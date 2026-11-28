module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27959 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27959_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27959Pattern row27959Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box27959_1_start : Option (Grid 12) := box27959_1_startRows.map Grid.ofRows
private theorem box27959_1_start_eq : (some (angleStart row27959Pattern row27959Cuts (205265626766245, 206004498580110))) = box27959_1_start := by decide +kernel

private def box27959_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_1_start.bind (run row27959Orientation.signs 14 0xa174a7817398a174a781321097a8a174a7812150a184827150212150))).map Grid.toRows)
private def box27959_1_gram0_run0 : Option (Grid 12) := box27959_1_gram0_run0Rows.map Grid.ofRows
private theorem box27959_1_gram0_run0_eq : (box27959_1_start.bind (run row27959Orientation.signs 14 0xa174a7817398a174a781321097a8a174a7812150a184827150212150)) = box27959_1_gram0_run0 := by decide +kernel

private theorem box27959_1_gram0_run : box27959_1_start.bind (run row27959Orientation.signs 14 0xa174a7817398a174a781321097a8a174a7812150a184827150212150) = box27959_1_gram0_run0 :=
  box27959_1_gram0_run0_eq

private def box27959_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_1_gram0_run0 0 0 3 7 (88218320660147) false).map Grid.toRows)
private def box27959_1_gram0_left : Option (Grid 12) := box27959_1_gram0_leftRows.map Grid.ofRows
private theorem box27959_1_gram0_left_eq : splitChild? row27959Orientation.signs box27959_1_gram0_run0 0 0 3 7 (88218320660147) false = box27959_1_gram0_left := by decide +kernel

private def box27959_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_1_gram0_run0 0 0 3 7 (88218320660147) true).map Grid.toRows)
private def box27959_1_gram0_right : Option (Grid 12) := box27959_1_gram0_rightRows.map Grid.ofRows
private theorem box27959_1_gram0_right_eq : splitChild? row27959Orientation.signs box27959_1_gram0_run0 0 0 3 7 (88218320660147) true = box27959_1_gram0_right := by decide +kernel

private def box27959_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_1_gram0_left.bind (run row27959Orientation.signs 6 0x705440314371437597837031))).map Grid.toRows)
private def box27959_1_gram1_run0 : Option (Grid 12) := box27959_1_gram1_run0Rows.map Grid.ofRows
private theorem box27959_1_gram1_run0_eq : (box27959_1_gram0_left.bind (run row27959Orientation.signs 6 0x705440314371437597837031)) = box27959_1_gram1_run0 := by decide +kernel

private theorem box27959_1_gram1_run : box27959_1_gram0_left.bind (run row27959Orientation.signs 6 0x705440314371437597837031) = box27959_1_gram1_run0 :=
  box27959_1_gram1_run0_eq

private def box27959_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_1_gram1_run0 0 0 3 7 (53061630294028) false).map Grid.toRows)
private def box27959_1_gram1_left : Option (Grid 12) := box27959_1_gram1_leftRows.map Grid.ofRows
private theorem box27959_1_gram1_left_eq : splitChild? row27959Orientation.signs box27959_1_gram1_run0 0 0 3 7 (53061630294028) false = box27959_1_gram1_left := by decide +kernel

private def box27959_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_1_gram1_run0 0 0 3 7 (53061630294028) true).map Grid.toRows)
private def box27959_1_gram1_right : Option (Grid 12) := box27959_1_gram1_rightRows.map Grid.ofRows
private theorem box27959_1_gram1_right_eq : splitChild? row27959Orientation.signs box27959_1_gram1_run0 0 0 3 7 (53061630294028) true = box27959_1_gram1_right := by decide +kernel

private def box27959_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_1_gram1_left.bind (run row27959Orientation.signs 32 0x321021a932b7b397a2b692b6b2a696a59573b273927391732173ba53b753a253a352978192815341827032702150923082739173807391434371507170313270))).map Grid.toRows)
private def box27959_1_gram2_run0 : Option (Grid 12) := box27959_1_gram2_run0Rows.map Grid.ofRows
private theorem box27959_1_gram2_run0_eq : (box27959_1_gram1_left.bind (run row27959Orientation.signs 32 0x321021a932b7b397a2b692b6b2a696a59573b273927391732173ba53b753a253a352978192815341827032702150923082739173807391434371507170313270)) = box27959_1_gram2_run0 := by decide +kernel

private theorem box27959_1_gram2_run : box27959_1_gram1_left.bind (run row27959Orientation.signs 32 0x321021a932b7b397a2b692b6b2a696a59573b273927391732173ba53b753a253a352978192815341827032702150923082739173807391434371507170313270) = box27959_1_gram2_run0 :=
  box27959_1_gram2_run0_eq

def box27959_1_gram2 : Tree 12 := .close 32 0x321021a932b7b397a2b692b6b2a696a59573b273927391732173ba53b753a253a352978192815341827032702150923082739173807391434371507170313270
private theorem box27959_1_gram2_checked : box27959_1_gram2.checkToFrom row27959Orientation.signs (fun _ => false) box27959_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27959_1_gram2_run (by decide +kernel)

private def box27959_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_1_gram1_right.bind (run row27959Orientation.signs 32 0x973292a1a28132712190321021a8a2b692b6b2a696a5a17495739273827391732173ba53b253a253a352a78153413270a2b69783928382738173ba53b253a253a3525371437170313270))).map Grid.toRows)
private def box27959_1_gram3_run0 : Option (Grid 12) := box27959_1_gram3_run0Rows.map Grid.ofRows
private theorem box27959_1_gram3_run0_eq : (box27959_1_gram1_right.bind (run row27959Orientation.signs 32 0x973292a1a28132712190321021a8a2b692b6b2a696a5a17495739273827391732173ba53b253a253a352a78153413270a2b69783928382738173ba53b253a253a3525371437170313270)) = box27959_1_gram3_run0 := by decide +kernel

private def box27959_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_1_gram3_run0.bind (run row27959Orientation.signs 5 0x973292a1a28132712190))).map Grid.toRows)
private def box27959_1_gram3_run32 : Option (Grid 12) := box27959_1_gram3_run32Rows.map Grid.ofRows
private theorem box27959_1_gram3_run32_eq : (box27959_1_gram3_run0.bind (run row27959Orientation.signs 5 0x973292a1a28132712190)) = box27959_1_gram3_run32 := by decide +kernel

private theorem box27959_1_gram3_run : box27959_1_gram1_right.bind (run row27959Orientation.signs 37 0x973292a1a28132712190321021a8a2b692b6b2a696a5a17495739273827391732173ba53b253a253a352a78153413270a2b69783928382738173ba53b253a253a3525371437170313270) = box27959_1_gram3_run32 :=
  run_from_eq row27959Orientation.signs 32 5 0x973292a1a28132712190321021a8a2b692b6b2a696a5a17495739273827391732173ba53b253a253a352a78153413270a2b69783928382738173ba53b253a253a3525371437170313270 box27959_1_gram3_run0_eq (box27959_1_gram3_run32_eq)

def box27959_1_gram3 : Tree 12 := .close 37 0x973292a1a28132712190321021a8a2b692b6b2a696a5a17495739273827391732173ba53b253a253a352a78153413270a2b69783928382738173ba53b253a253a3525371437170313270
private theorem box27959_1_gram3_checked : box27959_1_gram3.checkToFrom row27959Orientation.signs (fun _ => false) box27959_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27959_1_gram3_run (by decide +kernel)

def box27959_1_gram1 : Tree 12 := .split 6 0x705440314371437597837031 3 7 (53061630294028) box27959_1_gram2 box27959_1_gram3
private theorem box27959_1_gram1_checked : box27959_1_gram1.checkToFrom row27959Orientation.signs (fun _ => false) box27959_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27959_1_gram1_run box27959_1_gram1_left_eq box27959_1_gram1_right_eq box27959_1_gram2_checked box27959_1_gram3_checked

private def box27959_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_1_gram0_right.bind (run row27959Orientation.signs 32 0x21a992b7a2b692b6b2a696b4a18497839483927391738173ba53b753b253ba62a352a28184715371437182712130321073989287a2b6b2a6437597838173ba53b253a28153718271a34121307398978343713271))).map Grid.toRows)
private def box27959_1_gram4_run0 : Option (Grid 12) := box27959_1_gram4_run0Rows.map Grid.ofRows
private theorem box27959_1_gram4_run0_eq : (box27959_1_gram0_right.bind (run row27959Orientation.signs 32 0x21a992b7a2b692b6b2a696b4a18497839483927391738173ba53b753b253ba62a352a28184715371437182712130321073989287a2b6b2a6437597838173ba53b253a28153718271a34121307398978343713271)) = box27959_1_gram4_run0 := by decide +kernel

private def box27959_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_1_gram4_run0.bind (run row27959Orientation.signs 10 0x21a992b7a2b692b6b2a696b4a184978394839273))).map Grid.toRows)
private def box27959_1_gram4_run32 : Option (Grid 12) := box27959_1_gram4_run32Rows.map Grid.ofRows
private theorem box27959_1_gram4_run32_eq : (box27959_1_gram4_run0.bind (run row27959Orientation.signs 10 0x21a992b7a2b692b6b2a696b4a184978394839273)) = box27959_1_gram4_run32 := by decide +kernel

private theorem box27959_1_gram4_run : box27959_1_gram0_right.bind (run row27959Orientation.signs 42 0x21a992b7a2b692b6b2a696b4a18497839483927391738173ba53b753b253ba62a352a28184715371437182712130321073989287a2b6b2a6437597838173ba53b253a28153718271a34121307398978343713271) = box27959_1_gram4_run32 :=
  run_from_eq row27959Orientation.signs 32 10 0x21a992b7a2b692b6b2a696b4a18497839483927391738173ba53b753b253ba62a352a28184715371437182712130321073989287a2b6b2a6437597838173ba53b253a28153718271a34121307398978343713271 box27959_1_gram4_run0_eq (box27959_1_gram4_run32_eq)

def box27959_1_gram4 : Tree 12 := .close 42 0x21a992b7a2b692b6b2a696b4a18497839483927391738173ba53b753b253ba62a352a28184715371437182712130321073989287a2b6b2a6437597838173ba53b253a28153718271a34121307398978343713271
private theorem box27959_1_gram4_checked : box27959_1_gram4.checkToFrom row27959Orientation.signs (fun _ => false) box27959_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box27959_1_gram4_run (by decide +kernel)

def box27959_1_gram0 : Tree 12 := .split 14 0xa174a7817398a174a781321097a8a174a7812150a184827150212150 3 7 (88218320660147) box27959_1_gram1 box27959_1_gram4
private theorem box27959_1_gram0_checked : box27959_1_gram0.checkToFrom row27959Orientation.signs (fun _ => false) box27959_1_start = true :=
  Tree.checkToFrom_split_eq box27959_1_gram0_run box27959_1_gram0_left_eq box27959_1_gram0_right_eq box27959_1_gram1_checked box27959_1_gram4_checked

def box27959_1 : CoherenceTree 12 := .box box27959_1_gram0

theorem box27959_1_checked : box27959_1.withAngles row27959Pattern row27959Orientation.signs row27959Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27959Pattern) (s := row27959Orientation.signs) (cuts := row27959Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box27959_1_gram0)
    box27959_1_start_eq box27959_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
