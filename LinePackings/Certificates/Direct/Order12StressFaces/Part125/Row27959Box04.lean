module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27959 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27959_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27959Pattern row27959Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27959_4_start : Option (Grid 12) := box27959_4_startRows.map Grid.ofRows
private theorem box27959_4_start_eq : (some (angleStart row27959Pattern row27959Cuts (207112806300908, 207482242207841))) = box27959_4_start := by decide +kernel

private def box27959_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_4_start.bind (run row27959Orientation.signs 3 0x321021507398))).map Grid.toRows)
private def box27959_4_gram0_run0 : Option (Grid 12) := box27959_4_gram0_run0Rows.map Grid.ofRows
private theorem box27959_4_gram0_run0_eq : (box27959_4_start.bind (run row27959Orientation.signs 3 0x321021507398)) = box27959_4_gram0_run0 := by decide +kernel

private theorem box27959_4_gram0_run : box27959_4_start.bind (run row27959Orientation.signs 3 0x321021507398) = box27959_4_gram0_run0 :=
  box27959_4_gram0_run0_eq

private def box27959_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_4_gram0_run0 0 0 3 7 (93099440272778) false).map Grid.toRows)
private def box27959_4_gram0_left : Option (Grid 12) := box27959_4_gram0_leftRows.map Grid.ofRows
private theorem box27959_4_gram0_left_eq : splitChild? row27959Orientation.signs box27959_4_gram0_run0 0 0 3 7 (93099440272778) false = box27959_4_gram0_left := by decide +kernel

private def box27959_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_4_gram0_run0 0 0 3 7 (93099440272778) true).map Grid.toRows)
private def box27959_4_gram0_right : Option (Grid 12) := box27959_4_gram0_rightRows.map Grid.ofRows
private theorem box27959_4_gram0_right_eq : splitChild? row27959Orientation.signs box27959_4_gram0_run0 0 0 3 7 (93099440272778) true = box27959_4_gram0_right := by decide +kernel

private def box27959_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_4_gram0_left.bind (run row27959Orientation.signs 2 0x43759783))).map Grid.toRows)
private def box27959_4_gram1_run0 : Option (Grid 12) := box27959_4_gram1_run0Rows.map Grid.ofRows
private theorem box27959_4_gram1_run0_eq : (box27959_4_gram0_left.bind (run row27959Orientation.signs 2 0x43759783)) = box27959_4_gram1_run0 := by decide +kernel

private theorem box27959_4_gram1_run : box27959_4_gram0_left.bind (run row27959Orientation.signs 2 0x43759783) = box27959_4_gram1_run0 :=
  box27959_4_gram1_run0_eq

private def box27959_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_4_gram1_run0 0 0 3 7 (58208423567346) false).map Grid.toRows)
private def box27959_4_gram1_left : Option (Grid 12) := box27959_4_gram1_leftRows.map Grid.ofRows
private theorem box27959_4_gram1_left_eq : splitChild? row27959Orientation.signs box27959_4_gram1_run0 0 0 3 7 (58208423567346) false = box27959_4_gram1_left := by decide +kernel

private def box27959_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_4_gram1_run0 0 0 3 7 (58208423567346) true).map Grid.toRows)
private def box27959_4_gram1_right : Option (Grid 12) := box27959_4_gram1_rightRows.map Grid.ofRows
private theorem box27959_4_gram1_right_eq : splitChild? row27959Orientation.signs box27959_4_gram1_run0 0 0 3 7 (58208423567346) true = box27959_4_gram1_right := by decide +kernel

private def box27959_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_4_gram1_left.bind (run row27959Orientation.signs 32 0x42a942b7a2b692b6b2a6b2739273ba53a253a3529781947142714231219032509230a2b692b6b2a696a59573b273527391732173ba53b753a253a3529781534150414031327091739143437150717031))).map Grid.toRows)
private def box27959_4_gram2_run0 : Option (Grid 12) := box27959_4_gram2_run0Rows.map Grid.ofRows
private theorem box27959_4_gram2_run0_eq : (box27959_4_gram1_left.bind (run row27959Orientation.signs 32 0x42a942b7a2b692b6b2a6b2739273ba53a253a3529781947142714231219032509230a2b692b6b2a696a59573b273527391732173ba53b753a253a3529781534150414031327091739143437150717031)) = box27959_4_gram2_run0 := by decide +kernel

private def box27959_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_4_gram2_run0.bind (run row27959Orientation.signs 8 0x42a942b7a2b692b6b2a6b2739273ba53))).map Grid.toRows)
private def box27959_4_gram2_run32 : Option (Grid 12) := box27959_4_gram2_run32Rows.map Grid.ofRows
private theorem box27959_4_gram2_run32_eq : (box27959_4_gram2_run0.bind (run row27959Orientation.signs 8 0x42a942b7a2b692b6b2a6b2739273ba53)) = box27959_4_gram2_run32 := by decide +kernel

private theorem box27959_4_gram2_run : box27959_4_gram1_left.bind (run row27959Orientation.signs 40 0x42a942b7a2b692b6b2a6b2739273ba53a253a3529781947142714231219032509230a2b692b6b2a696a59573b273527391732173ba53b753a253a3529781534150414031327091739143437150717031) = box27959_4_gram2_run32 :=
  run_from_eq row27959Orientation.signs 32 8 0x42a942b7a2b692b6b2a6b2739273ba53a253a3529781947142714231219032509230a2b692b6b2a696a59573b273527391732173ba53b753a253a3529781534150414031327091739143437150717031 box27959_4_gram2_run0_eq (box27959_4_gram2_run32_eq)

def box27959_4_gram2 : Tree 12 := .close 40 0x42a942b7a2b692b6b2a6b2739273ba53a253a3529781947142714231219032509230a2b692b6b2a696a59573b273527391732173ba53b753a253a3529781534150414031327091739143437150717031
private theorem box27959_4_gram2_checked : box27959_4_gram2.checkToFrom row27959Orientation.signs (fun _ => false) box27959_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27959_4_gram2_run (by decide +kernel)

private def box27959_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_4_gram1_right.bind (run row27959Orientation.signs 21 0xa2b696b4ba53a3529471a2b6a784a184928382739173ba53b253a3528471534132709783817343717031))).map Grid.toRows)
private def box27959_4_gram3_run0 : Option (Grid 12) := box27959_4_gram3_run0Rows.map Grid.ofRows
private theorem box27959_4_gram3_run0_eq : (box27959_4_gram1_right.bind (run row27959Orientation.signs 21 0xa2b696b4ba53a3529471a2b6a784a184928382739173ba53b253a3528471534132709783817343717031)) = box27959_4_gram3_run0 := by decide +kernel

private theorem box27959_4_gram3_run : box27959_4_gram1_right.bind (run row27959Orientation.signs 21 0xa2b696b4ba53a3529471a2b6a784a184928382739173ba53b253a3528471534132709783817343717031) = box27959_4_gram3_run0 :=
  box27959_4_gram3_run0_eq

private def box27959_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_4_gram3_run0 0 0 3 7 (75653931920062) false).map Grid.toRows)
private def box27959_4_gram3_left : Option (Grid 12) := box27959_4_gram3_leftRows.map Grid.ofRows
private theorem box27959_4_gram3_left_eq : splitChild? row27959Orientation.signs box27959_4_gram3_run0 0 0 3 7 (75653931920062) false = box27959_4_gram3_left := by decide +kernel

private def box27959_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_4_gram3_run0 0 0 3 7 (75653931920062) true).map Grid.toRows)
private def box27959_4_gram3_right : Option (Grid 12) := box27959_4_gram3_rightRows.map Grid.ofRows
private theorem box27959_4_gram3_right_eq : splitChild? row27959Orientation.signs box27959_4_gram3_run0 0 0 3 7 (75653931920062) true = box27959_4_gram3_right := by decide +kernel

private def box27959_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_4_gram3_left.bind (run row27959Orientation.signs 22 0x321021a93297a2b692b6b2a6ba74a274a174a7939783b273927391732173b753b4534253a352537143713270))).map Grid.toRows)
private def box27959_4_gram4_run0 : Option (Grid 12) := box27959_4_gram4_run0Rows.map Grid.ofRows
private theorem box27959_4_gram4_run0_eq : (box27959_4_gram3_left.bind (run row27959Orientation.signs 22 0x321021a93297a2b692b6b2a6ba74a274a174a7939783b273927391732173b753b4534253a352537143713270)) = box27959_4_gram4_run0 := by decide +kernel

private theorem box27959_4_gram4_run : box27959_4_gram3_left.bind (run row27959Orientation.signs 22 0x321021a93297a2b692b6b2a6ba74a274a174a7939783b273927391732173b753b4534253a352537143713270) = box27959_4_gram4_run0 :=
  box27959_4_gram4_run0_eq

def box27959_4_gram4 : Tree 12 := .close 22 0x321021a93297a2b692b6b2a6ba74a274a174a7939783b273927391732173b753b4534253a352537143713270
private theorem box27959_4_gram4_checked : box27959_4_gram4.checkToFrom row27959Orientation.signs (fun _ => false) box27959_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box27959_4_gram4_run (by decide +kernel)

private def box27959_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_4_gram3_right.bind (run row27959Orientation.signs 24 0x312021a83297a2b692b6b2a6ba84a284a184a274a7939783b873b27382738173b753b453425353714371427132713270))).map Grid.toRows)
private def box27959_4_gram5_run0 : Option (Grid 12) := box27959_4_gram5_run0Rows.map Grid.ofRows
private theorem box27959_4_gram5_run0_eq : (box27959_4_gram3_right.bind (run row27959Orientation.signs 24 0x312021a83297a2b692b6b2a6ba84a284a184a274a7939783b873b27382738173b753b453425353714371427132713270)) = box27959_4_gram5_run0 := by decide +kernel

private theorem box27959_4_gram5_run : box27959_4_gram3_right.bind (run row27959Orientation.signs 24 0x312021a83297a2b692b6b2a6ba84a284a184a274a7939783b873b27382738173b753b453425353714371427132713270) = box27959_4_gram5_run0 :=
  box27959_4_gram5_run0_eq

def box27959_4_gram5 : Tree 12 := .close 24 0x312021a83297a2b692b6b2a6ba84a284a184a274a7939783b873b27382738173b753b453425353714371427132713270
private theorem box27959_4_gram5_checked : box27959_4_gram5.checkToFrom row27959Orientation.signs (fun _ => false) box27959_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box27959_4_gram5_run (by decide +kernel)

def box27959_4_gram3 : Tree 12 := .split 21 0xa2b696b4ba53a3529471a2b6a784a184928382739173ba53b253a3528471534132709783817343717031 3 7 (75653931920062) box27959_4_gram4 box27959_4_gram5
private theorem box27959_4_gram3_checked : box27959_4_gram3.checkToFrom row27959Orientation.signs (fun _ => false) box27959_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27959_4_gram3_run box27959_4_gram3_left_eq box27959_4_gram3_right_eq box27959_4_gram4_checked box27959_4_gram5_checked

def box27959_4_gram1 : Tree 12 := .split 2 0x43759783 3 7 (58208423567346) box27959_4_gram2 box27959_4_gram3
private theorem box27959_4_gram1_checked : box27959_4_gram1.checkToFrom row27959Orientation.signs (fun _ => false) box27959_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27959_4_gram1_run box27959_4_gram1_left_eq box27959_4_gram1_right_eq box27959_4_gram2_checked box27959_4_gram3_checked

private def box27959_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_4_gram0_right.bind (run row27959Orientation.signs 26 0x21a8a2b6a18482738173ba53b253a352a2818471537182715271a341213032107398a18497832130321073989783217343713271))).map Grid.toRows)
private def box27959_4_gram6_run0 : Option (Grid 12) := box27959_4_gram6_run0Rows.map Grid.ofRows
private theorem box27959_4_gram6_run0_eq : (box27959_4_gram0_right.bind (run row27959Orientation.signs 26 0x21a8a2b6a18482738173ba53b253a352a2818471537182715271a341213032107398a18497832130321073989783217343713271)) = box27959_4_gram6_run0 := by decide +kernel

private theorem box27959_4_gram6_run : box27959_4_gram0_right.bind (run row27959Orientation.signs 26 0x21a8a2b6a18482738173ba53b253a352a2818471537182715271a341213032107398a18497832130321073989783217343713271) = box27959_4_gram6_run0 :=
  box27959_4_gram6_run0_eq

def box27959_4_gram6 : Tree 12 := .close 26 0x21a8a2b6a18482738173ba53b253a352a2818471537182715271a341213032107398a18497832130321073989783217343713271
private theorem box27959_4_gram6_checked : box27959_4_gram6.checkToFrom row27959Orientation.signs (fun _ => false) box27959_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box27959_4_gram6_run (by decide +kernel)

def box27959_4_gram0 : Tree 12 := .split 3 0x321021507398 3 7 (93099440272778) box27959_4_gram1 box27959_4_gram6
private theorem box27959_4_gram0_checked : box27959_4_gram0.checkToFrom row27959Orientation.signs (fun _ => false) box27959_4_start = true :=
  Tree.checkToFrom_split_eq box27959_4_gram0_run box27959_4_gram0_left_eq box27959_4_gram0_right_eq box27959_4_gram1_checked box27959_4_gram6_checked

def box27959_4 : CoherenceTree 12 := .box box27959_4_gram0

theorem box27959_4_checked : box27959_4.withAngles row27959Pattern row27959Orientation.signs row27959Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27959Pattern) (s := row27959Orientation.signs) (cuts := row27959Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27959_4_gram0)
    box27959_4_start_eq box27959_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
