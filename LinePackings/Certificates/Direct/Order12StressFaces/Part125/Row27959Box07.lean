module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27959 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27959_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27959Pattern row27959Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27959_7_start : Option (Grid 12) := box27959_7_startRows.map Grid.ofRows
private theorem box27959_7_start_eq : (some (angleStart row27959Pattern row27959Cuts (208221114021707, 208590549928640))) = box27959_7_start := by decide +kernel

private def box27959_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_7_start.bind (run row27959Orientation.signs 9 0x32107398215097a8a781a184847182718541))).map Grid.toRows)
private def box27959_7_gram0_run0 : Option (Grid 12) := box27959_7_gram0_run0Rows.map Grid.ofRows
private theorem box27959_7_gram0_run0_eq : (box27959_7_start.bind (run row27959Orientation.signs 9 0x32107398215097a8a781a184847182718541)) = box27959_7_gram0_run0 := by decide +kernel

private theorem box27959_7_gram0_run : box27959_7_start.bind (run row27959Orientation.signs 9 0x32107398215097a8a781a184847182718541) = box27959_7_gram0_run0 :=
  box27959_7_gram0_run0_eq

private def box27959_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_7_gram0_run0 0 0 3 7 (96692282349826) false).map Grid.toRows)
private def box27959_7_gram0_left : Option (Grid 12) := box27959_7_gram0_leftRows.map Grid.ofRows
private theorem box27959_7_gram0_left_eq : splitChild? row27959Orientation.signs box27959_7_gram0_run0 0 0 3 7 (96692282349826) false = box27959_7_gram0_left := by decide +kernel

private def box27959_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_7_gram0_run0 0 0 3 7 (96692282349826) true).map Grid.toRows)
private def box27959_7_gram0_right : Option (Grid 12) := box27959_7_gram0_rightRows.map Grid.ofRows
private theorem box27959_7_gram0_right_eq : splitChild? row27959Orientation.signs box27959_7_gram0_run0 0 0 3 7 (96692282349826) true = box27959_7_gram0_right := by decide +kernel

private def box27959_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_7_gram0_left.bind (run row27959Orientation.signs 1 0x4375))).map Grid.toRows)
private def box27959_7_gram1_run0 : Option (Grid 12) := box27959_7_gram1_run0Rows.map Grid.ofRows
private theorem box27959_7_gram1_run0_eq : (box27959_7_gram0_left.bind (run row27959Orientation.signs 1 0x4375)) = box27959_7_gram1_run0 := by decide +kernel

private theorem box27959_7_gram1_run : box27959_7_gram0_left.bind (run row27959Orientation.signs 1 0x4375) = box27959_7_gram1_run0 :=
  box27959_7_gram1_run0_eq

private def box27959_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_7_gram1_run0 0 0 3 7 (61640221917142) false).map Grid.toRows)
private def box27959_7_gram1_left : Option (Grid 12) := box27959_7_gram1_leftRows.map Grid.ofRows
private theorem box27959_7_gram1_left_eq : splitChild? row27959Orientation.signs box27959_7_gram1_run0 0 0 3 7 (61640221917142) false = box27959_7_gram1_left := by decide +kernel

private def box27959_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_7_gram1_run0 0 0 3 7 (61640221917142) true).map Grid.toRows)
private def box27959_7_gram1_right : Option (Grid 12) := box27959_7_gram1_rightRows.map Grid.ofRows
private theorem box27959_7_gram1_right_eq : splitChild? row27959Orientation.signs box27959_7_gram1_run0 0 0 3 7 (61640221917142) true = box27959_7_gram1_right := by decide +kernel

private def box27959_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_7_gram1_left.bind (run row27959Orientation.signs 32 0xa2b6ba53a352a2b6b273ba53a3523250a2b65273ba53a253a3523250b2735273b75397815341504140319173a0539143a3524371a04132704375978350717031))).map Grid.toRows)
private def box27959_7_gram2_run0 : Option (Grid 12) := box27959_7_gram2_run0Rows.map Grid.ofRows
private theorem box27959_7_gram2_run0_eq : (box27959_7_gram1_left.bind (run row27959Orientation.signs 32 0xa2b6ba53a352a2b6b273ba53a3523250a2b65273ba53a253a3523250b2735273b75397815341504140319173a0539143a3524371a04132704375978350717031)) = box27959_7_gram2_run0 := by decide +kernel

private theorem box27959_7_gram2_run : box27959_7_gram1_left.bind (run row27959Orientation.signs 32 0xa2b6ba53a352a2b6b273ba53a3523250a2b65273ba53a253a3523250b2735273b75397815341504140319173a0539143a3524371a04132704375978350717031) = box27959_7_gram2_run0 :=
  box27959_7_gram2_run0_eq

private def box27959_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_7_gram2_run0 0 0 3 7 (44114191700800) false).map Grid.toRows)
private def box27959_7_gram2_left : Option (Grid 12) := box27959_7_gram2_leftRows.map Grid.ofRows
private theorem box27959_7_gram2_left_eq : splitChild? row27959Orientation.signs box27959_7_gram2_run0 0 0 3 7 (44114191700800) false = box27959_7_gram2_left := by decide +kernel

private def box27959_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_7_gram2_run0 0 0 3 7 (44114191700800) true).map Grid.toRows)
private def box27959_7_gram2_right : Option (Grid 12) := box27959_7_gram2_rightRows.map Grid.ofRows
private theorem box27959_7_gram2_right_eq : splitChild? row27959Orientation.signs box27959_7_gram2_run0 0 0 3 7 (44114191700800) true = box27959_7_gram2_right := by decide +kernel

private def box27959_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_7_gram2_left.bind (run row27959Orientation.signs 19 0xb2a6ba74a793b273b753b453a253a352978153413270b3979783527391738173b75343717031))).map Grid.toRows)
private def box27959_7_gram3_run0 : Option (Grid 12) := box27959_7_gram3_run0Rows.map Grid.ofRows
private theorem box27959_7_gram3_run0_eq : (box27959_7_gram2_left.bind (run row27959Orientation.signs 19 0xb2a6ba74a793b273b753b453a253a352978153413270b3979783527391738173b75343717031)) = box27959_7_gram3_run0 := by decide +kernel

private theorem box27959_7_gram3_run : box27959_7_gram2_left.bind (run row27959Orientation.signs 19 0xb2a6ba74a793b273b753b453a253a352978153413270b3979783527391738173b75343717031) = box27959_7_gram3_run0 :=
  box27959_7_gram3_run0_eq

def box27959_7_gram3 : Tree 12 := .close 19 0xb2a6ba74a793b273b753b453a253a352978153413270b3979783527391738173b75343717031
private theorem box27959_7_gram3_checked : box27959_7_gram3.checkToFrom row27959Orientation.signs (fun _ => false) box27959_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27959_7_gram3_run (by decide +kernel)

private def box27959_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_7_gram2_right.bind (run row27959Orientation.signs 22 0x90a4a052a091947150414031a2b6ba74a79397839083b273527391738073b753b453a3525371437170313270))).map Grid.toRows)
private def box27959_7_gram4_run0 : Option (Grid 12) := box27959_7_gram4_run0Rows.map Grid.ofRows
private theorem box27959_7_gram4_run0_eq : (box27959_7_gram2_right.bind (run row27959Orientation.signs 22 0x90a4a052a091947150414031a2b6ba74a79397839083b273527391738073b753b453a3525371437170313270)) = box27959_7_gram4_run0 := by decide +kernel

private theorem box27959_7_gram4_run : box27959_7_gram2_right.bind (run row27959Orientation.signs 22 0x90a4a052a091947150414031a2b6ba74a79397839083b273527391738073b753b453a3525371437170313270) = box27959_7_gram4_run0 :=
  box27959_7_gram4_run0_eq

def box27959_7_gram4 : Tree 12 := .close 22 0x90a4a052a091947150414031a2b6ba74a79397839083b273527391738073b753b453a3525371437170313270
private theorem box27959_7_gram4_checked : box27959_7_gram4.checkToFrom row27959Orientation.signs (fun _ => false) box27959_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box27959_7_gram4_run (by decide +kernel)

def box27959_7_gram2 : Tree 12 := .split 32 0xa2b6ba53a352a2b6b273ba53a3523250a2b65273ba53a253a3523250b2735273b75397815341504140319173a0539143a3524371a04132704375978350717031 3 7 (44114191700800) box27959_7_gram3 box27959_7_gram4
private theorem box27959_7_gram2_checked : box27959_7_gram2.checkToFrom row27959Orientation.signs (fun _ => false) box27959_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27959_7_gram2_run box27959_7_gram2_left_eq box27959_7_gram2_right_eq box27959_7_gram3_checked box27959_7_gram4_checked

private def box27959_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_7_gram1_right.bind (run row27959Orientation.signs 5 0x8571b897928797838273))).map Grid.toRows)
private def box27959_7_gram5_run0 : Option (Grid 12) := box27959_7_gram5_run0Rows.map Grid.ofRows
private theorem box27959_7_gram5_run0_eq : (box27959_7_gram1_right.bind (run row27959Orientation.signs 5 0x8571b897928797838273)) = box27959_7_gram5_run0 := by decide +kernel

private theorem box27959_7_gram5_run : box27959_7_gram1_right.bind (run row27959Orientation.signs 5 0x8571b897928797838273) = box27959_7_gram5_run0 :=
  box27959_7_gram5_run0_eq

private def box27959_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_7_gram5_run0 0 0 3 7 (79166252133484) false).map Grid.toRows)
private def box27959_7_gram5_left : Option (Grid 12) := box27959_7_gram5_leftRows.map Grid.ofRows
private theorem box27959_7_gram5_left_eq : splitChild? row27959Orientation.signs box27959_7_gram5_run0 0 0 3 7 (79166252133484) false = box27959_7_gram5_left := by decide +kernel

private def box27959_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_7_gram5_run0 0 0 3 7 (79166252133484) true).map Grid.toRows)
private def box27959_7_gram5_right : Option (Grid 12) := box27959_7_gram5_rightRows.map Grid.ofRows
private theorem box27959_7_gram5_right_eq : splitChild? row27959Orientation.signs box27959_7_gram5_run0 0 0 3 7 (79166252133484) true = box27959_7_gram5_right := by decide +kernel

private def box27959_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_7_gram5_left.bind (run row27959Orientation.signs 30 0x21a9a2b692b6b2a696b4ba74a174b273927391732173b753b453a791a781a28194715341927082703270a18497839083917381732173807343717031))).map Grid.toRows)
private def box27959_7_gram6_run0 : Option (Grid 12) := box27959_7_gram6_run0Rows.map Grid.ofRows
private theorem box27959_7_gram6_run0_eq : (box27959_7_gram5_left.bind (run row27959Orientation.signs 30 0x21a9a2b692b6b2a696b4ba74a174b273927391732173b753b453a791a781a28194715341927082703270a18497839083917381732173807343717031)) = box27959_7_gram6_run0 := by decide +kernel

private theorem box27959_7_gram6_run : box27959_7_gram5_left.bind (run row27959Orientation.signs 30 0x21a9a2b692b6b2a696b4ba74a174b273927391732173b753b453a791a781a28194715341927082703270a18497839083917381732173807343717031) = box27959_7_gram6_run0 :=
  box27959_7_gram6_run0_eq

def box27959_7_gram6 : Tree 12 := .close 30 0x21a9a2b692b6b2a696b4ba74a174b273927391732173b753b453a791a781a28194715341927082703270a18497839083917381732173807343717031
private theorem box27959_7_gram6_checked : box27959_7_gram6.checkToFrom row27959Orientation.signs (fun _ => false) box27959_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box27959_7_gram6_run (by decide +kernel)

private def box27959_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_7_gram5_right.bind (run row27959Orientation.signs 32 0x312021a93297a2b692b6b2a696b4ba84a184b87392739173b753b453b253a28194718471927182715341327021305287a18497838573917381735371437132717031))).map Grid.toRows)
private def box27959_7_gram7_run0 : Option (Grid 12) := box27959_7_gram7_run0Rows.map Grid.ofRows
private theorem box27959_7_gram7_run0_eq : (box27959_7_gram5_right.bind (run row27959Orientation.signs 32 0x312021a93297a2b692b6b2a696b4ba84a184b87392739173b753b453b253a28194718471927182715341327021305287a18497838573917381735371437132717031)) = box27959_7_gram7_run0 := by decide +kernel

private def box27959_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_7_gram7_run0.bind (run row27959Orientation.signs 1 0x3120))).map Grid.toRows)
private def box27959_7_gram7_run32 : Option (Grid 12) := box27959_7_gram7_run32Rows.map Grid.ofRows
private theorem box27959_7_gram7_run32_eq : (box27959_7_gram7_run0.bind (run row27959Orientation.signs 1 0x3120)) = box27959_7_gram7_run32 := by decide +kernel

private theorem box27959_7_gram7_run : box27959_7_gram5_right.bind (run row27959Orientation.signs 33 0x312021a93297a2b692b6b2a696b4ba84a184b87392739173b753b453b253a28194718471927182715341327021305287a18497838573917381735371437132717031) = box27959_7_gram7_run32 :=
  run_from_eq row27959Orientation.signs 32 1 0x312021a93297a2b692b6b2a696b4ba84a184b87392739173b753b453b253a28194718471927182715341327021305287a18497838573917381735371437132717031 box27959_7_gram7_run0_eq (box27959_7_gram7_run32_eq)

def box27959_7_gram7 : Tree 12 := .close 33 0x312021a93297a2b692b6b2a696b4ba84a184b87392739173b753b453b253a28194718471927182715341327021305287a18497838573917381735371437132717031
private theorem box27959_7_gram7_checked : box27959_7_gram7.checkToFrom row27959Orientation.signs (fun _ => false) box27959_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box27959_7_gram7_run (by decide +kernel)

def box27959_7_gram5 : Tree 12 := .split 5 0x8571b897928797838273 3 7 (79166252133484) box27959_7_gram6 box27959_7_gram7
private theorem box27959_7_gram5_checked : box27959_7_gram5.checkToFrom row27959Orientation.signs (fun _ => false) box27959_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27959_7_gram5_run box27959_7_gram5_left_eq box27959_7_gram5_right_eq box27959_7_gram6_checked box27959_7_gram7_checked

def box27959_7_gram1 : Tree 12 := .split 1 0x4375 3 7 (61640221917142) box27959_7_gram2 box27959_7_gram5
private theorem box27959_7_gram1_checked : box27959_7_gram1.checkToFrom row27959Orientation.signs (fun _ => false) box27959_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27959_7_gram1_run box27959_7_gram1_left_eq box27959_7_gram1_right_eq box27959_7_gram2_checked box27959_7_gram5_checked

private def box27959_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_7_gram0_right.bind (run row27959Orientation.signs 25 0x21a8a2b6ba84a184b87382738173b753b453b253537143715271435021303210739897835021213032107398978321733271))).map Grid.toRows)
private def box27959_7_gram8_run0 : Option (Grid 12) := box27959_7_gram8_run0Rows.map Grid.ofRows
private theorem box27959_7_gram8_run0_eq : (box27959_7_gram0_right.bind (run row27959Orientation.signs 25 0x21a8a2b6ba84a184b87382738173b753b453b253537143715271435021303210739897835021213032107398978321733271)) = box27959_7_gram8_run0 := by decide +kernel

private theorem box27959_7_gram8_run : box27959_7_gram0_right.bind (run row27959Orientation.signs 25 0x21a8a2b6ba84a184b87382738173b753b453b253537143715271435021303210739897835021213032107398978321733271) = box27959_7_gram8_run0 :=
  box27959_7_gram8_run0_eq

def box27959_7_gram8 : Tree 12 := .close 25 0x21a8a2b6ba84a184b87382738173b753b453b253537143715271435021303210739897835021213032107398978321733271
private theorem box27959_7_gram8_checked : box27959_7_gram8.checkToFrom row27959Orientation.signs (fun _ => false) box27959_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box27959_7_gram8_run (by decide +kernel)

def box27959_7_gram0 : Tree 12 := .split 9 0x32107398215097a8a781a184847182718541 3 7 (96692282349826) box27959_7_gram1 box27959_7_gram8
private theorem box27959_7_gram0_checked : box27959_7_gram0.checkToFrom row27959Orientation.signs (fun _ => false) box27959_7_start = true :=
  Tree.checkToFrom_split_eq box27959_7_gram0_run box27959_7_gram0_left_eq box27959_7_gram0_right_eq box27959_7_gram1_checked box27959_7_gram8_checked

def box27959_7 : CoherenceTree 12 := .box box27959_7_gram0

theorem box27959_7_checked : box27959_7.withAngles row27959Pattern row27959Orientation.signs row27959Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27959Pattern) (s := row27959Orientation.signs) (cuts := row27959Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27959_7_gram0)
    box27959_7_start_eq box27959_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
