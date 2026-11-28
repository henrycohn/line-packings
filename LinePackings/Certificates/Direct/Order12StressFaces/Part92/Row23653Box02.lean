module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23653 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23653_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23653Pattern row23653Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box23653_2_start : Option (Grid 12) := box23653_2_startRows.map Grid.ofRows
private theorem box23653_2_start_eq : (some (angleStart row23653Pattern row23653Cuts (206004498580110, 206743370393976))) = box23653_2_start := by decide +kernel

private def box23653_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_2_start.bind (run row23653Orientation.signs 32 0x94a797a42153657243722130321094a797a4769421532130321094a797a421532130321094a797a421532130321094a797a421532130321094a797a494a7738597a4215353712130321094a7738597a4215353712130321094a7738597a4215353712130321094a7738597a494a797a4502194602130321094a797a4215363426042537173513251946021303210))).map Grid.toRows)
private def box23653_2_gram0_run0 : Option (Grid 12) := box23653_2_gram0_run0Rows.map Grid.ofRows
private theorem box23653_2_gram0_run0_eq : (box23653_2_start.bind (run row23653Orientation.signs 32 0x94a797a42153657243722130321094a797a4769421532130321094a797a421532130321094a797a421532130321094a797a421532130321094a797a494a7738597a4215353712130321094a7738597a4215353712130321094a7738597a4215353712130321094a7738597a494a797a4502194602130321094a797a4215363426042537173513251946021303210)) = box23653_2_gram0_run0 := by decide +kernel

private def box23653_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_2_gram0_run0.bind (run row23653Orientation.signs 32 0x94a797a42153657243722130321094a797a4769421532130321094a797a421532130321094a797a421532130321094a797a421532130321094a797a494a7738597a4215353712130321094a77385))).map Grid.toRows)
private def box23653_2_gram0_run32 : Option (Grid 12) := box23653_2_gram0_run32Rows.map Grid.ofRows
private theorem box23653_2_gram0_run32_eq : (box23653_2_gram0_run0.bind (run row23653Orientation.signs 32 0x94a797a42153657243722130321094a797a4769421532130321094a797a421532130321094a797a421532130321094a797a421532130321094a797a494a7738597a4215353712130321094a77385)) = box23653_2_gram0_run32 := by decide +kernel

private def box23653_2_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_2_gram0_run32.bind (run row23653Orientation.signs 7 0x94a797a421536572437221303210))).map Grid.toRows)
private def box23653_2_gram0_run64 : Option (Grid 12) := box23653_2_gram0_run64Rows.map Grid.ofRows
private theorem box23653_2_gram0_run64_eq : (box23653_2_gram0_run32.bind (run row23653Orientation.signs 7 0x94a797a421536572437221303210)) = box23653_2_gram0_run64 := by decide +kernel

private theorem box23653_2_gram0_run : box23653_2_start.bind (run row23653Orientation.signs 71 0x94a797a42153657243722130321094a797a4769421532130321094a797a421532130321094a797a421532130321094a797a421532130321094a797a494a7738597a4215353712130321094a7738597a4215353712130321094a7738597a4215353712130321094a7738597a494a797a4502194602130321094a797a4215363426042537173513251946021303210) = box23653_2_gram0_run64 :=
  run_from_eq row23653Orientation.signs 32 39 0x94a797a42153657243722130321094a797a4769421532130321094a797a421532130321094a797a421532130321094a797a421532130321094a797a494a7738597a4215353712130321094a7738597a4215353712130321094a7738597a4215353712130321094a7738597a494a797a4502194602130321094a797a4215363426042537173513251946021303210 box23653_2_gram0_run0_eq (run_from_eq row23653Orientation.signs 32 7 0x94a797a42153657243722130321094a797a4769421532130321094a797a421532130321094a797a421532130321094a797a421532130321094a797a494a7738597a4215353712130321094a77385 box23653_2_gram0_run32_eq (box23653_2_gram0_run64_eq))

private def box23653_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_2_gram0_run64 0 0 3 4 (106008252323083) false).map Grid.toRows)
private def box23653_2_gram0_left : Option (Grid 12) := box23653_2_gram0_leftRows.map Grid.ofRows
private theorem box23653_2_gram0_left_eq : splitChild? row23653Orientation.signs box23653_2_gram0_run64 0 0 3 4 (106008252323083) false = box23653_2_gram0_left := by decide +kernel

private def box23653_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_2_gram0_run64 0 0 3 4 (106008252323083) true).map Grid.toRows)
private def box23653_2_gram0_right : Option (Grid 12) := box23653_2_gram0_rightRows.map Grid.ofRows
private theorem box23653_2_gram0_right_eq : splitChild? row23653Orientation.signs box23653_2_gram0_run64 0 0 3 4 (106008252323083) true = box23653_2_gram0_right := by decide +kernel

private def box23653_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_2_gram0_left.bind (run row23653Orientation.signs 1 0x9274))).map Grid.toRows)
private def box23653_2_gram1_run0 : Option (Grid 12) := box23653_2_gram1_run0Rows.map Grid.ofRows
private theorem box23653_2_gram1_run0_eq : (box23653_2_gram0_left.bind (run row23653Orientation.signs 1 0x9274)) = box23653_2_gram1_run0 := by decide +kernel

private theorem box23653_2_gram1_run : box23653_2_gram0_left.bind (run row23653Orientation.signs 1 0x9274) = box23653_2_gram1_run0 :=
  box23653_2_gram1_run0_eq

private def box23653_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_2_gram1_run0 0 0 3 4 (65264539802978) false).map Grid.toRows)
private def box23653_2_gram1_left : Option (Grid 12) := box23653_2_gram1_leftRows.map Grid.ofRows
private theorem box23653_2_gram1_left_eq : splitChild? row23653Orientation.signs box23653_2_gram1_run0 0 0 3 4 (65264539802978) false = box23653_2_gram1_left := by decide +kernel

private def box23653_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23653Orientation.signs box23653_2_gram1_run0 0 0 3 4 (65264539802978) true).map Grid.toRows)
private def box23653_2_gram1_right : Option (Grid 12) := box23653_2_gram1_rightRows.map Grid.ofRows
private theorem box23653_2_gram1_right_eq : splitChild? row23653Orientation.signs box23653_2_gram1_run0 0 0 3 4 (65264539802978) true = box23653_2_gram1_right := by decide +kernel

private def box23653_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_2_gram1_left.bind (run row23653Orientation.signs 32 0x74a994a797a49753753253719460324094a79576739597a49573975376439043604294a742979576739597a495737643924375325371405194606340324094a754979576739597a4957376435371405194606340957673957694504360425371405194a754974297957697a473a47694a39495739543654392439572956265425431634092403240))).map Grid.toRows)
private def box23653_2_gram2_run0 : Option (Grid 12) := box23653_2_gram2_run0Rows.map Grid.ofRows
private theorem box23653_2_gram2_run0_eq : (box23653_2_gram1_left.bind (run row23653Orientation.signs 32 0x74a994a797a49753753253719460324094a79576739597a49573975376439043604294a742979576739597a495737643924375325371405194606340324094a754979576739597a4957376435371405194606340957673957694504360425371405194a754974297957697a473a47694a39495739543654392439572956265425431634092403240)) = box23653_2_gram2_run0 := by decide +kernel

private def box23653_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_2_gram2_run0.bind (run row23653Orientation.signs 32 0x74a994a797a49753753253719460324094a79576739597a49573975376439043604294a742979576739597a495737643924375325371405194606340324094a754979576739597a4))).map Grid.toRows)
private def box23653_2_gram2_run32 : Option (Grid 12) := box23653_2_gram2_run32Rows.map Grid.ofRows
private theorem box23653_2_gram2_run32_eq : (box23653_2_gram2_run0.bind (run row23653Orientation.signs 32 0x74a994a797a49753753253719460324094a79576739597a49573975376439043604294a742979576739597a495737643924375325371405194606340324094a754979576739597a4)) = box23653_2_gram2_run32 := by decide +kernel

private def box23653_2_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_2_gram2_run32.bind (run row23653Orientation.signs 4 0x74a994a797a49753))).map Grid.toRows)
private def box23653_2_gram2_run64 : Option (Grid 12) := box23653_2_gram2_run64Rows.map Grid.ofRows
private theorem box23653_2_gram2_run64_eq : (box23653_2_gram2_run32.bind (run row23653Orientation.signs 4 0x74a994a797a49753)) = box23653_2_gram2_run64 := by decide +kernel

private theorem box23653_2_gram2_run : box23653_2_gram1_left.bind (run row23653Orientation.signs 68 0x74a994a797a49753753253719460324094a79576739597a49573975376439043604294a742979576739597a495737643924375325371405194606340324094a754979576739597a4957376435371405194606340957673957694504360425371405194a754974297957697a473a47694a39495739543654392439572956265425431634092403240) = box23653_2_gram2_run64 :=
  run_from_eq row23653Orientation.signs 32 36 0x74a994a797a49753753253719460324094a79576739597a49573975376439043604294a742979576739597a495737643924375325371405194606340324094a754979576739597a4957376435371405194606340957673957694504360425371405194a754974297957697a473a47694a39495739543654392439572956265425431634092403240 box23653_2_gram2_run0_eq (run_from_eq row23653Orientation.signs 32 4 0x74a994a797a49753753253719460324094a79576739597a49573975376439043604294a742979576739597a495737643924375325371405194606340324094a754979576739597a4 box23653_2_gram2_run32_eq (box23653_2_gram2_run64_eq))

def box23653_2_gram2 : Tree 12 := .close 68 0x74a994a797a49753753253719460324094a79576739597a49573975376439043604294a742979576739597a495737643924375325371405194606340324094a754979576739597a4957376435371405194606340957673957694504360425371405194a754974297957697a473a47694a39495739543654392439572956265425431634092403240
private theorem box23653_2_gram2_checked : box23653_2_gram2.checkToFrom row23653Orientation.signs (fun _ => false) box23653_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box23653_2_gram2_run (by decide +kernel)

private def box23653_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_2_gram1_right.bind (run row23653Orientation.signs 19 0x6397739597a47694956263526342649094609240324065979543904395729562543240319240))).map Grid.toRows)
private def box23653_2_gram3_run0 : Option (Grid 12) := box23653_2_gram3_run0Rows.map Grid.ofRows
private theorem box23653_2_gram3_run0_eq : (box23653_2_gram1_right.bind (run row23653Orientation.signs 19 0x6397739597a47694956263526342649094609240324065979543904395729562543240319240)) = box23653_2_gram3_run0 := by decide +kernel

private theorem box23653_2_gram3_run : box23653_2_gram1_right.bind (run row23653Orientation.signs 19 0x6397739597a47694956263526342649094609240324065979543904395729562543240319240) = box23653_2_gram3_run0 :=
  box23653_2_gram3_run0_eq

def box23653_2_gram3 : Tree 12 := .close 19 0x6397739597a47694956263526342649094609240324065979543904395729562543240319240
private theorem box23653_2_gram3_checked : box23653_2_gram3.checkToFrom row23653Orientation.signs (fun _ => false) box23653_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box23653_2_gram3_run (by decide +kernel)

def box23653_2_gram1 : Tree 12 := .split 1 0x9274 3 4 (65264539802978) box23653_2_gram2 box23653_2_gram3
private theorem box23653_2_gram1_checked : box23653_2_gram1.checkToFrom row23653Orientation.signs (fun _ => false) box23653_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box23653_2_gram1_run box23653_2_gram1_left_eq box23653_2_gram1_right_eq box23653_2_gram2_checked box23653_2_gram3_checked

private def box23653_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_2_gram0_right.bind (run row23653Orientation.signs 32 0x756176516541643154316130639753977596957643767395617597a4769473649573975365b2956263526152634260427532957195414231946092402130321065b794a797a49274736454b3b2532153b743b24391436352b342614260424231403121303210))).map Grid.toRows)
private def box23653_2_gram4_run0 : Option (Grid 12) := box23653_2_gram4_run0Rows.map Grid.ofRows
private theorem box23653_2_gram4_run0_eq : (box23653_2_gram0_right.bind (run row23653Orientation.signs 32 0x756176516541643154316130639753977596957643767395617597a4769473649573975365b2956263526152634260427532957195414231946092402130321065b794a797a49274736454b3b2532153b743b24391436352b342614260424231403121303210)) = box23653_2_gram4_run0 := by decide +kernel

private def box23653_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23653_2_gram4_run0.bind (run row23653Orientation.signs 19 0x756176516541643154316130639753977596957643767395617597a4769473649573975365b2))).map Grid.toRows)
private def box23653_2_gram4_run32 : Option (Grid 12) := box23653_2_gram4_run32Rows.map Grid.ofRows
private theorem box23653_2_gram4_run32_eq : (box23653_2_gram4_run0.bind (run row23653Orientation.signs 19 0x756176516541643154316130639753977596957643767395617597a4769473649573975365b2)) = box23653_2_gram4_run32 := by decide +kernel

private theorem box23653_2_gram4_run : box23653_2_gram0_right.bind (run row23653Orientation.signs 51 0x756176516541643154316130639753977596957643767395617597a4769473649573975365b2956263526152634260427532957195414231946092402130321065b794a797a49274736454b3b2532153b743b24391436352b342614260424231403121303210) = box23653_2_gram4_run32 :=
  run_from_eq row23653Orientation.signs 32 19 0x756176516541643154316130639753977596957643767395617597a4769473649573975365b2956263526152634260427532957195414231946092402130321065b794a797a49274736454b3b2532153b743b24391436352b342614260424231403121303210 box23653_2_gram4_run0_eq (box23653_2_gram4_run32_eq)

def box23653_2_gram4 : Tree 12 := .close 51 0x756176516541643154316130639753977596957643767395617597a4769473649573975365b2956263526152634260427532957195414231946092402130321065b794a797a49274736454b3b2532153b743b24391436352b342614260424231403121303210
private theorem box23653_2_gram4_checked : box23653_2_gram4.checkToFrom row23653Orientation.signs (fun _ => false) box23653_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box23653_2_gram4_run (by decide +kernel)

def box23653_2_gram0 : Tree 12 := .split 71 0x94a797a42153657243722130321094a797a4769421532130321094a797a421532130321094a797a421532130321094a797a421532130321094a797a494a7738597a4215353712130321094a7738597a4215353712130321094a7738597a4215353712130321094a7738597a494a797a4502194602130321094a797a4215363426042537173513251946021303210 3 4 (106008252323083) box23653_2_gram1 box23653_2_gram4
private theorem box23653_2_gram0_checked : box23653_2_gram0.checkToFrom row23653Orientation.signs (fun _ => false) box23653_2_start = true :=
  Tree.checkToFrom_split_eq box23653_2_gram0_run box23653_2_gram0_left_eq box23653_2_gram0_right_eq box23653_2_gram1_checked box23653_2_gram4_checked

def box23653_2 : CoherenceTree 12 := .box box23653_2_gram0

theorem box23653_2_checked : box23653_2.withAngles row23653Pattern row23653Orientation.signs row23653Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23653Pattern) (s := row23653Orientation.signs) (cuts := row23653Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box23653_2_gram0)
    box23653_2_start_eq box23653_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
