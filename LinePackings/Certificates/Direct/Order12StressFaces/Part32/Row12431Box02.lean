module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12431 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12431_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12431Pattern row12431Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box12431_2_start : Option (Grid 12) := box12431_2_startRows.map Grid.ofRows
private theorem box12431_2_start_eq : (some (angleStart row12431Pattern row12431Cuts (206004498580110, 206743370393976))) = box12431_2_start := by decide +kernel

private def box12431_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_2_start.bind (run row12431Orientation.signs 7 0x213084bab1a761a4a56463723270))).map Grid.toRows)
private def box12431_2_gram0_run0 : Option (Grid 12) := box12431_2_gram0_run0Rows.map Grid.ofRows
private theorem box12431_2_gram0_run0_eq : (box12431_2_start.bind (run row12431Orientation.signs 7 0x213084bab1a761a4a56463723270)) = box12431_2_gram0_run0 := by decide +kernel

private theorem box12431_2_gram0_run : box12431_2_start.bind (run row12431Orientation.signs 7 0x213084bab1a761a4a56463723270) = box12431_2_gram0_run0 :=
  box12431_2_gram0_run0_eq

private def box12431_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_2_gram0_run0 0 0 5 10 (113327675739974) false).map Grid.toRows)
private def box12431_2_gram0_left : Option (Grid 12) := box12431_2_gram0_leftRows.map Grid.ofRows
private theorem box12431_2_gram0_left_eq : splitChild? row12431Orientation.signs box12431_2_gram0_run0 0 0 5 10 (113327675739974) false = box12431_2_gram0_left := by decide +kernel

private def box12431_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_2_gram0_run0 0 0 5 10 (113327675739974) true).map Grid.toRows)
private def box12431_2_gram0_right : Option (Grid 12) := box12431_2_gram0_rightRows.map Grid.ofRows
private theorem box12431_2_gram0_right_eq : splitChild? row12431Orientation.signs box12431_2_gram0_run0 0 0 5 10 (113327675739974) true = box12431_2_gram0_right := by decide +kernel

private def box12431_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_2_gram0_left.bind (run row12431Orientation.signs 31 0x3120329792a621a6a2b56152b271a2612130321093b8b1a8b1982176b3a576a4a1948194916474a5b1a591a56152a57165a951a7a2767695b97551a4a354))).map Grid.toRows)
private def box12431_2_gram1_run0 : Option (Grid 12) := box12431_2_gram1_run0Rows.map Grid.ofRows
private theorem box12431_2_gram1_run0_eq : (box12431_2_gram0_left.bind (run row12431Orientation.signs 31 0x3120329792a621a6a2b56152b271a2612130321093b8b1a8b1982176b3a576a4a1948194916474a5b1a591a56152a57165a951a7a2767695b97551a4a354)) = box12431_2_gram1_run0 := by decide +kernel

private theorem box12431_2_gram1_run : box12431_2_gram0_left.bind (run row12431Orientation.signs 31 0x3120329792a621a6a2b56152b271a2612130321093b8b1a8b1982176b3a576a4a1948194916474a5b1a591a56152a57165a951a7a2767695b97551a4a354) = box12431_2_gram1_run0 :=
  box12431_2_gram1_run0_eq

def box12431_2_gram1 : Tree 12 := .close 31 0x3120329792a621a6a2b56152b271a2612130321093b8b1a8b1982176b3a576a4a1948194916474a5b1a591a56152a57165a951a7a2767695b97551a4a354
private theorem box12431_2_gram1_checked : box12431_2_gram1.checkToFrom row12431Orientation.signs (fun _ => false) box12431_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box12431_2_gram1_run (by decide +kernel)

private theorem box12431_2_gram2_run : box12431_2_gram0_right.bind (run row12431Orientation.signs 0 0x0) = box12431_2_gram0_right :=
  run_from_zero row12431Orientation.signs 0 box12431_2_gram0_right

private def box12431_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_2_gram0_right 0 0 5 10 (145904602970502) false).map Grid.toRows)
private def box12431_2_gram2_left : Option (Grid 12) := box12431_2_gram2_leftRows.map Grid.ofRows
private theorem box12431_2_gram2_left_eq : splitChild? row12431Orientation.signs box12431_2_gram0_right 0 0 5 10 (145904602970502) false = box12431_2_gram2_left := by decide +kernel

private def box12431_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_2_gram0_right 0 0 5 10 (145904602970502) true).map Grid.toRows)
private def box12431_2_gram2_right : Option (Grid 12) := box12431_2_gram2_rightRows.map Grid.ofRows
private theorem box12431_2_gram2_right_eq : splitChild? row12431Orientation.signs box12431_2_gram0_right 0 0 5 10 (145904602970502) true = box12431_2_gram2_right := by decide +kernel

private def box12431_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_2_gram2_left.bind (run row12431Orientation.signs 27 0x615451836582817285626152827182312130321051a8218787b581a58795869582953295938585ba85b951a7ba75b975926595a465a4))).map Grid.toRows)
private def box12431_2_gram3_run0 : Option (Grid 12) := box12431_2_gram3_run0Rows.map Grid.ofRows
private theorem box12431_2_gram3_run0_eq : (box12431_2_gram2_left.bind (run row12431Orientation.signs 27 0x615451836582817285626152827182312130321051a8218787b581a58795869582953295938585ba85b951a7ba75b975926595a465a4)) = box12431_2_gram3_run0 := by decide +kernel

private theorem box12431_2_gram3_run : box12431_2_gram2_left.bind (run row12431Orientation.signs 27 0x615451836582817285626152827182312130321051a8218787b581a58795869582953295938585ba85b951a7ba75b975926595a465a4) = box12431_2_gram3_run0 :=
  box12431_2_gram3_run0_eq

def box12431_2_gram3 : Tree 12 := .close 27 0x615451836582817285626152827182312130321051a8218787b581a58795869582953295938585ba85b951a7ba75b975926595a465a4
private theorem box12431_2_gram3_checked : box12431_2_gram3.checkToFrom row12431Orientation.signs (fun _ => false) box12431_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box12431_2_gram3_run (by decide +kernel)

private def box12431_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_2_gram2_right.bind (run row12431Orientation.signs 32 0x72a1a261213061203210219792a6a2969164a1546154a271927160312130321051a791645164a1546154215461522130321051a7a154215451a763954275a154607293b851a7b39792a674a57695b975a27595a465a4))).map Grid.toRows)
private def box12431_2_gram4_run0 : Option (Grid 12) := box12431_2_gram4_run0Rows.map Grid.ofRows
private theorem box12431_2_gram4_run0_eq : (box12431_2_gram2_right.bind (run row12431Orientation.signs 32 0x72a1a261213061203210219792a6a2969164a1546154a271927160312130321051a791645164a1546154215461522130321051a7a154215451a763954275a154607293b851a7b39792a674a57695b975a27595a465a4)) = box12431_2_gram4_run0 := by decide +kernel

private def box12431_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_2_gram4_run0.bind (run row12431Orientation.signs 11 0x72a1a261213061203210219792a6a2969164a1546154))).map Grid.toRows)
private def box12431_2_gram4_run32 : Option (Grid 12) := box12431_2_gram4_run32Rows.map Grid.ofRows
private theorem box12431_2_gram4_run32_eq : (box12431_2_gram4_run0.bind (run row12431Orientation.signs 11 0x72a1a261213061203210219792a6a2969164a1546154)) = box12431_2_gram4_run32 := by decide +kernel

private theorem box12431_2_gram4_run : box12431_2_gram2_right.bind (run row12431Orientation.signs 43 0x72a1a261213061203210219792a6a2969164a1546154a271927160312130321051a791645164a1546154215461522130321051a7a154215451a763954275a154607293b851a7b39792a674a57695b975a27595a465a4) = box12431_2_gram4_run32 :=
  run_from_eq row12431Orientation.signs 32 11 0x72a1a261213061203210219792a6a2969164a1546154a271927160312130321051a791645164a1546154215461522130321051a7a154215451a763954275a154607293b851a7b39792a674a57695b975a27595a465a4 box12431_2_gram4_run0_eq (box12431_2_gram4_run32_eq)

def box12431_2_gram4 : Tree 12 := .close 43 0x72a1a261213061203210219792a6a2969164a1546154a271927160312130321051a791645164a1546154215461522130321051a7a154215451a763954275a154607293b851a7b39792a674a57695b975a27595a465a4
private theorem box12431_2_gram4_checked : box12431_2_gram4.checkToFrom row12431Orientation.signs (fun _ => false) box12431_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box12431_2_gram4_run (by decide +kernel)

def box12431_2_gram2 : Tree 12 := .split 0 0x0 5 10 (145904602970502) box12431_2_gram3 box12431_2_gram4
private theorem box12431_2_gram2_checked : box12431_2_gram2.checkToFrom row12431Orientation.signs (fun _ => false) box12431_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12431_2_gram2_run box12431_2_gram2_left_eq box12431_2_gram2_right_eq box12431_2_gram3_checked box12431_2_gram4_checked

def box12431_2_gram0 : Tree 12 := .split 7 0x213084bab1a761a4a56463723270 5 10 (113327675739974) box12431_2_gram1 box12431_2_gram2
private theorem box12431_2_gram0_checked : box12431_2_gram0.checkToFrom row12431Orientation.signs (fun _ => false) box12431_2_start = true :=
  Tree.checkToFrom_split_eq box12431_2_gram0_run box12431_2_gram0_left_eq box12431_2_gram0_right_eq box12431_2_gram1_checked box12431_2_gram2_checked

def box12431_2 : CoherenceTree 12 := .box box12431_2_gram0

theorem box12431_2_checked : box12431_2.withAngles row12431Pattern row12431Orientation.signs row12431Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12431Pattern) (s := row12431Orientation.signs) (cuts := row12431Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box12431_2_gram0)
    box12431_2_start_eq box12431_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
