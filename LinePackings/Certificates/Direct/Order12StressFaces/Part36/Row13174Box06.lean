module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13174 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13174_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13174Pattern row13174Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box13174_6_start : Option (Grid 12) := box13174_6_startRows.map Grid.ofRows
private theorem box13174_6_start_eq : (some (angleStart row13174Pattern row13174Cuts (207851678114774, 208221114021707))) = box13174_6_start := by decide +kernel

private def box13174_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_6_start.bind (run row13174Orientation.signs 7 0x54ba86b9a5b8b3856372a0726072))).map Grid.toRows)
private def box13174_6_gram0_run0 : Option (Grid 12) := box13174_6_gram0_run0Rows.map Grid.ofRows
private theorem box13174_6_gram0_run0_eq : (box13174_6_start.bind (run row13174Orientation.signs 7 0x54ba86b9a5b8b3856372a0726072)) = box13174_6_gram0_run0 := by decide +kernel

private theorem box13174_6_gram0_run : box13174_6_start.bind (run row13174Orientation.signs 7 0x54ba86b9a5b8b3856372a0726072) = box13174_6_gram0_run0 :=
  box13174_6_gram0_run0_eq

private def box13174_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_6_gram0_run0 0 0 5 10 (121387923981312) false).map Grid.toRows)
private def box13174_6_gram0_left : Option (Grid 12) := box13174_6_gram0_leftRows.map Grid.ofRows
private theorem box13174_6_gram0_left_eq : splitChild? row13174Orientation.signs box13174_6_gram0_run0 0 0 5 10 (121387923981312) false = box13174_6_gram0_left := by decide +kernel

private def box13174_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_6_gram0_run0 0 0 5 10 (121387923981312) true).map Grid.toRows)
private def box13174_6_gram0_right : Option (Grid 12) := box13174_6_gram0_rightRows.map Grid.ofRows
private theorem box13174_6_gram0_right_eq : splitChild? row13174Orientation.signs box13174_6_gram0_run0 0 0 5 10 (121387923981312) true = box13174_6_gram0_right := by decide +kernel

private theorem box13174_6_gram1_run : box13174_6_gram0_left.bind (run row13174Orientation.signs 0 0x0) = box13174_6_gram0_left :=
  run_from_zero row13174Orientation.signs 0 box13174_6_gram0_left

private def box13174_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_6_gram0_left 0 0 5 10 (85229659022242) false).map Grid.toRows)
private def box13174_6_gram1_left : Option (Grid 12) := box13174_6_gram1_leftRows.map Grid.ofRows
private theorem box13174_6_gram1_left_eq : splitChild? row13174Orientation.signs box13174_6_gram0_left 0 0 5 10 (85229659022242) false = box13174_6_gram1_left := by decide +kernel

private def box13174_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_6_gram0_left 0 0 5 10 (85229659022242) true).map Grid.toRows)
private def box13174_6_gram1_right : Option (Grid 12) := box13174_6_gram1_rightRows.map Grid.ofRows
private theorem box13174_6_gram1_right_eq : splitChild? row13174Orientation.signs box13174_6_gram0_left 0 0 5 10 (85229659022242) true = box13174_6_gram1_right := by decide +kernel

private def box13174_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_6_gram1_left.bind (run row13174Orientation.signs 25 0x409890a680a6a086a0545062605286b965a860a8b9a4a974a0545043403174baa9b843a5b8758475a375437554a7a8b5b7a5))).map Grid.toRows)
private def box13174_6_gram2_run0 : Option (Grid 12) := box13174_6_gram2_run0Rows.map Grid.ofRows
private theorem box13174_6_gram2_run0_eq : (box13174_6_gram1_left.bind (run row13174Orientation.signs 25 0x409890a680a6a086a0545062605286b965a860a8b9a4a974a0545043403174baa9b843a5b8758475a375437554a7a8b5b7a5)) = box13174_6_gram2_run0 := by decide +kernel

private theorem box13174_6_gram2_run : box13174_6_gram1_left.bind (run row13174Orientation.signs 25 0x409890a680a6a086a0545062605286b965a860a8b9a4a974a0545043403174baa9b843a5b8758475a375437554a7a8b5b7a5) = box13174_6_gram2_run0 :=
  box13174_6_gram2_run0_eq

def box13174_6_gram2 : Tree 12 := .close 25 0x409890a680a6a086a0545062605286b965a860a8b9a4a974a0545043403174baa9b843a5b8758475a375437554a7a8b5b7a5
private theorem box13174_6_gram2_checked : box13174_6_gram2.checkToFrom row13174Orientation.signs (fun _ => false) box13174_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box13174_6_gram2_run (by decide +kernel)

private def box13174_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_6_gram1_right.bind (run row13174Orientation.signs 12 0x4031431040314310403163b8b875b3754375917454bab7a5))).map Grid.toRows)
private def box13174_6_gram3_run0 : Option (Grid 12) := box13174_6_gram3_run0Rows.map Grid.ofRows
private theorem box13174_6_gram3_run0_eq : (box13174_6_gram1_right.bind (run row13174Orientation.signs 12 0x4031431040314310403163b8b875b3754375917454bab7a5)) = box13174_6_gram3_run0 := by decide +kernel

private theorem box13174_6_gram3_run : box13174_6_gram1_right.bind (run row13174Orientation.signs 12 0x4031431040314310403163b8b875b3754375917454bab7a5) = box13174_6_gram3_run0 :=
  box13174_6_gram3_run0_eq

private def box13174_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_6_gram3_run0 0 0 5 10 (103308791501777) false).map Grid.toRows)
private def box13174_6_gram3_left : Option (Grid 12) := box13174_6_gram3_leftRows.map Grid.ofRows
private theorem box13174_6_gram3_left_eq : splitChild? row13174Orientation.signs box13174_6_gram3_run0 0 0 5 10 (103308791501777) false = box13174_6_gram3_left := by decide +kernel

private def box13174_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_6_gram3_run0 0 0 5 10 (103308791501777) true).map Grid.toRows)
private def box13174_6_gram3_right : Option (Grid 12) := box13174_6_gram3_rightRows.map Grid.ofRows
private theorem box13174_6_gram3_right_eq : splitChild? row13174Orientation.signs box13174_6_gram3_run0 0 0 5 10 (103308791501777) true = box13174_6_gram3_right := by decide +kernel

private def box13174_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_6_gram3_left.bind (run row13174Orientation.signs 32 0xa086a05380535062605265a860a8a086a05450435062403186b9b6a865a860a8b8754375b9a4a974a0545062403174ba54ba86b9a9b8b6a865a860a8b7a543a5a875a375a0545043))).map Grid.toRows)
private def box13174_6_gram4_run0 : Option (Grid 12) := box13174_6_gram4_run0Rows.map Grid.ofRows
private theorem box13174_6_gram4_run0_eq : (box13174_6_gram3_left.bind (run row13174Orientation.signs 32 0xa086a05380535062605265a860a8a086a05450435062403186b9b6a865a860a8b8754375b9a4a974a0545062403174ba54ba86b9a9b8b6a865a860a8b7a543a5a875a375a0545043)) = box13174_6_gram4_run0 := by decide +kernel

private def box13174_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_6_gram4_run0.bind (run row13174Orientation.signs 4 0xa086a05380535062))).map Grid.toRows)
private def box13174_6_gram4_run32 : Option (Grid 12) := box13174_6_gram4_run32Rows.map Grid.ofRows
private theorem box13174_6_gram4_run32_eq : (box13174_6_gram4_run0.bind (run row13174Orientation.signs 4 0xa086a05380535062)) = box13174_6_gram4_run32 := by decide +kernel

private theorem box13174_6_gram4_run : box13174_6_gram3_left.bind (run row13174Orientation.signs 36 0xa086a05380535062605265a860a8a086a05450435062403186b9b6a865a860a8b8754375b9a4a974a0545062403174ba54ba86b9a9b8b6a865a860a8b7a543a5a875a375a0545043) = box13174_6_gram4_run32 :=
  run_from_eq row13174Orientation.signs 32 4 0xa086a05380535062605265a860a8a086a05450435062403186b9b6a865a860a8b8754375b9a4a974a0545062403174ba54ba86b9a9b8b6a865a860a8b7a543a5a875a375a0545043 box13174_6_gram4_run0_eq (box13174_6_gram4_run32_eq)

def box13174_6_gram4 : Tree 12 := .close 36 0xa086a05380535062605265a860a8a086a05450435062403186b9b6a865a860a8b8754375b9a4a974a0545062403174ba54ba86b9a9b8b6a865a860a8b7a543a5a875a375a0545043
private theorem box13174_6_gram4_checked : box13174_6_gram4.checkToFrom row13174Orientation.signs (fun _ => false) box13174_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box13174_6_gram4_run (by decide +kernel)

private def box13174_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_6_gram3_right.bind (run row13174Orientation.signs 32 0xa6536352653263a163a032a06180613086b963b993b8b6a865a861a8a296a086b3a5a985b875a875a375a5b4b9a481a4a974957481a380a360a39271a0316130213084ba74ba54ba86b9a9b8b6a863a860a832a7b8a5b7a5a875a375a05450434310))).map Grid.toRows)
private def box13174_6_gram5_run0 : Option (Grid 12) := box13174_6_gram5_run0Rows.map Grid.ofRows
private theorem box13174_6_gram5_run0_eq : (box13174_6_gram3_right.bind (run row13174Orientation.signs 32 0xa6536352653263a163a032a06180613086b963b993b8b6a865a861a8a296a086b3a5a985b875a875a375a5b4b9a481a4a974957481a380a360a39271a0316130213084ba74ba54ba86b9a9b8b6a863a860a832a7b8a5b7a5a875a375a05450434310)) = box13174_6_gram5_run0 := by decide +kernel

private def box13174_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_6_gram5_run0.bind (run row13174Orientation.signs 17 0xa6536352653263a163a032a06180613086b963b993b8b6a865a861a8a296a086b3a5))).map Grid.toRows)
private def box13174_6_gram5_run32 : Option (Grid 12) := box13174_6_gram5_run32Rows.map Grid.ofRows
private theorem box13174_6_gram5_run32_eq : (box13174_6_gram5_run0.bind (run row13174Orientation.signs 17 0xa6536352653263a163a032a06180613086b963b993b8b6a865a861a8a296a086b3a5)) = box13174_6_gram5_run32 := by decide +kernel

private theorem box13174_6_gram5_run : box13174_6_gram3_right.bind (run row13174Orientation.signs 49 0xa6536352653263a163a032a06180613086b963b993b8b6a865a861a8a296a086b3a5a985b875a875a375a5b4b9a481a4a974957481a380a360a39271a0316130213084ba74ba54ba86b9a9b8b6a863a860a832a7b8a5b7a5a875a375a05450434310) = box13174_6_gram5_run32 :=
  run_from_eq row13174Orientation.signs 32 17 0xa6536352653263a163a032a06180613086b963b993b8b6a865a861a8a296a086b3a5a985b875a875a375a5b4b9a481a4a974957481a380a360a39271a0316130213084ba74ba54ba86b9a9b8b6a863a860a832a7b8a5b7a5a875a375a05450434310 box13174_6_gram5_run0_eq (box13174_6_gram5_run32_eq)

def box13174_6_gram5 : Tree 12 := .close 49 0xa6536352653263a163a032a06180613086b963b993b8b6a865a861a8a296a086b3a5a985b875a875a375a5b4b9a481a4a974957481a380a360a39271a0316130213084ba74ba54ba86b9a9b8b6a863a860a832a7b8a5b7a5a875a375a05450434310
private theorem box13174_6_gram5_checked : box13174_6_gram5.checkToFrom row13174Orientation.signs (fun _ => false) box13174_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box13174_6_gram5_run (by decide +kernel)

def box13174_6_gram3 : Tree 12 := .split 12 0x4031431040314310403163b8b875b3754375917454bab7a5 5 10 (103308791501777) box13174_6_gram4 box13174_6_gram5
private theorem box13174_6_gram3_checked : box13174_6_gram3.checkToFrom row13174Orientation.signs (fun _ => false) box13174_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box13174_6_gram3_run box13174_6_gram3_left_eq box13174_6_gram3_right_eq box13174_6_gram4_checked box13174_6_gram5_checked

def box13174_6_gram1 : Tree 12 := .split 0 0x0 5 10 (85229659022242) box13174_6_gram2 box13174_6_gram3
private theorem box13174_6_gram1_checked : box13174_6_gram1.checkToFrom row13174Orientation.signs (fun _ => false) box13174_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box13174_6_gram1_run box13174_6_gram1_left_eq box13174_6_gram1_right_eq box13174_6_gram2_checked box13174_6_gram3_checked

private def box13174_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_6_gram0_right.bind (run row13174Orientation.signs 5 0xa5b454baa5b454baa5b4))).map Grid.toRows)
private def box13174_6_gram6_run0 : Option (Grid 12) := box13174_6_gram6_run0Rows.map Grid.ofRows
private theorem box13174_6_gram6_run0_eq : (box13174_6_gram0_right.bind (run row13174Orientation.signs 5 0xa5b454baa5b454baa5b4)) = box13174_6_gram6_run0 := by decide +kernel

private theorem box13174_6_gram6_run : box13174_6_gram0_right.bind (run row13174Orientation.signs 5 0xa5b454baa5b454baa5b4) = box13174_6_gram6_run0 :=
  box13174_6_gram6_run0_eq

def box13174_6_gram6 : Tree 12 := .close 5 0xa5b454baa5b454baa5b4
private theorem box13174_6_gram6_checked : box13174_6_gram6.checkToFrom row13174Orientation.signs (fun _ => false) box13174_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box13174_6_gram6_run (by decide +kernel)

def box13174_6_gram0 : Tree 12 := .split 7 0x54ba86b9a5b8b3856372a0726072 5 10 (121387923981312) box13174_6_gram1 box13174_6_gram6
private theorem box13174_6_gram0_checked : box13174_6_gram0.checkToFrom row13174Orientation.signs (fun _ => false) box13174_6_start = true :=
  Tree.checkToFrom_split_eq box13174_6_gram0_run box13174_6_gram0_left_eq box13174_6_gram0_right_eq box13174_6_gram1_checked box13174_6_gram6_checked

def box13174_6 : CoherenceTree 12 := .box box13174_6_gram0

theorem box13174_6_checked : box13174_6.withAngles row13174Pattern row13174Orientation.signs row13174Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13174Pattern) (s := row13174Orientation.signs) (cuts := row13174Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box13174_6_gram0)
    box13174_6_start_eq box13174_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
