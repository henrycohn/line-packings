module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27739 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27739_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27739Pattern row27739Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27739_3_start : Option (Grid 12) := box27739_3_startRows.map Grid.ofRows
private theorem box27739_3_start_eq : (some (angleStart row27739Pattern row27739Cuts (204896190859312, 205265626766245))) = box27739_3_start := by decide +kernel

private def box27739_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_3_start.bind (run row27739Orientation.signs 15 0xa871a751321061a5a184a084a0412150a1877395a785a8b4857184718541))).map Grid.toRows)
private def box27739_3_gram0_run0 : Option (Grid 12) := box27739_3_gram0_run0Rows.map Grid.ofRows
private theorem box27739_3_gram0_run0_eq : (box27739_3_start.bind (run row27739Orientation.signs 15 0xa871a751321061a5a184a084a0412150a1877395a785a8b4857184718541)) = box27739_3_gram0_run0 := by decide +kernel

private theorem box27739_3_gram0_run : box27739_3_start.bind (run row27739Orientation.signs 15 0xa871a751321061a5a184a084a0412150a1877395a785a8b4857184718541) = box27739_3_gram0_run0 :=
  box27739_3_gram0_run0_eq

private def box27739_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_3_gram0_run0 0 0 0 7 (101887654526870) false).map Grid.toRows)
private def box27739_3_gram0_left : Option (Grid 12) := box27739_3_gram0_leftRows.map Grid.ofRows
private theorem box27739_3_gram0_left_eq : splitChild? row27739Orientation.signs box27739_3_gram0_run0 0 0 0 7 (101887654526870) false = box27739_3_gram0_left := by decide +kernel

private def box27739_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_3_gram0_run0 0 0 0 7 (101887654526870) true).map Grid.toRows)
private def box27739_3_gram0_right : Option (Grid 12) := box27739_3_gram0_rightRows.map Grid.ofRows
private theorem box27739_3_gram0_right_eq : splitChild? row27739Orientation.signs box27739_3_gram0_run0 0 0 0 7 (101887654526870) true = box27739_3_gram0_right := by decide +kernel

private def box27739_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_3_gram0_left.bind (run row27739Orientation.signs 24 0x80318170813080b4b0a4a084807170514051807350717051502121307310321050744071705150212130507432707310))).map Grid.toRows)
private def box27739_3_gram1_run0 : Option (Grid 12) := box27739_3_gram1_run0Rows.map Grid.ofRows
private theorem box27739_3_gram1_run0_eq : (box27739_3_gram0_left.bind (run row27739Orientation.signs 24 0x80318170813080b4b0a4a084807170514051807350717051502121307310321050744071705150212130507432707310)) = box27739_3_gram1_run0 := by decide +kernel

private theorem box27739_3_gram1_run : box27739_3_gram0_left.bind (run row27739Orientation.signs 24 0x80318170813080b4b0a4a084807170514051807350717051502121307310321050744071705150212130507432707310) = box27739_3_gram1_run0 :=
  box27739_3_gram1_run0_eq

def box27739_3_gram1 : Tree 12 := .close 24 0x80318170813080b4b0a4a084807170514051807350717051502121307310321050744071705150212130507432707310
private theorem box27739_3_gram1_checked : box27739_3_gram1.checkToFrom row27739Orientation.signs (fun _ => false) box27739_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box27739_3_gram1_run (by decide +kernel)

private def box27739_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_3_gram0_right.bind (run row27739Orientation.signs 3 0xb38443505071))).map Grid.toRows)
private def box27739_3_gram2_run0 : Option (Grid 12) := box27739_3_gram2_run0Rows.map Grid.ofRows
private theorem box27739_3_gram2_run0_eq : (box27739_3_gram0_right.bind (run row27739Orientation.signs 3 0xb38443505071)) = box27739_3_gram2_run0 := by decide +kernel

private theorem box27739_3_gram2_run : box27739_3_gram0_right.bind (run row27739Orientation.signs 3 0xb38443505071) = box27739_3_gram2_run0 :=
  box27739_3_gram2_run0_eq

private def box27739_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_3_gram2_run0 0 0 0 7 (138098607988842) false).map Grid.toRows)
private def box27739_3_gram2_left : Option (Grid 12) := box27739_3_gram2_leftRows.map Grid.ofRows
private theorem box27739_3_gram2_left_eq : splitChild? row27739Orientation.signs box27739_3_gram2_run0 0 0 0 7 (138098607988842) false = box27739_3_gram2_left := by decide +kernel

private def box27739_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_3_gram2_run0 0 0 0 7 (138098607988842) true).map Grid.toRows)
private def box27739_3_gram2_right : Option (Grid 12) := box27739_3_gram2_rightRows.map Grid.ofRows
private theorem box27739_3_gram2_right_eq : splitChild? row27739Orientation.signs box27739_3_gram2_run0 0 0 0 7 (138098607988842) true = box27739_3_gram2_right := by decide +kernel

private theorem box27739_3_gram3_run : box27739_3_gram2_left.bind (run row27739Orientation.signs 0 0x0) = box27739_3_gram2_left :=
  run_from_zero row27739Orientation.signs 0 box27739_3_gram2_left

private def box27739_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_3_gram2_left 0 0 0 7 (119993131257856) false).map Grid.toRows)
private def box27739_3_gram3_left : Option (Grid 12) := box27739_3_gram3_leftRows.map Grid.ofRows
private theorem box27739_3_gram3_left_eq : splitChild? row27739Orientation.signs box27739_3_gram2_left 0 0 0 7 (119993131257856) false = box27739_3_gram3_left := by decide +kernel

private def box27739_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_3_gram2_left 0 0 0 7 (119993131257856) true).map Grid.toRows)
private def box27739_3_gram3_right : Option (Grid 12) := box27739_3_gram3_rightRows.map Grid.ofRows
private theorem box27739_3_gram3_right_eq : splitChild? row27739Orientation.signs box27739_3_gram2_left 0 0 0 7 (119993131257856) true = box27739_3_gram3_right := by decide +kernel

private def box27739_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_3_gram3_left.bind (run row27739Orientation.signs 30 0x86a5a8b465a386326532857184718271527153418621827021704350a840a34081302130862080a4a084827361738073605350434371407132707310))).map Grid.toRows)
private def box27739_3_gram4_run0 : Option (Grid 12) := box27739_3_gram4_run0Rows.map Grid.ofRows
private theorem box27739_3_gram4_run0_eq : (box27739_3_gram3_left.bind (run row27739Orientation.signs 30 0x86a5a8b465a386326532857184718271527153418621827021704350a840a34081302130862080a4a084827361738073605350434371407132707310)) = box27739_3_gram4_run0 := by decide +kernel

private theorem box27739_3_gram4_run : box27739_3_gram3_left.bind (run row27739Orientation.signs 30 0x86a5a8b465a386326532857184718271527153418621827021704350a840a34081302130862080a4a084827361738073605350434371407132707310) = box27739_3_gram4_run0 :=
  box27739_3_gram4_run0_eq

def box27739_3_gram4 : Tree 12 := .close 30 0x86a5a8b465a386326532857184718271527153418621827021704350a840a34081302130862080a4a084827361738073605350434371407132707310
private theorem box27739_3_gram4_checked : box27739_3_gram4.checkToFrom row27739Orientation.signs (fun _ => false) box27739_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box27739_3_gram4_run (by decide +kernel)

private def box27739_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_3_gram3_right.bind (run row27739Orientation.signs 32 0x926565a39253a3526352a3213270954065baa38752a6a296738686a5a8b4b68421746593a2539253905365328671647153415041b590b490427043504250a940954086a561a5a395a0b4b0a4b084a08450746593b083905386727632653240715341403182704350a9409540a387b3846173765390536532537143718071507132707310))).map Grid.toRows)
private def box27739_3_gram5_run0 : Option (Grid 12) := box27739_3_gram5_run0Rows.map Grid.ofRows
private theorem box27739_3_gram5_run0_eq : (box27739_3_gram3_right.bind (run row27739Orientation.signs 32 0x926565a39253a3526352a3213270954065baa38752a6a296738686a5a8b4b68421746593a2539253905365328671647153415041b590b490427043504250a940954086a561a5a395a0b4b0a4b084a08450746593b083905386727632653240715341403182704350a9409540a387b3846173765390536532537143718071507132707310)) = box27739_3_gram5_run0 := by decide +kernel

private def box27739_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_3_gram5_run0.bind (run row27739Orientation.signs 32 0x926565a39253a3526352a3213270954065baa38752a6a296738686a5a8b4b68421746593a2539253905365328671647153415041b590b490427043504250a940954086a5))).map Grid.toRows)
private def box27739_3_gram5_run32 : Option (Grid 12) := box27739_3_gram5_run32Rows.map Grid.ofRows
private theorem box27739_3_gram5_run32_eq : (box27739_3_gram5_run0.bind (run row27739Orientation.signs 32 0x926565a39253a3526352a3213270954065baa38752a6a296738686a5a8b4b68421746593a2539253905365328671647153415041b590b490427043504250a940954086a5)) = box27739_3_gram5_run32 := by decide +kernel

private def box27739_3_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_3_gram5_run32.bind (run row27739Orientation.signs 2 0x926565a3))).map Grid.toRows)
private def box27739_3_gram5_run64 : Option (Grid 12) := box27739_3_gram5_run64Rows.map Grid.ofRows
private theorem box27739_3_gram5_run64_eq : (box27739_3_gram5_run32.bind (run row27739Orientation.signs 2 0x926565a3)) = box27739_3_gram5_run64 := by decide +kernel

private theorem box27739_3_gram5_run : box27739_3_gram3_right.bind (run row27739Orientation.signs 66 0x926565a39253a3526352a3213270954065baa38752a6a296738686a5a8b4b68421746593a2539253905365328671647153415041b590b490427043504250a940954086a561a5a395a0b4b0a4b084a08450746593b083905386727632653240715341403182704350a9409540a387b3846173765390536532537143718071507132707310) = box27739_3_gram5_run64 :=
  run_from_eq row27739Orientation.signs 32 34 0x926565a39253a3526352a3213270954065baa38752a6a296738686a5a8b4b68421746593a2539253905365328671647153415041b590b490427043504250a940954086a561a5a395a0b4b0a4b084a08450746593b083905386727632653240715341403182704350a9409540a387b3846173765390536532537143718071507132707310 box27739_3_gram5_run0_eq (run_from_eq row27739Orientation.signs 32 2 0x926565a39253a3526352a3213270954065baa38752a6a296738686a5a8b4b68421746593a2539253905365328671647153415041b590b490427043504250a940954086a5 box27739_3_gram5_run32_eq (box27739_3_gram5_run64_eq))

def box27739_3_gram5 : Tree 12 := .close 66 0x926565a39253a3526352a3213270954065baa38752a6a296738686a5a8b4b68421746593a2539253905365328671647153415041b590b490427043504250a940954086a561a5a395a0b4b0a4b084a08450746593b083905386727632653240715341403182704350a9409540a387b3846173765390536532537143718071507132707310
private theorem box27739_3_gram5_checked : box27739_3_gram5.checkToFrom row27739Orientation.signs (fun _ => false) box27739_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box27739_3_gram5_run (by decide +kernel)

def box27739_3_gram3 : Tree 12 := .split 0 0x0 0 7 (119993131257856) box27739_3_gram4 box27739_3_gram5
private theorem box27739_3_gram3_checked : box27739_3_gram3.checkToFrom row27739Orientation.signs (fun _ => false) box27739_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box27739_3_gram3_run box27739_3_gram3_left_eq box27739_3_gram3_right_eq box27739_3_gram4_checked box27739_3_gram5_checked

private def box27739_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_3_gram2_right.bind (run row27739Orientation.signs 11 0x65bab6956532b59032509540b084b083905380715071))).map Grid.toRows)
private def box27739_3_gram6_run0 : Option (Grid 12) := box27739_3_gram6_run0Rows.map Grid.ofRows
private theorem box27739_3_gram6_run0_eq : (box27739_3_gram2_right.bind (run row27739Orientation.signs 11 0x65bab6956532b59032509540b084b083905380715071)) = box27739_3_gram6_run0 := by decide +kernel

private theorem box27739_3_gram6_run : box27739_3_gram2_right.bind (run row27739Orientation.signs 11 0x65bab6956532b59032509540b084b083905380715071) = box27739_3_gram6_run0 :=
  box27739_3_gram6_run0_eq

def box27739_3_gram6 : Tree 12 := .close 11 0x65bab6956532b59032509540b084b083905380715071
private theorem box27739_3_gram6_checked : box27739_3_gram6.checkToFrom row27739Orientation.signs (fun _ => false) box27739_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box27739_3_gram6_run (by decide +kernel)

def box27739_3_gram2 : Tree 12 := .split 3 0xb38443505071 0 7 (138098607988842) box27739_3_gram3 box27739_3_gram6
private theorem box27739_3_gram2_checked : box27739_3_gram2.checkToFrom row27739Orientation.signs (fun _ => false) box27739_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27739_3_gram2_run box27739_3_gram2_left_eq box27739_3_gram2_right_eq box27739_3_gram3_checked box27739_3_gram6_checked

def box27739_3_gram0 : Tree 12 := .split 15 0xa871a751321061a5a184a084a0412150a1877395a785a8b4857184718541 0 7 (101887654526870) box27739_3_gram1 box27739_3_gram2
private theorem box27739_3_gram0_checked : box27739_3_gram0.checkToFrom row27739Orientation.signs (fun _ => false) box27739_3_start = true :=
  Tree.checkToFrom_split_eq box27739_3_gram0_run box27739_3_gram0_left_eq box27739_3_gram0_right_eq box27739_3_gram1_checked box27739_3_gram2_checked

def box27739_3 : CoherenceTree 12 := .box box27739_3_gram0

theorem box27739_3_checked : box27739_3.withAngles row27739Pattern row27739Orientation.signs row27739Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27739Pattern) (s := row27739Orientation.signs) (cuts := row27739Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27739_3_gram0)
    box27739_3_start_eq box27739_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
