module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29694 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29694_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29694Pattern row29694Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box29694_1_start : Option (Grid 12) := box29694_1_startRows.map Grid.ofRows
private theorem box29694_1_start_eq : (some (angleStart row29694Pattern row29694Cuts (205265626766245, 206743370393976))) = box29694_1_start := by decide +kernel

private def box29694_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_1_start.bind (run row29694Orientation.signs 16 0x321061b5b1652130321061b5b1652130619450a7948661b573a532a5b195a470))).map Grid.toRows)
private def box29694_1_gram0_run0 : Option (Grid 12) := box29694_1_gram0_run0Rows.map Grid.ofRows
private theorem box29694_1_gram0_run0_eq : (box29694_1_start.bind (run row29694Orientation.signs 16 0x321061b5b1652130321061b5b1652130619450a7948661b573a532a5b195a470)) = box29694_1_gram0_run0 := by decide +kernel

private theorem box29694_1_gram0_run : box29694_1_start.bind (run row29694Orientation.signs 16 0x321061b5b1652130321061b5b1652130619450a7948661b573a532a5b195a470) = box29694_1_gram0_run0 :=
  box29694_1_gram0_run0_eq

private def box29694_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_1_gram0_run0 0 0 1 6 (82488828645858) false).map Grid.toRows)
private def box29694_1_gram0_left : Option (Grid 12) := box29694_1_gram0_leftRows.map Grid.ofRows
private theorem box29694_1_gram0_left_eq : splitChild? row29694Orientation.signs box29694_1_gram0_run0 0 0 1 6 (82488828645858) false = box29694_1_gram0_left := by decide +kernel

private def box29694_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_1_gram0_run0 0 0 1 6 (82488828645858) true).map Grid.toRows)
private def box29694_1_gram0_right : Option (Grid 12) := box29694_1_gram0_rightRows.map Grid.ofRows
private theorem box29694_1_gram0_right_eq : splitChild? row29694Orientation.signs box29694_1_gram0_run0 0 0 1 6 (82488828645858) true = box29694_1_gram0_right := by decide +kernel

private def box29694_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_1_gram0_left.bind (run row29694Orientation.signs 1 0x6351))).map Grid.toRows)
private def box29694_1_gram1_run0 : Option (Grid 12) := box29694_1_gram1_run0Rows.map Grid.ofRows
private theorem box29694_1_gram1_run0_eq : (box29694_1_gram0_left.bind (run row29694Orientation.signs 1 0x6351)) = box29694_1_gram1_run0 := by decide +kernel

private theorem box29694_1_gram1_run : box29694_1_gram0_left.bind (run row29694Orientation.signs 1 0x6351) = box29694_1_gram1_run0 :=
  box29694_1_gram1_run0_eq

private def box29694_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_1_gram1_run0 0 0 1 2 (55901302392516) false).map Grid.toRows)
private def box29694_1_gram1_left : Option (Grid 12) := box29694_1_gram1_leftRows.map Grid.ofRows
private theorem box29694_1_gram1_left_eq : splitChild? row29694Orientation.signs box29694_1_gram1_run0 0 0 1 2 (55901302392516) false = box29694_1_gram1_left := by decide +kernel

private def box29694_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_1_gram1_run0 0 0 1 2 (55901302392516) true).map Grid.toRows)
private def box29694_1_gram1_right : Option (Grid 12) := box29694_1_gram1_rightRows.map Grid.ofRows
private theorem box29694_1_gram1_right_eq : splitChild? row29694Orientation.signs box29694_1_gram1_run0 0 0 1 2 (55901302392516) true = box29694_1_gram1_right := by decide +kernel

private def box29694_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_1_gram1_left.bind (run row29694Orientation.signs 27 0x304143704396407343717341713063a7719497a373414396a96463a77341a6404396a473437197416321439632a57162526163213210))).map Grid.toRows)
private def box29694_1_gram2_run0 : Option (Grid 12) := box29694_1_gram2_run0Rows.map Grid.ofRows
private theorem box29694_1_gram2_run0_eq : (box29694_1_gram1_left.bind (run row29694Orientation.signs 27 0x304143704396407343717341713063a7719497a373414396a96463a77341a6404396a473437197416321439632a57162526163213210)) = box29694_1_gram2_run0 := by decide +kernel

private theorem box29694_1_gram2_run : box29694_1_gram1_left.bind (run row29694Orientation.signs 27 0x304143704396407343717341713063a7719497a373414396a96463a77341a6404396a473437197416321439632a57162526163213210) = box29694_1_gram2_run0 :=
  box29694_1_gram2_run0_eq

def box29694_1_gram2 : Tree 12 := .close 27 0x304143704396407343717341713063a7719497a373414396a96463a77341a6404396a473437197416321439632a57162526163213210
private theorem box29694_1_gram2_checked : box29694_1_gram2.checkToFrom row29694Orientation.signs (fun _ => false) box29694_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box29694_1_gram2_run (by decide +kernel)

private def box29694_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_1_gram1_right.bind (run row29694Orientation.signs 1 0x3120))).map Grid.toRows)
private def box29694_1_gram3_run0 : Option (Grid 12) := box29694_1_gram3_run0Rows.map Grid.ofRows
private theorem box29694_1_gram3_run0_eq : (box29694_1_gram1_right.bind (run row29694Orientation.signs 1 0x3120)) = box29694_1_gram3_run0 := by decide +kernel

private theorem box29694_1_gram3_run : box29694_1_gram1_right.bind (run row29694Orientation.signs 1 0x3120) = box29694_1_gram3_run0 :=
  box29694_1_gram3_run0_eq

def box29694_1_gram3 : Tree 12 := .close 1 0x3120
private theorem box29694_1_gram3_checked : box29694_1_gram3.checkToFrom row29694Orientation.signs (fun _ => false) box29694_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box29694_1_gram3_run (by decide +kernel)

def box29694_1_gram1 : Tree 12 := .split 1 0x6351 1 2 (55901302392516) box29694_1_gram2 box29694_1_gram3
private theorem box29694_1_gram1_checked : box29694_1_gram1.checkToFrom row29694Orientation.signs (fun _ => false) box29694_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box29694_1_gram1_run box29694_1_gram1_left_eq box29694_1_gram1_right_eq box29694_1_gram2_checked box29694_1_gram3_checked

private def box29694_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_1_gram0_right.bind (run row29694Orientation.signs 32 0x321032ba21989276817491a321a3a1738763a253a1b27162735296b192b1b26152619741b321632171302130632032108396948661b53275b165a9647062735296b1836152612130a620631061b532a5b16552616051))).map Grid.toRows)
private def box29694_1_gram4_run0 : Option (Grid 12) := box29694_1_gram4_run0Rows.map Grid.ofRows
private theorem box29694_1_gram4_run0_eq : (box29694_1_gram0_right.bind (run row29694Orientation.signs 32 0x321032ba21989276817491a321a3a1738763a253a1b27162735296b192b1b26152619741b321632171302130632032108396948661b53275b165a9647062735296b1836152612130a620631061b532a5b16552616051)) = box29694_1_gram4_run0 := by decide +kernel

private def box29694_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_1_gram4_run0.bind (run row29694Orientation.signs 11 0x321032ba21989276817491a321a3a1738763a253a1b2))).map Grid.toRows)
private def box29694_1_gram4_run32 : Option (Grid 12) := box29694_1_gram4_run32Rows.map Grid.ofRows
private theorem box29694_1_gram4_run32_eq : (box29694_1_gram4_run0.bind (run row29694Orientation.signs 11 0x321032ba21989276817491a321a3a1738763a253a1b2)) = box29694_1_gram4_run32 := by decide +kernel

private theorem box29694_1_gram4_run : box29694_1_gram0_right.bind (run row29694Orientation.signs 43 0x321032ba21989276817491a321a3a1738763a253a1b27162735296b192b1b26152619741b321632171302130632032108396948661b53275b165a9647062735296b1836152612130a620631061b532a5b16552616051) = box29694_1_gram4_run32 :=
  run_from_eq row29694Orientation.signs 32 11 0x321032ba21989276817491a321a3a1738763a253a1b27162735296b192b1b26152619741b321632171302130632032108396948661b53275b165a9647062735296b1836152612130a620631061b532a5b16552616051 box29694_1_gram4_run0_eq (box29694_1_gram4_run32_eq)

def box29694_1_gram4 : Tree 12 := .close 43 0x321032ba21989276817491a321a3a1738763a253a1b27162735296b192b1b26152619741b321632171302130632032108396948661b53275b165a9647062735296b1836152612130a620631061b532a5b16552616051
private theorem box29694_1_gram4_checked : box29694_1_gram4.checkToFrom row29694Orientation.signs (fun _ => false) box29694_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box29694_1_gram4_run (by decide +kernel)

def box29694_1_gram0 : Tree 12 := .split 16 0x321061b5b1652130321061b5b1652130619450a7948661b573a532a5b195a470 1 6 (82488828645858) box29694_1_gram1 box29694_1_gram4
private theorem box29694_1_gram0_checked : box29694_1_gram0.checkToFrom row29694Orientation.signs (fun _ => false) box29694_1_start = true :=
  Tree.checkToFrom_split_eq box29694_1_gram0_run box29694_1_gram0_left_eq box29694_1_gram0_right_eq box29694_1_gram1_checked box29694_1_gram4_checked

def box29694_1 : CoherenceTree 12 := .box box29694_1_gram0

theorem box29694_1_checked : box29694_1.withAngles row29694Pattern row29694Orientation.signs row29694Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29694Pattern) (s := row29694Orientation.signs) (cuts := row29694Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box29694_1_gram0)
    box29694_1_start_eq box29694_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
