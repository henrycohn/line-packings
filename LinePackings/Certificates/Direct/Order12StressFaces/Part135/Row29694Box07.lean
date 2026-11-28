module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29694 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29694_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29694Pattern row29694Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box29694_7_start : Option (Grid 12) := box29694_7_startRows.map Grid.ofRows
private theorem box29694_7_start_eq : (some (angleStart row29694Pattern row29694Cuts (208590549928640, 208959985835573))) = box29694_7_start := by decide +kernel

private def box29694_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_7_start.bind (run row29694Orientation.signs 7 0x2130321061b5b1958194213050a7))).map Grid.toRows)
private def box29694_7_gram0_run0 : Option (Grid 12) := box29694_7_gram0_run0Rows.map Grid.ofRows
private theorem box29694_7_gram0_run0_eq : (box29694_7_start.bind (run row29694Orientation.signs 7 0x2130321061b5b1958194213050a7)) = box29694_7_gram0_run0 := by decide +kernel

private theorem box29694_7_gram0_run : box29694_7_start.bind (run row29694Orientation.signs 7 0x2130321061b5b1958194213050a7) = box29694_7_gram0_run0 :=
  box29694_7_gram0_run0_eq

private def box29694_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_7_gram0_run0 0 0 1 2 (91611540559708) false).map Grid.toRows)
private def box29694_7_gram0_left : Option (Grid 12) := box29694_7_gram0_leftRows.map Grid.ofRows
private theorem box29694_7_gram0_left_eq : splitChild? row29694Orientation.signs box29694_7_gram0_run0 0 0 1 2 (91611540559708) false = box29694_7_gram0_left := by decide +kernel

private def box29694_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_7_gram0_run0 0 0 1 2 (91611540559708) true).map Grid.toRows)
private def box29694_7_gram0_right : Option (Grid 12) := box29694_7_gram0_rightRows.map Grid.ofRows
private theorem box29694_7_gram0_right_eq : splitChild? row29694Orientation.signs box29694_7_gram0_run0 0 0 1 2 (91611540559708) true = box29694_7_gram0_right := by decide +kernel

private def box29694_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_7_gram0_left.bind (run row29694Orientation.signs 1 0x3210))).map Grid.toRows)
private def box29694_7_gram1_run0 : Option (Grid 12) := box29694_7_gram1_run0Rows.map Grid.ofRows
private theorem box29694_7_gram1_run0_eq : (box29694_7_gram0_left.bind (run row29694Orientation.signs 1 0x3210)) = box29694_7_gram1_run0 := by decide +kernel

private theorem box29694_7_gram1_run : box29694_7_gram0_left.bind (run row29694Orientation.signs 1 0x3210) = box29694_7_gram1_run0 :=
  box29694_7_gram1_run0_eq

private def box29694_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_7_gram1_run0 0 0 1 6 (89318905904038) false).map Grid.toRows)
private def box29694_7_gram1_left : Option (Grid 12) := box29694_7_gram1_leftRows.map Grid.ofRows
private theorem box29694_7_gram1_left_eq : splitChild? row29694Orientation.signs box29694_7_gram1_run0 0 0 1 6 (89318905904038) false = box29694_7_gram1_left := by decide +kernel

private def box29694_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_7_gram1_run0 0 0 1 6 (89318905904038) true).map Grid.toRows)
private def box29694_7_gram1_right : Option (Grid 12) := box29694_7_gram1_rightRows.map Grid.ofRows
private theorem box29694_7_gram1_right_eq : splitChild? row29694Orientation.signs box29694_7_gram1_run0 0 0 1 6 (89318905904038) true = box29694_7_gram1_right := by decide +kernel

private def box29694_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_7_gram1_left.bind (run row29694Orientation.signs 1 0x8164))).map Grid.toRows)
private def box29694_7_gram2_run0 : Option (Grid 12) := box29694_7_gram2_run0Rows.map Grid.ofRows
private theorem box29694_7_gram2_run0_eq : (box29694_7_gram1_left.bind (run row29694Orientation.signs 1 0x8164)) = box29694_7_gram2_run0 := by decide +kernel

private theorem box29694_7_gram2_run : box29694_7_gram1_left.bind (run row29694Orientation.signs 1 0x8164) = box29694_7_gram2_run0 :=
  box29694_7_gram2_run0_eq

private def box29694_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_7_gram2_run0 0 0 1 2 (59646916331018) false).map Grid.toRows)
private def box29694_7_gram2_left : Option (Grid 12) := box29694_7_gram2_leftRows.map Grid.ofRows
private theorem box29694_7_gram2_left_eq : splitChild? row29694Orientation.signs box29694_7_gram2_run0 0 0 1 2 (59646916331018) false = box29694_7_gram2_left := by decide +kernel

private def box29694_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_7_gram2_run0 0 0 1 2 (59646916331018) true).map Grid.toRows)
private def box29694_7_gram2_right : Option (Grid 12) := box29694_7_gram2_rightRows.map Grid.ofRows
private theorem box29694_7_gram2_right_eq : splitChild? row29694Orientation.signs box29694_7_gram2_run0 0 0 1 2 (59646916331018) true = box29694_7_gram2_right := by decide +kernel

private def box29694_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_7_gram2_left.bind (run row29694Orientation.signs 1 0x3210))).map Grid.toRows)
private def box29694_7_gram3_run0 : Option (Grid 12) := box29694_7_gram3_run0Rows.map Grid.ofRows
private theorem box29694_7_gram3_run0_eq : (box29694_7_gram2_left.bind (run row29694Orientation.signs 1 0x3210)) = box29694_7_gram3_run0 := by decide +kernel

private theorem box29694_7_gram3_run : box29694_7_gram2_left.bind (run row29694Orientation.signs 1 0x3210) = box29694_7_gram3_run0 :=
  box29694_7_gram3_run0_eq

private def box29694_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_7_gram3_run0 0 0 1 6 (58500599003183) false).map Grid.toRows)
private def box29694_7_gram3_left : Option (Grid 12) := box29694_7_gram3_leftRows.map Grid.ofRows
private theorem box29694_7_gram3_left_eq : splitChild? row29694Orientation.signs box29694_7_gram3_run0 0 0 1 6 (58500599003183) false = box29694_7_gram3_left := by decide +kernel

private def box29694_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_7_gram3_run0 0 0 1 6 (58500599003183) true).map Grid.toRows)
private def box29694_7_gram3_right : Option (Grid 12) := box29694_7_gram3_rightRows.map Grid.ofRows
private theorem box29694_7_gram3_right_eq : splitChild? row29694Orientation.signs box29694_7_gram3_run0 0 0 1 6 (58500599003183) true = box29694_7_gram3_right := by decide +kernel

private def box29694_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_7_gram3_left.bind (run row29694Orientation.signs 11 0xa173839673a56321731032a581647162836152616351))).map Grid.toRows)
private def box29694_7_gram4_run0 : Option (Grid 12) := box29694_7_gram4_run0Rows.map Grid.ofRows
private theorem box29694_7_gram4_run0_eq : (box29694_7_gram3_left.bind (run row29694Orientation.signs 11 0xa173839673a56321731032a581647162836152616351)) = box29694_7_gram4_run0 := by decide +kernel

private theorem box29694_7_gram4_run : box29694_7_gram3_left.bind (run row29694Orientation.signs 11 0xa173839673a56321731032a581647162836152616351) = box29694_7_gram4_run0 :=
  box29694_7_gram4_run0_eq

private def box29694_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_7_gram4_run0 0 0 1 2 (43664604216673) false).map Grid.toRows)
private def box29694_7_gram4_left : Option (Grid 12) := box29694_7_gram4_leftRows.map Grid.ofRows
private theorem box29694_7_gram4_left_eq : splitChild? row29694Orientation.signs box29694_7_gram4_run0 0 0 1 2 (43664604216673) false = box29694_7_gram4_left := by decide +kernel

private def box29694_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_7_gram4_run0 0 0 1 2 (43664604216673) true).map Grid.toRows)
private def box29694_7_gram4_right : Option (Grid 12) := box29694_7_gram4_rightRows.map Grid.ofRows
private theorem box29694_7_gram4_right_eq : splitChild? row29694Orientation.signs box29694_7_gram4_run0 0 0 1 2 (43664604216673) true = box29694_7_gram4_right := by decide +kernel

private def box29694_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_7_gram4_left.bind (run row29694Orientation.signs 11 0xa1323291928191868174876371629261862163213210))).map Grid.toRows)
private def box29694_7_gram5_run0 : Option (Grid 12) := box29694_7_gram5_run0Rows.map Grid.ofRows
private theorem box29694_7_gram5_run0_eq : (box29694_7_gram4_left.bind (run row29694Orientation.signs 11 0xa1323291928191868174876371629261862163213210)) = box29694_7_gram5_run0 := by decide +kernel

private theorem box29694_7_gram5_run : box29694_7_gram4_left.bind (run row29694Orientation.signs 11 0xa1323291928191868174876371629261862163213210) = box29694_7_gram5_run0 :=
  box29694_7_gram5_run0_eq

def box29694_7_gram5 : Tree 12 := .close 11 0xa1323291928191868174876371629261862163213210
private theorem box29694_7_gram5_checked : box29694_7_gram5.checkToFrom row29694Orientation.signs (fun _ => false) box29694_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box29694_7_gram5_run (by decide +kernel)

private def box29694_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_7_gram4_right.bind (run row29694Orientation.signs 2 0xa1323210))).map Grid.toRows)
private def box29694_7_gram6_run0 : Option (Grid 12) := box29694_7_gram6_run0Rows.map Grid.ofRows
private theorem box29694_7_gram6_run0_eq : (box29694_7_gram4_right.bind (run row29694Orientation.signs 2 0xa1323210)) = box29694_7_gram6_run0 := by decide +kernel

private theorem box29694_7_gram6_run : box29694_7_gram4_right.bind (run row29694Orientation.signs 2 0xa1323210) = box29694_7_gram6_run0 :=
  box29694_7_gram6_run0_eq

def box29694_7_gram6 : Tree 12 := .close 2 0xa1323210
private theorem box29694_7_gram6_checked : box29694_7_gram6.checkToFrom row29694Orientation.signs (fun _ => false) box29694_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box29694_7_gram6_run (by decide +kernel)

def box29694_7_gram4 : Tree 12 := .split 11 0xa173839673a56321731032a581647162836152616351 1 2 (43664604216673) box29694_7_gram5 box29694_7_gram6
private theorem box29694_7_gram4_checked : box29694_7_gram4.checkToFrom row29694Orientation.signs (fun _ => false) box29694_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box29694_7_gram4_run box29694_7_gram4_left_eq box29694_7_gram4_right_eq box29694_7_gram5_checked box29694_7_gram6_checked

private def box29694_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_7_gram3_right.bind (run row29694Orientation.signs 32 0x32102198817491a38763a1b2716292b1b261872163212130321063ba32ba83b973a5a9b391a3a1b2b3a271627352a9b15261b821a621b321213032baa1b2b261b321b165))).map Grid.toRows)
private def box29694_7_gram7_run0 : Option (Grid 12) := box29694_7_gram7_run0Rows.map Grid.ofRows
private theorem box29694_7_gram7_run0_eq : (box29694_7_gram3_right.bind (run row29694Orientation.signs 32 0x32102198817491a38763a1b2716292b1b261872163212130321063ba32ba83b973a5a9b391a3a1b2b3a271627352a9b15261b821a621b321213032baa1b2b261b321b165)) = box29694_7_gram7_run0 := by decide +kernel

private def box29694_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_7_gram7_run0.bind (run row29694Orientation.signs 2 0x32102198))).map Grid.toRows)
private def box29694_7_gram7_run32 : Option (Grid 12) := box29694_7_gram7_run32Rows.map Grid.ofRows
private theorem box29694_7_gram7_run32_eq : (box29694_7_gram7_run0.bind (run row29694Orientation.signs 2 0x32102198)) = box29694_7_gram7_run32 := by decide +kernel

private theorem box29694_7_gram7_run : box29694_7_gram3_right.bind (run row29694Orientation.signs 34 0x32102198817491a38763a1b2716292b1b261872163212130321063ba32ba83b973a5a9b391a3a1b2b3a271627352a9b15261b821a621b321213032baa1b2b261b321b165) = box29694_7_gram7_run32 :=
  run_from_eq row29694Orientation.signs 32 2 0x32102198817491a38763a1b2716292b1b261872163212130321063ba32ba83b973a5a9b391a3a1b2b3a271627352a9b15261b821a621b321213032baa1b2b261b321b165 box29694_7_gram7_run0_eq (box29694_7_gram7_run32_eq)

def box29694_7_gram7 : Tree 12 := .close 34 0x32102198817491a38763a1b2716292b1b261872163212130321063ba32ba83b973a5a9b391a3a1b2b3a271627352a9b15261b821a621b321213032baa1b2b261b321b165
private theorem box29694_7_gram7_checked : box29694_7_gram7.checkToFrom row29694Orientation.signs (fun _ => false) box29694_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box29694_7_gram7_run (by decide +kernel)

def box29694_7_gram3 : Tree 12 := .split 1 0x3210 1 6 (58500599003183) box29694_7_gram4 box29694_7_gram7
private theorem box29694_7_gram3_checked : box29694_7_gram3.checkToFrom row29694Orientation.signs (fun _ => false) box29694_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box29694_7_gram3_run box29694_7_gram3_left_eq box29694_7_gram3_right_eq box29694_7_gram4_checked box29694_7_gram7_checked

private def box29694_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_7_gram2_right.bind (run row29694Orientation.signs 9 0x21a5216552a3a25353a2a532a13252103210))).map Grid.toRows)
private def box29694_7_gram8_run0 : Option (Grid 12) := box29694_7_gram8_run0Rows.map Grid.ofRows
private theorem box29694_7_gram8_run0_eq : (box29694_7_gram2_right.bind (run row29694Orientation.signs 9 0x21a5216552a3a25353a2a532a13252103210)) = box29694_7_gram8_run0 := by decide +kernel

private theorem box29694_7_gram8_run : box29694_7_gram2_right.bind (run row29694Orientation.signs 9 0x21a5216552a3a25353a2a532a13252103210) = box29694_7_gram8_run0 :=
  box29694_7_gram8_run0_eq

def box29694_7_gram8 : Tree 12 := .close 9 0x21a5216552a3a25353a2a532a13252103210
private theorem box29694_7_gram8_checked : box29694_7_gram8.checkToFrom row29694Orientation.signs (fun _ => false) box29694_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box29694_7_gram8_run (by decide +kernel)

def box29694_7_gram2 : Tree 12 := .split 1 0x8164 1 2 (59646916331018) box29694_7_gram3 box29694_7_gram8
private theorem box29694_7_gram2_checked : box29694_7_gram2.checkToFrom row29694Orientation.signs (fun _ => false) box29694_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box29694_7_gram2_run box29694_7_gram2_left_eq box29694_7_gram2_right_eq box29694_7_gram3_checked box29694_7_gram8_checked

private def box29694_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_7_gram1_right.bind (run row29694Orientation.signs 32 0x321032bab276a275b7a3a5b2b3a2b7527352b2615261b3212130321032ba73a5b261b3212130321032ba61b5b165b261b321213073ba61b532a5b165b7525261b32161b5b165))).map Grid.toRows)
private def box29694_7_gram9_run0 : Option (Grid 12) := box29694_7_gram9_run0Rows.map Grid.ofRows
private theorem box29694_7_gram9_run0_eq : (box29694_7_gram1_right.bind (run row29694Orientation.signs 32 0x321032bab276a275b7a3a5b2b3a2b7527352b2615261b3212130321032ba73a5b261b3212130321032ba61b5b165b261b321213073ba61b532a5b165b7525261b32161b5b165)) = box29694_7_gram9_run0 := by decide +kernel

private def box29694_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_7_gram9_run0.bind (run row29694Orientation.signs 3 0x321032bab276))).map Grid.toRows)
private def box29694_7_gram9_run32 : Option (Grid 12) := box29694_7_gram9_run32Rows.map Grid.ofRows
private theorem box29694_7_gram9_run32_eq : (box29694_7_gram9_run0.bind (run row29694Orientation.signs 3 0x321032bab276)) = box29694_7_gram9_run32 := by decide +kernel

private theorem box29694_7_gram9_run : box29694_7_gram1_right.bind (run row29694Orientation.signs 35 0x321032bab276a275b7a3a5b2b3a2b7527352b2615261b3212130321032ba73a5b261b3212130321032ba61b5b165b261b321213073ba61b532a5b165b7525261b32161b5b165) = box29694_7_gram9_run32 :=
  run_from_eq row29694Orientation.signs 32 3 0x321032bab276a275b7a3a5b2b3a2b7527352b2615261b3212130321032ba73a5b261b3212130321032ba61b5b165b261b321213073ba61b532a5b165b7525261b32161b5b165 box29694_7_gram9_run0_eq (box29694_7_gram9_run32_eq)

def box29694_7_gram9 : Tree 12 := .close 35 0x321032bab276a275b7a3a5b2b3a2b7527352b2615261b3212130321032ba73a5b261b3212130321032ba61b5b165b261b321213073ba61b532a5b165b7525261b32161b5b165
private theorem box29694_7_gram9_checked : box29694_7_gram9.checkToFrom row29694Orientation.signs (fun _ => false) box29694_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box29694_7_gram9_run (by decide +kernel)

def box29694_7_gram1 : Tree 12 := .split 1 0x3210 1 6 (89318905904038) box29694_7_gram2 box29694_7_gram9
private theorem box29694_7_gram1_checked : box29694_7_gram1.checkToFrom row29694Orientation.signs (fun _ => false) box29694_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box29694_7_gram1_run box29694_7_gram1_left_eq box29694_7_gram1_right_eq box29694_7_gram2_checked box29694_7_gram9_checked

private def box29694_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_7_gram0_right.bind (run row29694Orientation.signs 6 0x31a2a132a2312130a1203210))).map Grid.toRows)
private def box29694_7_gram10_run0 : Option (Grid 12) := box29694_7_gram10_run0Rows.map Grid.ofRows
private theorem box29694_7_gram10_run0_eq : (box29694_7_gram0_right.bind (run row29694Orientation.signs 6 0x31a2a132a2312130a1203210)) = box29694_7_gram10_run0 := by decide +kernel

private theorem box29694_7_gram10_run : box29694_7_gram0_right.bind (run row29694Orientation.signs 6 0x31a2a132a2312130a1203210) = box29694_7_gram10_run0 :=
  box29694_7_gram10_run0_eq

def box29694_7_gram10 : Tree 12 := .close 6 0x31a2a132a2312130a1203210
private theorem box29694_7_gram10_checked : box29694_7_gram10.checkToFrom row29694Orientation.signs (fun _ => false) box29694_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box29694_7_gram10_run (by decide +kernel)

def box29694_7_gram0 : Tree 12 := .split 7 0x2130321061b5b1958194213050a7 1 2 (91611540559708) box29694_7_gram1 box29694_7_gram10
private theorem box29694_7_gram0_checked : box29694_7_gram0.checkToFrom row29694Orientation.signs (fun _ => false) box29694_7_start = true :=
  Tree.checkToFrom_split_eq box29694_7_gram0_run box29694_7_gram0_left_eq box29694_7_gram0_right_eq box29694_7_gram1_checked box29694_7_gram10_checked

def box29694_7 : CoherenceTree 12 := .box box29694_7_gram0

theorem box29694_7_checked : box29694_7.withAngles row29694Pattern row29694Orientation.signs row29694Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29694Pattern) (s := row29694Orientation.signs) (cuts := row29694Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box29694_7_gram0)
    box29694_7_start_eq box29694_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
