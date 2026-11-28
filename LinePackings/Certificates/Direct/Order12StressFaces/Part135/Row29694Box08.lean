module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29694 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29694_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29694Pattern row29694Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box29694_8_start : Option (Grid 12) := box29694_8_startRows.map Grid.ofRows
private theorem box29694_8_start_eq : (some (angleStart row29694Pattern row29694Cuts (208959985835573, 209329421742506))) = box29694_8_start := by decide +kernel

private def box29694_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_8_start.bind (run row29694Orientation.signs 14 0x2130321061b5b195819495b121303210b19595b1b19595b1b19550a7))).map Grid.toRows)
private def box29694_8_gram0_run0 : Option (Grid 12) := box29694_8_gram0_run0Rows.map Grid.ofRows
private theorem box29694_8_gram0_run0_eq : (box29694_8_start.bind (run row29694Orientation.signs 14 0x2130321061b5b195819495b121303210b19595b1b19595b1b19550a7)) = box29694_8_gram0_run0 := by decide +kernel

private theorem box29694_8_gram0_run : box29694_8_start.bind (run row29694Orientation.signs 14 0x2130321061b5b195819495b121303210b19595b1b19595b1b19550a7) = box29694_8_gram0_run0 :=
  box29694_8_gram0_run0_eq

private def box29694_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_8_gram0_run0 0 0 1 2 (92434832834617) false).map Grid.toRows)
private def box29694_8_gram0_left : Option (Grid 12) := box29694_8_gram0_leftRows.map Grid.ofRows
private theorem box29694_8_gram0_left_eq : splitChild? row29694Orientation.signs box29694_8_gram0_run0 0 0 1 2 (92434832834617) false = box29694_8_gram0_left := by decide +kernel

private def box29694_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_8_gram0_run0 0 0 1 2 (92434832834617) true).map Grid.toRows)
private def box29694_8_gram0_right : Option (Grid 12) := box29694_8_gram0_rightRows.map Grid.ofRows
private theorem box29694_8_gram0_right_eq : splitChild? row29694Orientation.signs box29694_8_gram0_run0 0 0 1 2 (92434832834617) true = box29694_8_gram0_right := by decide +kernel

private def box29694_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_8_gram0_left.bind (run row29694Orientation.signs 1 0x3210))).map Grid.toRows)
private def box29694_8_gram1_run0 : Option (Grid 12) := box29694_8_gram1_run0Rows.map Grid.ofRows
private theorem box29694_8_gram1_run0_eq : (box29694_8_gram0_left.bind (run row29694Orientation.signs 1 0x3210)) = box29694_8_gram1_run0 := by decide +kernel

private theorem box29694_8_gram1_run : box29694_8_gram0_left.bind (run row29694Orientation.signs 1 0x3210) = box29694_8_gram1_run0 :=
  box29694_8_gram1_run0_eq

private def box29694_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_8_gram1_run0 0 0 1 6 (90034962859505) false).map Grid.toRows)
private def box29694_8_gram1_left : Option (Grid 12) := box29694_8_gram1_leftRows.map Grid.ofRows
private theorem box29694_8_gram1_left_eq : splitChild? row29694Orientation.signs box29694_8_gram1_run0 0 0 1 6 (90034962859505) false = box29694_8_gram1_left := by decide +kernel

private def box29694_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_8_gram1_run0 0 0 1 6 (90034962859505) true).map Grid.toRows)
private def box29694_8_gram1_right : Option (Grid 12) := box29694_8_gram1_rightRows.map Grid.ofRows
private theorem box29694_8_gram1_right_eq : splitChild? row29694Orientation.signs box29694_8_gram1_run0 0 0 1 6 (90034962859505) true = box29694_8_gram1_right := by decide +kernel

private def box29694_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_8_gram1_left.bind (run row29694Orientation.signs 2 0x81646351))).map Grid.toRows)
private def box29694_8_gram2_run0 : Option (Grid 12) := box29694_8_gram2_run0Rows.map Grid.ofRows
private theorem box29694_8_gram2_run0_eq : (box29694_8_gram1_left.bind (run row29694Orientation.signs 2 0x81646351)) = box29694_8_gram2_run0 := by decide +kernel

private theorem box29694_8_gram2_run : box29694_8_gram1_left.bind (run row29694Orientation.signs 2 0x81646351) = box29694_8_gram2_run0 :=
  box29694_8_gram2_run0_eq

private def box29694_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_8_gram2_run0 0 0 1 2 (60606597546663) false).map Grid.toRows)
private def box29694_8_gram2_left : Option (Grid 12) := box29694_8_gram2_leftRows.map Grid.ofRows
private theorem box29694_8_gram2_left_eq : splitChild? row29694Orientation.signs box29694_8_gram2_run0 0 0 1 2 (60606597546663) false = box29694_8_gram2_left := by decide +kernel

private def box29694_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_8_gram2_run0 0 0 1 2 (60606597546663) true).map Grid.toRows)
private def box29694_8_gram2_right : Option (Grid 12) := box29694_8_gram2_rightRows.map Grid.ofRows
private theorem box29694_8_gram2_right_eq : splitChild? row29694Orientation.signs box29694_8_gram2_run0 0 0 1 2 (60606597546663) true = box29694_8_gram2_right := by decide +kernel

private def box29694_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_8_gram2_left.bind (run row29694Orientation.signs 1 0x3210))).map Grid.toRows)
private def box29694_8_gram3_run0 : Option (Grid 12) := box29694_8_gram3_run0Rows.map Grid.ofRows
private theorem box29694_8_gram3_run0_eq : (box29694_8_gram2_left.bind (run row29694Orientation.signs 1 0x3210)) = box29694_8_gram3_run0 := by decide +kernel

private theorem box29694_8_gram3_run : box29694_8_gram2_left.bind (run row29694Orientation.signs 1 0x3210) = box29694_8_gram3_run0 :=
  box29694_8_gram3_run0_eq

private def box29694_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_8_gram3_run0 0 0 1 6 (59406662559107) false).map Grid.toRows)
private def box29694_8_gram3_left : Option (Grid 12) := box29694_8_gram3_leftRows.map Grid.ofRows
private theorem box29694_8_gram3_left_eq : splitChild? row29694Orientation.signs box29694_8_gram3_run0 0 0 1 6 (59406662559107) false = box29694_8_gram3_left := by decide +kernel

private def box29694_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_8_gram3_run0 0 0 1 6 (59406662559107) true).map Grid.toRows)
private def box29694_8_gram3_right : Option (Grid 12) := box29694_8_gram3_rightRows.map Grid.ofRows
private theorem box29694_8_gram3_right_eq : splitChild? row29694Orientation.signs box29694_8_gram3_run0 0 0 1 6 (59406662559107) true = box29694_8_gram3_right := by decide +kernel

private def box29694_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_8_gram3_left.bind (run row29694Orientation.signs 6 0x7310b1658164716294615261))).map Grid.toRows)
private def box29694_8_gram4_run0 : Option (Grid 12) := box29694_8_gram4_run0Rows.map Grid.ofRows
private theorem box29694_8_gram4_run0_eq : (box29694_8_gram3_left.bind (run row29694Orientation.signs 6 0x7310b1658164716294615261)) = box29694_8_gram4_run0 := by decide +kernel

private theorem box29694_8_gram4_run : box29694_8_gram3_left.bind (run row29694Orientation.signs 6 0x7310b1658164716294615261) = box29694_8_gram4_run0 :=
  box29694_8_gram4_run0_eq

private def box29694_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_8_gram4_run0 0 0 1 2 (44692479902686) false).map Grid.toRows)
private def box29694_8_gram4_left : Option (Grid 12) := box29694_8_gram4_leftRows.map Grid.ofRows
private theorem box29694_8_gram4_left_eq : splitChild? row29694Orientation.signs box29694_8_gram4_run0 0 0 1 2 (44692479902686) false = box29694_8_gram4_left := by decide +kernel

private def box29694_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_8_gram4_run0 0 0 1 2 (44692479902686) true).map Grid.toRows)
private def box29694_8_gram4_right : Option (Grid 12) := box29694_8_gram4_rightRows.map Grid.ofRows
private theorem box29694_8_gram4_right_eq : splitChild? row29694Orientation.signs box29694_8_gram4_run0 0 0 1 2 (44692479902686) true = box29694_8_gram4_right := by decide +kernel

private def box29694_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_8_gram4_left.bind (run row29694Orientation.signs 31 0x9281923132ba9186b36563948174917397638763946343719741734197219621862183964396948673a5816471629281b261926186218321632153213210))).map Grid.toRows)
private def box29694_8_gram5_run0 : Option (Grid 12) := box29694_8_gram5_run0Rows.map Grid.ofRows
private theorem box29694_8_gram5_run0_eq : (box29694_8_gram4_left.bind (run row29694Orientation.signs 31 0x9281923132ba9186b36563948174917397638763946343719741734197219621862183964396948673a5816471629281b261926186218321632153213210)) = box29694_8_gram5_run0 := by decide +kernel

private theorem box29694_8_gram5_run : box29694_8_gram4_left.bind (run row29694Orientation.signs 31 0x9281923132ba9186b36563948174917397638763946343719741734197219621862183964396948673a5816471629281b261926186218321632153213210) = box29694_8_gram5_run0 :=
  box29694_8_gram5_run0_eq

def box29694_8_gram5 : Tree 12 := .close 31 0x9281923132ba9186b36563948174917397638763946343719741734197219621862183964396948673a5816471629281b261926186218321632153213210
private theorem box29694_8_gram5_checked : box29694_8_gram5.checkToFrom row29694Orientation.signs (fun _ => false) box29694_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box29694_8_gram5_run (by decide +kernel)

private def box29694_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_8_gram4_right.bind (run row29694Orientation.signs 5 0x52a3a25353a2a5323210))).map Grid.toRows)
private def box29694_8_gram6_run0 : Option (Grid 12) := box29694_8_gram6_run0Rows.map Grid.ofRows
private theorem box29694_8_gram6_run0_eq : (box29694_8_gram4_right.bind (run row29694Orientation.signs 5 0x52a3a25353a2a5323210)) = box29694_8_gram6_run0 := by decide +kernel

private theorem box29694_8_gram6_run : box29694_8_gram4_right.bind (run row29694Orientation.signs 5 0x52a3a25353a2a5323210) = box29694_8_gram6_run0 :=
  box29694_8_gram6_run0_eq

def box29694_8_gram6 : Tree 12 := .close 5 0x52a3a25353a2a5323210
private theorem box29694_8_gram6_checked : box29694_8_gram6.checkToFrom row29694Orientation.signs (fun _ => false) box29694_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box29694_8_gram6_run (by decide +kernel)

def box29694_8_gram4 : Tree 12 := .split 6 0x7310b1658164716294615261 1 2 (44692479902686) box29694_8_gram5 box29694_8_gram6
private theorem box29694_8_gram4_checked : box29694_8_gram4.checkToFrom row29694Orientation.signs (fun _ => false) box29694_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box29694_8_gram4_run box29694_8_gram4_left_eq box29694_8_gram4_right_eq box29694_8_gram5_checked box29694_8_gram6_checked

private def box29694_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_8_gram3_right.bind (run row29694Orientation.signs 32 0xb162b29192812130321032ba817491a38763a1b27162b32163212130321032ba83b973a5a9b3b3a27352b2619261b821b32153212130321032ba5261b321213032bab261b321b165))).map Grid.toRows)
private def box29694_8_gram7_run0 : Option (Grid 12) := box29694_8_gram7_run0Rows.map Grid.ofRows
private theorem box29694_8_gram7_run0_eq : (box29694_8_gram3_right.bind (run row29694Orientation.signs 32 0xb162b29192812130321032ba817491a38763a1b27162b32163212130321032ba83b973a5a9b3b3a27352b2619261b821b32153212130321032ba5261b321213032bab261b321b165)) = box29694_8_gram7_run0 := by decide +kernel

private def box29694_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_8_gram7_run0.bind (run row29694Orientation.signs 4 0xb162b29192812130))).map Grid.toRows)
private def box29694_8_gram7_run32 : Option (Grid 12) := box29694_8_gram7_run32Rows.map Grid.ofRows
private theorem box29694_8_gram7_run32_eq : (box29694_8_gram7_run0.bind (run row29694Orientation.signs 4 0xb162b29192812130)) = box29694_8_gram7_run32 := by decide +kernel

private theorem box29694_8_gram7_run : box29694_8_gram3_right.bind (run row29694Orientation.signs 36 0xb162b29192812130321032ba817491a38763a1b27162b32163212130321032ba83b973a5a9b3b3a27352b2619261b821b32153212130321032ba5261b321213032bab261b321b165) = box29694_8_gram7_run32 :=
  run_from_eq row29694Orientation.signs 32 4 0xb162b29192812130321032ba817491a38763a1b27162b32163212130321032ba83b973a5a9b3b3a27352b2619261b821b32153212130321032ba5261b321213032bab261b321b165 box29694_8_gram7_run0_eq (box29694_8_gram7_run32_eq)

def box29694_8_gram7 : Tree 12 := .close 36 0xb162b29192812130321032ba817491a38763a1b27162b32163212130321032ba83b973a5a9b3b3a27352b2619261b821b32153212130321032ba5261b321213032bab261b321b165
private theorem box29694_8_gram7_checked : box29694_8_gram7.checkToFrom row29694Orientation.signs (fun _ => false) box29694_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box29694_8_gram7_run (by decide +kernel)

def box29694_8_gram3 : Tree 12 := .split 1 0x3210 1 6 (59406662559107) box29694_8_gram4 box29694_8_gram7
private theorem box29694_8_gram3_checked : box29694_8_gram3.checkToFrom row29694Orientation.signs (fun _ => false) box29694_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box29694_8_gram3_run box29694_8_gram3_left_eq box29694_8_gram3_right_eq box29694_8_gram4_checked box29694_8_gram7_checked

private def box29694_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_8_gram2_right.bind (run row29694Orientation.signs 6 0x32a552a353a2a53252103210))).map Grid.toRows)
private def box29694_8_gram8_run0 : Option (Grid 12) := box29694_8_gram8_run0Rows.map Grid.ofRows
private theorem box29694_8_gram8_run0_eq : (box29694_8_gram2_right.bind (run row29694Orientation.signs 6 0x32a552a353a2a53252103210)) = box29694_8_gram8_run0 := by decide +kernel

private theorem box29694_8_gram8_run : box29694_8_gram2_right.bind (run row29694Orientation.signs 6 0x32a552a353a2a53252103210) = box29694_8_gram8_run0 :=
  box29694_8_gram8_run0_eq

def box29694_8_gram8 : Tree 12 := .close 6 0x32a552a353a2a53252103210
private theorem box29694_8_gram8_checked : box29694_8_gram8.checkToFrom row29694Orientation.signs (fun _ => false) box29694_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box29694_8_gram8_run (by decide +kernel)

def box29694_8_gram2 : Tree 12 := .split 2 0x81646351 1 2 (60606597546663) box29694_8_gram3 box29694_8_gram8
private theorem box29694_8_gram2_checked : box29694_8_gram2.checkToFrom row29694Orientation.signs (fun _ => false) box29694_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box29694_8_gram2_run box29694_8_gram2_left_eq box29694_8_gram2_right_eq box29694_8_gram3_checked box29694_8_gram8_checked

private def box29694_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_8_gram1_right.bind (run row29694Orientation.signs 32 0xba63a67263727362a631a231b321632121306320321073ba32baa275a5b2a1b2b752b2615261b32160212130321032ba61b5b165b261b3212130321032ba61b5b165b261b321213061b532a5b165526161b5b165))).map Grid.toRows)
private def box29694_8_gram9_run0 : Option (Grid 12) := box29694_8_gram9_run0Rows.map Grid.ofRows
private theorem box29694_8_gram9_run0_eq : (box29694_8_gram1_right.bind (run row29694Orientation.signs 32 0xba63a67263727362a631a231b321632121306320321073ba32baa275a5b2a1b2b752b2615261b32160212130321032ba61b5b165b261b3212130321032ba61b5b165b261b321213061b532a5b165526161b5b165)) = box29694_8_gram9_run0 := by decide +kernel

private def box29694_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_8_gram9_run0.bind (run row29694Orientation.signs 10 0xba63a67263727362a631a231b321632121306320))).map Grid.toRows)
private def box29694_8_gram9_run32 : Option (Grid 12) := box29694_8_gram9_run32Rows.map Grid.ofRows
private theorem box29694_8_gram9_run32_eq : (box29694_8_gram9_run0.bind (run row29694Orientation.signs 10 0xba63a67263727362a631a231b321632121306320)) = box29694_8_gram9_run32 := by decide +kernel

private theorem box29694_8_gram9_run : box29694_8_gram1_right.bind (run row29694Orientation.signs 42 0xba63a67263727362a631a231b321632121306320321073ba32baa275a5b2a1b2b752b2615261b32160212130321032ba61b5b165b261b3212130321032ba61b5b165b261b321213061b532a5b165526161b5b165) = box29694_8_gram9_run32 :=
  run_from_eq row29694Orientation.signs 32 10 0xba63a67263727362a631a231b321632121306320321073ba32baa275a5b2a1b2b752b2615261b32160212130321032ba61b5b165b261b3212130321032ba61b5b165b261b321213061b532a5b165526161b5b165 box29694_8_gram9_run0_eq (box29694_8_gram9_run32_eq)

def box29694_8_gram9 : Tree 12 := .close 42 0xba63a67263727362a631a231b321632121306320321073ba32baa275a5b2a1b2b752b2615261b32160212130321032ba61b5b165b261b3212130321032ba61b5b165b261b321213061b532a5b165526161b5b165
private theorem box29694_8_gram9_checked : box29694_8_gram9.checkToFrom row29694Orientation.signs (fun _ => false) box29694_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box29694_8_gram9_run (by decide +kernel)

def box29694_8_gram1 : Tree 12 := .split 1 0x3210 1 6 (90034962859505) box29694_8_gram2 box29694_8_gram9
private theorem box29694_8_gram1_checked : box29694_8_gram1.checkToFrom row29694Orientation.signs (fun _ => false) box29694_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box29694_8_gram1_run box29694_8_gram1_left_eq box29694_8_gram1_right_eq box29694_8_gram2_checked box29694_8_gram9_checked

private def box29694_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_8_gram0_right.bind (run row29694Orientation.signs 6 0x31a2a132a2312130a1203210))).map Grid.toRows)
private def box29694_8_gram10_run0 : Option (Grid 12) := box29694_8_gram10_run0Rows.map Grid.ofRows
private theorem box29694_8_gram10_run0_eq : (box29694_8_gram0_right.bind (run row29694Orientation.signs 6 0x31a2a132a2312130a1203210)) = box29694_8_gram10_run0 := by decide +kernel

private theorem box29694_8_gram10_run : box29694_8_gram0_right.bind (run row29694Orientation.signs 6 0x31a2a132a2312130a1203210) = box29694_8_gram10_run0 :=
  box29694_8_gram10_run0_eq

def box29694_8_gram10 : Tree 12 := .close 6 0x31a2a132a2312130a1203210
private theorem box29694_8_gram10_checked : box29694_8_gram10.checkToFrom row29694Orientation.signs (fun _ => false) box29694_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box29694_8_gram10_run (by decide +kernel)

def box29694_8_gram0 : Tree 12 := .split 14 0x2130321061b5b195819495b121303210b19595b1b19595b1b19550a7 1 2 (92434832834617) box29694_8_gram1 box29694_8_gram10
private theorem box29694_8_gram0_checked : box29694_8_gram0.checkToFrom row29694Orientation.signs (fun _ => false) box29694_8_start = true :=
  Tree.checkToFrom_split_eq box29694_8_gram0_run box29694_8_gram0_left_eq box29694_8_gram0_right_eq box29694_8_gram1_checked box29694_8_gram10_checked

def box29694_8 : CoherenceTree 12 := .box box29694_8_gram0

theorem box29694_8_checked : box29694_8.withAngles row29694Pattern row29694Orientation.signs row29694Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29694Pattern) (s := row29694Orientation.signs) (cuts := row29694Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box29694_8_gram0)
    box29694_8_start_eq box29694_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
