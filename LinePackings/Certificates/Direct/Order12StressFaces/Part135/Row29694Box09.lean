module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29694 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29694_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29694Pattern row29694Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box29694_9_start : Option (Grid 12) := box29694_9_startRows.map Grid.ofRows
private theorem box29694_9_start_eq : (some (angleStart row29694Pattern row29694Cuts (209329421742506, 209698857649439))) = box29694_9_start := by decide +kernel

private def box29694_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_9_start.bind (run row29694Orientation.signs 6 0x2130321061b5b1658194a153))).map Grid.toRows)
private def box29694_9_gram0_run0 : Option (Grid 12) := box29694_9_gram0_run0Rows.map Grid.ofRows
private theorem box29694_9_gram0_run0_eq : (box29694_9_start.bind (run row29694Orientation.signs 6 0x2130321061b5b1658194a153)) = box29694_9_gram0_run0 := by decide +kernel

private theorem box29694_9_gram0_run : box29694_9_start.bind (run row29694Orientation.signs 6 0x2130321061b5b1658194a153) = box29694_9_gram0_run0 :=
  box29694_9_gram0_run0_eq

private def box29694_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_9_gram0_run0 0 0 1 2 (93259581437970) false).map Grid.toRows)
private def box29694_9_gram0_left : Option (Grid 12) := box29694_9_gram0_leftRows.map Grid.ofRows
private theorem box29694_9_gram0_left_eq : splitChild? row29694Orientation.signs box29694_9_gram0_run0 0 0 1 2 (93259581437970) false = box29694_9_gram0_left := by decide +kernel

private def box29694_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_9_gram0_run0 0 0 1 2 (93259581437970) true).map Grid.toRows)
private def box29694_9_gram0_right : Option (Grid 12) := box29694_9_gram0_rightRows.map Grid.ofRows
private theorem box29694_9_gram0_right_eq : splitChild? row29694Orientation.signs box29694_9_gram0_run0 0 0 1 2 (93259581437970) true = box29694_9_gram0_right := by decide +kernel

private def box29694_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_9_gram0_left.bind (run row29694Orientation.signs 1 0x3210))).map Grid.toRows)
private def box29694_9_gram1_run0 : Option (Grid 12) := box29694_9_gram1_run0Rows.map Grid.ofRows
private theorem box29694_9_gram1_run0_eq : (box29694_9_gram0_left.bind (run row29694Orientation.signs 1 0x3210)) = box29694_9_gram1_run0 := by decide +kernel

private theorem box29694_9_gram1_run : box29694_9_gram0_left.bind (run row29694Orientation.signs 1 0x3210) = box29694_9_gram1_run0 :=
  box29694_9_gram1_run0_eq

private def box29694_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_9_gram1_run0 0 0 1 6 (90749212836947) false).map Grid.toRows)
private def box29694_9_gram1_left : Option (Grid 12) := box29694_9_gram1_leftRows.map Grid.ofRows
private theorem box29694_9_gram1_left_eq : splitChild? row29694Orientation.signs box29694_9_gram1_run0 0 0 1 6 (90749212836947) false = box29694_9_gram1_left := by decide +kernel

private def box29694_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_9_gram1_run0 0 0 1 6 (90749212836947) true).map Grid.toRows)
private def box29694_9_gram1_right : Option (Grid 12) := box29694_9_gram1_rightRows.map Grid.ofRows
private theorem box29694_9_gram1_right_eq : splitChild? row29694Orientation.signs box29694_9_gram1_run0 0 0 1 6 (90749212836947) true = box29694_9_gram1_right := by decide +kernel

private def box29694_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_9_gram1_left.bind (run row29694Orientation.signs 2 0x81646351))).map Grid.toRows)
private def box29694_9_gram2_run0 : Option (Grid 12) := box29694_9_gram2_run0Rows.map Grid.ofRows
private theorem box29694_9_gram2_run0_eq : (box29694_9_gram1_left.bind (run row29694Orientation.signs 2 0x81646351)) = box29694_9_gram2_run0 := by decide +kernel

private theorem box29694_9_gram2_run : box29694_9_gram1_left.bind (run row29694Orientation.signs 2 0x81646351) = box29694_9_gram2_run0 :=
  box29694_9_gram2_run0_eq

private def box29694_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_9_gram2_run0 0 0 1 2 (61567976695786) false).map Grid.toRows)
private def box29694_9_gram2_left : Option (Grid 12) := box29694_9_gram2_leftRows.map Grid.ofRows
private theorem box29694_9_gram2_left_eq : splitChild? row29694Orientation.signs box29694_9_gram2_run0 0 0 1 2 (61567976695786) false = box29694_9_gram2_left := by decide +kernel

private def box29694_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_9_gram2_run0 0 0 1 2 (61567976695786) true).map Grid.toRows)
private def box29694_9_gram2_right : Option (Grid 12) := box29694_9_gram2_rightRows.map Grid.ofRows
private theorem box29694_9_gram2_right_eq : splitChild? row29694Orientation.signs box29694_9_gram2_run0 0 0 1 2 (61567976695786) true = box29694_9_gram2_right := by decide +kernel

private def box29694_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_9_gram2_left.bind (run row29694Orientation.signs 1 0x3210))).map Grid.toRows)
private def box29694_9_gram3_run0 : Option (Grid 12) := box29694_9_gram3_run0Rows.map Grid.ofRows
private theorem box29694_9_gram3_run0_eq : (box29694_9_gram2_left.bind (run row29694Orientation.signs 1 0x3210)) = box29694_9_gram3_run0 := by decide +kernel

private theorem box29694_9_gram3_run : box29694_9_gram2_left.bind (run row29694Orientation.signs 1 0x3210) = box29694_9_gram3_run0 :=
  box29694_9_gram3_run0_eq

private def box29694_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_9_gram3_run0 0 0 1 6 (60312792395274) false).map Grid.toRows)
private def box29694_9_gram3_left : Option (Grid 12) := box29694_9_gram3_leftRows.map Grid.ofRows
private theorem box29694_9_gram3_left_eq : splitChild? row29694Orientation.signs box29694_9_gram3_run0 0 0 1 6 (60312792395274) false = box29694_9_gram3_left := by decide +kernel

private def box29694_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_9_gram3_run0 0 0 1 6 (60312792395274) true).map Grid.toRows)
private def box29694_9_gram3_right : Option (Grid 12) := box29694_9_gram3_rightRows.map Grid.ofRows
private theorem box29694_9_gram3_right_eq : splitChild? row29694Orientation.signs box29694_9_gram3_run0 0 0 1 6 (60312792395274) true = box29694_9_gram3_right := by decide +kernel

private def box29694_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_9_gram3_left.bind (run row29694Orientation.signs 1 0x8164))).map Grid.toRows)
private def box29694_9_gram4_run0 : Option (Grid 12) := box29694_9_gram4_run0Rows.map Grid.ofRows
private theorem box29694_9_gram4_run0_eq : (box29694_9_gram3_left.bind (run row29694Orientation.signs 1 0x8164)) = box29694_9_gram4_run0 := by decide +kernel

private theorem box29694_9_gram4_run : box29694_9_gram3_left.bind (run row29694Orientation.signs 1 0x8164) = box29694_9_gram4_run0 :=
  box29694_9_gram4_run0_eq

private def box29694_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_9_gram4_run0 0 0 1 2 (45722174324694) false).map Grid.toRows)
private def box29694_9_gram4_left : Option (Grid 12) := box29694_9_gram4_leftRows.map Grid.ofRows
private theorem box29694_9_gram4_left_eq : splitChild? row29694Orientation.signs box29694_9_gram4_run0 0 0 1 2 (45722174324694) false = box29694_9_gram4_left := by decide +kernel

private def box29694_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_9_gram4_run0 0 0 1 2 (45722174324694) true).map Grid.toRows)
private def box29694_9_gram4_right : Option (Grid 12) := box29694_9_gram4_rightRows.map Grid.ofRows
private theorem box29694_9_gram4_right_eq : splitChild? row29694Orientation.signs box29694_9_gram4_run0 0 0 1 2 (45722174324694) true = box29694_9_gram4_right := by decide +kernel

private def box29694_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_9_gram4_left.bind (run row29694Orientation.signs 32 0x71939173976397437382637287623281437197417341873186216398839643969486918673a581748364876343717531862163a7839673a5817473518721a62186218321532173108164a1b2876271625261862163213210))).map Grid.toRows)
private def box29694_9_gram5_run0 : Option (Grid 12) := box29694_9_gram5_run0Rows.map Grid.ofRows
private theorem box29694_9_gram5_run0_eq : (box29694_9_gram4_left.bind (run row29694Orientation.signs 32 0x71939173976397437382637287623281437197417341873186216398839643969486918673a581748364876343717531862163a7839673a5817473518721a62186218321532173108164a1b2876271625261862163213210)) = box29694_9_gram5_run0 := by decide +kernel

private def box29694_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_9_gram5_run0.bind (run row29694Orientation.signs 12 0x719391739763974373826372876232814371974173418731))).map Grid.toRows)
private def box29694_9_gram5_run32 : Option (Grid 12) := box29694_9_gram5_run32Rows.map Grid.ofRows
private theorem box29694_9_gram5_run32_eq : (box29694_9_gram5_run0.bind (run row29694Orientation.signs 12 0x719391739763974373826372876232814371974173418731)) = box29694_9_gram5_run32 := by decide +kernel

private theorem box29694_9_gram5_run : box29694_9_gram4_left.bind (run row29694Orientation.signs 44 0x71939173976397437382637287623281437197417341873186216398839643969486918673a581748364876343717531862163a7839673a5817473518721a62186218321532173108164a1b2876271625261862163213210) = box29694_9_gram5_run32 :=
  run_from_eq row29694Orientation.signs 32 12 0x71939173976397437382637287623281437197417341873186216398839643969486918673a581748364876343717531862163a7839673a5817473518721a62186218321532173108164a1b2876271625261862163213210 box29694_9_gram5_run0_eq (box29694_9_gram5_run32_eq)

def box29694_9_gram5 : Tree 12 := .close 44 0x71939173976397437382637287623281437197417341873186216398839643969486918673a581748364876343717531862163a7839673a5817473518721a62186218321532173108164a1b2876271625261862163213210
private theorem box29694_9_gram5_checked : box29694_9_gram5.checkToFrom row29694Orientation.signs (fun _ => false) box29694_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box29694_9_gram5_run (by decide +kernel)

private def box29694_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_9_gram4_right.bind (run row29694Orientation.signs 6 0x52a3a25353a2a53252613210))).map Grid.toRows)
private def box29694_9_gram6_run0 : Option (Grid 12) := box29694_9_gram6_run0Rows.map Grid.ofRows
private theorem box29694_9_gram6_run0_eq : (box29694_9_gram4_right.bind (run row29694Orientation.signs 6 0x52a3a25353a2a53252613210)) = box29694_9_gram6_run0 := by decide +kernel

private theorem box29694_9_gram6_run : box29694_9_gram4_right.bind (run row29694Orientation.signs 6 0x52a3a25353a2a53252613210) = box29694_9_gram6_run0 :=
  box29694_9_gram6_run0_eq

def box29694_9_gram6 : Tree 12 := .close 6 0x52a3a25353a2a53252613210
private theorem box29694_9_gram6_checked : box29694_9_gram6.checkToFrom row29694Orientation.signs (fun _ => false) box29694_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box29694_9_gram6_run (by decide +kernel)

def box29694_9_gram4 : Tree 12 := .split 1 0x8164 1 2 (45722174324694) box29694_9_gram5 box29694_9_gram6
private theorem box29694_9_gram4_checked : box29694_9_gram4.checkToFrom row29694Orientation.signs (fun _ => false) box29694_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box29694_9_gram4_run box29694_9_gram4_left_eq box29694_9_gram4_right_eq box29694_9_gram5_checked box29694_9_gram6_checked

private def box29694_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_9_gram3_right.bind (run row29694Orientation.signs 32 0x817487b2b7a27162b7528132b891b2919281b2615261a231b821872183212130321032ba83b9817491a3b7638763a1b2b3a27162a13292b1a231b821b7218621b32163212130321032ba83b973a58174a9b38763a1b2b3a27162a1328132a231b821b321632153212130321032ba83b973a57352a132b2615261a231b821b32153212130321032baa1b2b261b321213032bab321b261b165))).map Grid.toRows)
private def box29694_9_gram7_run0 : Option (Grid 12) := box29694_9_gram7_run0Rows.map Grid.ofRows
private theorem box29694_9_gram7_run0_eq : (box29694_9_gram3_right.bind (run row29694Orientation.signs 32 0x817487b2b7a27162b7528132b891b2919281b2615261a231b821872183212130321032ba83b9817491a3b7638763a1b2b3a27162a13292b1a231b821b7218621b32163212130321032ba83b973a58174a9b38763a1b2b3a27162a1328132a231b821b321632153212130321032ba83b973a57352a132b2615261a231b821b32153212130321032baa1b2b261b321213032bab321b261b165)) = box29694_9_gram7_run0 := by decide +kernel

private def box29694_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_9_gram7_run0.bind (run row29694Orientation.signs 32 0x817487b2b7a27162b7528132b891b2919281b2615261a231b821872183212130321032ba83b9817491a3b7638763a1b2b3a27162a13292b1a231b821b7218621b32163212130321032ba83b973a58174a9b38763a1b2b3a2))).map Grid.toRows)
private def box29694_9_gram7_run32 : Option (Grid 12) := box29694_9_gram7_run32Rows.map Grid.ofRows
private theorem box29694_9_gram7_run32_eq : (box29694_9_gram7_run0.bind (run row29694Orientation.signs 32 0x817487b2b7a27162b7528132b891b2919281b2615261a231b821872183212130321032ba83b9817491a3b7638763a1b2b3a27162a13292b1a231b821b7218621b32163212130321032ba83b973a58174a9b38763a1b2b3a2)) = box29694_9_gram7_run32 := by decide +kernel

private def box29694_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_9_gram7_run32.bind (run row29694Orientation.signs 12 0x817487b2b7a27162b7528132b891b2919281b2615261a231))).map Grid.toRows)
private def box29694_9_gram7_run64 : Option (Grid 12) := box29694_9_gram7_run64Rows.map Grid.ofRows
private theorem box29694_9_gram7_run64_eq : (box29694_9_gram7_run32.bind (run row29694Orientation.signs 12 0x817487b2b7a27162b7528132b891b2919281b2615261a231)) = box29694_9_gram7_run64 := by decide +kernel

private theorem box29694_9_gram7_run : box29694_9_gram3_right.bind (run row29694Orientation.signs 76 0x817487b2b7a27162b7528132b891b2919281b2615261a231b821872183212130321032ba83b9817491a3b7638763a1b2b3a27162a13292b1a231b821b7218621b32163212130321032ba83b973a58174a9b38763a1b2b3a27162a1328132a231b821b321632153212130321032ba83b973a57352a132b2615261a231b821b32153212130321032baa1b2b261b321213032bab321b261b165) = box29694_9_gram7_run64 :=
  run_from_eq row29694Orientation.signs 32 44 0x817487b2b7a27162b7528132b891b2919281b2615261a231b821872183212130321032ba83b9817491a3b7638763a1b2b3a27162a13292b1a231b821b7218621b32163212130321032ba83b973a58174a9b38763a1b2b3a27162a1328132a231b821b321632153212130321032ba83b973a57352a132b2615261a231b821b32153212130321032baa1b2b261b321213032bab321b261b165 box29694_9_gram7_run0_eq (run_from_eq row29694Orientation.signs 32 12 0x817487b2b7a27162b7528132b891b2919281b2615261a231b821872183212130321032ba83b9817491a3b7638763a1b2b3a27162a13292b1a231b821b7218621b32163212130321032ba83b973a58174a9b38763a1b2b3a2 box29694_9_gram7_run32_eq (box29694_9_gram7_run64_eq))

def box29694_9_gram7 : Tree 12 := .close 76 0x817487b2b7a27162b7528132b891b2919281b2615261a231b821872183212130321032ba83b9817491a3b7638763a1b2b3a27162a13292b1a231b821b7218621b32163212130321032ba83b973a58174a9b38763a1b2b3a27162a1328132a231b821b321632153212130321032ba83b973a57352a132b2615261a231b821b32153212130321032baa1b2b261b321213032bab321b261b165
private theorem box29694_9_gram7_checked : box29694_9_gram7.checkToFrom row29694Orientation.signs (fun _ => false) box29694_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box29694_9_gram7_run (by decide +kernel)

def box29694_9_gram3 : Tree 12 := .split 1 0x3210 1 6 (60312792395274) box29694_9_gram4 box29694_9_gram7
private theorem box29694_9_gram3_checked : box29694_9_gram3.checkToFrom row29694Orientation.signs (fun _ => false) box29694_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box29694_9_gram3_run box29694_9_gram3_left_eq box29694_9_gram3_right_eq box29694_9_gram4_checked box29694_9_gram7_checked

private def box29694_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_9_gram2_right.bind (run row29694Orientation.signs 4 0x63b963b5b3a23210))).map Grid.toRows)
private def box29694_9_gram8_run0 : Option (Grid 12) := box29694_9_gram8_run0Rows.map Grid.ofRows
private theorem box29694_9_gram8_run0_eq : (box29694_9_gram2_right.bind (run row29694Orientation.signs 4 0x63b963b5b3a23210)) = box29694_9_gram8_run0 := by decide +kernel

private theorem box29694_9_gram8_run : box29694_9_gram2_right.bind (run row29694Orientation.signs 4 0x63b963b5b3a23210) = box29694_9_gram8_run0 :=
  box29694_9_gram8_run0_eq

def box29694_9_gram8 : Tree 12 := .close 4 0x63b963b5b3a23210
private theorem box29694_9_gram8_checked : box29694_9_gram8.checkToFrom row29694Orientation.signs (fun _ => false) box29694_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box29694_9_gram8_run (by decide +kernel)

def box29694_9_gram2 : Tree 12 := .split 2 0x81646351 1 2 (61567976695786) box29694_9_gram3 box29694_9_gram8
private theorem box29694_9_gram2_checked : box29694_9_gram2.checkToFrom row29694Orientation.signs (fun _ => false) box29694_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box29694_9_gram2_run box29694_9_gram2_left_eq box29694_9_gram2_right_eq box29694_9_gram3_checked box29694_9_gram8_checked

private def box29694_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_9_gram1_right.bind (run row29694Orientation.signs 32 0x70327031732171302130321073ba32baa275a5b271627062b7527352b26152616031b321632121306320321032bab261b3212130321032bab165b762b261b321213032ba61b5b165b261b32161b5b165b26161b5b16561b5b165))).map Grid.toRows)
private def box29694_9_gram9_run0 : Option (Grid 12) := box29694_9_gram9_run0Rows.map Grid.ofRows
private theorem box29694_9_gram9_run0_eq : (box29694_9_gram1_right.bind (run row29694Orientation.signs 32 0x70327031732171302130321073ba32baa275a5b271627062b7527352b26152616031b321632121306320321032bab261b3212130321032bab165b762b261b321213032ba61b5b165b261b32161b5b165b26161b5b16561b5b165)) = box29694_9_gram9_run0 := by decide +kernel

private def box29694_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_9_gram9_run0.bind (run row29694Orientation.signs 13 0x70327031732171302130321073ba32baa275a5b271627062b752))).map Grid.toRows)
private def box29694_9_gram9_run32 : Option (Grid 12) := box29694_9_gram9_run32Rows.map Grid.ofRows
private theorem box29694_9_gram9_run32_eq : (box29694_9_gram9_run0.bind (run row29694Orientation.signs 13 0x70327031732171302130321073ba32baa275a5b271627062b752)) = box29694_9_gram9_run32 := by decide +kernel

private theorem box29694_9_gram9_run : box29694_9_gram1_right.bind (run row29694Orientation.signs 45 0x70327031732171302130321073ba32baa275a5b271627062b7527352b26152616031b321632121306320321032bab261b3212130321032bab165b762b261b321213032ba61b5b165b261b32161b5b165b26161b5b16561b5b165) = box29694_9_gram9_run32 :=
  run_from_eq row29694Orientation.signs 32 13 0x70327031732171302130321073ba32baa275a5b271627062b7527352b26152616031b321632121306320321032bab261b3212130321032bab165b762b261b321213032ba61b5b165b261b32161b5b165b26161b5b16561b5b165 box29694_9_gram9_run0_eq (box29694_9_gram9_run32_eq)

def box29694_9_gram9 : Tree 12 := .close 45 0x70327031732171302130321073ba32baa275a5b271627062b7527352b26152616031b321632121306320321032bab261b3212130321032bab165b762b261b321213032ba61b5b165b261b32161b5b165b26161b5b16561b5b165
private theorem box29694_9_gram9_checked : box29694_9_gram9.checkToFrom row29694Orientation.signs (fun _ => false) box29694_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box29694_9_gram9_run (by decide +kernel)

def box29694_9_gram1 : Tree 12 := .split 1 0x3210 1 6 (90749212836947) box29694_9_gram2 box29694_9_gram9
private theorem box29694_9_gram1_checked : box29694_9_gram1.checkToFrom row29694Orientation.signs (fun _ => false) box29694_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box29694_9_gram1_run box29694_9_gram1_left_eq box29694_9_gram1_right_eq box29694_9_gram2_checked box29694_9_gram9_checked

private def box29694_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_9_gram0_right.bind (run row29694Orientation.signs 6 0x31a2a132a2312130a1203210))).map Grid.toRows)
private def box29694_9_gram10_run0 : Option (Grid 12) := box29694_9_gram10_run0Rows.map Grid.ofRows
private theorem box29694_9_gram10_run0_eq : (box29694_9_gram0_right.bind (run row29694Orientation.signs 6 0x31a2a132a2312130a1203210)) = box29694_9_gram10_run0 := by decide +kernel

private theorem box29694_9_gram10_run : box29694_9_gram0_right.bind (run row29694Orientation.signs 6 0x31a2a132a2312130a1203210) = box29694_9_gram10_run0 :=
  box29694_9_gram10_run0_eq

def box29694_9_gram10 : Tree 12 := .close 6 0x31a2a132a2312130a1203210
private theorem box29694_9_gram10_checked : box29694_9_gram10.checkToFrom row29694Orientation.signs (fun _ => false) box29694_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box29694_9_gram10_run (by decide +kernel)

def box29694_9_gram0 : Tree 12 := .split 6 0x2130321061b5b1658194a153 1 2 (93259581437970) box29694_9_gram1 box29694_9_gram10
private theorem box29694_9_gram0_checked : box29694_9_gram0.checkToFrom row29694Orientation.signs (fun _ => false) box29694_9_start = true :=
  Tree.checkToFrom_split_eq box29694_9_gram0_run box29694_9_gram0_left_eq box29694_9_gram0_right_eq box29694_9_gram1_checked box29694_9_gram10_checked

def box29694_9 : CoherenceTree 12 := .box box29694_9_gram0

theorem box29694_9_checked : box29694_9.withAngles row29694Pattern row29694Orientation.signs row29694Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29694Pattern) (s := row29694Orientation.signs) (cuts := row29694Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box29694_9_gram0)
    box29694_9_start_eq box29694_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
