module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35051 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35051_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35051Pattern row35051Cuts (197656654458315, 198086519524310)))).map Grid.toRows)
private def box35051_8_start : Option (Grid 11) := box35051_8_startRows.map Grid.ofRows
private theorem box35051_8_start_eq : (some (angleStart row35051Pattern row35051Cuts (197656654458315, 198086519524310))) = box35051_8_start := by decide +kernel

private def box35051_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_start.bind (run row35051Orientation.signs 8 0x32102130321021303210213032102130a398918495636153))).map Grid.toRows)
private def box35051_8_gram0_run0 : Option (Grid 11) := box35051_8_gram0_run0Rows.map Grid.ofRows
private theorem box35051_8_gram0_run0_eq : (box35051_8_start.bind (run row35051Orientation.signs 8 0x32102130321021303210213032102130a398918495636153)) = box35051_8_gram0_run0 := by decide +kernel

private def box35051_8_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram0_run0.bind (run row35051Orientation.signs 4 0x3210213032102130))).map Grid.toRows)
private def box35051_8_gram0_run8 : Option (Grid 11) := box35051_8_gram0_run8Rows.map Grid.ofRows
private theorem box35051_8_gram0_run8_eq : (box35051_8_gram0_run0.bind (run row35051Orientation.signs 4 0x3210213032102130)) = box35051_8_gram0_run8 := by decide +kernel

private theorem box35051_8_gram0_run : box35051_8_start.bind (run row35051Orientation.signs 12 0x32102130321021303210213032102130a398918495636153) = box35051_8_gram0_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x32102130321021303210213032102130a398918495636153 box35051_8_gram0_run0_eq (box35051_8_gram0_run8_eq)

private def box35051_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram0_run8 0 0 5 9 (-100548886175954) false).map Grid.toRows)
private def box35051_8_gram0_left : Option (Grid 11) := box35051_8_gram0_leftRows.map Grid.ofRows
private theorem box35051_8_gram0_left_eq : splitChild? row35051Orientation.signs box35051_8_gram0_run8 0 0 5 9 (-100548886175954) false = box35051_8_gram0_left := by decide +kernel

private def box35051_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram0_run8 0 0 5 9 (-100548886175954) true).map Grid.toRows)
private def box35051_8_gram0_right : Option (Grid 11) := box35051_8_gram0_rightRows.map Grid.ofRows
private theorem box35051_8_gram0_right_eq : splitChild? row35051Orientation.signs box35051_8_gram0_run8 0 0 5 9 (-100548886175954) true = box35051_8_gram0_right := by decide +kernel

private def box35051_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram0_left.bind (run row35051Orientation.signs 2 0x52635296))).map Grid.toRows)
private def box35051_8_gram1_run0 : Option (Grid 11) := box35051_8_gram1_run0Rows.map Grid.ofRows
private theorem box35051_8_gram1_run0_eq : (box35051_8_gram0_left.bind (run row35051Orientation.signs 2 0x52635296)) = box35051_8_gram1_run0 := by decide +kernel

private theorem box35051_8_gram1_run : box35051_8_gram0_left.bind (run row35051Orientation.signs 2 0x52635296) = box35051_8_gram1_run0 :=
  box35051_8_gram1_run0_eq

private def box35051_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram1_run0 0 0 1 9 (91077776514132) false).map Grid.toRows)
private def box35051_8_gram1_left : Option (Grid 11) := box35051_8_gram1_leftRows.map Grid.ofRows
private theorem box35051_8_gram1_left_eq : splitChild? row35051Orientation.signs box35051_8_gram1_run0 0 0 1 9 (91077776514132) false = box35051_8_gram1_left := by decide +kernel

private def box35051_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram1_run0 0 0 1 9 (91077776514132) true).map Grid.toRows)
private def box35051_8_gram1_right : Option (Grid 11) := box35051_8_gram1_rightRows.map Grid.ofRows
private theorem box35051_8_gram1_right_eq : splitChild? row35051Orientation.signs box35051_8_gram1_run0 0 0 1 9 (91077776514132) true = box35051_8_gram1_right := by decide +kernel

private theorem box35051_8_gram2_run : box35051_8_gram1_left.bind (run row35051Orientation.signs 0 0x0) = box35051_8_gram1_left :=
  run_from_zero row35051Orientation.signs 0 box35051_8_gram1_left

private def box35051_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram1_left 0 0 5 9 (-149317702850132) false).map Grid.toRows)
private def box35051_8_gram2_left : Option (Grid 11) := box35051_8_gram2_leftRows.map Grid.ofRows
private theorem box35051_8_gram2_left_eq : splitChild? row35051Orientation.signs box35051_8_gram1_left 0 0 5 9 (-149317702850132) false = box35051_8_gram2_left := by decide +kernel

private def box35051_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram1_left 0 0 5 9 (-149317702850132) true).map Grid.toRows)
private def box35051_8_gram2_right : Option (Grid 11) := box35051_8_gram2_rightRows.map Grid.ofRows
private theorem box35051_8_gram2_right_eq : splitChild? row35051Orientation.signs box35051_8_gram1_left 0 0 5 9 (-149317702850132) true = box35051_8_gram2_right := by decide +kernel

private def box35051_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram2_left.bind (run row35051Orientation.signs 4 0xa398a983a398a965))).map Grid.toRows)
private def box35051_8_gram3_run0 : Option (Grid 11) := box35051_8_gram3_run0Rows.map Grid.ofRows
private theorem box35051_8_gram3_run0_eq : (box35051_8_gram2_left.bind (run row35051Orientation.signs 4 0xa398a983a398a965)) = box35051_8_gram3_run0 := by decide +kernel

private theorem box35051_8_gram3_run : box35051_8_gram2_left.bind (run row35051Orientation.signs 4 0xa398a983a398a965) = box35051_8_gram3_run0 :=
  box35051_8_gram3_run0_eq

private def box35051_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram3_run0 0 0 1 9 (60338278209253) false).map Grid.toRows)
private def box35051_8_gram3_left : Option (Grid 11) := box35051_8_gram3_leftRows.map Grid.ofRows
private theorem box35051_8_gram3_left_eq : splitChild? row35051Orientation.signs box35051_8_gram3_run0 0 0 1 9 (60338278209253) false = box35051_8_gram3_left := by decide +kernel

private def box35051_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram3_run0 0 0 1 9 (60338278209253) true).map Grid.toRows)
private def box35051_8_gram3_right : Option (Grid 11) := box35051_8_gram3_rightRows.map Grid.ofRows
private theorem box35051_8_gram3_right_eq : splitChild? row35051Orientation.signs box35051_8_gram3_run0 0 0 1 9 (60338278209253) true = box35051_8_gram3_right := by decide +kernel

private def box35051_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram3_left.bind (run row35051Orientation.signs 8 0x9083a263a653809180414031a398a19891848193a9838491a398918484938193a9834391))).map Grid.toRows)
private def box35051_8_gram4_run0 : Option (Grid 11) := box35051_8_gram4_run0Rows.map Grid.ofRows
private theorem box35051_8_gram4_run0_eq : (box35051_8_gram3_left.bind (run row35051Orientation.signs 8 0x9083a263a653809180414031a398a19891848193a9838491a398918484938193a9834391)) = box35051_8_gram4_run0 := by decide +kernel

private def box35051_8_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram4_run0.bind (run row35051Orientation.signs 8 0x9083a263a653809180414031a398a19891848193))).map Grid.toRows)
private def box35051_8_gram4_run8 : Option (Grid 11) := box35051_8_gram4_run8Rows.map Grid.ofRows
private theorem box35051_8_gram4_run8_eq : (box35051_8_gram4_run0.bind (run row35051Orientation.signs 8 0x9083a263a653809180414031a398a19891848193)) = box35051_8_gram4_run8 := by decide +kernel

private def box35051_8_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram4_run8.bind (run row35051Orientation.signs 2 0x9083a263))).map Grid.toRows)
private def box35051_8_gram4_run16 : Option (Grid 11) := box35051_8_gram4_run16Rows.map Grid.ofRows
private theorem box35051_8_gram4_run16_eq : (box35051_8_gram4_run8.bind (run row35051Orientation.signs 2 0x9083a263)) = box35051_8_gram4_run16 := by decide +kernel

private theorem box35051_8_gram4_run : box35051_8_gram3_left.bind (run row35051Orientation.signs 18 0x9083a263a653809180414031a398a19891848193a9838491a398918484938193a9834391) = box35051_8_gram4_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x9083a263a653809180414031a398a19891848193a9838491a398918484938193a9834391 box35051_8_gram4_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x9083a263a653809180414031a398a19891848193 box35051_8_gram4_run8_eq (box35051_8_gram4_run16_eq))

private def box35051_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram4_run16 0 0 5 9 (-173702111187221) false).map Grid.toRows)
private def box35051_8_gram4_left : Option (Grid 11) := box35051_8_gram4_leftRows.map Grid.ofRows
private theorem box35051_8_gram4_left_eq : splitChild? row35051Orientation.signs box35051_8_gram4_run16 0 0 5 9 (-173702111187221) false = box35051_8_gram4_left := by decide +kernel

private def box35051_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram4_run16 0 0 5 9 (-173702111187221) true).map Grid.toRows)
private def box35051_8_gram4_right : Option (Grid 11) := box35051_8_gram4_rightRows.map Grid.ofRows
private theorem box35051_8_gram4_right_eq : splitChild? row35051Orientation.signs box35051_8_gram4_run16 0 0 5 9 (-173702111187221) true = box35051_8_gram4_right := by decide +kernel

private def box35051_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram4_left.bind (run row35051Orientation.signs 8 0x4290928042809240824082a742a7a263a653a4538741a398a96571545491))).map Grid.toRows)
private def box35051_8_gram5_run0 : Option (Grid 11) := box35051_8_gram5_run0Rows.map Grid.ofRows
private theorem box35051_8_gram5_run0_eq : (box35051_8_gram4_left.bind (run row35051Orientation.signs 8 0x4290928042809240824082a742a7a263a653a4538741a398a96571545491)) = box35051_8_gram5_run0 := by decide +kernel

private def box35051_8_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram5_run0.bind (run row35051Orientation.signs 7 0x4290928042809240824082a742a7))).map Grid.toRows)
private def box35051_8_gram5_run8 : Option (Grid 11) := box35051_8_gram5_run8Rows.map Grid.ofRows
private theorem box35051_8_gram5_run8_eq : (box35051_8_gram5_run0.bind (run row35051Orientation.signs 7 0x4290928042809240824082a742a7)) = box35051_8_gram5_run8 := by decide +kernel

private theorem box35051_8_gram5_run : box35051_8_gram4_left.bind (run row35051Orientation.signs 15 0x4290928042809240824082a742a7a263a653a4538741a398a96571545491) = box35051_8_gram5_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x4290928042809240824082a742a7a263a653a4538741a398a96571545491 box35051_8_gram5_run0_eq (box35051_8_gram5_run8_eq)

def box35051_8_gram5 : Tree 11 := .close 15 0x4290928042809240824082a742a7a263a653a4538741a398a96571545491
private theorem box35051_8_gram5_checked : box35051_8_gram5.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box35051_8_gram5_run (by decide +kernel)

private theorem box35051_8_gram6_run : box35051_8_gram4_right.bind (run row35051Orientation.signs 0 0x0) = box35051_8_gram4_right :=
  run_from_zero row35051Orientation.signs 0 box35051_8_gram4_right

private def box35051_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram4_right 0 0 1 9 (46125252765629) false).map Grid.toRows)
private def box35051_8_gram6_left : Option (Grid 11) := box35051_8_gram6_leftRows.map Grid.ofRows
private theorem box35051_8_gram6_left_eq : splitChild? row35051Orientation.signs box35051_8_gram4_right 0 0 1 9 (46125252765629) false = box35051_8_gram6_left := by decide +kernel

private def box35051_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram4_right 0 0 1 9 (46125252765629) true).map Grid.toRows)
private def box35051_8_gram6_right : Option (Grid 11) := box35051_8_gram6_rightRows.map Grid.ofRows
private theorem box35051_8_gram6_right_eq : splitChild? row35051Orientation.signs box35051_8_gram4_right 0 0 1 9 (46125252765629) true = box35051_8_gram6_right := by decide +kernel

private def box35051_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram6_left.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031a4804280218082306420a398a19842a7869580946094918484938193a083645391434391a09180914031a980a48042808230a198859481949184849381938093a083914354914391a091809140919041))).map Grid.toRows)
private def box35051_8_gram7_run0 : Option (Grid 11) := box35051_8_gram7_run0Rows.map Grid.ofRows
private theorem box35051_8_gram7_run0_eq : (box35051_8_gram6_left.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031a4804280218082306420a398a19842a7869580946094918484938193a083645391434391a09180914031a980a48042808230a198859481949184849381938093a083914354914391a091809140919041)) = box35051_8_gram7_run0 := by decide +kernel

private def box35051_8_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram7_run0.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031a4804280218082306420a398a19842a7869580946094918484938193a083645391434391a09180914031a980a48042808230a198859481949184849381938093))).map Grid.toRows)
private def box35051_8_gram7_run8 : Option (Grid 11) := box35051_8_gram7_run8Rows.map Grid.ofRows
private theorem box35051_8_gram7_run8_eq : (box35051_8_gram7_run0.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031a4804280218082306420a398a19842a7869580946094918484938193a083645391434391a09180914031a980a48042808230a198859481949184849381938093)) = box35051_8_gram7_run8 := by decide +kernel

private def box35051_8_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram7_run8.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031a4804280218082306420a398a19842a7869580946094918484938193a083645391434391a09180914031a980a4804280))).map Grid.toRows)
private def box35051_8_gram7_run16 : Option (Grid 11) := box35051_8_gram7_run16Rows.map Grid.ofRows
private theorem box35051_8_gram7_run16_eq : (box35051_8_gram7_run8.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031a4804280218082306420a398a19842a7869580946094918484938193a083645391434391a09180914031a980a4804280)) = box35051_8_gram7_run16 := by decide +kernel

private def box35051_8_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram7_run16.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031a4804280218082306420a398a19842a7869580946094918484938193a0836453))).map Grid.toRows)
private def box35051_8_gram7_run24 : Option (Grid 11) := box35051_8_gram7_run24Rows.map Grid.ofRows
private theorem box35051_8_gram7_run24_eq : (box35051_8_gram7_run16.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031a4804280218082306420a398a19842a7869580946094918484938193a0836453)) = box35051_8_gram7_run24 := by decide +kernel

private def box35051_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram7_run24.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031a4804280218082306420a398a19842a7))).map Grid.toRows)
private def box35051_8_gram7_run32 : Option (Grid 11) := box35051_8_gram7_run32Rows.map Grid.ofRows
private theorem box35051_8_gram7_run32_eq : (box35051_8_gram7_run24.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031a4804280218082306420a398a19842a7)) = box35051_8_gram7_run32 := by decide +kernel

private def box35051_8_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram7_run32.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031))).map Grid.toRows)
private def box35051_8_gram7_run40 : Option (Grid 11) := box35051_8_gram7_run40Rows.map Grid.ofRows
private theorem box35051_8_gram7_run40_eq : (box35051_8_gram7_run32.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031)) = box35051_8_gram7_run40 := by decide +kernel

private def box35051_8_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram7_run40.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493))).map Grid.toRows)
private def box35051_8_gram7_run48 : Option (Grid 11) := box35051_8_gram7_run48Rows.map Grid.ofRows
private theorem box35051_8_gram7_run48_eq : (box35051_8_gram7_run40.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493)) = box35051_8_gram7_run48 := by decide +kernel

private def box35051_8_gram7_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram7_run48.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420))).map Grid.toRows)
private def box35051_8_gram7_run56 : Option (Grid 11) := box35051_8_gram7_run56Rows.map Grid.ofRows
private theorem box35051_8_gram7_run56_eq : (box35051_8_gram7_run48.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420)) = box35051_8_gram7_run56 := by decide +kernel

private def box35051_8_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram7_run56.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a263))).map Grid.toRows)
private def box35051_8_gram7_run64 : Option (Grid 11) := box35051_8_gram7_run64Rows.map Grid.ofRows
private theorem box35051_8_gram7_run64_eq : (box35051_8_gram7_run56.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a263)) = box35051_8_gram7_run64 := by decide +kernel

private def box35051_8_gram7_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram7_run64.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240))).map Grid.toRows)
private def box35051_8_gram7_run72 : Option (Grid 11) := box35051_8_gram7_run72Rows.map Grid.ofRows
private theorem box35051_8_gram7_run72_eq : (box35051_8_gram7_run64.bind (run row35051Orientation.signs 8 0xa4724281a2512190a480928082405240)) = box35051_8_gram7_run72 := by decide +kernel

private theorem box35051_8_gram7_run : box35051_8_gram6_left.bind (run row35051Orientation.signs 80 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031a4804280218082306420a398a19842a7869580946094918484938193a083645391434391a09180914031a980a48042808230a198859481949184849381938093a083914354914391a091809140919041) = box35051_8_gram7_run72 :=
  run_from_eq row35051Orientation.signs 8 72 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031a4804280218082306420a398a19842a7869580946094918484938193a083645391434391a09180914031a980a48042808230a198859481949184849381938093a083914354914391a091809140919041 box35051_8_gram7_run0_eq (run_from_eq row35051Orientation.signs 8 64 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031a4804280218082306420a398a19842a7869580946094918484938193a083645391434391a09180914031a980a48042808230a198859481949184849381938093 box35051_8_gram7_run8_eq (run_from_eq row35051Orientation.signs 8 56 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031a4804280218082306420a398a19842a7869580946094918484938193a083645391434391a09180914031a980a4804280 box35051_8_gram7_run16_eq (run_from_eq row35051Orientation.signs 8 48 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031a4804280218082306420a398a19842a7869580946094918484938193a0836453 box35051_8_gram7_run24_eq (run_from_eq row35051Orientation.signs 8 40 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031a4804280218082306420a398a19842a7 box35051_8_gram7_run32_eq (run_from_eq row35051Orientation.signs 8 32 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031 box35051_8_gram7_run40_eq (run_from_eq row35051Orientation.signs 8 24 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493 box35051_8_gram7_run48_eq (run_from_eq row35051Orientation.signs 8 16 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420 box35051_8_gram7_run56_eq (run_from_eq row35051Orientation.signs 8 8 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a263 box35051_8_gram7_run64_eq (box35051_8_gram7_run72_eq)))))))))

def box35051_8_gram7 : Tree 11 := .close 80 0xa4724281a2512190a480928082405240a09842a75496a1868694a274a983a2635263a65382615041a480428061406420321042a7a38686948094609482548493a083a263a65354914391a09180914031a4804280218082306420a398a19842a7869580946094918484938193a083645391434391a09180914031a980a48042808230a198859481949184849381938093a083914354914391a091809140919041
private theorem box35051_8_gram7_checked : box35051_8_gram7.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box35051_8_gram7_run (by decide +kernel)

private def box35051_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram6_right.bind (run row35051Orientation.signs 8 0x2180a6538261218082612180a38686918491809182618230869561958594819354919031))).map Grid.toRows)
private def box35051_8_gram8_run0 : Option (Grid 11) := box35051_8_gram8_run0Rows.map Grid.ofRows
private theorem box35051_8_gram8_run0_eq : (box35051_8_gram6_right.bind (run row35051Orientation.signs 8 0x2180a6538261218082612180a38686918491809182618230869561958594819354919031)) = box35051_8_gram8_run0 := by decide +kernel

private def box35051_8_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram8_run0.bind (run row35051Orientation.signs 8 0x2180a6538261218082612180a386869184918091))).map Grid.toRows)
private def box35051_8_gram8_run8 : Option (Grid 11) := box35051_8_gram8_run8Rows.map Grid.ofRows
private theorem box35051_8_gram8_run8_eq : (box35051_8_gram8_run0.bind (run row35051Orientation.signs 8 0x2180a6538261218082612180a386869184918091)) = box35051_8_gram8_run8 := by decide +kernel

private def box35051_8_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram8_run8.bind (run row35051Orientation.signs 2 0x2180a653))).map Grid.toRows)
private def box35051_8_gram8_run16 : Option (Grid 11) := box35051_8_gram8_run16Rows.map Grid.ofRows
private theorem box35051_8_gram8_run16_eq : (box35051_8_gram8_run8.bind (run row35051Orientation.signs 2 0x2180a653)) = box35051_8_gram8_run16 := by decide +kernel

private theorem box35051_8_gram8_run : box35051_8_gram6_right.bind (run row35051Orientation.signs 18 0x2180a6538261218082612180a38686918491809182618230869561958594819354919031) = box35051_8_gram8_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x2180a6538261218082612180a38686918491809182618230869561958594819354919031 box35051_8_gram8_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x2180a6538261218082612180a386869184918091 box35051_8_gram8_run8_eq (box35051_8_gram8_run16_eq))

private def box35051_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram8_run16 0 0 5 9 (-161509907018677) false).map Grid.toRows)
private def box35051_8_gram8_left : Option (Grid 11) := box35051_8_gram8_leftRows.map Grid.ofRows
private theorem box35051_8_gram8_left_eq : splitChild? row35051Orientation.signs box35051_8_gram8_run16 0 0 5 9 (-161509907018677) false = box35051_8_gram8_left := by decide +kernel

private def box35051_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram8_run16 0 0 5 9 (-161509907018677) true).map Grid.toRows)
private def box35051_8_gram8_right : Option (Grid 11) := box35051_8_gram8_rightRows.map Grid.ofRows
private theorem box35051_8_gram8_right_eq : splitChild? row35051Orientation.signs box35051_8_gram8_run16 0 0 5 9 (-161509907018677) true = box35051_8_gram8_right := by decide +kernel

private def box35051_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram8_left.bind (run row35051Orientation.signs 8 0x842042a7a453a253524042a7a486a386a6958695a965a2638591549150913210))).map Grid.toRows)
private def box35051_8_gram9_run0 : Option (Grid 11) := box35051_8_gram9_run0Rows.map Grid.ofRows
private theorem box35051_8_gram9_run0_eq : (box35051_8_gram8_left.bind (run row35051Orientation.signs 8 0x842042a7a453a253524042a7a486a386a6958695a965a2638591549150913210)) = box35051_8_gram9_run0 := by decide +kernel

private def box35051_8_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram9_run0.bind (run row35051Orientation.signs 8 0x842042a7a453a253524042a7a486a386))).map Grid.toRows)
private def box35051_8_gram9_run8 : Option (Grid 11) := box35051_8_gram9_run8Rows.map Grid.ofRows
private theorem box35051_8_gram9_run8_eq : (box35051_8_gram9_run0.bind (run row35051Orientation.signs 8 0x842042a7a453a253524042a7a486a386)) = box35051_8_gram9_run8 := by decide +kernel

private theorem box35051_8_gram9_run : box35051_8_gram8_left.bind (run row35051Orientation.signs 16 0x842042a7a453a253524042a7a486a386a6958695a965a2638591549150913210) = box35051_8_gram9_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x842042a7a453a253524042a7a486a386a6958695a965a2638591549150913210 box35051_8_gram9_run0_eq (box35051_8_gram9_run8_eq)

def box35051_8_gram9 : Tree 11 := .close 16 0x842042a7a453a253524042a7a486a386a6958695a965a2638591549150913210
private theorem box35051_8_gram9_checked : box35051_8_gram9.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box35051_8_gram9_run (by decide +kernel)

private def box35051_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram8_right.bind (run row35051Orientation.signs 8 0x92809240824042a7a263a653a4533210a3868691218061958261))).map Grid.toRows)
private def box35051_8_gram10_run0 : Option (Grid 11) := box35051_8_gram10_run0Rows.map Grid.ofRows
private theorem box35051_8_gram10_run0_eq : (box35051_8_gram8_right.bind (run row35051Orientation.signs 8 0x92809240824042a7a263a653a4533210a3868691218061958261)) = box35051_8_gram10_run0 := by decide +kernel

private def box35051_8_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram10_run0.bind (run row35051Orientation.signs 5 0x92809240824042a7a263))).map Grid.toRows)
private def box35051_8_gram10_run8 : Option (Grid 11) := box35051_8_gram10_run8Rows.map Grid.ofRows
private theorem box35051_8_gram10_run8_eq : (box35051_8_gram10_run0.bind (run row35051Orientation.signs 5 0x92809240824042a7a263)) = box35051_8_gram10_run8 := by decide +kernel

private theorem box35051_8_gram10_run : box35051_8_gram8_right.bind (run row35051Orientation.signs 13 0x92809240824042a7a263a653a4533210a3868691218061958261) = box35051_8_gram10_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x92809240824042a7a263a653a4533210a3868691218061958261 box35051_8_gram10_run0_eq (box35051_8_gram10_run8_eq)

def box35051_8_gram10 : Tree 11 := .close 13 0x92809240824042a7a263a653a4533210a3868691218061958261
private theorem box35051_8_gram10_checked : box35051_8_gram10.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box35051_8_gram10_run (by decide +kernel)

def box35051_8_gram8 : Tree 11 := .split 18 0x2180a6538261218082612180a38686918491809182618230869561958594819354919031 5 9 (-161509907018677) box35051_8_gram9 box35051_8_gram10
private theorem box35051_8_gram8_checked : box35051_8_gram8.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box35051_8_gram8_run box35051_8_gram8_left_eq box35051_8_gram8_right_eq box35051_8_gram9_checked box35051_8_gram10_checked

def box35051_8_gram6 : Tree 11 := .split 0 0x0 1 9 (46125252765629) box35051_8_gram7 box35051_8_gram8
private theorem box35051_8_gram6_checked : box35051_8_gram6.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box35051_8_gram6_run box35051_8_gram6_left_eq box35051_8_gram6_right_eq box35051_8_gram7_checked box35051_8_gram8_checked

def box35051_8_gram4 : Tree 11 := .split 18 0x9083a263a653809180414031a398a19891848193a9838491a398918484938193a9834391 5 9 (-173702111187221) box35051_8_gram5 box35051_8_gram6
private theorem box35051_8_gram4_checked : box35051_8_gram4.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box35051_8_gram4_run box35051_8_gram4_left_eq box35051_8_gram4_right_eq box35051_8_gram5_checked box35051_8_gram6_checked

private def box35051_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram3_right.bind (run row35051Orientation.signs 4 0x61958193a6539510))).map Grid.toRows)
private def box35051_8_gram11_run0 : Option (Grid 11) := box35051_8_gram11_run0Rows.map Grid.ofRows
private theorem box35051_8_gram11_run0_eq : (box35051_8_gram3_right.bind (run row35051Orientation.signs 4 0x61958193a6539510)) = box35051_8_gram11_run0 := by decide +kernel

private theorem box35051_8_gram11_run : box35051_8_gram3_right.bind (run row35051Orientation.signs 4 0x61958193a6539510) = box35051_8_gram11_run0 :=
  box35051_8_gram11_run0_eq

private def box35051_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram11_run0 0 0 1 9 (75708027361692) false).map Grid.toRows)
private def box35051_8_gram11_left : Option (Grid 11) := box35051_8_gram11_leftRows.map Grid.ofRows
private theorem box35051_8_gram11_left_eq : splitChild? row35051Orientation.signs box35051_8_gram11_run0 0 0 1 9 (75708027361692) false = box35051_8_gram11_left := by decide +kernel

private def box35051_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram11_run0 0 0 1 9 (75708027361692) true).map Grid.toRows)
private def box35051_8_gram11_right : Option (Grid 11) := box35051_8_gram11_rightRows.map Grid.ofRows
private theorem box35051_8_gram11_right_eq : splitChild? row35051Orientation.signs box35051_8_gram11_run0 0 0 1 9 (75708027361692) true = box35051_8_gram11_right := by decide +kernel

private def box35051_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram11_left.bind (run row35051Orientation.signs 8 0x92809240824042a7a263a653a453826140318230a38686915491439180919031))).map Grid.toRows)
private def box35051_8_gram12_run0 : Option (Grid 11) := box35051_8_gram12_run0Rows.map Grid.ofRows
private theorem box35051_8_gram12_run0_eq : (box35051_8_gram11_left.bind (run row35051Orientation.signs 8 0x92809240824042a7a263a653a453826140318230a38686915491439180919031)) = box35051_8_gram12_run0 := by decide +kernel

private def box35051_8_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram12_run0.bind (run row35051Orientation.signs 8 0x92809240824042a7a263a653a4538261))).map Grid.toRows)
private def box35051_8_gram12_run8 : Option (Grid 11) := box35051_8_gram12_run8Rows.map Grid.ofRows
private theorem box35051_8_gram12_run8_eq : (box35051_8_gram12_run0.bind (run row35051Orientation.signs 8 0x92809240824042a7a263a653a4538261)) = box35051_8_gram12_run8 := by decide +kernel

private theorem box35051_8_gram12_run : box35051_8_gram11_left.bind (run row35051Orientation.signs 16 0x92809240824042a7a263a653a453826140318230a38686915491439180919031) = box35051_8_gram12_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x92809240824042a7a263a653a453826140318230a38686915491439180919031 box35051_8_gram12_run0_eq (box35051_8_gram12_run8_eq)

def box35051_8_gram12 : Tree 11 := .close 16 0x92809240824042a7a263a653a453826140318230a38686915491439180919031
private theorem box35051_8_gram12_checked : box35051_8_gram12.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box35051_8_gram12_run (by decide +kernel)

private def box35051_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram11_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_8_gram13_run0 : Option (Grid 11) := box35051_8_gram13_run0Rows.map Grid.ofRows
private theorem box35051_8_gram13_run0_eq : (box35051_8_gram11_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_8_gram13_run0 := by decide +kernel

private theorem box35051_8_gram13_run : box35051_8_gram11_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_8_gram13_run0 :=
  box35051_8_gram13_run0_eq

def box35051_8_gram13 : Tree 11 := .close 1 0x9051
private theorem box35051_8_gram13_checked : box35051_8_gram13.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box35051_8_gram13_run (by decide +kernel)

def box35051_8_gram11 : Tree 11 := .split 4 0x61958193a6539510 1 9 (75708027361692) box35051_8_gram12 box35051_8_gram13
private theorem box35051_8_gram11_checked : box35051_8_gram11.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box35051_8_gram11_run box35051_8_gram11_left_eq box35051_8_gram11_right_eq box35051_8_gram12_checked box35051_8_gram13_checked

def box35051_8_gram3 : Tree 11 := .split 4 0xa398a983a398a965 1 9 (60338278209253) box35051_8_gram4 box35051_8_gram11
private theorem box35051_8_gram3_checked : box35051_8_gram3.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box35051_8_gram3_run box35051_8_gram3_left_eq box35051_8_gram3_right_eq box35051_8_gram4_checked box35051_8_gram11_checked

private theorem box35051_8_gram14_run : box35051_8_gram2_right.bind (run row35051Orientation.signs 0 0x0) = box35051_8_gram2_right :=
  run_from_zero row35051Orientation.signs 0 box35051_8_gram2_right

private def box35051_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram2_right 0 0 1 9 (60338278209253) false).map Grid.toRows)
private def box35051_8_gram14_left : Option (Grid 11) := box35051_8_gram14_leftRows.map Grid.ofRows
private theorem box35051_8_gram14_left_eq : splitChild? row35051Orientation.signs box35051_8_gram2_right 0 0 1 9 (60338278209253) false = box35051_8_gram14_left := by decide +kernel

private def box35051_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram2_right 0 0 1 9 (60338278209253) true).map Grid.toRows)
private def box35051_8_gram14_right : Option (Grid 11) := box35051_8_gram14_rightRows.map Grid.ofRows
private theorem box35051_8_gram14_right_eq : splitChild? row35051Orientation.signs box35051_8_gram2_right 0 0 1 9 (60338278209253) true = box35051_8_gram14_right := by decide +kernel

private def box35051_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram14_left.bind (run row35051Orientation.signs 8 0x80415041403185938193a083849154914391809185319031918481938491))).map Grid.toRows)
private def box35051_8_gram15_run0 : Option (Grid 11) := box35051_8_gram15_run0Rows.map Grid.ofRows
private theorem box35051_8_gram15_run0_eq : (box35051_8_gram14_left.bind (run row35051Orientation.signs 8 0x80415041403185938193a083849154914391809185319031918481938491)) = box35051_8_gram15_run0 := by decide +kernel

private def box35051_8_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram15_run0.bind (run row35051Orientation.signs 7 0x80415041403185938193a0838491))).map Grid.toRows)
private def box35051_8_gram15_run8 : Option (Grid 11) := box35051_8_gram15_run8Rows.map Grid.ofRows
private theorem box35051_8_gram15_run8_eq : (box35051_8_gram15_run0.bind (run row35051Orientation.signs 7 0x80415041403185938193a0838491)) = box35051_8_gram15_run8 := by decide +kernel

private theorem box35051_8_gram15_run : box35051_8_gram14_left.bind (run row35051Orientation.signs 15 0x80415041403185938193a083849154914391809185319031918481938491) = box35051_8_gram15_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x80415041403185938193a083849154914391809185319031918481938491 box35051_8_gram15_run0_eq (box35051_8_gram15_run8_eq)

private def box35051_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram15_run8 0 0 5 9 (-124933294513043) false).map Grid.toRows)
private def box35051_8_gram15_left : Option (Grid 11) := box35051_8_gram15_leftRows.map Grid.ofRows
private theorem box35051_8_gram15_left_eq : splitChild? row35051Orientation.signs box35051_8_gram15_run8 0 0 5 9 (-124933294513043) false = box35051_8_gram15_left := by decide +kernel

private def box35051_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram15_run8 0 0 5 9 (-124933294513043) true).map Grid.toRows)
private def box35051_8_gram15_right : Option (Grid 11) := box35051_8_gram15_rightRows.map Grid.ofRows
private theorem box35051_8_gram15_right_eq : splitChild? row35051Orientation.signs box35051_8_gram15_run8 0 0 5 9 (-124933294513043) true = box35051_8_gram15_right := by decide +kernel

private def box35051_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram15_left.bind (run row35051Orientation.signs 1 0x8593))).map Grid.toRows)
private def box35051_8_gram16_run0 : Option (Grid 11) := box35051_8_gram16_run0Rows.map Grid.ofRows
private theorem box35051_8_gram16_run0_eq : (box35051_8_gram15_left.bind (run row35051Orientation.signs 1 0x8593)) = box35051_8_gram16_run0 := by decide +kernel

private theorem box35051_8_gram16_run : box35051_8_gram15_left.bind (run row35051Orientation.signs 1 0x8593) = box35051_8_gram16_run0 :=
  box35051_8_gram16_run0_eq

private def box35051_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram16_run0 0 0 1 9 (46125252765629) false).map Grid.toRows)
private def box35051_8_gram16_left : Option (Grid 11) := box35051_8_gram16_leftRows.map Grid.ofRows
private theorem box35051_8_gram16_left_eq : splitChild? row35051Orientation.signs box35051_8_gram16_run0 0 0 1 9 (46125252765629) false = box35051_8_gram16_left := by decide +kernel

private def box35051_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram16_run0 0 0 1 9 (46125252765629) true).map Grid.toRows)
private def box35051_8_gram16_right : Option (Grid 11) := box35051_8_gram16_rightRows.map Grid.ofRows
private theorem box35051_8_gram16_right_eq : splitChild? row35051Orientation.signs box35051_8_gram16_run0 0 0 1 9 (46125252765629) true = box35051_8_gram16_right := by decide +kernel

private def box35051_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram16_left.bind (run row35051Orientation.signs 8 0x42a7a263a48042503250a386a6958695a095a98585915491809150919041))).map Grid.toRows)
private def box35051_8_gram17_run0 : Option (Grid 11) := box35051_8_gram17_run0Rows.map Grid.ofRows
private theorem box35051_8_gram17_run0_eq : (box35051_8_gram16_left.bind (run row35051Orientation.signs 8 0x42a7a263a48042503250a386a6958695a095a98585915491809150919041)) = box35051_8_gram17_run0 := by decide +kernel

private def box35051_8_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram17_run0.bind (run row35051Orientation.signs 7 0x42a7a263a48042503250a386a695))).map Grid.toRows)
private def box35051_8_gram17_run8 : Option (Grid 11) := box35051_8_gram17_run8Rows.map Grid.ofRows
private theorem box35051_8_gram17_run8_eq : (box35051_8_gram17_run0.bind (run row35051Orientation.signs 7 0x42a7a263a48042503250a386a695)) = box35051_8_gram17_run8 := by decide +kernel

private theorem box35051_8_gram17_run : box35051_8_gram16_left.bind (run row35051Orientation.signs 15 0x42a7a263a48042503250a386a6958695a095a98585915491809150919041) = box35051_8_gram17_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x42a7a263a48042503250a386a6958695a095a98585915491809150919041 box35051_8_gram17_run0_eq (box35051_8_gram17_run8_eq)

def box35051_8_gram17 : Tree 11 := .close 15 0x42a7a263a48042503250a386a6958695a095a98585915491809150919041
private theorem box35051_8_gram17_checked : box35051_8_gram17.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box35051_8_gram17_run (by decide +kernel)

private def box35051_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram16_right.bind (run row35051Orientation.signs 3 0x819354919031))).map Grid.toRows)
private def box35051_8_gram18_run0 : Option (Grid 11) := box35051_8_gram18_run0Rows.map Grid.ofRows
private theorem box35051_8_gram18_run0_eq : (box35051_8_gram16_right.bind (run row35051Orientation.signs 3 0x819354919031)) = box35051_8_gram18_run0 := by decide +kernel

private theorem box35051_8_gram18_run : box35051_8_gram16_right.bind (run row35051Orientation.signs 3 0x819354919031) = box35051_8_gram18_run0 :=
  box35051_8_gram18_run0_eq

private def box35051_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram18_run0 0 0 5 9 (-137125498681588) false).map Grid.toRows)
private def box35051_8_gram18_left : Option (Grid 11) := box35051_8_gram18_leftRows.map Grid.ofRows
private theorem box35051_8_gram18_left_eq : splitChild? row35051Orientation.signs box35051_8_gram18_run0 0 0 5 9 (-137125498681588) false = box35051_8_gram18_left := by decide +kernel

private def box35051_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram18_run0 0 0 5 9 (-137125498681588) true).map Grid.toRows)
private def box35051_8_gram18_right : Option (Grid 11) := box35051_8_gram18_rightRows.map Grid.ofRows
private theorem box35051_8_gram18_right_eq : splitChild? row35051Orientation.signs box35051_8_gram18_run0 0 0 5 9 (-137125498681588) true = box35051_8_gram18_right := by decide +kernel

private def box35051_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram18_left.bind (run row35051Orientation.signs 4 0xa653a386a6958695))).map Grid.toRows)
private def box35051_8_gram19_run0 : Option (Grid 11) := box35051_8_gram19_run0Rows.map Grid.ofRows
private theorem box35051_8_gram19_run0_eq : (box35051_8_gram18_left.bind (run row35051Orientation.signs 4 0xa653a386a6958695)) = box35051_8_gram19_run0 := by decide +kernel

private theorem box35051_8_gram19_run : box35051_8_gram18_left.bind (run row35051Orientation.signs 4 0xa653a386a6958695) = box35051_8_gram19_run0 :=
  box35051_8_gram19_run0_eq

private def box35051_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram19_run0 0 0 1 9 (53231765487441) false).map Grid.toRows)
private def box35051_8_gram19_left : Option (Grid 11) := box35051_8_gram19_leftRows.map Grid.ofRows
private theorem box35051_8_gram19_left_eq : splitChild? row35051Orientation.signs box35051_8_gram19_run0 0 0 1 9 (53231765487441) false = box35051_8_gram19_left := by decide +kernel

private def box35051_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram19_run0 0 0 1 9 (53231765487441) true).map Grid.toRows)
private def box35051_8_gram19_right : Option (Grid 11) := box35051_8_gram19_rightRows.map Grid.ofRows
private theorem box35051_8_gram19_right_eq : splitChild? row35051Orientation.signs box35051_8_gram19_run0 0 0 1 9 (53231765487441) true = box35051_8_gram19_right := by decide +kernel

private def box35051_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram19_left.bind (run row35051Orientation.signs 8 0x50425491509142805240823042a7a485508485935493a2635263a6538491549153914391809150914091))).map Grid.toRows)
private def box35051_8_gram20_run0 : Option (Grid 11) := box35051_8_gram20_run0Rows.map Grid.ofRows
private theorem box35051_8_gram20_run0_eq : (box35051_8_gram19_left.bind (run row35051Orientation.signs 8 0x50425491509142805240823042a7a485508485935493a2635263a6538491549153914391809150914091)) = box35051_8_gram20_run0 := by decide +kernel

private def box35051_8_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram20_run0.bind (run row35051Orientation.signs 8 0x50425491509142805240823042a7a485508485935493a2635263))).map Grid.toRows)
private def box35051_8_gram20_run8 : Option (Grid 11) := box35051_8_gram20_run8Rows.map Grid.ofRows
private theorem box35051_8_gram20_run8_eq : (box35051_8_gram20_run0.bind (run row35051Orientation.signs 8 0x50425491509142805240823042a7a485508485935493a2635263)) = box35051_8_gram20_run8 := by decide +kernel

private def box35051_8_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram20_run8.bind (run row35051Orientation.signs 5 0x50425491509142805240))).map Grid.toRows)
private def box35051_8_gram20_run16 : Option (Grid 11) := box35051_8_gram20_run16Rows.map Grid.ofRows
private theorem box35051_8_gram20_run16_eq : (box35051_8_gram20_run8.bind (run row35051Orientation.signs 5 0x50425491509142805240)) = box35051_8_gram20_run16 := by decide +kernel

private theorem box35051_8_gram20_run : box35051_8_gram19_left.bind (run row35051Orientation.signs 21 0x50425491509142805240823042a7a485508485935493a2635263a6538491549153914391809150914091) = box35051_8_gram20_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0x50425491509142805240823042a7a485508485935493a2635263a6538491549153914391809150914091 box35051_8_gram20_run0_eq (run_from_eq row35051Orientation.signs 8 5 0x50425491509142805240823042a7a485508485935493a2635263 box35051_8_gram20_run8_eq (box35051_8_gram20_run16_eq))

def box35051_8_gram20 : Tree 11 := .close 21 0x50425491509142805240823042a7a485508485935493a2635263a6538491549153914391809150914091
private theorem box35051_8_gram20_checked : box35051_8_gram20.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box35051_8_gram20_run (by decide +kernel)

private def box35051_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram19_right.bind (run row35051Orientation.signs 8 0xa0747092a0829742924121909280824042a7a263a653a4804280a3868691849180918261a05140318230a18661958193a0834391809150919031))).map Grid.toRows)
private def box35051_8_gram21_run0 : Option (Grid 11) := box35051_8_gram21_run0Rows.map Grid.ofRows
private theorem box35051_8_gram21_run0_eq : (box35051_8_gram19_right.bind (run row35051Orientation.signs 8 0xa0747092a0829742924121909280824042a7a263a653a4804280a3868691849180918261a05140318230a18661958193a0834391809150919031)) = box35051_8_gram21_run0 := by decide +kernel

private def box35051_8_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram21_run0.bind (run row35051Orientation.signs 8 0xa0747092a0829742924121909280824042a7a263a653a4804280a3868691849180918261a05140318230))).map Grid.toRows)
private def box35051_8_gram21_run8 : Option (Grid 11) := box35051_8_gram21_run8Rows.map Grid.ofRows
private theorem box35051_8_gram21_run8_eq : (box35051_8_gram21_run0.bind (run row35051Orientation.signs 8 0xa0747092a0829742924121909280824042a7a263a653a4804280a3868691849180918261a05140318230)) = box35051_8_gram21_run8 := by decide +kernel

private def box35051_8_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram21_run8.bind (run row35051Orientation.signs 8 0xa0747092a0829742924121909280824042a7a263a653a4804280))).map Grid.toRows)
private def box35051_8_gram21_run16 : Option (Grid 11) := box35051_8_gram21_run16Rows.map Grid.ofRows
private theorem box35051_8_gram21_run16_eq : (box35051_8_gram21_run8.bind (run row35051Orientation.signs 8 0xa0747092a0829742924121909280824042a7a263a653a4804280)) = box35051_8_gram21_run16 := by decide +kernel

private def box35051_8_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram21_run16.bind (run row35051Orientation.signs 5 0xa0747092a08297429241))).map Grid.toRows)
private def box35051_8_gram21_run24 : Option (Grid 11) := box35051_8_gram21_run24Rows.map Grid.ofRows
private theorem box35051_8_gram21_run24_eq : (box35051_8_gram21_run16.bind (run row35051Orientation.signs 5 0xa0747092a08297429241)) = box35051_8_gram21_run24 := by decide +kernel

private theorem box35051_8_gram21_run : box35051_8_gram19_right.bind (run row35051Orientation.signs 29 0xa0747092a0829742924121909280824042a7a263a653a4804280a3868691849180918261a05140318230a18661958193a0834391809150919031) = box35051_8_gram21_run24 :=
  run_from_eq row35051Orientation.signs 8 21 0xa0747092a0829742924121909280824042a7a263a653a4804280a3868691849180918261a05140318230a18661958193a0834391809150919031 box35051_8_gram21_run0_eq (run_from_eq row35051Orientation.signs 8 13 0xa0747092a0829742924121909280824042a7a263a653a4804280a3868691849180918261a05140318230 box35051_8_gram21_run8_eq (run_from_eq row35051Orientation.signs 8 5 0xa0747092a0829742924121909280824042a7a263a653a4804280 box35051_8_gram21_run16_eq (box35051_8_gram21_run24_eq)))

def box35051_8_gram21 : Tree 11 := .close 29 0xa0747092a0829742924121909280824042a7a263a653a4804280a3868691849180918261a05140318230a18661958193a0834391809150919031
private theorem box35051_8_gram21_checked : box35051_8_gram21.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box35051_8_gram21_run (by decide +kernel)

def box35051_8_gram19 : Tree 11 := .split 4 0xa653a386a6958695 1 9 (53231765487441) box35051_8_gram20 box35051_8_gram21
private theorem box35051_8_gram19_checked : box35051_8_gram19.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box35051_8_gram19_run box35051_8_gram19_left_eq box35051_8_gram19_right_eq box35051_8_gram20_checked box35051_8_gram21_checked

private def box35051_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram18_right.bind (run row35051Orientation.signs 8 0x32a5a2745263a4535491549042503250a386a69586956395a9855263859153915091))).map Grid.toRows)
private def box35051_8_gram22_run0 : Option (Grid 11) := box35051_8_gram22_run0Rows.map Grid.ofRows
private theorem box35051_8_gram22_run0_eq : (box35051_8_gram18_right.bind (run row35051Orientation.signs 8 0x32a5a2745263a4535491549042503250a386a69586956395a9855263859153915091)) = box35051_8_gram22_run0 := by decide +kernel

private def box35051_8_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram22_run0.bind (run row35051Orientation.signs 8 0x32a5a2745263a4535491549042503250a386))).map Grid.toRows)
private def box35051_8_gram22_run8 : Option (Grid 11) := box35051_8_gram22_run8Rows.map Grid.ofRows
private theorem box35051_8_gram22_run8_eq : (box35051_8_gram22_run0.bind (run row35051Orientation.signs 8 0x32a5a2745263a4535491549042503250a386)) = box35051_8_gram22_run8 := by decide +kernel

private def box35051_8_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram22_run8.bind (run row35051Orientation.signs 1 0x32a5))).map Grid.toRows)
private def box35051_8_gram22_run16 : Option (Grid 11) := box35051_8_gram22_run16Rows.map Grid.ofRows
private theorem box35051_8_gram22_run16_eq : (box35051_8_gram22_run8.bind (run row35051Orientation.signs 1 0x32a5)) = box35051_8_gram22_run16 := by decide +kernel

private theorem box35051_8_gram22_run : box35051_8_gram18_right.bind (run row35051Orientation.signs 17 0x32a5a2745263a4535491549042503250a386a69586956395a9855263859153915091) = box35051_8_gram22_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x32a5a2745263a4535491549042503250a386a69586956395a9855263859153915091 box35051_8_gram22_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x32a5a2745263a4535491549042503250a386 box35051_8_gram22_run8_eq (box35051_8_gram22_run16_eq))

def box35051_8_gram22 : Tree 11 := .close 17 0x32a5a2745263a4535491549042503250a386a69586956395a9855263859153915091
private theorem box35051_8_gram22_checked : box35051_8_gram22.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box35051_8_gram22_run (by decide +kernel)

def box35051_8_gram18 : Tree 11 := .split 3 0x819354919031 5 9 (-137125498681588) box35051_8_gram19 box35051_8_gram22
private theorem box35051_8_gram18_checked : box35051_8_gram18.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box35051_8_gram18_run box35051_8_gram18_left_eq box35051_8_gram18_right_eq box35051_8_gram19_checked box35051_8_gram22_checked

def box35051_8_gram16 : Tree 11 := .split 1 0x8593 1 9 (46125252765629) box35051_8_gram17 box35051_8_gram18
private theorem box35051_8_gram16_checked : box35051_8_gram16.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box35051_8_gram16_run box35051_8_gram16_left_eq box35051_8_gram16_right_eq box35051_8_gram17_checked box35051_8_gram18_checked

private def box35051_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram15_right.bind (run row35051Orientation.signs 8 0x542042a75296a26350415490a48092503250a398a695a095a9855263859153915091))).map Grid.toRows)
private def box35051_8_gram23_run0 : Option (Grid 11) := box35051_8_gram23_run0Rows.map Grid.ofRows
private theorem box35051_8_gram23_run0_eq : (box35051_8_gram15_right.bind (run row35051Orientation.signs 8 0x542042a75296a26350415490a48092503250a398a695a095a9855263859153915091)) = box35051_8_gram23_run0 := by decide +kernel

private def box35051_8_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram23_run0.bind (run row35051Orientation.signs 8 0x542042a75296a26350415490a48092503250))).map Grid.toRows)
private def box35051_8_gram23_run8 : Option (Grid 11) := box35051_8_gram23_run8Rows.map Grid.ofRows
private theorem box35051_8_gram23_run8_eq : (box35051_8_gram23_run0.bind (run row35051Orientation.signs 8 0x542042a75296a26350415490a48092503250)) = box35051_8_gram23_run8 := by decide +kernel

private def box35051_8_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram23_run8.bind (run row35051Orientation.signs 1 0x5420))).map Grid.toRows)
private def box35051_8_gram23_run16 : Option (Grid 11) := box35051_8_gram23_run16Rows.map Grid.ofRows
private theorem box35051_8_gram23_run16_eq : (box35051_8_gram23_run8.bind (run row35051Orientation.signs 1 0x5420)) = box35051_8_gram23_run16 := by decide +kernel

private theorem box35051_8_gram23_run : box35051_8_gram15_right.bind (run row35051Orientation.signs 17 0x542042a75296a26350415490a48092503250a398a695a095a9855263859153915091) = box35051_8_gram23_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x542042a75296a26350415490a48092503250a398a695a095a9855263859153915091 box35051_8_gram23_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x542042a75296a26350415490a48092503250 box35051_8_gram23_run8_eq (box35051_8_gram23_run16_eq))

def box35051_8_gram23 : Tree 11 := .close 17 0x542042a75296a26350415490a48092503250a398a695a095a9855263859153915091
private theorem box35051_8_gram23_checked : box35051_8_gram23.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box35051_8_gram23_run (by decide +kernel)

def box35051_8_gram15 : Tree 11 := .split 15 0x80415041403185938193a083849154914391809185319031918481938491 5 9 (-124933294513043) box35051_8_gram16 box35051_8_gram23
private theorem box35051_8_gram15_checked : box35051_8_gram15.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box35051_8_gram15_run box35051_8_gram15_left_eq box35051_8_gram15_right_eq box35051_8_gram16_checked box35051_8_gram23_checked

private def box35051_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram14_right.bind (run row35051Orientation.signs 2 0x85318193))).map Grid.toRows)
private def box35051_8_gram24_run0 : Option (Grid 11) := box35051_8_gram24_run0Rows.map Grid.ofRows
private theorem box35051_8_gram24_run0_eq : (box35051_8_gram14_right.bind (run row35051Orientation.signs 2 0x85318193)) = box35051_8_gram24_run0 := by decide +kernel

private theorem box35051_8_gram24_run : box35051_8_gram14_right.bind (run row35051Orientation.signs 2 0x85318193) = box35051_8_gram24_run0 :=
  box35051_8_gram24_run0_eq

private def box35051_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram24_run0 0 0 5 9 (-124933294513043) false).map Grid.toRows)
private def box35051_8_gram24_left : Option (Grid 11) := box35051_8_gram24_leftRows.map Grid.ofRows
private theorem box35051_8_gram24_left_eq : splitChild? row35051Orientation.signs box35051_8_gram24_run0 0 0 5 9 (-124933294513043) false = box35051_8_gram24_left := by decide +kernel

private def box35051_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram24_run0 0 0 5 9 (-124933294513043) true).map Grid.toRows)
private def box35051_8_gram24_right : Option (Grid 11) := box35051_8_gram24_rightRows.map Grid.ofRows
private theorem box35051_8_gram24_right_eq : splitChild? row35051Orientation.signs box35051_8_gram24_run0 0 0 5 9 (-124933294513043) true = box35051_8_gram24_right := by decide +kernel

private def box35051_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram24_left.bind (run row35051Orientation.signs 3 0xa69586958593))).map Grid.toRows)
private def box35051_8_gram25_run0 : Option (Grid 11) := box35051_8_gram25_run0Rows.map Grid.ofRows
private theorem box35051_8_gram25_run0_eq : (box35051_8_gram24_left.bind (run row35051Orientation.signs 3 0xa69586958593)) = box35051_8_gram25_run0 := by decide +kernel

private theorem box35051_8_gram25_run : box35051_8_gram24_left.bind (run row35051Orientation.signs 3 0xa69586958593) = box35051_8_gram25_run0 :=
  box35051_8_gram25_run0_eq

private def box35051_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram25_run0 0 0 1 9 (75708027361692) false).map Grid.toRows)
private def box35051_8_gram25_left : Option (Grid 11) := box35051_8_gram25_leftRows.map Grid.ofRows
private theorem box35051_8_gram25_left_eq : splitChild? row35051Orientation.signs box35051_8_gram25_run0 0 0 1 9 (75708027361692) false = box35051_8_gram25_left := by decide +kernel

private def box35051_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram25_run0 0 0 1 9 (75708027361692) true).map Grid.toRows)
private def box35051_8_gram25_right : Option (Grid 11) := box35051_8_gram25_rightRows.map Grid.ofRows
private theorem box35051_8_gram25_right_eq : splitChild? row35051Orientation.signs box35051_8_gram25_run0 0 0 1 9 (75708027361692) true = box35051_8_gram25_right := by decide +kernel

private def box35051_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram25_left.bind (run row35051Orientation.signs 7 0x8091403182308193439180919031))).map Grid.toRows)
private def box35051_8_gram26_run0 : Option (Grid 11) := box35051_8_gram26_run0Rows.map Grid.ofRows
private theorem box35051_8_gram26_run0_eq : (box35051_8_gram25_left.bind (run row35051Orientation.signs 7 0x8091403182308193439180919031)) = box35051_8_gram26_run0 := by decide +kernel

private theorem box35051_8_gram26_run : box35051_8_gram25_left.bind (run row35051Orientation.signs 7 0x8091403182308193439180919031) = box35051_8_gram26_run0 :=
  box35051_8_gram26_run0_eq

private def box35051_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram26_run0 0 0 5 9 (-137125498681588) false).map Grid.toRows)
private def box35051_8_gram26_left : Option (Grid 11) := box35051_8_gram26_leftRows.map Grid.ofRows
private theorem box35051_8_gram26_left_eq : splitChild? row35051Orientation.signs box35051_8_gram26_run0 0 0 5 9 (-137125498681588) false = box35051_8_gram26_left := by decide +kernel

private def box35051_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram26_run0 0 0 5 9 (-137125498681588) true).map Grid.toRows)
private def box35051_8_gram26_right : Option (Grid 11) := box35051_8_gram26_rightRows.map Grid.ofRows
private theorem box35051_8_gram26_right_eq : splitChild? row35051Orientation.signs box35051_8_gram26_run0 0 0 5 9 (-137125498681588) true = box35051_8_gram26_right := by decide +kernel

private def box35051_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram26_left.bind (run row35051Orientation.signs 8 0x40a550a4a074a4537092a082a4729742a251a0519241542150214290219092808240524042a7a386a2635263a653a4533210a386a6532180a386a186a65382612160a386a6958695619560948593645354915091))).map Grid.toRows)
private def box35051_8_gram27_run0 : Option (Grid 11) := box35051_8_gram27_run0Rows.map Grid.ofRows
private theorem box35051_8_gram27_run0_eq : (box35051_8_gram26_left.bind (run row35051Orientation.signs 8 0x40a550a4a074a4537092a082a4729742a251a0519241542150214290219092808240524042a7a386a2635263a653a4533210a386a6532180a386a186a65382612160a386a6958695619560948593645354915091)) = box35051_8_gram27_run0 := by decide +kernel

private def box35051_8_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram27_run0.bind (run row35051Orientation.signs 8 0x40a550a4a074a4537092a082a4729742a251a0519241542150214290219092808240524042a7a386a2635263a653a4533210a386a6532180a386a186a65382612160a386))).map Grid.toRows)
private def box35051_8_gram27_run8 : Option (Grid 11) := box35051_8_gram27_run8Rows.map Grid.ofRows
private theorem box35051_8_gram27_run8_eq : (box35051_8_gram27_run0.bind (run row35051Orientation.signs 8 0x40a550a4a074a4537092a082a4729742a251a0519241542150214290219092808240524042a7a386a2635263a653a4533210a386a6532180a386a186a65382612160a386)) = box35051_8_gram27_run8 := by decide +kernel

private def box35051_8_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram27_run8.bind (run row35051Orientation.signs 8 0x40a550a4a074a4537092a082a4729742a251a0519241542150214290219092808240524042a7a386a2635263a653a4533210a386))).map Grid.toRows)
private def box35051_8_gram27_run16 : Option (Grid 11) := box35051_8_gram27_run16Rows.map Grid.ofRows
private theorem box35051_8_gram27_run16_eq : (box35051_8_gram27_run8.bind (run row35051Orientation.signs 8 0x40a550a4a074a4537092a082a4729742a251a0519241542150214290219092808240524042a7a386a2635263a653a4533210a386)) = box35051_8_gram27_run16 := by decide +kernel

private def box35051_8_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram27_run16.bind (run row35051Orientation.signs 8 0x40a550a4a074a4537092a082a4729742a251a05192415421502142902190928082405240))).map Grid.toRows)
private def box35051_8_gram27_run24 : Option (Grid 11) := box35051_8_gram27_run24Rows.map Grid.ofRows
private theorem box35051_8_gram27_run24_eq : (box35051_8_gram27_run16.bind (run row35051Orientation.signs 8 0x40a550a4a074a4537092a082a4729742a251a05192415421502142902190928082405240)) = box35051_8_gram27_run24 := by decide +kernel

private def box35051_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram27_run24.bind (run row35051Orientation.signs 8 0x40a550a4a074a4537092a082a4729742a251a051))).map Grid.toRows)
private def box35051_8_gram27_run32 : Option (Grid 11) := box35051_8_gram27_run32Rows.map Grid.ofRows
private theorem box35051_8_gram27_run32_eq : (box35051_8_gram27_run24.bind (run row35051Orientation.signs 8 0x40a550a4a074a4537092a082a4729742a251a051)) = box35051_8_gram27_run32 := by decide +kernel

private def box35051_8_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram27_run32.bind (run row35051Orientation.signs 2 0x40a550a4))).map Grid.toRows)
private def box35051_8_gram27_run40 : Option (Grid 11) := box35051_8_gram27_run40Rows.map Grid.ofRows
private theorem box35051_8_gram27_run40_eq : (box35051_8_gram27_run32.bind (run row35051Orientation.signs 2 0x40a550a4)) = box35051_8_gram27_run40 := by decide +kernel

private theorem box35051_8_gram27_run : box35051_8_gram26_left.bind (run row35051Orientation.signs 42 0x40a550a4a074a4537092a082a4729742a251a0519241542150214290219092808240524042a7a386a2635263a653a4533210a386a6532180a386a186a65382612160a386a6958695619560948593645354915091) = box35051_8_gram27_run40 :=
  run_from_eq row35051Orientation.signs 8 34 0x40a550a4a074a4537092a082a4729742a251a0519241542150214290219092808240524042a7a386a2635263a653a4533210a386a6532180a386a186a65382612160a386a6958695619560948593645354915091 box35051_8_gram27_run0_eq (run_from_eq row35051Orientation.signs 8 26 0x40a550a4a074a4537092a082a4729742a251a0519241542150214290219092808240524042a7a386a2635263a653a4533210a386a6532180a386a186a65382612160a386 box35051_8_gram27_run8_eq (run_from_eq row35051Orientation.signs 8 18 0x40a550a4a074a4537092a082a4729742a251a0519241542150214290219092808240524042a7a386a2635263a653a4533210a386 box35051_8_gram27_run16_eq (run_from_eq row35051Orientation.signs 8 10 0x40a550a4a074a4537092a082a4729742a251a05192415421502142902190928082405240 box35051_8_gram27_run24_eq (run_from_eq row35051Orientation.signs 8 2 0x40a550a4a074a4537092a082a4729742a251a051 box35051_8_gram27_run32_eq (box35051_8_gram27_run40_eq)))))

def box35051_8_gram27 : Tree 11 := .close 42 0x40a550a4a074a4537092a082a4729742a251a0519241542150214290219092808240524042a7a386a2635263a653a4533210a386a6532180a386a186a65382612160a386a6958695619560948593645354915091
private theorem box35051_8_gram27_checked : box35051_8_gram27.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box35051_8_gram27_run (by decide +kernel)

private def box35051_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram26_right.bind (run row35051Orientation.signs 8 0xa263a653a386a653a386a6958695a9858593))).map Grid.toRows)
private def box35051_8_gram28_run0 : Option (Grid 11) := box35051_8_gram28_run0Rows.map Grid.ofRows
private theorem box35051_8_gram28_run0_eq : (box35051_8_gram26_right.bind (run row35051Orientation.signs 8 0xa263a653a386a653a386a6958695a9858593)) = box35051_8_gram28_run0 := by decide +kernel

private def box35051_8_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram28_run0.bind (run row35051Orientation.signs 1 0xa263))).map Grid.toRows)
private def box35051_8_gram28_run8 : Option (Grid 11) := box35051_8_gram28_run8Rows.map Grid.ofRows
private theorem box35051_8_gram28_run8_eq : (box35051_8_gram28_run0.bind (run row35051Orientation.signs 1 0xa263)) = box35051_8_gram28_run8 := by decide +kernel

private theorem box35051_8_gram28_run : box35051_8_gram26_right.bind (run row35051Orientation.signs 9 0xa263a653a386a653a386a6958695a9858593) = box35051_8_gram28_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0xa263a653a386a653a386a6958695a9858593 box35051_8_gram28_run0_eq (box35051_8_gram28_run8_eq)

private def box35051_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram28_run8 0 0 1 9 (68023152785472) false).map Grid.toRows)
private def box35051_8_gram28_left : Option (Grid 11) := box35051_8_gram28_leftRows.map Grid.ofRows
private theorem box35051_8_gram28_left_eq : splitChild? row35051Orientation.signs box35051_8_gram28_run8 0 0 1 9 (68023152785472) false = box35051_8_gram28_left := by decide +kernel

private def box35051_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram28_run8 0 0 1 9 (68023152785472) true).map Grid.toRows)
private def box35051_8_gram28_right : Option (Grid 11) := box35051_8_gram28_rightRows.map Grid.ofRows
private theorem box35051_8_gram28_right_eq : splitChild? row35051Orientation.signs box35051_8_gram28_run8 0 0 1 9 (68023152785472) true = box35051_8_gram28_right := by decide +kernel

private def box35051_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram28_left.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a4535491539143915091))).map Grid.toRows)
private def box35051_8_gram29_run0 : Option (Grid 11) := box35051_8_gram29_run0Rows.map Grid.ofRows
private theorem box35051_8_gram29_run0_eq : (box35051_8_gram28_left.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a4535491539143915091)) = box35051_8_gram29_run0 := by decide +kernel

private def box35051_8_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram29_run0.bind (run row35051Orientation.signs 2 0x542042a7))).map Grid.toRows)
private def box35051_8_gram29_run8 : Option (Grid 11) := box35051_8_gram29_run8Rows.map Grid.ofRows
private theorem box35051_8_gram29_run8_eq : (box35051_8_gram29_run0.bind (run row35051Orientation.signs 2 0x542042a7)) = box35051_8_gram29_run8 := by decide +kernel

private theorem box35051_8_gram29_run : box35051_8_gram28_left.bind (run row35051Orientation.signs 10 0x542042a7a2635263a653a4535491539143915091) = box35051_8_gram29_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x542042a7a2635263a653a4535491539143915091 box35051_8_gram29_run0_eq (box35051_8_gram29_run8_eq)

def box35051_8_gram29 : Tree 11 := .close 10 0x542042a7a2635263a653a4535491539143915091
private theorem box35051_8_gram29_checked : box35051_8_gram29.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box35051_8_gram29_run (by decide +kernel)

private def box35051_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram28_right.bind (run row35051Orientation.signs 8 0x42304320321042a7a2959281529042902190a980a48092803280824042a7849180918261a0514031a4802160a1866195609484938193a0836453a053549143918091509140919031))).map Grid.toRows)
private def box35051_8_gram30_run0 : Option (Grid 11) := box35051_8_gram30_run0Rows.map Grid.ofRows
private theorem box35051_8_gram30_run0_eq : (box35051_8_gram28_right.bind (run row35051Orientation.signs 8 0x42304320321042a7a2959281529042902190a980a48092803280824042a7849180918261a0514031a4802160a1866195609484938193a0836453a053549143918091509140919031)) = box35051_8_gram30_run0 := by decide +kernel

private def box35051_8_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram30_run0.bind (run row35051Orientation.signs 8 0x42304320321042a7a2959281529042902190a980a48092803280824042a7849180918261a0514031a4802160a1866195609484938193a083))).map Grid.toRows)
private def box35051_8_gram30_run8 : Option (Grid 11) := box35051_8_gram30_run8Rows.map Grid.ofRows
private theorem box35051_8_gram30_run8_eq : (box35051_8_gram30_run0.bind (run row35051Orientation.signs 8 0x42304320321042a7a2959281529042902190a980a48092803280824042a7849180918261a0514031a4802160a1866195609484938193a083)) = box35051_8_gram30_run8 := by decide +kernel

private def box35051_8_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram30_run8.bind (run row35051Orientation.signs 8 0x42304320321042a7a2959281529042902190a980a48092803280824042a7849180918261a0514031))).map Grid.toRows)
private def box35051_8_gram30_run16 : Option (Grid 11) := box35051_8_gram30_run16Rows.map Grid.ofRows
private theorem box35051_8_gram30_run16_eq : (box35051_8_gram30_run8.bind (run row35051Orientation.signs 8 0x42304320321042a7a2959281529042902190a980a48092803280824042a7849180918261a0514031)) = box35051_8_gram30_run16 := by decide +kernel

private def box35051_8_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram30_run16.bind (run row35051Orientation.signs 8 0x42304320321042a7a2959281529042902190a980a4809280))).map Grid.toRows)
private def box35051_8_gram30_run24 : Option (Grid 11) := box35051_8_gram30_run24Rows.map Grid.ofRows
private theorem box35051_8_gram30_run24_eq : (box35051_8_gram30_run16.bind (run row35051Orientation.signs 8 0x42304320321042a7a2959281529042902190a980a4809280)) = box35051_8_gram30_run24 := by decide +kernel

private def box35051_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram30_run24.bind (run row35051Orientation.signs 4 0x42304320321042a7))).map Grid.toRows)
private def box35051_8_gram30_run32 : Option (Grid 11) := box35051_8_gram30_run32Rows.map Grid.ofRows
private theorem box35051_8_gram30_run32_eq : (box35051_8_gram30_run24.bind (run row35051Orientation.signs 4 0x42304320321042a7)) = box35051_8_gram30_run32 := by decide +kernel

private theorem box35051_8_gram30_run : box35051_8_gram28_right.bind (run row35051Orientation.signs 36 0x42304320321042a7a2959281529042902190a980a48092803280824042a7849180918261a0514031a4802160a1866195609484938193a0836453a053549143918091509140919031) = box35051_8_gram30_run32 :=
  run_from_eq row35051Orientation.signs 8 28 0x42304320321042a7a2959281529042902190a980a48092803280824042a7849180918261a0514031a4802160a1866195609484938193a0836453a053549143918091509140919031 box35051_8_gram30_run0_eq (run_from_eq row35051Orientation.signs 8 20 0x42304320321042a7a2959281529042902190a980a48092803280824042a7849180918261a0514031a4802160a1866195609484938193a083 box35051_8_gram30_run8_eq (run_from_eq row35051Orientation.signs 8 12 0x42304320321042a7a2959281529042902190a980a48092803280824042a7849180918261a0514031 box35051_8_gram30_run16_eq (run_from_eq row35051Orientation.signs 8 4 0x42304320321042a7a2959281529042902190a980a4809280 box35051_8_gram30_run24_eq (box35051_8_gram30_run32_eq))))

def box35051_8_gram30 : Tree 11 := .close 36 0x42304320321042a7a2959281529042902190a980a48092803280824042a7849180918261a0514031a4802160a1866195609484938193a0836453a053549143918091509140919031
private theorem box35051_8_gram30_checked : box35051_8_gram30.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box35051_8_gram30_run (by decide +kernel)

def box35051_8_gram28 : Tree 11 := .split 9 0xa263a653a386a653a386a6958695a9858593 1 9 (68023152785472) box35051_8_gram29 box35051_8_gram30
private theorem box35051_8_gram28_checked : box35051_8_gram28.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box35051_8_gram28_run box35051_8_gram28_left_eq box35051_8_gram28_right_eq box35051_8_gram29_checked box35051_8_gram30_checked

def box35051_8_gram26 : Tree 11 := .split 7 0x8091403182308193439180919031 5 9 (-137125498681588) box35051_8_gram27 box35051_8_gram28
private theorem box35051_8_gram26_checked : box35051_8_gram26.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box35051_8_gram26_run box35051_8_gram26_left_eq box35051_8_gram26_right_eq box35051_8_gram27_checked box35051_8_gram28_checked

private def box35051_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram25_right.bind (run row35051Orientation.signs 8 0x7354218075a882618741734182a77194a263974032109784a6532160874061208510a386a6956094a983706286918091a381543140318490a18661956094849381936453869154914391809150919031))).map Grid.toRows)
private def box35051_8_gram31_run0 : Option (Grid 11) := box35051_8_gram31_run0Rows.map Grid.ofRows
private theorem box35051_8_gram31_run0_eq : (box35051_8_gram25_right.bind (run row35051Orientation.signs 8 0x7354218075a882618741734182a77194a263974032109784a6532160874061208510a386a6956094a983706286918091a381543140318490a18661956094849381936453869154914391809150919031)) = box35051_8_gram31_run0 := by decide +kernel

private def box35051_8_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram31_run0.bind (run row35051Orientation.signs 8 0x7354218075a882618741734182a77194a263974032109784a6532160874061208510a386a6956094a983706286918091a381543140318490a186619560948493))).map Grid.toRows)
private def box35051_8_gram31_run8 : Option (Grid 11) := box35051_8_gram31_run8Rows.map Grid.ofRows
private theorem box35051_8_gram31_run8_eq : (box35051_8_gram31_run0.bind (run row35051Orientation.signs 8 0x7354218075a882618741734182a77194a263974032109784a6532160874061208510a386a6956094a983706286918091a381543140318490a186619560948493)) = box35051_8_gram31_run8 := by decide +kernel

private def box35051_8_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram31_run8.bind (run row35051Orientation.signs 8 0x7354218075a882618741734182a77194a263974032109784a6532160874061208510a386a6956094a983706286918091))).map Grid.toRows)
private def box35051_8_gram31_run16 : Option (Grid 11) := box35051_8_gram31_run16Rows.map Grid.ofRows
private theorem box35051_8_gram31_run16_eq : (box35051_8_gram31_run8.bind (run row35051Orientation.signs 8 0x7354218075a882618741734182a77194a263974032109784a6532160874061208510a386a6956094a983706286918091)) = box35051_8_gram31_run16 := by decide +kernel

private def box35051_8_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram31_run16.bind (run row35051Orientation.signs 8 0x7354218075a882618741734182a77194a263974032109784a653216087406120))).map Grid.toRows)
private def box35051_8_gram31_run24 : Option (Grid 11) := box35051_8_gram31_run24Rows.map Grid.ofRows
private theorem box35051_8_gram31_run24_eq : (box35051_8_gram31_run16.bind (run row35051Orientation.signs 8 0x7354218075a882618741734182a77194a263974032109784a653216087406120)) = box35051_8_gram31_run24 := by decide +kernel

private def box35051_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram31_run24.bind (run row35051Orientation.signs 8 0x7354218075a882618741734182a77194))).map Grid.toRows)
private def box35051_8_gram31_run32 : Option (Grid 11) := box35051_8_gram31_run32Rows.map Grid.ofRows
private theorem box35051_8_gram31_run32_eq : (box35051_8_gram31_run24.bind (run row35051Orientation.signs 8 0x7354218075a882618741734182a77194)) = box35051_8_gram31_run32 := by decide +kernel

private theorem box35051_8_gram31_run : box35051_8_gram25_right.bind (run row35051Orientation.signs 40 0x7354218075a882618741734182a77194a263974032109784a6532160874061208510a386a6956094a983706286918091a381543140318490a18661956094849381936453869154914391809150919031) = box35051_8_gram31_run32 :=
  run_from_eq row35051Orientation.signs 8 32 0x7354218075a882618741734182a77194a263974032109784a6532160874061208510a386a6956094a983706286918091a381543140318490a18661956094849381936453869154914391809150919031 box35051_8_gram31_run0_eq (run_from_eq row35051Orientation.signs 8 24 0x7354218075a882618741734182a77194a263974032109784a6532160874061208510a386a6956094a983706286918091a381543140318490a186619560948493 box35051_8_gram31_run8_eq (run_from_eq row35051Orientation.signs 8 16 0x7354218075a882618741734182a77194a263974032109784a6532160874061208510a386a6956094a983706286918091 box35051_8_gram31_run16_eq (run_from_eq row35051Orientation.signs 8 8 0x7354218075a882618741734182a77194a263974032109784a653216087406120 box35051_8_gram31_run24_eq (box35051_8_gram31_run32_eq))))

private def box35051_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram31_run32 0 0 5 9 (-137125498681588) false).map Grid.toRows)
private def box35051_8_gram31_left : Option (Grid 11) := box35051_8_gram31_leftRows.map Grid.ofRows
private theorem box35051_8_gram31_left_eq : splitChild? row35051Orientation.signs box35051_8_gram31_run32 0 0 5 9 (-137125498681588) false = box35051_8_gram31_left := by decide +kernel

private def box35051_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram31_run32 0 0 5 9 (-137125498681588) true).map Grid.toRows)
private def box35051_8_gram31_right : Option (Grid 11) := box35051_8_gram31_rightRows.map Grid.ofRows
private theorem box35051_8_gram31_right_eq : splitChild? row35051Orientation.signs box35051_8_gram31_run32 0 0 5 9 (-137125498681588) true = box35051_8_gram31_right := by decide +kernel

private def box35051_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram31_left.bind (run row35051Orientation.signs 8 0x32a7a386a274735475a3a263a653a45342538691a386a69586956195a985735452638591549153913210))).map Grid.toRows)
private def box35051_8_gram32_run0 : Option (Grid 11) := box35051_8_gram32_run0Rows.map Grid.ofRows
private theorem box35051_8_gram32_run0_eq : (box35051_8_gram31_left.bind (run row35051Orientation.signs 8 0x32a7a386a274735475a3a263a653a45342538691a386a69586956195a985735452638591549153913210)) = box35051_8_gram32_run0 := by decide +kernel

private def box35051_8_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram32_run0.bind (run row35051Orientation.signs 8 0x32a7a386a274735475a3a263a653a45342538691a386a6958695))).map Grid.toRows)
private def box35051_8_gram32_run8 : Option (Grid 11) := box35051_8_gram32_run8Rows.map Grid.ofRows
private theorem box35051_8_gram32_run8_eq : (box35051_8_gram32_run0.bind (run row35051Orientation.signs 8 0x32a7a386a274735475a3a263a653a45342538691a386a6958695)) = box35051_8_gram32_run8 := by decide +kernel

private def box35051_8_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram32_run8.bind (run row35051Orientation.signs 5 0x32a7a386a274735475a3))).map Grid.toRows)
private def box35051_8_gram32_run16 : Option (Grid 11) := box35051_8_gram32_run16Rows.map Grid.ofRows
private theorem box35051_8_gram32_run16_eq : (box35051_8_gram32_run8.bind (run row35051Orientation.signs 5 0x32a7a386a274735475a3)) = box35051_8_gram32_run16 := by decide +kernel

private theorem box35051_8_gram32_run : box35051_8_gram31_left.bind (run row35051Orientation.signs 21 0x32a7a386a274735475a3a263a653a45342538691a386a69586956195a985735452638591549153913210) = box35051_8_gram32_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0x32a7a386a274735475a3a263a653a45342538691a386a69586956195a985735452638591549153913210 box35051_8_gram32_run0_eq (run_from_eq row35051Orientation.signs 8 5 0x32a7a386a274735475a3a263a653a45342538691a386a6958695 box35051_8_gram32_run8_eq (box35051_8_gram32_run16_eq))

def box35051_8_gram32 : Tree 11 := .close 21 0x32a7a386a274735475a3a263a653a45342538691a386a69586956195a985735452638591549153913210
private theorem box35051_8_gram32_checked : box35051_8_gram32.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box35051_8_gram32_run (by decide +kernel)

private def box35051_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram31_right.bind (run row35051Orientation.signs 8 0xa083a0737092a3729742a251924132414290219092808240524042a7a186735475a3a2635263a653a453321075a8a386a69586956195a9858593))).map Grid.toRows)
private def box35051_8_gram33_run0 : Option (Grid 11) := box35051_8_gram33_run0Rows.map Grid.ofRows
private theorem box35051_8_gram33_run0_eq : (box35051_8_gram31_right.bind (run row35051Orientation.signs 8 0xa083a0737092a3729742a251924132414290219092808240524042a7a186735475a3a2635263a653a453321075a8a386a69586956195a9858593)) = box35051_8_gram33_run0 := by decide +kernel

private def box35051_8_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram33_run0.bind (run row35051Orientation.signs 8 0xa083a0737092a3729742a251924132414290219092808240524042a7a186735475a3a2635263a653a453))).map Grid.toRows)
private def box35051_8_gram33_run8 : Option (Grid 11) := box35051_8_gram33_run8Rows.map Grid.ofRows
private theorem box35051_8_gram33_run8_eq : (box35051_8_gram33_run0.bind (run row35051Orientation.signs 8 0xa083a0737092a3729742a251924132414290219092808240524042a7a186735475a3a2635263a653a453)) = box35051_8_gram33_run8 := by decide +kernel

private def box35051_8_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram33_run8.bind (run row35051Orientation.signs 8 0xa083a0737092a3729742a2519241324142902190928082405240))).map Grid.toRows)
private def box35051_8_gram33_run16 : Option (Grid 11) := box35051_8_gram33_run16Rows.map Grid.ofRows
private theorem box35051_8_gram33_run16_eq : (box35051_8_gram33_run8.bind (run row35051Orientation.signs 8 0xa083a0737092a3729742a2519241324142902190928082405240)) = box35051_8_gram33_run16 := by decide +kernel

private def box35051_8_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram33_run16.bind (run row35051Orientation.signs 5 0xa083a0737092a3729742))).map Grid.toRows)
private def box35051_8_gram33_run24 : Option (Grid 11) := box35051_8_gram33_run24Rows.map Grid.ofRows
private theorem box35051_8_gram33_run24_eq : (box35051_8_gram33_run16.bind (run row35051Orientation.signs 5 0xa083a0737092a3729742)) = box35051_8_gram33_run24 := by decide +kernel

private theorem box35051_8_gram33_run : box35051_8_gram31_right.bind (run row35051Orientation.signs 29 0xa083a0737092a3729742a251924132414290219092808240524042a7a186735475a3a2635263a653a453321075a8a386a69586956195a9858593) = box35051_8_gram33_run24 :=
  run_from_eq row35051Orientation.signs 8 21 0xa083a0737092a3729742a251924132414290219092808240524042a7a186735475a3a2635263a653a453321075a8a386a69586956195a9858593 box35051_8_gram33_run0_eq (run_from_eq row35051Orientation.signs 8 13 0xa083a0737092a3729742a251924132414290219092808240524042a7a186735475a3a2635263a653a453 box35051_8_gram33_run8_eq (run_from_eq row35051Orientation.signs 8 5 0xa083a0737092a3729742a2519241324142902190928082405240 box35051_8_gram33_run16_eq (box35051_8_gram33_run24_eq)))

def box35051_8_gram33 : Tree 11 := .close 29 0xa083a0737092a3729742a251924132414290219092808240524042a7a186735475a3a2635263a653a453321075a8a386a69586956195a9858593
private theorem box35051_8_gram33_checked : box35051_8_gram33.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box35051_8_gram33_run (by decide +kernel)

def box35051_8_gram31 : Tree 11 := .split 40 0x7354218075a882618741734182a77194a263974032109784a6532160874061208510a386a6956094a983706286918091a381543140318490a18661956094849381936453869154914391809150919031 5 9 (-137125498681588) box35051_8_gram32 box35051_8_gram33
private theorem box35051_8_gram31_checked : box35051_8_gram31.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box35051_8_gram31_run box35051_8_gram31_left_eq box35051_8_gram31_right_eq box35051_8_gram32_checked box35051_8_gram33_checked

def box35051_8_gram25 : Tree 11 := .split 3 0xa69586958593 1 9 (75708027361692) box35051_8_gram26 box35051_8_gram31
private theorem box35051_8_gram25_checked : box35051_8_gram25.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box35051_8_gram25_run box35051_8_gram25_left_eq box35051_8_gram25_right_eq box35051_8_gram26_checked box35051_8_gram31_checked

private def box35051_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram24_right.bind (run row35051Orientation.signs 2 0xa9858593))).map Grid.toRows)
private def box35051_8_gram34_run0 : Option (Grid 11) := box35051_8_gram34_run0Rows.map Grid.ofRows
private theorem box35051_8_gram34_run0_eq : (box35051_8_gram24_right.bind (run row35051Orientation.signs 2 0xa9858593)) = box35051_8_gram34_run0 := by decide +kernel

private theorem box35051_8_gram34_run : box35051_8_gram24_right.bind (run row35051Orientation.signs 2 0xa9858593) = box35051_8_gram34_run0 :=
  box35051_8_gram34_run0_eq

private def box35051_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram34_run0 0 0 1 9 (75708027361692) false).map Grid.toRows)
private def box35051_8_gram34_left : Option (Grid 11) := box35051_8_gram34_leftRows.map Grid.ofRows
private theorem box35051_8_gram34_left_eq : splitChild? row35051Orientation.signs box35051_8_gram34_run0 0 0 1 9 (75708027361692) false = box35051_8_gram34_left := by decide +kernel

private def box35051_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram34_run0 0 0 1 9 (75708027361692) true).map Grid.toRows)
private def box35051_8_gram34_right : Option (Grid 11) := box35051_8_gram34_rightRows.map Grid.ofRows
private theorem box35051_8_gram34_right_eq : splitChild? row35051Orientation.signs box35051_8_gram34_run0 0 0 1 9 (75708027361692) true = box35051_8_gram34_right := by decide +kernel

private def box35051_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram34_left.bind (run row35051Orientation.signs 8 0x542042a7a26352635490a4803250a695a095a985a0838591809150919031))).map Grid.toRows)
private def box35051_8_gram35_run0 : Option (Grid 11) := box35051_8_gram35_run0Rows.map Grid.ofRows
private theorem box35051_8_gram35_run0_eq : (box35051_8_gram34_left.bind (run row35051Orientation.signs 8 0x542042a7a26352635490a4803250a695a095a985a0838591809150919031)) = box35051_8_gram35_run0 := by decide +kernel

private def box35051_8_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram35_run0.bind (run row35051Orientation.signs 7 0x542042a7a26352635490a4803250))).map Grid.toRows)
private def box35051_8_gram35_run8 : Option (Grid 11) := box35051_8_gram35_run8Rows.map Grid.ofRows
private theorem box35051_8_gram35_run8_eq : (box35051_8_gram35_run0.bind (run row35051Orientation.signs 7 0x542042a7a26352635490a4803250)) = box35051_8_gram35_run8 := by decide +kernel

private theorem box35051_8_gram35_run : box35051_8_gram34_left.bind (run row35051Orientation.signs 15 0x542042a7a26352635490a4803250a695a095a985a0838591809150919031) = box35051_8_gram35_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x542042a7a26352635490a4803250a695a095a985a0838591809150919031 box35051_8_gram35_run0_eq (box35051_8_gram35_run8_eq)

def box35051_8_gram35 : Tree 11 := .close 15 0x542042a7a26352635490a4803250a695a095a985a0838591809150919031
private theorem box35051_8_gram35_checked : box35051_8_gram35.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box35051_8_gram35_run (by decide +kernel)

private def box35051_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram34_right.bind (run row35051Orientation.signs 8 0x809140318490a480a09584938193a0834391809150919031))).map Grid.toRows)
private def box35051_8_gram36_run0 : Option (Grid 11) := box35051_8_gram36_run0Rows.map Grid.ofRows
private theorem box35051_8_gram36_run0_eq : (box35051_8_gram34_right.bind (run row35051Orientation.signs 8 0x809140318490a480a09584938193a0834391809150919031)) = box35051_8_gram36_run0 := by decide +kernel

private def box35051_8_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram36_run0.bind (run row35051Orientation.signs 4 0x809140318490a480))).map Grid.toRows)
private def box35051_8_gram36_run8 : Option (Grid 11) := box35051_8_gram36_run8Rows.map Grid.ofRows
private theorem box35051_8_gram36_run8_eq : (box35051_8_gram36_run0.bind (run row35051Orientation.signs 4 0x809140318490a480)) = box35051_8_gram36_run8 := by decide +kernel

private theorem box35051_8_gram36_run : box35051_8_gram34_right.bind (run row35051Orientation.signs 12 0x809140318490a480a09584938193a0834391809150919031) = box35051_8_gram36_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x809140318490a480a09584938193a0834391809150919031 box35051_8_gram36_run0_eq (box35051_8_gram36_run8_eq)

private def box35051_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram36_run8 0 0 5 9 (-112741090344499) false).map Grid.toRows)
private def box35051_8_gram36_left : Option (Grid 11) := box35051_8_gram36_leftRows.map Grid.ofRows
private theorem box35051_8_gram36_left_eq : splitChild? row35051Orientation.signs box35051_8_gram36_run8 0 0 5 9 (-112741090344499) false = box35051_8_gram36_left := by decide +kernel

private def box35051_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram36_run8 0 0 5 9 (-112741090344499) true).map Grid.toRows)
private def box35051_8_gram36_right : Option (Grid 11) := box35051_8_gram36_rightRows.map Grid.ofRows
private theorem box35051_8_gram36_right_eq : splitChild? row35051Orientation.signs box35051_8_gram36_run8 0 0 5 9 (-112741090344499) true = box35051_8_gram36_right := by decide +kernel

private def box35051_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram36_left.bind (run row35051Orientation.signs 8 0xa0747092a0829281824082619740612082a76194609497848740642042a7a2637062a480a386a6958695a095a9856094859364535491))).map Grid.toRows)
private def box35051_8_gram37_run0 : Option (Grid 11) := box35051_8_gram37_run0Rows.map Grid.ofRows
private theorem box35051_8_gram37_run0_eq : (box35051_8_gram36_left.bind (run row35051Orientation.signs 8 0xa0747092a0829281824082619740612082a76194609497848740642042a7a2637062a480a386a6958695a095a9856094859364535491)) = box35051_8_gram37_run0 := by decide +kernel

private def box35051_8_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram37_run0.bind (run row35051Orientation.signs 8 0xa0747092a0829281824082619740612082a76194609497848740642042a7a2637062a480a386))).map Grid.toRows)
private def box35051_8_gram37_run8 : Option (Grid 11) := box35051_8_gram37_run8Rows.map Grid.ofRows
private theorem box35051_8_gram37_run8_eq : (box35051_8_gram37_run0.bind (run row35051Orientation.signs 8 0xa0747092a0829281824082619740612082a76194609497848740642042a7a2637062a480a386)) = box35051_8_gram37_run8 := by decide +kernel

private def box35051_8_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram37_run8.bind (run row35051Orientation.signs 8 0xa0747092a0829281824082619740612082a761946094))).map Grid.toRows)
private def box35051_8_gram37_run16 : Option (Grid 11) := box35051_8_gram37_run16Rows.map Grid.ofRows
private theorem box35051_8_gram37_run16_eq : (box35051_8_gram37_run8.bind (run row35051Orientation.signs 8 0xa0747092a0829281824082619740612082a761946094)) = box35051_8_gram37_run16 := by decide +kernel

private def box35051_8_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram37_run16.bind (run row35051Orientation.signs 3 0xa0747092a082))).map Grid.toRows)
private def box35051_8_gram37_run24 : Option (Grid 11) := box35051_8_gram37_run24Rows.map Grid.ofRows
private theorem box35051_8_gram37_run24_eq : (box35051_8_gram37_run16.bind (run row35051Orientation.signs 3 0xa0747092a082)) = box35051_8_gram37_run24 := by decide +kernel

private theorem box35051_8_gram37_run : box35051_8_gram36_left.bind (run row35051Orientation.signs 27 0xa0747092a0829281824082619740612082a76194609497848740642042a7a2637062a480a386a6958695a095a9856094859364535491) = box35051_8_gram37_run24 :=
  run_from_eq row35051Orientation.signs 8 19 0xa0747092a0829281824082619740612082a76194609497848740642042a7a2637062a480a386a6958695a095a9856094859364535491 box35051_8_gram37_run0_eq (run_from_eq row35051Orientation.signs 8 11 0xa0747092a0829281824082619740612082a76194609497848740642042a7a2637062a480a386 box35051_8_gram37_run8_eq (run_from_eq row35051Orientation.signs 8 3 0xa0747092a0829281824082619740612082a761946094 box35051_8_gram37_run16_eq (box35051_8_gram37_run24_eq)))

def box35051_8_gram37 : Tree 11 := .close 27 0xa0747092a0829281824082619740612082a76194609497848740642042a7a2637062a480a386a6958695a095a9856094859364535491
private theorem box35051_8_gram37_checked : box35051_8_gram37.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box35051_8_gram37_run (by decide +kernel)

private def box35051_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram36_right.bind (run row35051Orientation.signs 8 0x32a632a5a395a274a26352635341a4804250325042a7a386a69586956395a295a095a985a485526385915491539150915490))).map Grid.toRows)
private def box35051_8_gram38_run0 : Option (Grid 11) := box35051_8_gram38_run0Rows.map Grid.ofRows
private theorem box35051_8_gram38_run0_eq : (box35051_8_gram36_right.bind (run row35051Orientation.signs 8 0x32a632a5a395a274a26352635341a4804250325042a7a386a69586956395a295a095a985a485526385915491539150915490)) = box35051_8_gram38_run0 := by decide +kernel

private def box35051_8_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram38_run0.bind (run row35051Orientation.signs 8 0x32a632a5a395a274a26352635341a4804250325042a7a386a69586956395a295a095))).map Grid.toRows)
private def box35051_8_gram38_run8 : Option (Grid 11) := box35051_8_gram38_run8Rows.map Grid.ofRows
private theorem box35051_8_gram38_run8_eq : (box35051_8_gram38_run0.bind (run row35051Orientation.signs 8 0x32a632a5a395a274a26352635341a4804250325042a7a386a69586956395a295a095)) = box35051_8_gram38_run8 := by decide +kernel

private def box35051_8_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram38_run8.bind (run row35051Orientation.signs 8 0x32a632a5a395a274a26352635341a4804250))).map Grid.toRows)
private def box35051_8_gram38_run16 : Option (Grid 11) := box35051_8_gram38_run16Rows.map Grid.ofRows
private theorem box35051_8_gram38_run16_eq : (box35051_8_gram38_run8.bind (run row35051Orientation.signs 8 0x32a632a5a395a274a26352635341a4804250)) = box35051_8_gram38_run16 := by decide +kernel

private def box35051_8_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram38_run16.bind (run row35051Orientation.signs 1 0x32a6))).map Grid.toRows)
private def box35051_8_gram38_run24 : Option (Grid 11) := box35051_8_gram38_run24Rows.map Grid.ofRows
private theorem box35051_8_gram38_run24_eq : (box35051_8_gram38_run16.bind (run row35051Orientation.signs 1 0x32a6)) = box35051_8_gram38_run24 := by decide +kernel

private theorem box35051_8_gram38_run : box35051_8_gram36_right.bind (run row35051Orientation.signs 25 0x32a632a5a395a274a26352635341a4804250325042a7a386a69586956395a295a095a985a485526385915491539150915490) = box35051_8_gram38_run24 :=
  run_from_eq row35051Orientation.signs 8 17 0x32a632a5a395a274a26352635341a4804250325042a7a386a69586956395a295a095a985a485526385915491539150915490 box35051_8_gram38_run0_eq (run_from_eq row35051Orientation.signs 8 9 0x32a632a5a395a274a26352635341a4804250325042a7a386a69586956395a295a095 box35051_8_gram38_run8_eq (run_from_eq row35051Orientation.signs 8 1 0x32a632a5a395a274a26352635341a4804250 box35051_8_gram38_run16_eq (box35051_8_gram38_run24_eq)))

def box35051_8_gram38 : Tree 11 := .close 25 0x32a632a5a395a274a26352635341a4804250325042a7a386a69586956395a295a095a985a485526385915491539150915490
private theorem box35051_8_gram38_checked : box35051_8_gram38.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box35051_8_gram38_run (by decide +kernel)

def box35051_8_gram36 : Tree 11 := .split 12 0x809140318490a480a09584938193a0834391809150919031 5 9 (-112741090344499) box35051_8_gram37 box35051_8_gram38
private theorem box35051_8_gram36_checked : box35051_8_gram36.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box35051_8_gram36_run box35051_8_gram36_left_eq box35051_8_gram36_right_eq box35051_8_gram37_checked box35051_8_gram38_checked

def box35051_8_gram34 : Tree 11 := .split 2 0xa9858593 1 9 (75708027361692) box35051_8_gram35 box35051_8_gram36
private theorem box35051_8_gram34_checked : box35051_8_gram34.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box35051_8_gram34_run box35051_8_gram34_left_eq box35051_8_gram34_right_eq box35051_8_gram35_checked box35051_8_gram36_checked

def box35051_8_gram24 : Tree 11 := .split 2 0x85318193 5 9 (-124933294513043) box35051_8_gram25 box35051_8_gram34
private theorem box35051_8_gram24_checked : box35051_8_gram24.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box35051_8_gram24_run box35051_8_gram24_left_eq box35051_8_gram24_right_eq box35051_8_gram25_checked box35051_8_gram34_checked

def box35051_8_gram14 : Tree 11 := .split 0 0x0 1 9 (60338278209253) box35051_8_gram15 box35051_8_gram24
private theorem box35051_8_gram14_checked : box35051_8_gram14.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box35051_8_gram14_run box35051_8_gram14_left_eq box35051_8_gram14_right_eq box35051_8_gram15_checked box35051_8_gram24_checked

def box35051_8_gram2 : Tree 11 := .split 0 0x0 5 9 (-149317702850132) box35051_8_gram3 box35051_8_gram14
private theorem box35051_8_gram2_checked : box35051_8_gram2.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box35051_8_gram2_run box35051_8_gram2_left_eq box35051_8_gram2_right_eq box35051_8_gram3_checked box35051_8_gram14_checked

private theorem box35051_8_gram39_run : box35051_8_gram1_right.bind (run row35051Orientation.signs 0 0x0) = box35051_8_gram1_right :=
  run_from_zero row35051Orientation.signs 0 box35051_8_gram1_right

private def box35051_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram1_right 0 0 5 9 (-133639448754139) false).map Grid.toRows)
private def box35051_8_gram39_left : Option (Grid 11) := box35051_8_gram39_leftRows.map Grid.ofRows
private theorem box35051_8_gram39_left_eq : splitChild? row35051Orientation.signs box35051_8_gram1_right 0 0 5 9 (-133639448754139) false = box35051_8_gram39_left := by decide +kernel

private def box35051_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram1_right 0 0 5 9 (-133639448754139) true).map Grid.toRows)
private def box35051_8_gram39_right : Option (Grid 11) := box35051_8_gram39_rightRows.map Grid.ofRows
private theorem box35051_8_gram39_right_eq : splitChild? row35051Orientation.signs box35051_8_gram1_right 0 0 5 9 (-133639448754139) true = box35051_8_gram39_right := by decide +kernel

private def box35051_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram39_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_8_gram40_run0 : Option (Grid 11) := box35051_8_gram40_run0Rows.map Grid.ofRows
private theorem box35051_8_gram40_run0_eq : (box35051_8_gram39_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_8_gram40_run0 := by decide +kernel

private theorem box35051_8_gram40_run : box35051_8_gram39_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_8_gram40_run0 :=
  box35051_8_gram40_run0_eq

def box35051_8_gram40 : Tree 11 := .close 1 0x9051
private theorem box35051_8_gram40_checked : box35051_8_gram40.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box35051_8_gram40_run (by decide +kernel)

private theorem box35051_8_gram41_run : box35051_8_gram39_right.bind (run row35051Orientation.signs 0 0x0) = box35051_8_gram39_right :=
  run_from_zero row35051Orientation.signs 0 box35051_8_gram39_right

private def box35051_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram39_right 0 0 1 9 (121817274819010) false).map Grid.toRows)
private def box35051_8_gram41_left : Option (Grid 11) := box35051_8_gram41_leftRows.map Grid.ofRows
private theorem box35051_8_gram41_left_eq : splitChild? row35051Orientation.signs box35051_8_gram39_right 0 0 1 9 (121817274819010) false = box35051_8_gram41_left := by decide +kernel

private def box35051_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram39_right 0 0 1 9 (121817274819010) true).map Grid.toRows)
private def box35051_8_gram41_right : Option (Grid 11) := box35051_8_gram41_rightRows.map Grid.ofRows
private theorem box35051_8_gram41_right_eq : splitChild? row35051Orientation.signs box35051_8_gram39_right 0 0 1 9 (121817274819010) true = box35051_8_gram41_right := by decide +kernel

private def box35051_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram41_left.bind (run row35051Orientation.signs 5 0x40318193439150919031))).map Grid.toRows)
private def box35051_8_gram42_run0 : Option (Grid 11) := box35051_8_gram42_run0Rows.map Grid.ofRows
private theorem box35051_8_gram42_run0_eq : (box35051_8_gram41_left.bind (run row35051Orientation.signs 5 0x40318193439150919031)) = box35051_8_gram42_run0 := by decide +kernel

private theorem box35051_8_gram42_run : box35051_8_gram41_left.bind (run row35051Orientation.signs 5 0x40318193439150919031) = box35051_8_gram42_run0 :=
  box35051_8_gram42_run0_eq

private def box35051_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram42_run0 0 0 5 9 (-117094167465047) false).map Grid.toRows)
private def box35051_8_gram42_left : Option (Grid 11) := box35051_8_gram42_leftRows.map Grid.ofRows
private theorem box35051_8_gram42_left_eq : splitChild? row35051Orientation.signs box35051_8_gram42_run0 0 0 5 9 (-117094167465047) false = box35051_8_gram42_left := by decide +kernel

private def box35051_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram42_run0 0 0 5 9 (-117094167465047) true).map Grid.toRows)
private def box35051_8_gram42_right : Option (Grid 11) := box35051_8_gram42_rightRows.map Grid.ofRows
private theorem box35051_8_gram42_right_eq : splitChild? row35051Orientation.signs box35051_8_gram42_run0 0 0 5 9 (-117094167465047) true = box35051_8_gram42_right := by decide +kernel

private def box35051_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram42_left.bind (run row35051Orientation.signs 8 0xa2635263a6533210a0512160a386a186609486916481a69586956195a98585935091))).map Grid.toRows)
private def box35051_8_gram43_run0 : Option (Grid 11) := box35051_8_gram43_run0Rows.map Grid.ofRows
private theorem box35051_8_gram43_run0_eq : (box35051_8_gram42_left.bind (run row35051Orientation.signs 8 0xa2635263a6533210a0512160a386a186609486916481a69586956195a98585935091)) = box35051_8_gram43_run0 := by decide +kernel

private def box35051_8_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram43_run0.bind (run row35051Orientation.signs 8 0xa2635263a6533210a0512160a386a1866094))).map Grid.toRows)
private def box35051_8_gram43_run8 : Option (Grid 11) := box35051_8_gram43_run8Rows.map Grid.ofRows
private theorem box35051_8_gram43_run8_eq : (box35051_8_gram43_run0.bind (run row35051Orientation.signs 8 0xa2635263a6533210a0512160a386a1866094)) = box35051_8_gram43_run8 := by decide +kernel

private def box35051_8_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram43_run8.bind (run row35051Orientation.signs 1 0xa263))).map Grid.toRows)
private def box35051_8_gram43_run16 : Option (Grid 11) := box35051_8_gram43_run16Rows.map Grid.ofRows
private theorem box35051_8_gram43_run16_eq : (box35051_8_gram43_run8.bind (run row35051Orientation.signs 1 0xa263)) = box35051_8_gram43_run16 := by decide +kernel

private theorem box35051_8_gram43_run : box35051_8_gram42_left.bind (run row35051Orientation.signs 17 0xa2635263a6533210a0512160a386a186609486916481a69586956195a98585935091) = box35051_8_gram43_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0xa2635263a6533210a0512160a386a186609486916481a69586956195a98585935091 box35051_8_gram43_run0_eq (run_from_eq row35051Orientation.signs 8 1 0xa2635263a6533210a0512160a386a1866094 box35051_8_gram43_run8_eq (box35051_8_gram43_run16_eq))

private def box35051_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram43_run16 0 0 1 9 (106447525666571) false).map Grid.toRows)
private def box35051_8_gram43_left : Option (Grid 11) := box35051_8_gram43_leftRows.map Grid.ofRows
private theorem box35051_8_gram43_left_eq : splitChild? row35051Orientation.signs box35051_8_gram43_run16 0 0 1 9 (106447525666571) false = box35051_8_gram43_left := by decide +kernel

private def box35051_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram43_run16 0 0 1 9 (106447525666571) true).map Grid.toRows)
private def box35051_8_gram43_right : Option (Grid 11) := box35051_8_gram43_rightRows.map Grid.ofRows
private theorem box35051_8_gram43_right_eq : splitChild? row35051Orientation.signs box35051_8_gram43_run16 0 0 1 9 (106447525666571) true = box35051_8_gram43_right := by decide +kernel

private def box35051_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram43_left.bind (run row35051Orientation.signs 8 0x42a7a2534253a490524042a7534154314031a490a98054914391809150919031))).map Grid.toRows)
private def box35051_8_gram44_run0 : Option (Grid 11) := box35051_8_gram44_run0Rows.map Grid.ofRows
private theorem box35051_8_gram44_run0_eq : (box35051_8_gram43_left.bind (run row35051Orientation.signs 8 0x42a7a2534253a490524042a7534154314031a490a98054914391809150919031)) = box35051_8_gram44_run0 := by decide +kernel

private def box35051_8_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram44_run0.bind (run row35051Orientation.signs 8 0x42a7a2534253a490524042a753415431))).map Grid.toRows)
private def box35051_8_gram44_run8 : Option (Grid 11) := box35051_8_gram44_run8Rows.map Grid.ofRows
private theorem box35051_8_gram44_run8_eq : (box35051_8_gram44_run0.bind (run row35051Orientation.signs 8 0x42a7a2534253a490524042a753415431)) = box35051_8_gram44_run8 := by decide +kernel

private theorem box35051_8_gram44_run : box35051_8_gram43_left.bind (run row35051Orientation.signs 16 0x42a7a2534253a490524042a7534154314031a490a98054914391809150919031) = box35051_8_gram44_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x42a7a2534253a490524042a7534154314031a490a98054914391809150919031 box35051_8_gram44_run0_eq (box35051_8_gram44_run8_eq)

def box35051_8_gram44 : Tree 11 := .close 16 0x42a7a2534253a490524042a7534154314031a490a98054914391809150919031
private theorem box35051_8_gram44_checked : box35051_8_gram44.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box35051_8_gram44_run (by decide +kernel)

private def box35051_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram43_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_8_gram45_run0 : Option (Grid 11) := box35051_8_gram45_run0Rows.map Grid.ofRows
private theorem box35051_8_gram45_run0_eq : (box35051_8_gram43_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_8_gram45_run0 := by decide +kernel

private theorem box35051_8_gram45_run : box35051_8_gram43_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_8_gram45_run0 :=
  box35051_8_gram45_run0_eq

def box35051_8_gram45 : Tree 11 := .close 1 0x9051
private theorem box35051_8_gram45_checked : box35051_8_gram45.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box35051_8_gram45_run (by decide +kernel)

def box35051_8_gram43 : Tree 11 := .split 17 0xa2635263a6533210a0512160a386a186609486916481a69586956195a98585935091 1 9 (106447525666571) box35051_8_gram44 box35051_8_gram45
private theorem box35051_8_gram43_checked : box35051_8_gram43.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box35051_8_gram43_run box35051_8_gram43_left_eq box35051_8_gram43_right_eq box35051_8_gram44_checked box35051_8_gram45_checked

private def box35051_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram42_right.bind (run row35051Orientation.signs 7 0x6481a0518695a1956195a9858593))).map Grid.toRows)
private def box35051_8_gram46_run0 : Option (Grid 11) := box35051_8_gram46_run0Rows.map Grid.ofRows
private theorem box35051_8_gram46_run0_eq : (box35051_8_gram42_right.bind (run row35051Orientation.signs 7 0x6481a0518695a1956195a9858593)) = box35051_8_gram46_run0 := by decide +kernel

private theorem box35051_8_gram46_run : box35051_8_gram42_right.bind (run row35051Orientation.signs 7 0x6481a0518695a1956195a9858593) = box35051_8_gram46_run0 :=
  box35051_8_gram46_run0_eq

private def box35051_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram46_run0 0 0 1 9 (106447525666571) false).map Grid.toRows)
private def box35051_8_gram46_left : Option (Grid 11) := box35051_8_gram46_leftRows.map Grid.ofRows
private theorem box35051_8_gram46_left_eq : splitChild? row35051Orientation.signs box35051_8_gram46_run0 0 0 1 9 (106447525666571) false = box35051_8_gram46_left := by decide +kernel

private def box35051_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram46_run0 0 0 1 9 (106447525666571) true).map Grid.toRows)
private def box35051_8_gram46_right : Option (Grid 11) := box35051_8_gram46_rightRows.map Grid.ofRows
private theorem box35051_8_gram46_right_eq : splitChild? row35051Orientation.signs box35051_8_gram46_run0 0 0 1 9 (106447525666571) true = box35051_8_gram46_right := by decide +kernel

private def box35051_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram46_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2633210a398a980a48021608740a695a095609470628091403160948493819343919031))).map Grid.toRows)
private def box35051_8_gram47_run0 : Option (Grid 11) := box35051_8_gram47_run0Rows.map Grid.ofRows
private theorem box35051_8_gram47_run0_eq : (box35051_8_gram46_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2633210a398a980a48021608740a695a095609470628091403160948493819343919031)) = box35051_8_gram47_run0 := by decide +kernel

private def box35051_8_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram47_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2633210a398a980a48021608740a695a0956094))).map Grid.toRows)
private def box35051_8_gram47_run8 : Option (Grid 11) := box35051_8_gram47_run8Rows.map Grid.ofRows
private theorem box35051_8_gram47_run8_eq : (box35051_8_gram47_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2633210a398a980a48021608740a695a0956094)) = box35051_8_gram47_run8 := by decide +kernel

private def box35051_8_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram47_run8.bind (run row35051Orientation.signs 7 0x32808240324082a742a7a2633210))).map Grid.toRows)
private def box35051_8_gram47_run16 : Option (Grid 11) := box35051_8_gram47_run16Rows.map Grid.ofRows
private theorem box35051_8_gram47_run16_eq : (box35051_8_gram47_run8.bind (run row35051Orientation.signs 7 0x32808240324082a742a7a2633210)) = box35051_8_gram47_run16 := by decide +kernel

private theorem box35051_8_gram47_run : box35051_8_gram46_left.bind (run row35051Orientation.signs 23 0x32808240324082a742a7a2633210a398a980a48021608740a695a095609470628091403160948493819343919031) = box35051_8_gram47_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x32808240324082a742a7a2633210a398a980a48021608740a695a095609470628091403160948493819343919031 box35051_8_gram47_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x32808240324082a742a7a2633210a398a980a48021608740a695a0956094 box35051_8_gram47_run8_eq (box35051_8_gram47_run16_eq))

def box35051_8_gram47 : Tree 11 := .close 23 0x32808240324082a742a7a2633210a398a980a48021608740a695a095609470628091403160948493819343919031
private theorem box35051_8_gram47_checked : box35051_8_gram47.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram46_left = true :=
  Tree.checkToFrom_close_eq box35051_8_gram47_run (by decide +kernel)

private def box35051_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram46_right.bind (run row35051Orientation.signs 8 0x42a7a274a2634253a4903210a398a6956395a09553414031a98021606195a095609454914391809150919031))).map Grid.toRows)
private def box35051_8_gram48_run0 : Option (Grid 11) := box35051_8_gram48_run0Rows.map Grid.ofRows
private theorem box35051_8_gram48_run0_eq : (box35051_8_gram46_right.bind (run row35051Orientation.signs 8 0x42a7a274a2634253a4903210a398a6956395a09553414031a98021606195a095609454914391809150919031)) = box35051_8_gram48_run0 := by decide +kernel

private def box35051_8_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram48_run0.bind (run row35051Orientation.signs 8 0x42a7a274a2634253a4903210a398a6956395a09553414031a9802160))).map Grid.toRows)
private def box35051_8_gram48_run8 : Option (Grid 11) := box35051_8_gram48_run8Rows.map Grid.ofRows
private theorem box35051_8_gram48_run8_eq : (box35051_8_gram48_run0.bind (run row35051Orientation.signs 8 0x42a7a274a2634253a4903210a398a6956395a09553414031a9802160)) = box35051_8_gram48_run8 := by decide +kernel

private def box35051_8_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram48_run8.bind (run row35051Orientation.signs 6 0x42a7a274a2634253a4903210))).map Grid.toRows)
private def box35051_8_gram48_run16 : Option (Grid 11) := box35051_8_gram48_run16Rows.map Grid.ofRows
private theorem box35051_8_gram48_run16_eq : (box35051_8_gram48_run8.bind (run row35051Orientation.signs 6 0x42a7a274a2634253a4903210)) = box35051_8_gram48_run16 := by decide +kernel

private theorem box35051_8_gram48_run : box35051_8_gram46_right.bind (run row35051Orientation.signs 22 0x42a7a274a2634253a4903210a398a6956395a09553414031a98021606195a095609454914391809150919031) = box35051_8_gram48_run16 :=
  run_from_eq row35051Orientation.signs 8 14 0x42a7a274a2634253a4903210a398a6956395a09553414031a98021606195a095609454914391809150919031 box35051_8_gram48_run0_eq (run_from_eq row35051Orientation.signs 8 6 0x42a7a274a2634253a4903210a398a6956395a09553414031a9802160 box35051_8_gram48_run8_eq (box35051_8_gram48_run16_eq))

def box35051_8_gram48 : Tree 11 := .close 22 0x42a7a274a2634253a4903210a398a6956395a09553414031a98021606195a095609454914391809150919031
private theorem box35051_8_gram48_checked : box35051_8_gram48.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box35051_8_gram48_run (by decide +kernel)

def box35051_8_gram46 : Tree 11 := .split 7 0x6481a0518695a1956195a9858593 1 9 (106447525666571) box35051_8_gram47 box35051_8_gram48
private theorem box35051_8_gram46_checked : box35051_8_gram46.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram42_right = true :=
  Tree.checkToFrom_split_eq box35051_8_gram46_run box35051_8_gram46_left_eq box35051_8_gram46_right_eq box35051_8_gram47_checked box35051_8_gram48_checked

def box35051_8_gram42 : Tree 11 := .split 5 0x40318193439150919031 5 9 (-117094167465047) box35051_8_gram43 box35051_8_gram46
private theorem box35051_8_gram42_checked : box35051_8_gram42.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box35051_8_gram42_run box35051_8_gram42_left_eq box35051_8_gram42_right_eq box35051_8_gram43_checked box35051_8_gram46_checked

private def box35051_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram41_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_8_gram49_run0 : Option (Grid 11) := box35051_8_gram49_run0Rows.map Grid.ofRows
private theorem box35051_8_gram49_run0_eq : (box35051_8_gram41_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_8_gram49_run0 := by decide +kernel

private theorem box35051_8_gram49_run : box35051_8_gram41_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_8_gram49_run0 :=
  box35051_8_gram49_run0_eq

def box35051_8_gram49 : Tree 11 := .close 1 0x9051
private theorem box35051_8_gram49_checked : box35051_8_gram49.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box35051_8_gram49_run (by decide +kernel)

def box35051_8_gram41 : Tree 11 := .split 0 0x0 1 9 (121817274819010) box35051_8_gram42 box35051_8_gram49
private theorem box35051_8_gram41_checked : box35051_8_gram41.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram39_right = true :=
  Tree.checkToFrom_split_eq box35051_8_gram41_run box35051_8_gram41_left_eq box35051_8_gram41_right_eq box35051_8_gram42_checked box35051_8_gram49_checked

def box35051_8_gram39 : Tree 11 := .split 0 0x0 5 9 (-133639448754139) box35051_8_gram40 box35051_8_gram41
private theorem box35051_8_gram39_checked : box35051_8_gram39.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box35051_8_gram39_run box35051_8_gram39_left_eq box35051_8_gram39_right_eq box35051_8_gram40_checked box35051_8_gram41_checked

def box35051_8_gram1 : Tree 11 := .split 2 0x52635296 1 9 (91077776514132) box35051_8_gram2 box35051_8_gram39
private theorem box35051_8_gram1_checked : box35051_8_gram1.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box35051_8_gram1_run box35051_8_gram1_left_eq box35051_8_gram1_right_eq box35051_8_gram2_checked box35051_8_gram39_checked

private def box35051_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram0_right.bind (run row35051Orientation.signs 2 0x86958593))).map Grid.toRows)
private def box35051_8_gram50_run0 : Option (Grid 11) := box35051_8_gram50_run0Rows.map Grid.ofRows
private theorem box35051_8_gram50_run0_eq : (box35051_8_gram0_right.bind (run row35051Orientation.signs 2 0x86958593)) = box35051_8_gram50_run0 := by decide +kernel

private theorem box35051_8_gram50_run : box35051_8_gram0_right.bind (run row35051Orientation.signs 2 0x86958593) = box35051_8_gram50_run0 :=
  box35051_8_gram50_run0_eq

private def box35051_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram50_run0 0 0 1 9 (113842649714342) false).map Grid.toRows)
private def box35051_8_gram50_left : Option (Grid 11) := box35051_8_gram50_leftRows.map Grid.ofRows
private theorem box35051_8_gram50_left_eq : splitChild? row35051Orientation.signs box35051_8_gram50_run0 0 0 1 9 (113842649714342) false = box35051_8_gram50_left := by decide +kernel

private def box35051_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram50_run0 0 0 1 9 (113842649714342) true).map Grid.toRows)
private def box35051_8_gram50_right : Option (Grid 11) := box35051_8_gram50_rightRows.map Grid.ofRows
private theorem box35051_8_gram50_right_eq : splitChild? row35051Orientation.signs box35051_8_gram50_run0 0 0 1 9 (113842649714342) true = box35051_8_gram50_right := by decide +kernel

private theorem box35051_8_gram51_run : box35051_8_gram50_left.bind (run row35051Orientation.signs 0 0x0) = box35051_8_gram50_left :=
  run_from_zero row35051Orientation.signs 0 box35051_8_gram50_left

private def box35051_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram50_left 0 0 5 9 (-51780069501776) false).map Grid.toRows)
private def box35051_8_gram51_left : Option (Grid 11) := box35051_8_gram51_leftRows.map Grid.ofRows
private theorem box35051_8_gram51_left_eq : splitChild? row35051Orientation.signs box35051_8_gram50_left 0 0 5 9 (-51780069501776) false = box35051_8_gram51_left := by decide +kernel

private def box35051_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram50_left 0 0 5 9 (-51780069501776) true).map Grid.toRows)
private def box35051_8_gram51_right : Option (Grid 11) := box35051_8_gram51_rightRows.map Grid.ofRows
private theorem box35051_8_gram51_right_eq : splitChild? row35051Orientation.signs box35051_8_gram50_left 0 0 5 9 (-51780069501776) true = box35051_8_gram51_right := by decide +kernel

private def box35051_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram51_left.bind (run row35051Orientation.signs 2 0xa9858593))).map Grid.toRows)
private def box35051_8_gram52_run0 : Option (Grid 11) := box35051_8_gram52_run0Rows.map Grid.ofRows
private theorem box35051_8_gram52_run0_eq : (box35051_8_gram51_left.bind (run row35051Orientation.signs 2 0xa9858593)) = box35051_8_gram52_run0 := by decide +kernel

private theorem box35051_8_gram52_run : box35051_8_gram51_left.bind (run row35051Orientation.signs 2 0xa9858593) = box35051_8_gram52_run0 :=
  box35051_8_gram52_run0_eq

private def box35051_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram52_run0 0 0 1 9 (71720714809358) false).map Grid.toRows)
private def box35051_8_gram52_left : Option (Grid 11) := box35051_8_gram52_leftRows.map Grid.ofRows
private theorem box35051_8_gram52_left_eq : splitChild? row35051Orientation.signs box35051_8_gram52_run0 0 0 1 9 (71720714809358) false = box35051_8_gram52_left := by decide +kernel

private def box35051_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram52_run0 0 0 1 9 (71720714809358) true).map Grid.toRows)
private def box35051_8_gram52_right : Option (Grid 11) := box35051_8_gram52_rightRows.map Grid.ofRows
private theorem box35051_8_gram52_right_eq : splitChild? row35051Orientation.signs box35051_8_gram52_run0 0 0 1 9 (71720714809358) true = box35051_8_gram52_right := by decide +kernel

private def box35051_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram52_left.bind (run row35051Orientation.signs 8 0x542042a7a296a69552639253a981a4813250a195a9855263854153415490a1905210a0958193a08343918091509140919031))).map Grid.toRows)
private def box35051_8_gram53_run0 : Option (Grid 11) := box35051_8_gram53_run0Rows.map Grid.ofRows
private theorem box35051_8_gram53_run0_eq : (box35051_8_gram52_left.bind (run row35051Orientation.signs 8 0x542042a7a296a69552639253a981a4813250a195a9855263854153415490a1905210a0958193a08343918091509140919031)) = box35051_8_gram53_run0 := by decide +kernel

private def box35051_8_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram53_run0.bind (run row35051Orientation.signs 8 0x542042a7a296a69552639253a981a4813250a195a9855263854153415490a1905210))).map Grid.toRows)
private def box35051_8_gram53_run8 : Option (Grid 11) := box35051_8_gram53_run8Rows.map Grid.ofRows
private theorem box35051_8_gram53_run8_eq : (box35051_8_gram53_run0.bind (run row35051Orientation.signs 8 0x542042a7a296a69552639253a981a4813250a195a9855263854153415490a1905210)) = box35051_8_gram53_run8 := by decide +kernel

private def box35051_8_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram53_run8.bind (run row35051Orientation.signs 8 0x542042a7a296a69552639253a981a4813250))).map Grid.toRows)
private def box35051_8_gram53_run16 : Option (Grid 11) := box35051_8_gram53_run16Rows.map Grid.ofRows
private theorem box35051_8_gram53_run16_eq : (box35051_8_gram53_run8.bind (run row35051Orientation.signs 8 0x542042a7a296a69552639253a981a4813250)) = box35051_8_gram53_run16 := by decide +kernel

private def box35051_8_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram53_run16.bind (run row35051Orientation.signs 1 0x5420))).map Grid.toRows)
private def box35051_8_gram53_run24 : Option (Grid 11) := box35051_8_gram53_run24Rows.map Grid.ofRows
private theorem box35051_8_gram53_run24_eq : (box35051_8_gram53_run16.bind (run row35051Orientation.signs 1 0x5420)) = box35051_8_gram53_run24 := by decide +kernel

private theorem box35051_8_gram53_run : box35051_8_gram52_left.bind (run row35051Orientation.signs 25 0x542042a7a296a69552639253a981a4813250a195a9855263854153415490a1905210a0958193a08343918091509140919031) = box35051_8_gram53_run24 :=
  run_from_eq row35051Orientation.signs 8 17 0x542042a7a296a69552639253a981a4813250a195a9855263854153415490a1905210a0958193a08343918091509140919031 box35051_8_gram53_run0_eq (run_from_eq row35051Orientation.signs 8 9 0x542042a7a296a69552639253a981a4813250a195a9855263854153415490a1905210 box35051_8_gram53_run8_eq (run_from_eq row35051Orientation.signs 8 1 0x542042a7a296a69552639253a981a4813250 box35051_8_gram53_run16_eq (box35051_8_gram53_run24_eq)))

def box35051_8_gram53 : Tree 11 := .close 25 0x542042a7a296a69552639253a981a4813250a195a9855263854153415490a1905210a0958193a08343918091509140919031
private theorem box35051_8_gram53_checked : box35051_8_gram53.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box35051_8_gram53_run (by decide +kernel)

private def box35051_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram52_right.bind (run row35051Orientation.signs 3 0x403143919031))).map Grid.toRows)
private def box35051_8_gram54_run0 : Option (Grid 11) := box35051_8_gram54_run0Rows.map Grid.ofRows
private theorem box35051_8_gram54_run0_eq : (box35051_8_gram52_right.bind (run row35051Orientation.signs 3 0x403143919031)) = box35051_8_gram54_run0 := by decide +kernel

private theorem box35051_8_gram54_run : box35051_8_gram52_right.bind (run row35051Orientation.signs 3 0x403143919031) = box35051_8_gram54_run0 :=
  box35051_8_gram54_run0_eq

private def box35051_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram54_run0 0 0 5 9 (-76164477838865) false).map Grid.toRows)
private def box35051_8_gram54_left : Option (Grid 11) := box35051_8_gram54_leftRows.map Grid.ofRows
private theorem box35051_8_gram54_left_eq : splitChild? row35051Orientation.signs box35051_8_gram54_run0 0 0 5 9 (-76164477838865) false = box35051_8_gram54_left := by decide +kernel

private def box35051_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram54_run0 0 0 5 9 (-76164477838865) true).map Grid.toRows)
private def box35051_8_gram54_right : Option (Grid 11) := box35051_8_gram54_rightRows.map Grid.ofRows
private theorem box35051_8_gram54_right_eq : splitChild? row35051Orientation.signs box35051_8_gram54_run0 0 0 5 9 (-76164477838865) true = box35051_8_gram54_right := by decide +kernel

private def box35051_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram54_left.bind (run row35051Orientation.signs 2 0xa395a985))).map Grid.toRows)
private def box35051_8_gram55_run0 : Option (Grid 11) := box35051_8_gram55_run0Rows.map Grid.ofRows
private theorem box35051_8_gram55_run0_eq : (box35051_8_gram54_left.bind (run row35051Orientation.signs 2 0xa395a985)) = box35051_8_gram55_run0 := by decide +kernel

private theorem box35051_8_gram55_run : box35051_8_gram54_left.bind (run row35051Orientation.signs 2 0xa395a985) = box35051_8_gram55_run0 :=
  box35051_8_gram55_run0_eq

private def box35051_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram55_run0 0 0 1 9 (92781682261850) false).map Grid.toRows)
private def box35051_8_gram55_left : Option (Grid 11) := box35051_8_gram55_leftRows.map Grid.ofRows
private theorem box35051_8_gram55_left_eq : splitChild? row35051Orientation.signs box35051_8_gram55_run0 0 0 1 9 (92781682261850) false = box35051_8_gram55_left := by decide +kernel

private def box35051_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram55_run0 0 0 1 9 (92781682261850) true).map Grid.toRows)
private def box35051_8_gram55_right : Option (Grid 11) := box35051_8_gram55_rightRows.map Grid.ofRows
private theorem box35051_8_gram55_right_eq : splitChild? row35051Orientation.signs box35051_8_gram55_run0 0 0 1 9 (92781682261850) true = box35051_8_gram55_right := by decide +kernel

private def box35051_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram55_left.bind (run row35051Orientation.signs 8 0x542042a7a296a695a98552638541a490549092503250a095a985859381935263539150919031))).map Grid.toRows)
private def box35051_8_gram56_run0 : Option (Grid 11) := box35051_8_gram56_run0Rows.map Grid.ofRows
private theorem box35051_8_gram56_run0_eq : (box35051_8_gram55_left.bind (run row35051Orientation.signs 8 0x542042a7a296a695a98552638541a490549092503250a095a985859381935263539150919031)) = box35051_8_gram56_run0 := by decide +kernel

private def box35051_8_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram56_run0.bind (run row35051Orientation.signs 8 0x542042a7a296a695a98552638541a490549092503250))).map Grid.toRows)
private def box35051_8_gram56_run8 : Option (Grid 11) := box35051_8_gram56_run8Rows.map Grid.ofRows
private theorem box35051_8_gram56_run8_eq : (box35051_8_gram56_run0.bind (run row35051Orientation.signs 8 0x542042a7a296a695a98552638541a490549092503250)) = box35051_8_gram56_run8 := by decide +kernel

private def box35051_8_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram56_run8.bind (run row35051Orientation.signs 3 0x542042a7a296))).map Grid.toRows)
private def box35051_8_gram56_run16 : Option (Grid 11) := box35051_8_gram56_run16Rows.map Grid.ofRows
private theorem box35051_8_gram56_run16_eq : (box35051_8_gram56_run8.bind (run row35051Orientation.signs 3 0x542042a7a296)) = box35051_8_gram56_run16 := by decide +kernel

private theorem box35051_8_gram56_run : box35051_8_gram55_left.bind (run row35051Orientation.signs 19 0x542042a7a296a695a98552638541a490549092503250a095a985859381935263539150919031) = box35051_8_gram56_run16 :=
  run_from_eq row35051Orientation.signs 8 11 0x542042a7a296a695a98552638541a490549092503250a095a985859381935263539150919031 box35051_8_gram56_run0_eq (run_from_eq row35051Orientation.signs 8 3 0x542042a7a296a695a98552638541a490549092503250 box35051_8_gram56_run8_eq (box35051_8_gram56_run16_eq))

def box35051_8_gram56 : Tree 11 := .close 19 0x542042a7a296a695a98552638541a490549092503250a095a985859381935263539150919031
private theorem box35051_8_gram56_checked : box35051_8_gram56.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram55_left = true :=
  Tree.checkToFrom_close_eq box35051_8_gram56_run (by decide +kernel)

private def box35051_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram55_right.bind (run row35051Orientation.signs 8 0x80914031a09584938193a0834391809150919031))).map Grid.toRows)
private def box35051_8_gram57_run0 : Option (Grid 11) := box35051_8_gram57_run0Rows.map Grid.ofRows
private theorem box35051_8_gram57_run0_eq : (box35051_8_gram55_right.bind (run row35051Orientation.signs 8 0x80914031a09584938193a0834391809150919031)) = box35051_8_gram57_run0 := by decide +kernel

private def box35051_8_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram57_run0.bind (run row35051Orientation.signs 2 0x80914031))).map Grid.toRows)
private def box35051_8_gram57_run8 : Option (Grid 11) := box35051_8_gram57_run8Rows.map Grid.ofRows
private theorem box35051_8_gram57_run8_eq : (box35051_8_gram57_run0.bind (run row35051Orientation.signs 2 0x80914031)) = box35051_8_gram57_run8 := by decide +kernel

private theorem box35051_8_gram57_run : box35051_8_gram55_right.bind (run row35051Orientation.signs 10 0x80914031a09584938193a0834391809150919031) = box35051_8_gram57_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x80914031a09584938193a0834391809150919031 box35051_8_gram57_run0_eq (box35051_8_gram57_run8_eq)

private def box35051_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram57_run8 0 0 5 9 (-88356682007410) false).map Grid.toRows)
private def box35051_8_gram57_left : Option (Grid 11) := box35051_8_gram57_leftRows.map Grid.ofRows
private theorem box35051_8_gram57_left_eq : splitChild? row35051Orientation.signs box35051_8_gram57_run8 0 0 5 9 (-88356682007410) false = box35051_8_gram57_left := by decide +kernel

private def box35051_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram57_run8 0 0 5 9 (-88356682007410) true).map Grid.toRows)
private def box35051_8_gram57_right : Option (Grid 11) := box35051_8_gram57_rightRows.map Grid.ofRows
private theorem box35051_8_gram57_right_eq : splitChild? row35051Orientation.signs box35051_8_gram57_run8 0 0 5 9 (-88356682007410) true = box35051_8_gram57_right := by decide +kernel

private def box35051_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram57_left.bind (run row35051Orientation.signs 8 0x62535243546253423240642042a76094a26352636481a480a3985296a695869563956195a095a985859350915490))).map Grid.toRows)
private def box35051_8_gram58_run0 : Option (Grid 11) := box35051_8_gram58_run0Rows.map Grid.ofRows
private theorem box35051_8_gram58_run0_eq : (box35051_8_gram57_left.bind (run row35051Orientation.signs 8 0x62535243546253423240642042a76094a26352636481a480a3985296a695869563956195a095a985859350915490)) = box35051_8_gram58_run0 := by decide +kernel

private def box35051_8_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram58_run0.bind (run row35051Orientation.signs 8 0x62535243546253423240642042a76094a26352636481a480a3985296a695))).map Grid.toRows)
private def box35051_8_gram58_run8 : Option (Grid 11) := box35051_8_gram58_run8Rows.map Grid.ofRows
private theorem box35051_8_gram58_run8_eq : (box35051_8_gram58_run0.bind (run row35051Orientation.signs 8 0x62535243546253423240642042a76094a26352636481a480a3985296a695)) = box35051_8_gram58_run8 := by decide +kernel

private def box35051_8_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram58_run8.bind (run row35051Orientation.signs 7 0x62535243546253423240642042a7))).map Grid.toRows)
private def box35051_8_gram58_run16 : Option (Grid 11) := box35051_8_gram58_run16Rows.map Grid.ofRows
private theorem box35051_8_gram58_run16_eq : (box35051_8_gram58_run8.bind (run row35051Orientation.signs 7 0x62535243546253423240642042a7)) = box35051_8_gram58_run16 := by decide +kernel

private theorem box35051_8_gram58_run : box35051_8_gram57_left.bind (run row35051Orientation.signs 23 0x62535243546253423240642042a76094a26352636481a480a3985296a695869563956195a095a985859350915490) = box35051_8_gram58_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x62535243546253423240642042a76094a26352636481a480a3985296a695869563956195a095a985859350915490 box35051_8_gram58_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x62535243546253423240642042a76094a26352636481a480a3985296a695 box35051_8_gram58_run8_eq (box35051_8_gram58_run16_eq))

def box35051_8_gram58 : Tree 11 := .close 23 0x62535243546253423240642042a76094a26352636481a480a3985296a695869563956195a095a985859350915490
private theorem box35051_8_gram58_checked : box35051_8_gram58.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box35051_8_gram58_run (by decide +kernel)

private def box35051_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram57_right.bind (run row35051Orientation.signs 8 0x42a7a296a695a985a2748541a49054909250425042a7a295a095a98552638591549153915091a480))).map Grid.toRows)
private def box35051_8_gram59_run0 : Option (Grid 11) := box35051_8_gram59_run0Rows.map Grid.ofRows
private theorem box35051_8_gram59_run0_eq : (box35051_8_gram57_right.bind (run row35051Orientation.signs 8 0x42a7a296a695a985a2748541a49054909250425042a7a295a095a98552638591549153915091a480)) = box35051_8_gram59_run0 := by decide +kernel

private def box35051_8_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram59_run0.bind (run row35051Orientation.signs 8 0x42a7a296a695a985a2748541a49054909250425042a7a295))).map Grid.toRows)
private def box35051_8_gram59_run8 : Option (Grid 11) := box35051_8_gram59_run8Rows.map Grid.ofRows
private theorem box35051_8_gram59_run8_eq : (box35051_8_gram59_run0.bind (run row35051Orientation.signs 8 0x42a7a296a695a985a2748541a49054909250425042a7a295)) = box35051_8_gram59_run8 := by decide +kernel

private def box35051_8_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram59_run8.bind (run row35051Orientation.signs 4 0x42a7a296a695a985))).map Grid.toRows)
private def box35051_8_gram59_run16 : Option (Grid 11) := box35051_8_gram59_run16Rows.map Grid.ofRows
private theorem box35051_8_gram59_run16_eq : (box35051_8_gram59_run8.bind (run row35051Orientation.signs 4 0x42a7a296a695a985)) = box35051_8_gram59_run16 := by decide +kernel

private theorem box35051_8_gram59_run : box35051_8_gram57_right.bind (run row35051Orientation.signs 20 0x42a7a296a695a985a2748541a49054909250425042a7a295a095a98552638591549153915091a480) = box35051_8_gram59_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x42a7a296a695a985a2748541a49054909250425042a7a295a095a98552638591549153915091a480 box35051_8_gram59_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x42a7a296a695a985a2748541a49054909250425042a7a295 box35051_8_gram59_run8_eq (box35051_8_gram59_run16_eq))

def box35051_8_gram59 : Tree 11 := .close 20 0x42a7a296a695a985a2748541a49054909250425042a7a295a095a98552638591549153915091a480
private theorem box35051_8_gram59_checked : box35051_8_gram59.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box35051_8_gram59_run (by decide +kernel)

def box35051_8_gram57 : Tree 11 := .split 10 0x80914031a09584938193a0834391809150919031 5 9 (-88356682007410) box35051_8_gram58 box35051_8_gram59
private theorem box35051_8_gram57_checked : box35051_8_gram57.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram55_right = true :=
  Tree.checkToFrom_split_eq box35051_8_gram57_run box35051_8_gram57_left_eq box35051_8_gram57_right_eq box35051_8_gram58_checked box35051_8_gram59_checked

def box35051_8_gram55 : Tree 11 := .split 2 0xa395a985 1 9 (92781682261850) box35051_8_gram56 box35051_8_gram57
private theorem box35051_8_gram55_checked : box35051_8_gram55.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram54_left = true :=
  Tree.checkToFrom_split_eq box35051_8_gram55_run box35051_8_gram55_left_eq box35051_8_gram55_right_eq box35051_8_gram56_checked box35051_8_gram57_checked

private def box35051_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram54_right.bind (run row35051Orientation.signs 8 0x524042a7a493a2635263a6533250a398a395a98585935263534154905091))).map Grid.toRows)
private def box35051_8_gram60_run0 : Option (Grid 11) := box35051_8_gram60_run0Rows.map Grid.ofRows
private theorem box35051_8_gram60_run0_eq : (box35051_8_gram54_right.bind (run row35051Orientation.signs 8 0x524042a7a493a2635263a6533250a398a395a98585935263534154905091)) = box35051_8_gram60_run0 := by decide +kernel

private def box35051_8_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram60_run0.bind (run row35051Orientation.signs 7 0x524042a7a493a2635263a6533250))).map Grid.toRows)
private def box35051_8_gram60_run8 : Option (Grid 11) := box35051_8_gram60_run8Rows.map Grid.ofRows
private theorem box35051_8_gram60_run8_eq : (box35051_8_gram60_run0.bind (run row35051Orientation.signs 7 0x524042a7a493a2635263a6533250)) = box35051_8_gram60_run8 := by decide +kernel

private theorem box35051_8_gram60_run : box35051_8_gram54_right.bind (run row35051Orientation.signs 15 0x524042a7a493a2635263a6533250a398a395a98585935263534154905091) = box35051_8_gram60_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x524042a7a493a2635263a6533250a398a395a98585935263534154905091 box35051_8_gram60_run0_eq (box35051_8_gram60_run8_eq)

def box35051_8_gram60 : Tree 11 := .close 15 0x524042a7a493a2635263a6533250a398a395a98585935263534154905091
private theorem box35051_8_gram60_checked : box35051_8_gram60.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box35051_8_gram60_run (by decide +kernel)

def box35051_8_gram54 : Tree 11 := .split 3 0x403143919031 5 9 (-76164477838865) box35051_8_gram55 box35051_8_gram60
private theorem box35051_8_gram54_checked : box35051_8_gram54.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram52_right = true :=
  Tree.checkToFrom_split_eq box35051_8_gram54_run box35051_8_gram54_left_eq box35051_8_gram54_right_eq box35051_8_gram55_checked box35051_8_gram60_checked

def box35051_8_gram52 : Tree 11 := .split 2 0xa9858593 1 9 (71720714809358) box35051_8_gram53 box35051_8_gram54
private theorem box35051_8_gram52_checked : box35051_8_gram52.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram51_left = true :=
  Tree.checkToFrom_split_eq box35051_8_gram52_run box35051_8_gram52_left_eq box35051_8_gram52_right_eq box35051_8_gram53_checked box35051_8_gram54_checked

private def box35051_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram51_right.bind (run row35051Orientation.signs 8 0x42a7a296a274a4934263a6539253645154904350325061a9a39842a7a98352635031a490a23053a9a398a395a195a095a983a398a395a983a398a395a965a653a398a965a653a398a983a398a365a065a695a985a68585935091))).map Grid.toRows)
private def box35051_8_gram61_run0 : Option (Grid 11) := box35051_8_gram61_run0Rows.map Grid.ofRows
private theorem box35051_8_gram61_run0_eq : (box35051_8_gram51_right.bind (run row35051Orientation.signs 8 0x42a7a296a274a4934263a6539253645154904350325061a9a39842a7a98352635031a490a23053a9a398a395a195a095a983a398a395a983a398a395a965a653a398a965a653a398a983a398a365a065a695a985a68585935091)) = box35051_8_gram61_run0 := by decide +kernel

private def box35051_8_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram61_run0.bind (run row35051Orientation.signs 8 0x42a7a296a274a4934263a6539253645154904350325061a9a39842a7a98352635031a490a23053a9a398a395a195a095a983a398a395a983a398a395a965a653a398a965a653a398a983))).map Grid.toRows)
private def box35051_8_gram61_run8 : Option (Grid 11) := box35051_8_gram61_run8Rows.map Grid.ofRows
private theorem box35051_8_gram61_run8_eq : (box35051_8_gram61_run0.bind (run row35051Orientation.signs 8 0x42a7a296a274a4934263a6539253645154904350325061a9a39842a7a98352635031a490a23053a9a398a395a195a095a983a398a395a983a398a395a965a653a398a965a653a398a983)) = box35051_8_gram61_run8 := by decide +kernel

private def box35051_8_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram61_run8.bind (run row35051Orientation.signs 8 0x42a7a296a274a4934263a6539253645154904350325061a9a39842a7a98352635031a490a23053a9a398a395a195a095a983a398a395a983a398))).map Grid.toRows)
private def box35051_8_gram61_run16 : Option (Grid 11) := box35051_8_gram61_run16Rows.map Grid.ofRows
private theorem box35051_8_gram61_run16_eq : (box35051_8_gram61_run8.bind (run row35051Orientation.signs 8 0x42a7a296a274a4934263a6539253645154904350325061a9a39842a7a98352635031a490a23053a9a398a395a195a095a983a398a395a983a398)) = box35051_8_gram61_run16 := by decide +kernel

private def box35051_8_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram61_run16.bind (run row35051Orientation.signs 8 0x42a7a296a274a4934263a6539253645154904350325061a9a39842a7a98352635031a490a23053a9a398))).map Grid.toRows)
private def box35051_8_gram61_run24 : Option (Grid 11) := box35051_8_gram61_run24Rows.map Grid.ofRows
private theorem box35051_8_gram61_run24_eq : (box35051_8_gram61_run16.bind (run row35051Orientation.signs 8 0x42a7a296a274a4934263a6539253645154904350325061a9a39842a7a98352635031a490a23053a9a398)) = box35051_8_gram61_run24 := by decide +kernel

private def box35051_8_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram61_run24.bind (run row35051Orientation.signs 8 0x42a7a296a274a4934263a6539253645154904350325061a9a398))).map Grid.toRows)
private def box35051_8_gram61_run32 : Option (Grid 11) := box35051_8_gram61_run32Rows.map Grid.ofRows
private theorem box35051_8_gram61_run32_eq : (box35051_8_gram61_run24.bind (run row35051Orientation.signs 8 0x42a7a296a274a4934263a6539253645154904350325061a9a398)) = box35051_8_gram61_run32 := by decide +kernel

private def box35051_8_gram61_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram61_run32.bind (run row35051Orientation.signs 5 0x42a7a296a274a4934263))).map Grid.toRows)
private def box35051_8_gram61_run40 : Option (Grid 11) := box35051_8_gram61_run40Rows.map Grid.ofRows
private theorem box35051_8_gram61_run40_eq : (box35051_8_gram61_run32.bind (run row35051Orientation.signs 5 0x42a7a296a274a4934263)) = box35051_8_gram61_run40 := by decide +kernel

private theorem box35051_8_gram61_run : box35051_8_gram51_right.bind (run row35051Orientation.signs 45 0x42a7a296a274a4934263a6539253645154904350325061a9a39842a7a98352635031a490a23053a9a398a395a195a095a983a398a395a983a398a395a965a653a398a965a653a398a983a398a365a065a695a985a68585935091) = box35051_8_gram61_run40 :=
  run_from_eq row35051Orientation.signs 8 37 0x42a7a296a274a4934263a6539253645154904350325061a9a39842a7a98352635031a490a23053a9a398a395a195a095a983a398a395a983a398a395a965a653a398a965a653a398a983a398a365a065a695a985a68585935091 box35051_8_gram61_run0_eq (run_from_eq row35051Orientation.signs 8 29 0x42a7a296a274a4934263a6539253645154904350325061a9a39842a7a98352635031a490a23053a9a398a395a195a095a983a398a395a983a398a395a965a653a398a965a653a398a983 box35051_8_gram61_run8_eq (run_from_eq row35051Orientation.signs 8 21 0x42a7a296a274a4934263a6539253645154904350325061a9a39842a7a98352635031a490a23053a9a398a395a195a095a983a398a395a983a398 box35051_8_gram61_run16_eq (run_from_eq row35051Orientation.signs 8 13 0x42a7a296a274a4934263a6539253645154904350325061a9a39842a7a98352635031a490a23053a9a398 box35051_8_gram61_run24_eq (run_from_eq row35051Orientation.signs 8 5 0x42a7a296a274a4934263a6539253645154904350325061a9a398 box35051_8_gram61_run32_eq (box35051_8_gram61_run40_eq)))))

def box35051_8_gram61 : Tree 11 := .close 45 0x42a7a296a274a4934263a6539253645154904350325061a9a39842a7a98352635031a490a23053a9a398a395a195a095a983a398a395a983a398a395a965a653a398a965a653a398a983a398a365a065a695a985a68585935091
private theorem box35051_8_gram61_checked : box35051_8_gram61.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram51_right = true :=
  Tree.checkToFrom_close_eq box35051_8_gram61_run (by decide +kernel)

def box35051_8_gram51 : Tree 11 := .split 0 0x0 5 9 (-51780069501776) box35051_8_gram52 box35051_8_gram61
private theorem box35051_8_gram51_checked : box35051_8_gram51.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram50_left = true :=
  Tree.checkToFrom_split_eq box35051_8_gram51_run box35051_8_gram51_left_eq box35051_8_gram51_right_eq box35051_8_gram52_checked box35051_8_gram61_checked

private theorem box35051_8_gram62_run : box35051_8_gram50_right.bind (run row35051Orientation.signs 0 0x0) = box35051_8_gram50_right :=
  run_from_zero row35051Orientation.signs 0 box35051_8_gram50_right

private def box35051_8_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram50_right 0 0 5 9 (-51780069501776) false).map Grid.toRows)
private def box35051_8_gram62_left : Option (Grid 11) := box35051_8_gram62_leftRows.map Grid.ofRows
private theorem box35051_8_gram62_left_eq : splitChild? row35051Orientation.signs box35051_8_gram50_right 0 0 5 9 (-51780069501776) false = box35051_8_gram62_left := by decide +kernel

private def box35051_8_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram50_right 0 0 5 9 (-51780069501776) true).map Grid.toRows)
private def box35051_8_gram62_right : Option (Grid 11) := box35051_8_gram62_rightRows.map Grid.ofRows
private theorem box35051_8_gram62_right_eq : splitChild? row35051Orientation.signs box35051_8_gram50_right 0 0 5 9 (-51780069501776) true = box35051_8_gram62_right := by decide +kernel

private def box35051_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram62_left.bind (run row35051Orientation.signs 1 0x9153))).map Grid.toRows)
private def box35051_8_gram63_run0 : Option (Grid 11) := box35051_8_gram63_run0Rows.map Grid.ofRows
private theorem box35051_8_gram63_run0_eq : (box35051_8_gram62_left.bind (run row35051Orientation.signs 1 0x9153)) = box35051_8_gram63_run0 := by decide +kernel

private theorem box35051_8_gram63_run : box35051_8_gram62_left.bind (run row35051Orientation.signs 1 0x9153) = box35051_8_gram63_run0 :=
  box35051_8_gram63_run0_eq

private def box35051_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram63_run0 0 0 1 9 (151924363528669) false).map Grid.toRows)
private def box35051_8_gram63_left : Option (Grid 11) := box35051_8_gram63_leftRows.map Grid.ofRows
private theorem box35051_8_gram63_left_eq : splitChild? row35051Orientation.signs box35051_8_gram63_run0 0 0 1 9 (151924363528669) false = box35051_8_gram63_left := by decide +kernel

private def box35051_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram63_run0 0 0 1 9 (151924363528669) true).map Grid.toRows)
private def box35051_8_gram63_right : Option (Grid 11) := box35051_8_gram63_rightRows.map Grid.ofRows
private theorem box35051_8_gram63_right_eq : splitChild? row35051Orientation.signs box35051_8_gram63_run0 0 0 1 9 (151924363528669) true = box35051_8_gram63_right := by decide +kernel

private def box35051_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram63_left.bind (run row35051Orientation.signs 7 0x4031804343818193439150919031))).map Grid.toRows)
private def box35051_8_gram64_run0 : Option (Grid 11) := box35051_8_gram64_run0Rows.map Grid.ofRows
private theorem box35051_8_gram64_run0_eq : (box35051_8_gram63_left.bind (run row35051Orientation.signs 7 0x4031804343818193439150919031)) = box35051_8_gram64_run0 := by decide +kernel

private theorem box35051_8_gram64_run : box35051_8_gram63_left.bind (run row35051Orientation.signs 7 0x4031804343818193439150919031) = box35051_8_gram64_run0 :=
  box35051_8_gram64_run0_eq

private def box35051_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram64_run0 0 0 5 9 (-76164477838865) false).map Grid.toRows)
private def box35051_8_gram64_left : Option (Grid 11) := box35051_8_gram64_leftRows.map Grid.ofRows
private theorem box35051_8_gram64_left_eq : splitChild? row35051Orientation.signs box35051_8_gram64_run0 0 0 5 9 (-76164477838865) false = box35051_8_gram64_left := by decide +kernel

private def box35051_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram64_run0 0 0 5 9 (-76164477838865) true).map Grid.toRows)
private def box35051_8_gram64_right : Option (Grid 11) := box35051_8_gram64_rightRows.map Grid.ofRows
private theorem box35051_8_gram64_right_eq : splitChild? row35051Orientation.signs box35051_8_gram64_run0 0 0 5 9 (-76164477838865) true = box35051_8_gram64_right := by decide +kernel

private def box35051_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram64_left.bind (run row35051Orientation.signs 5 0xa0518695a195a9858593))).map Grid.toRows)
private def box35051_8_gram65_run0 : Option (Grid 11) := box35051_8_gram65_run0Rows.map Grid.ofRows
private theorem box35051_8_gram65_run0_eq : (box35051_8_gram64_left.bind (run row35051Orientation.signs 5 0xa0518695a195a9858593)) = box35051_8_gram65_run0 := by decide +kernel

private theorem box35051_8_gram65_run : box35051_8_gram64_left.bind (run row35051Orientation.signs 5 0xa0518695a195a9858593) = box35051_8_gram65_run0 :=
  box35051_8_gram65_run0_eq

private def box35051_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram65_run0 0 0 1 9 (132883506621505) false).map Grid.toRows)
private def box35051_8_gram65_left : Option (Grid 11) := box35051_8_gram65_leftRows.map Grid.ofRows
private theorem box35051_8_gram65_left_eq : splitChild? row35051Orientation.signs box35051_8_gram65_run0 0 0 1 9 (132883506621505) false = box35051_8_gram65_left := by decide +kernel

private def box35051_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_8_gram65_run0 0 0 1 9 (132883506621505) true).map Grid.toRows)
private def box35051_8_gram65_right : Option (Grid 11) := box35051_8_gram65_rightRows.map Grid.ofRows
private theorem box35051_8_gram65_right_eq : splitChild? row35051Orientation.signs box35051_8_gram65_run0 0 0 1 9 (132883506621505) true = box35051_8_gram65_right := by decide +kernel

private def box35051_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram65_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a695706240318490a980a480a09560956094645380435491439150919031))).map Grid.toRows)
private def box35051_8_gram66_run0 : Option (Grid 11) := box35051_8_gram66_run0Rows.map Grid.ofRows
private theorem box35051_8_gram66_run0_eq : (box35051_8_gram65_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a695706240318490a980a480a09560956094645380435491439150919031)) = box35051_8_gram66_run0 := by decide +kernel

private def box35051_8_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram66_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a695706240318490a980a480a095))).map Grid.toRows)
private def box35051_8_gram66_run8 : Option (Grid 11) := box35051_8_gram66_run8Rows.map Grid.ofRows
private theorem box35051_8_gram66_run8_eq : (box35051_8_gram66_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a695706240318490a980a480a095)) = box35051_8_gram66_run8 := by decide +kernel

private def box35051_8_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram66_run8.bind (run row35051Orientation.signs 7 0x32808240324082a742a7a2638740))).map Grid.toRows)
private def box35051_8_gram66_run16 : Option (Grid 11) := box35051_8_gram66_run16Rows.map Grid.ofRows
private theorem box35051_8_gram66_run16_eq : (box35051_8_gram66_run8.bind (run row35051Orientation.signs 7 0x32808240324082a742a7a2638740)) = box35051_8_gram66_run16 := by decide +kernel

private theorem box35051_8_gram66_run : box35051_8_gram65_left.bind (run row35051Orientation.signs 23 0x32808240324082a742a7a2638740a398a695706240318490a980a480a09560956094645380435491439150919031) = box35051_8_gram66_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x32808240324082a742a7a2638740a398a695706240318490a980a480a09560956094645380435491439150919031 box35051_8_gram66_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x32808240324082a742a7a2638740a398a695706240318490a980a480a095 box35051_8_gram66_run8_eq (box35051_8_gram66_run16_eq))

def box35051_8_gram66 : Tree 11 := .close 23 0x32808240324082a742a7a2638740a398a695706240318490a980a480a09560956094645380435491439150919031
private theorem box35051_8_gram66_checked : box35051_8_gram66.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram65_left = true :=
  Tree.checkToFrom_close_eq box35051_8_gram66_run (by decide +kernel)

private def box35051_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram65_right.bind (run row35051Orientation.signs 8 0x842042a7a29592658265a274859352634253408153418031a4908490a980526082305210a0956095609481936453804386915491439150919031))).map Grid.toRows)
private def box35051_8_gram67_run0 : Option (Grid 11) := box35051_8_gram67_run0Rows.map Grid.ofRows
private theorem box35051_8_gram67_run0_eq : (box35051_8_gram65_right.bind (run row35051Orientation.signs 8 0x842042a7a29592658265a274859352634253408153418031a4908490a980526082305210a0956095609481936453804386915491439150919031)) = box35051_8_gram67_run0 := by decide +kernel

private def box35051_8_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram67_run0.bind (run row35051Orientation.signs 8 0x842042a7a29592658265a274859352634253408153418031a4908490a980526082305210a09560956094))).map Grid.toRows)
private def box35051_8_gram67_run8 : Option (Grid 11) := box35051_8_gram67_run8Rows.map Grid.ofRows
private theorem box35051_8_gram67_run8_eq : (box35051_8_gram67_run0.bind (run row35051Orientation.signs 8 0x842042a7a29592658265a274859352634253408153418031a4908490a980526082305210a09560956094)) = box35051_8_gram67_run8 := by decide +kernel

private def box35051_8_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram67_run8.bind (run row35051Orientation.signs 8 0x842042a7a29592658265a274859352634253408153418031a490))).map Grid.toRows)
private def box35051_8_gram67_run16 : Option (Grid 11) := box35051_8_gram67_run16Rows.map Grid.ofRows
private theorem box35051_8_gram67_run16_eq : (box35051_8_gram67_run8.bind (run row35051Orientation.signs 8 0x842042a7a29592658265a274859352634253408153418031a490)) = box35051_8_gram67_run16 := by decide +kernel

private def box35051_8_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram67_run16.bind (run row35051Orientation.signs 5 0x842042a7a29592658265))).map Grid.toRows)
private def box35051_8_gram67_run24 : Option (Grid 11) := box35051_8_gram67_run24Rows.map Grid.ofRows
private theorem box35051_8_gram67_run24_eq : (box35051_8_gram67_run16.bind (run row35051Orientation.signs 5 0x842042a7a29592658265)) = box35051_8_gram67_run24 := by decide +kernel

private theorem box35051_8_gram67_run : box35051_8_gram65_right.bind (run row35051Orientation.signs 29 0x842042a7a29592658265a274859352634253408153418031a4908490a980526082305210a0956095609481936453804386915491439150919031) = box35051_8_gram67_run24 :=
  run_from_eq row35051Orientation.signs 8 21 0x842042a7a29592658265a274859352634253408153418031a4908490a980526082305210a0956095609481936453804386915491439150919031 box35051_8_gram67_run0_eq (run_from_eq row35051Orientation.signs 8 13 0x842042a7a29592658265a274859352634253408153418031a4908490a980526082305210a09560956094 box35051_8_gram67_run8_eq (run_from_eq row35051Orientation.signs 8 5 0x842042a7a29592658265a274859352634253408153418031a490 box35051_8_gram67_run16_eq (box35051_8_gram67_run24_eq)))

def box35051_8_gram67 : Tree 11 := .close 29 0x842042a7a29592658265a274859352634253408153418031a4908490a980526082305210a0956095609481936453804386915491439150919031
private theorem box35051_8_gram67_checked : box35051_8_gram67.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram65_right = true :=
  Tree.checkToFrom_close_eq box35051_8_gram67_run (by decide +kernel)

def box35051_8_gram65 : Tree 11 := .split 5 0xa0518695a195a9858593 1 9 (132883506621505) box35051_8_gram66 box35051_8_gram67
private theorem box35051_8_gram65_checked : box35051_8_gram65.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram64_left = true :=
  Tree.checkToFrom_split_eq box35051_8_gram65_run box35051_8_gram65_left_eq box35051_8_gram65_right_eq box35051_8_gram66_checked box35051_8_gram67_checked

private def box35051_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram64_right.bind (run row35051Orientation.signs 8 0x842042a782969265a263826352635243324042a7a490a983a263a081a398a695a193a983a398a983a398a395a095a983a083a3988695a395a98585935490))).map Grid.toRows)
private def box35051_8_gram68_run0 : Option (Grid 11) := box35051_8_gram68_run0Rows.map Grid.ofRows
private theorem box35051_8_gram68_run0_eq : (box35051_8_gram64_right.bind (run row35051Orientation.signs 8 0x842042a782969265a263826352635243324042a7a490a983a263a081a398a695a193a983a398a983a398a395a095a983a083a3988695a395a98585935490)) = box35051_8_gram68_run0 := by decide +kernel

private def box35051_8_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram68_run0.bind (run row35051Orientation.signs 8 0x842042a782969265a263826352635243324042a7a490a983a263a081a398a695a193a983a398a983a398a395a095))).map Grid.toRows)
private def box35051_8_gram68_run8 : Option (Grid 11) := box35051_8_gram68_run8Rows.map Grid.ofRows
private theorem box35051_8_gram68_run8_eq : (box35051_8_gram68_run0.bind (run row35051Orientation.signs 8 0x842042a782969265a263826352635243324042a7a490a983a263a081a398a695a193a983a398a983a398a395a095)) = box35051_8_gram68_run8 := by decide +kernel

private def box35051_8_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram68_run8.bind (run row35051Orientation.signs 8 0x842042a782969265a263826352635243324042a7a490a983a263a081a398))).map Grid.toRows)
private def box35051_8_gram68_run16 : Option (Grid 11) := box35051_8_gram68_run16Rows.map Grid.ofRows
private theorem box35051_8_gram68_run16_eq : (box35051_8_gram68_run8.bind (run row35051Orientation.signs 8 0x842042a782969265a263826352635243324042a7a490a983a263a081a398)) = box35051_8_gram68_run16 := by decide +kernel

private def box35051_8_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram68_run16.bind (run row35051Orientation.signs 7 0x842042a782969265a26382635263))).map Grid.toRows)
private def box35051_8_gram68_run24 : Option (Grid 11) := box35051_8_gram68_run24Rows.map Grid.ofRows
private theorem box35051_8_gram68_run24_eq : (box35051_8_gram68_run16.bind (run row35051Orientation.signs 7 0x842042a782969265a26382635263)) = box35051_8_gram68_run24 := by decide +kernel

private theorem box35051_8_gram68_run : box35051_8_gram64_right.bind (run row35051Orientation.signs 31 0x842042a782969265a263826352635243324042a7a490a983a263a081a398a695a193a983a398a983a398a395a095a983a083a3988695a395a98585935490) = box35051_8_gram68_run24 :=
  run_from_eq row35051Orientation.signs 8 23 0x842042a782969265a263826352635243324042a7a490a983a263a081a398a695a193a983a398a983a398a395a095a983a083a3988695a395a98585935490 box35051_8_gram68_run0_eq (run_from_eq row35051Orientation.signs 8 15 0x842042a782969265a263826352635243324042a7a490a983a263a081a398a695a193a983a398a983a398a395a095 box35051_8_gram68_run8_eq (run_from_eq row35051Orientation.signs 8 7 0x842042a782969265a263826352635243324042a7a490a983a263a081a398 box35051_8_gram68_run16_eq (box35051_8_gram68_run24_eq)))

def box35051_8_gram68 : Tree 11 := .close 31 0x842042a782969265a263826352635243324042a7a490a983a263a081a398a695a193a983a398a983a398a395a095a983a083a3988695a395a98585935490
private theorem box35051_8_gram68_checked : box35051_8_gram68.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram64_right = true :=
  Tree.checkToFrom_close_eq box35051_8_gram68_run (by decide +kernel)

def box35051_8_gram64 : Tree 11 := .split 7 0x4031804343818193439150919031 5 9 (-76164477838865) box35051_8_gram65 box35051_8_gram68
private theorem box35051_8_gram64_checked : box35051_8_gram64.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram63_left = true :=
  Tree.checkToFrom_split_eq box35051_8_gram64_run box35051_8_gram64_left_eq box35051_8_gram64_right_eq box35051_8_gram65_checked box35051_8_gram68_checked

private def box35051_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram63_right.bind (run row35051Orientation.signs 8 0x42a7a295a2745263925395415431a980a48042808230321082a7a095a9854381a0519541854154318490216087405263a163a6537062438140815341803160318490a3986195a985859381938093804354914391509195319031))).map Grid.toRows)
private def box35051_8_gram69_run0 : Option (Grid 11) := box35051_8_gram69_run0Rows.map Grid.ofRows
private theorem box35051_8_gram69_run0_eq : (box35051_8_gram63_right.bind (run row35051Orientation.signs 8 0x42a7a295a2745263925395415431a980a48042808230321082a7a095a9854381a0519541854154318490216087405263a163a6537062438140815341803160318490a3986195a985859381938093804354914391509195319031)) = box35051_8_gram69_run0 := by decide +kernel

private def box35051_8_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram69_run0.bind (run row35051Orientation.signs 8 0x42a7a295a2745263925395415431a980a48042808230321082a7a095a9854381a0519541854154318490216087405263a163a6537062438140815341803160318490a3986195a9858593))).map Grid.toRows)
private def box35051_8_gram69_run8 : Option (Grid 11) := box35051_8_gram69_run8Rows.map Grid.ofRows
private theorem box35051_8_gram69_run8_eq : (box35051_8_gram69_run0.bind (run row35051Orientation.signs 8 0x42a7a295a2745263925395415431a980a48042808230321082a7a095a9854381a0519541854154318490216087405263a163a6537062438140815341803160318490a3986195a9858593)) = box35051_8_gram69_run8 := by decide +kernel

private def box35051_8_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram69_run8.bind (run row35051Orientation.signs 8 0x42a7a295a2745263925395415431a980a48042808230321082a7a095a9854381a0519541854154318490216087405263a163a653706243814081))).map Grid.toRows)
private def box35051_8_gram69_run16 : Option (Grid 11) := box35051_8_gram69_run16Rows.map Grid.ofRows
private theorem box35051_8_gram69_run16_eq : (box35051_8_gram69_run8.bind (run row35051Orientation.signs 8 0x42a7a295a2745263925395415431a980a48042808230321082a7a095a9854381a0519541854154318490216087405263a163a653706243814081)) = box35051_8_gram69_run16 := by decide +kernel

private def box35051_8_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram69_run16.bind (run row35051Orientation.signs 8 0x42a7a295a2745263925395415431a980a48042808230321082a7a095a9854381a0519541854154318490))).map Grid.toRows)
private def box35051_8_gram69_run24 : Option (Grid 11) := box35051_8_gram69_run24Rows.map Grid.ofRows
private theorem box35051_8_gram69_run24_eq : (box35051_8_gram69_run16.bind (run row35051Orientation.signs 8 0x42a7a295a2745263925395415431a980a48042808230321082a7a095a9854381a0519541854154318490)) = box35051_8_gram69_run24 := by decide +kernel

private def box35051_8_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram69_run24.bind (run row35051Orientation.signs 8 0x42a7a295a2745263925395415431a980a48042808230321082a7))).map Grid.toRows)
private def box35051_8_gram69_run32 : Option (Grid 11) := box35051_8_gram69_run32Rows.map Grid.ofRows
private theorem box35051_8_gram69_run32_eq : (box35051_8_gram69_run24.bind (run row35051Orientation.signs 8 0x42a7a295a2745263925395415431a980a48042808230321082a7)) = box35051_8_gram69_run32 := by decide +kernel

private def box35051_8_gram69_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram69_run32.bind (run row35051Orientation.signs 5 0x42a7a295a27452639253))).map Grid.toRows)
private def box35051_8_gram69_run40 : Option (Grid 11) := box35051_8_gram69_run40Rows.map Grid.ofRows
private theorem box35051_8_gram69_run40_eq : (box35051_8_gram69_run32.bind (run row35051Orientation.signs 5 0x42a7a295a27452639253)) = box35051_8_gram69_run40 := by decide +kernel

private theorem box35051_8_gram69_run : box35051_8_gram63_right.bind (run row35051Orientation.signs 45 0x42a7a295a2745263925395415431a980a48042808230321082a7a095a9854381a0519541854154318490216087405263a163a6537062438140815341803160318490a3986195a985859381938093804354914391509195319031) = box35051_8_gram69_run40 :=
  run_from_eq row35051Orientation.signs 8 37 0x42a7a295a2745263925395415431a980a48042808230321082a7a095a9854381a0519541854154318490216087405263a163a6537062438140815341803160318490a3986195a985859381938093804354914391509195319031 box35051_8_gram69_run0_eq (run_from_eq row35051Orientation.signs 8 29 0x42a7a295a2745263925395415431a980a48042808230321082a7a095a9854381a0519541854154318490216087405263a163a6537062438140815341803160318490a3986195a9858593 box35051_8_gram69_run8_eq (run_from_eq row35051Orientation.signs 8 21 0x42a7a295a2745263925395415431a980a48042808230321082a7a095a9854381a0519541854154318490216087405263a163a653706243814081 box35051_8_gram69_run16_eq (run_from_eq row35051Orientation.signs 8 13 0x42a7a295a2745263925395415431a980a48042808230321082a7a095a9854381a0519541854154318490 box35051_8_gram69_run24_eq (run_from_eq row35051Orientation.signs 8 5 0x42a7a295a2745263925395415431a980a48042808230321082a7 box35051_8_gram69_run32_eq (box35051_8_gram69_run40_eq)))))

def box35051_8_gram69 : Tree 11 := .close 45 0x42a7a295a2745263925395415431a980a48042808230321082a7a095a9854381a0519541854154318490216087405263a163a6537062438140815341803160318490a3986195a985859381938093804354914391509195319031
private theorem box35051_8_gram69_checked : box35051_8_gram69.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram63_right = true :=
  Tree.checkToFrom_close_eq box35051_8_gram69_run (by decide +kernel)

def box35051_8_gram63 : Tree 11 := .split 1 0x9153 1 9 (151924363528669) box35051_8_gram64 box35051_8_gram69
private theorem box35051_8_gram63_checked : box35051_8_gram63.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram62_left = true :=
  Tree.checkToFrom_split_eq box35051_8_gram63_run box35051_8_gram63_left_eq box35051_8_gram63_right_eq box35051_8_gram64_checked box35051_8_gram69_checked

private def box35051_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram62_right.bind (run row35051Orientation.signs 8 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983a263a6539253a031a49085a963a953a9a398a395a193a983526353a9a398a395a095a983a083a398a395a983a398a395a965a653a398a965a653a398a983a398a965a365a653a398a695a985a6858593))).map Grid.toRows)
private def box35051_8_gram70_run0 : Option (Grid 11) := box35051_8_gram70_run0Rows.map Grid.ofRows
private theorem box35051_8_gram70_run0_eq : (box35051_8_gram62_right.bind (run row35051Orientation.signs 8 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983a263a6539253a031a49085a963a953a9a398a395a193a983526353a9a398a395a095a983a083a398a395a983a398a395a965a653a398a965a653a398a983a398a965a365a653a398a695a985a6858593)) = box35051_8_gram70_run0 := by decide +kernel

private def box35051_8_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram70_run0.bind (run row35051Orientation.signs 8 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983a263a6539253a031a49085a963a953a9a398a395a193a983526353a9a398a395a095a983a083a398a395a983a398a395a965a653a398a965a653a398a983a398))).map Grid.toRows)
private def box35051_8_gram70_run8 : Option (Grid 11) := box35051_8_gram70_run8Rows.map Grid.ofRows
private theorem box35051_8_gram70_run8_eq : (box35051_8_gram70_run0.bind (run row35051Orientation.signs 8 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983a263a6539253a031a49085a963a953a9a398a395a193a983526353a9a398a395a095a983a083a398a395a983a398a395a965a653a398a965a653a398a983a398)) = box35051_8_gram70_run8 := by decide +kernel

private def box35051_8_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram70_run8.bind (run row35051Orientation.signs 8 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983a263a6539253a031a49085a963a953a9a398a395a193a983526353a9a398a395a095a983a083a398a395a983a398a395))).map Grid.toRows)
private def box35051_8_gram70_run16 : Option (Grid 11) := box35051_8_gram70_run16Rows.map Grid.ofRows
private theorem box35051_8_gram70_run16_eq : (box35051_8_gram70_run8.bind (run row35051Orientation.signs 8 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983a263a6539253a031a49085a963a953a9a398a395a193a983526353a9a398a395a095a983a083a398a395a983a398a395)) = box35051_8_gram70_run16 := by decide +kernel

private def box35051_8_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram70_run16.bind (run row35051Orientation.signs 8 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983a263a6539253a031a49085a963a953a9a398a395a193a983526353a9a398a395))).map Grid.toRows)
private def box35051_8_gram70_run24 : Option (Grid 11) := box35051_8_gram70_run24Rows.map Grid.ofRows
private theorem box35051_8_gram70_run24_eq : (box35051_8_gram70_run16.bind (run row35051Orientation.signs 8 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983a263a6539253a031a49085a963a953a9a398a395a193a983526353a9a398a395)) = box35051_8_gram70_run24 := by decide +kernel

private def box35051_8_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram70_run24.bind (run row35051Orientation.signs 8 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983a263a6539253a031a49085a963a953a9))).map Grid.toRows)
private def box35051_8_gram70_run32 : Option (Grid 11) := box35051_8_gram70_run32Rows.map Grid.ofRows
private theorem box35051_8_gram70_run32_eq : (box35051_8_gram70_run24.bind (run row35051Orientation.signs 8 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983a263a6539253a031a49085a963a953a9)) = box35051_8_gram70_run32 := by decide +kernel

private def box35051_8_gram70_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram70_run32.bind (run row35051Orientation.signs 8 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983))).map Grid.toRows)
private def box35051_8_gram70_run40 : Option (Grid 11) := box35051_8_gram70_run40Rows.map Grid.ofRows
private theorem box35051_8_gram70_run40_eq : (box35051_8_gram70_run32.bind (run row35051Orientation.signs 8 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983)) = box35051_8_gram70_run40 := by decide +kernel

private def box35051_8_gram70_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram70_run40.bind (run row35051Orientation.signs 8 0x804282412130321042a7a296829621848193a6539153a4909240))).map Grid.toRows)
private def box35051_8_gram70_run48 : Option (Grid 11) := box35051_8_gram70_run48Rows.map Grid.ofRows
private theorem box35051_8_gram70_run48_eq : (box35051_8_gram70_run40.bind (run row35051Orientation.signs 8 0x804282412130321042a7a296829621848193a6539153a4909240)) = box35051_8_gram70_run48 := by decide +kernel

private def box35051_8_gram70_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_8_gram70_run48.bind (run row35051Orientation.signs 5 0x804282412130321042a7))).map Grid.toRows)
private def box35051_8_gram70_run56 : Option (Grid 11) := box35051_8_gram70_run56Rows.map Grid.ofRows
private theorem box35051_8_gram70_run56_eq : (box35051_8_gram70_run48.bind (run row35051Orientation.signs 5 0x804282412130321042a7)) = box35051_8_gram70_run56 := by decide +kernel

private theorem box35051_8_gram70_run : box35051_8_gram62_right.bind (run row35051Orientation.signs 61 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983a263a6539253a031a49085a963a953a9a398a395a193a983526353a9a398a395a095a983a083a398a395a983a398a395a965a653a398a965a653a398a983a398a965a365a653a398a695a985a6858593) = box35051_8_gram70_run56 :=
  run_from_eq row35051Orientation.signs 8 53 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983a263a6539253a031a49085a963a953a9a398a395a193a983526353a9a398a395a095a983a083a398a395a983a398a395a965a653a398a965a653a398a983a398a965a365a653a398a695a985a6858593 box35051_8_gram70_run0_eq (run_from_eq row35051Orientation.signs 8 45 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983a263a6539253a031a49085a963a953a9a398a395a193a983526353a9a398a395a095a983a083a398a395a983a398a395a965a653a398a965a653a398a983a398 box35051_8_gram70_run8_eq (run_from_eq row35051Orientation.signs 8 37 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983a263a6539253a031a49085a963a953a9a398a395a193a983526353a9a398a395a095a983a083a398a395a983a398a395 box35051_8_gram70_run16_eq (run_from_eq row35051Orientation.signs 8 29 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983a263a6539253a031a49085a963a953a9a398a395a193a983526353a9a398a395 box35051_8_gram70_run24_eq (run_from_eq row35051Orientation.signs 8 21 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983a263a6539253a031a49085a963a953a9 box35051_8_gram70_run32_eq (run_from_eq row35051Orientation.signs 8 13 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983 box35051_8_gram70_run40_eq (run_from_eq row35051Orientation.signs 8 5 0x804282412130321042a7a296829621848193a6539153a4909240 box35051_8_gram70_run48_eq (box35051_8_gram70_run56_eq)))))))

def box35051_8_gram70 : Tree 11 := .close 61 0x804282412130321042a7a296829621848193a6539153a490924086a953a9a39842a7829686958593a983a263a6539253a031a49085a963a953a9a398a395a193a983526353a9a398a395a095a983a083a398a395a983a398a395a965a653a398a965a653a398a983a398a965a365a653a398a695a985a6858593
private theorem box35051_8_gram70_checked : box35051_8_gram70.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram62_right = true :=
  Tree.checkToFrom_close_eq box35051_8_gram70_run (by decide +kernel)

def box35051_8_gram62 : Tree 11 := .split 0 0x0 5 9 (-51780069501776) box35051_8_gram63 box35051_8_gram70
private theorem box35051_8_gram62_checked : box35051_8_gram62.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram50_right = true :=
  Tree.checkToFrom_split_eq box35051_8_gram62_run box35051_8_gram62_left_eq box35051_8_gram62_right_eq box35051_8_gram63_checked box35051_8_gram70_checked

def box35051_8_gram50 : Tree 11 := .split 2 0x86958593 1 9 (113842649714342) box35051_8_gram51 box35051_8_gram62
private theorem box35051_8_gram50_checked : box35051_8_gram50.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box35051_8_gram50_run box35051_8_gram50_left_eq box35051_8_gram50_right_eq box35051_8_gram51_checked box35051_8_gram62_checked

def box35051_8_gram0 : Tree 11 := .split 12 0x32102130321021303210213032102130a398918495636153 5 9 (-100548886175954) box35051_8_gram1 box35051_8_gram50
private theorem box35051_8_gram0_checked : box35051_8_gram0.checkToFrom row35051Orientation.signs (fun _ => false) box35051_8_start = true :=
  Tree.checkToFrom_split_eq box35051_8_gram0_run box35051_8_gram0_left_eq box35051_8_gram0_right_eq box35051_8_gram1_checked box35051_8_gram50_checked

def box35051_8 : CoherenceTree 11 := .box box35051_8_gram0

theorem box35051_8_checked : box35051_8.withAngles row35051Pattern row35051Orientation.signs row35051Cuts
    (fun _ _ => false) (197656654458315, 198086519524310) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35051Pattern) (s := row35051Orientation.signs) (cuts := row35051Cuts)
    (finish := (fun _ _ => false)) (b := (197656654458315, 198086519524310)) (t := box35051_8_gram0)
    box35051_8_start_eq box35051_8_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
