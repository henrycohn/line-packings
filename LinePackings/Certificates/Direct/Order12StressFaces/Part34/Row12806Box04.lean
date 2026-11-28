module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12806 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12806_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12806Pattern row12806Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12806_4_start : Option (Grid 12) := box12806_4_startRows.map Grid.ofRows
private theorem box12806_4_start_eq : (some (angleStart row12806Pattern row12806Cuts (205265626766245, 205635062673177))) = box12806_4_start := by decide +kernel

private def box12806_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_start.bind (run row12806Orientation.signs 6 0x21303210213032102130b1a4))).map Grid.toRows)
private def box12806_4_gram0_run0 : Option (Grid 12) := box12806_4_gram0_run0Rows.map Grid.ofRows
private theorem box12806_4_gram0_run0_eq : (box12806_4_start.bind (run row12806Orientation.signs 6 0x21303210213032102130b1a4)) = box12806_4_gram0_run0 := by decide +kernel

private theorem box12806_4_gram0_run : box12806_4_start.bind (run row12806Orientation.signs 6 0x21303210213032102130b1a4) = box12806_4_gram0_run0 :=
  box12806_4_gram0_run0_eq

private def box12806_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram0_run0 0 0 3 4 (111770001300543) false).map Grid.toRows)
private def box12806_4_gram0_left : Option (Grid 12) := box12806_4_gram0_leftRows.map Grid.ofRows
private theorem box12806_4_gram0_left_eq : splitChild? row12806Orientation.signs box12806_4_gram0_run0 0 0 3 4 (111770001300543) false = box12806_4_gram0_left := by decide +kernel

private def box12806_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram0_run0 0 0 3 4 (111770001300543) true).map Grid.toRows)
private def box12806_4_gram0_right : Option (Grid 12) := box12806_4_gram0_rightRows.map Grid.ofRows
private theorem box12806_4_gram0_right_eq : splitChild? row12806Orientation.signs box12806_4_gram0_run0 0 0 3 4 (111770001300543) true = box12806_4_gram0_right := by decide +kernel

private theorem box12806_4_gram1_run : box12806_4_gram0_left.bind (run row12806Orientation.signs 0 0x0) = box12806_4_gram0_left :=
  run_from_zero row12806Orientation.signs 0 box12806_4_gram0_left

private def box12806_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram0_left 0 0 3 11 (-111770001300544) false).map Grid.toRows)
private def box12806_4_gram1_left : Option (Grid 12) := box12806_4_gram1_leftRows.map Grid.ofRows
private theorem box12806_4_gram1_left_eq : splitChild? row12806Orientation.signs box12806_4_gram0_left 0 0 3 11 (-111770001300544) false = box12806_4_gram1_left := by decide +kernel

private def box12806_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram0_left 0 0 3 11 (-111770001300544) true).map Grid.toRows)
private def box12806_4_gram1_right : Option (Grid 12) := box12806_4_gram1_rightRows.map Grid.ofRows
private theorem box12806_4_gram1_right_eq : splitChild? row12806Orientation.signs box12806_4_gram0_left 0 0 3 11 (-111770001300544) true = box12806_4_gram1_right := by decide +kernel

private def box12806_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram1_left.bind (run row12806Orientation.signs 1 0x93b8))).map Grid.toRows)
private def box12806_4_gram2_run0 : Option (Grid 12) := box12806_4_gram2_run0Rows.map Grid.ofRows
private theorem box12806_4_gram2_run0_eq : (box12806_4_gram1_left.bind (run row12806Orientation.signs 1 0x93b8)) = box12806_4_gram2_run0 := by decide +kernel

private theorem box12806_4_gram2_run : box12806_4_gram1_left.bind (run row12806Orientation.signs 1 0x93b8) = box12806_4_gram2_run0 :=
  box12806_4_gram2_run0_eq

private def box12806_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram2_run0 0 0 3 4 (64837470614226) false).map Grid.toRows)
private def box12806_4_gram2_left : Option (Grid 12) := box12806_4_gram2_leftRows.map Grid.ofRows
private theorem box12806_4_gram2_left_eq : splitChild? row12806Orientation.signs box12806_4_gram2_run0 0 0 3 4 (64837470614226) false = box12806_4_gram2_left := by decide +kernel

private def box12806_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram2_run0 0 0 3 4 (64837470614226) true).map Grid.toRows)
private def box12806_4_gram2_right : Option (Grid 12) := box12806_4_gram2_rightRows.map Grid.ofRows
private theorem box12806_4_gram2_right_eq : splitChild? row12806Orientation.signs box12806_4_gram2_run0 0 0 3 4 (64837470614226) true = box12806_4_gram2_right := by decide +kernel

private def box12806_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram2_left.bind (run row12806Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12806_4_gram3_run0 : Option (Grid 12) := box12806_4_gram3_run0Rows.map Grid.ofRows
private theorem box12806_4_gram3_run0_eq : (box12806_4_gram2_left.bind (run row12806Orientation.signs 1 0x4031)) = box12806_4_gram3_run0 := by decide +kernel

private theorem box12806_4_gram3_run : box12806_4_gram2_left.bind (run row12806Orientation.signs 1 0x4031) = box12806_4_gram3_run0 :=
  box12806_4_gram3_run0_eq

private def box12806_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram3_run0 0 0 3 11 (-158702531986861) false).map Grid.toRows)
private def box12806_4_gram3_left : Option (Grid 12) := box12806_4_gram3_leftRows.map Grid.ofRows
private theorem box12806_4_gram3_left_eq : splitChild? row12806Orientation.signs box12806_4_gram3_run0 0 0 3 11 (-158702531986861) false = box12806_4_gram3_left := by decide +kernel

private def box12806_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram3_run0 0 0 3 11 (-158702531986861) true).map Grid.toRows)
private def box12806_4_gram3_right : Option (Grid 12) := box12806_4_gram3_rightRows.map Grid.ofRows
private theorem box12806_4_gram3_right_eq : splitChild? row12806Orientation.signs box12806_4_gram3_run0 0 0 3 11 (-158702531986861) true = box12806_4_gram3_right := by decide +kernel

private def box12806_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram3_left.bind (run row12806Orientation.signs 5 0xb073708387b384b3b783))).map Grid.toRows)
private def box12806_4_gram4_run0 : Option (Grid 12) := box12806_4_gram4_run0Rows.map Grid.ofRows
private theorem box12806_4_gram4_run0_eq : (box12806_4_gram3_left.bind (run row12806Orientation.signs 5 0xb073708387b384b3b783)) = box12806_4_gram4_run0 := by decide +kernel

private theorem box12806_4_gram4_run : box12806_4_gram3_left.bind (run row12806Orientation.signs 5 0xb073708387b384b3b783) = box12806_4_gram4_run0 :=
  box12806_4_gram4_run0_eq

private def box12806_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram4_run0 0 0 3 4 (41371205271068) false).map Grid.toRows)
private def box12806_4_gram4_left : Option (Grid 12) := box12806_4_gram4_leftRows.map Grid.ofRows
private theorem box12806_4_gram4_left_eq : splitChild? row12806Orientation.signs box12806_4_gram4_run0 0 0 3 4 (41371205271068) false = box12806_4_gram4_left := by decide +kernel

private def box12806_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram4_run0 0 0 3 4 (41371205271068) true).map Grid.toRows)
private def box12806_4_gram4_right : Option (Grid 12) := box12806_4_gram4_rightRows.map Grid.ofRows
private theorem box12806_4_gram4_right_eq : splitChild? row12806Orientation.signs box12806_4_gram4_run0 0 0 3 4 (41371205271068) true = box12806_4_gram4_right := by decide +kernel

private def box12806_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram4_left.bind (run row12806Orientation.signs 32 0x80b4b094409390528490b980b09892769753b943905293b85087927697538753b9439543904393b8b985b9439543704372a121a093b885b7b98570b4a0738753b94393b885b7b08770b4a3548753b943904185b7b985938553b4875353ba93b885b7a3b475ba74baa3b785b487b374b1b7a153b484b3b183b14391438143b0434031))).map Grid.toRows)
private def box12806_4_gram5_run0 : Option (Grid 12) := box12806_4_gram5_run0Rows.map Grid.ofRows
private theorem box12806_4_gram5_run0_eq : (box12806_4_gram4_left.bind (run row12806Orientation.signs 32 0x80b4b094409390528490b980b09892769753b943905293b85087927697538753b9439543904393b8b985b9439543704372a121a093b885b7b98570b4a0738753b94393b885b7b08770b4a3548753b943904185b7b985938553b4875353ba93b885b7a3b475ba74baa3b785b487b374b1b7a153b484b3b183b14391438143b0434031)) = box12806_4_gram5_run0 := by decide +kernel

private def box12806_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram5_run0.bind (run row12806Orientation.signs 32 0x80b4b094409390528490b980b09892769753b943905293b85087927697538753b9439543904393b8b985b9439543704372a121a093b885b7b98570b4a0738753b943))).map Grid.toRows)
private def box12806_4_gram5_run32 : Option (Grid 12) := box12806_4_gram5_run32Rows.map Grid.ofRows
private theorem box12806_4_gram5_run32_eq : (box12806_4_gram5_run0.bind (run row12806Orientation.signs 32 0x80b4b094409390528490b980b09892769753b943905293b85087927697538753b9439543904393b8b985b9439543704372a121a093b885b7b98570b4a0738753b943)) = box12806_4_gram5_run32 := by decide +kernel

private def box12806_4_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram5_run32.bind (run row12806Orientation.signs 1 0x80b4))).map Grid.toRows)
private def box12806_4_gram5_run64 : Option (Grid 12) := box12806_4_gram5_run64Rows.map Grid.ofRows
private theorem box12806_4_gram5_run64_eq : (box12806_4_gram5_run32.bind (run row12806Orientation.signs 1 0x80b4)) = box12806_4_gram5_run64 := by decide +kernel

private theorem box12806_4_gram5_run : box12806_4_gram4_left.bind (run row12806Orientation.signs 65 0x80b4b094409390528490b980b09892769753b943905293b85087927697538753b9439543904393b8b985b9439543704372a121a093b885b7b98570b4a0738753b94393b885b7b08770b4a3548753b943904185b7b985938553b4875353ba93b885b7a3b475ba74baa3b785b487b374b1b7a153b484b3b183b14391438143b0434031) = box12806_4_gram5_run64 :=
  run_from_eq row12806Orientation.signs 32 33 0x80b4b094409390528490b980b09892769753b943905293b85087927697538753b9439543904393b8b985b9439543704372a121a093b885b7b98570b4a0738753b94393b885b7b08770b4a3548753b943904185b7b985938553b4875353ba93b885b7a3b475ba74baa3b785b487b374b1b7a153b484b3b183b14391438143b0434031 box12806_4_gram5_run0_eq (run_from_eq row12806Orientation.signs 32 1 0x80b4b094409390528490b980b09892769753b943905293b85087927697538753b9439543904393b8b985b9439543704372a121a093b885b7b98570b4a0738753b943 box12806_4_gram5_run32_eq (box12806_4_gram5_run64_eq))

def box12806_4_gram5 : Tree 12 := .close 65 0x80b4b094409390528490b980b09892769753b943905293b85087927697538753b9439543904393b8b985b9439543704372a121a093b885b7b98570b4a0738753b94393b885b7b08770b4a3548753b943904185b7b985938553b4875353ba93b885b7a3b475ba74baa3b785b487b374b1b7a153b484b3b183b14391438143b0434031
private theorem box12806_4_gram5_checked : box12806_4_gram5.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box12806_4_gram5_run (by decide +kernel)

private def box12806_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram4_right.bind (run row12806Orientation.signs 4 0x4320403143204031))).map Grid.toRows)
private def box12806_4_gram6_run0 : Option (Grid 12) := box12806_4_gram6_run0Rows.map Grid.ofRows
private theorem box12806_4_gram6_run0_eq : (box12806_4_gram4_right.bind (run row12806Orientation.signs 4 0x4320403143204031)) = box12806_4_gram6_run0 := by decide +kernel

private theorem box12806_4_gram6_run : box12806_4_gram4_right.bind (run row12806Orientation.signs 4 0x4320403143204031) = box12806_4_gram6_run0 :=
  box12806_4_gram6_run0_eq

def box12806_4_gram6 : Tree 12 := .close 4 0x4320403143204031
private theorem box12806_4_gram6_checked : box12806_4_gram6.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box12806_4_gram6_run (by decide +kernel)

def box12806_4_gram4 : Tree 12 := .split 5 0xb073708387b384b3b783 3 4 (41371205271068) box12806_4_gram5 box12806_4_gram6
private theorem box12806_4_gram4_checked : box12806_4_gram4.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box12806_4_gram4_run box12806_4_gram4_left_eq box12806_4_gram4_right_eq box12806_4_gram5_checked box12806_4_gram6_checked

private def box12806_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram3_right.bind (run row12806Orientation.signs 32 0x85b7927642b59785938521b4a15487b3b1839253b2435362b342b04240b1b7a172a14321b7803240213070b885b742b5938553b451b421b4a15487b3b183b24340a25362b342b142b04240b1b7a14321b7803240213085b7a2b542b551b421b487b3b183a073b243b0436592b342a342b142b04270b140b132402130a2b542b5b243b142b04240b1b7a13240213042b521b4b183b243b04240b1321081b742b521b4b183b243b042b7a13240213081b742b587b3b183b243b7a1324081b742b587b3b183b243b043b7a1324081b742b5b154b18342ba81b751b487b3b7a1b2a151bab183814353ba85b4a3b484b3))).map Grid.toRows)
private def box12806_4_gram7_run0 : Option (Grid 12) := box12806_4_gram7_run0Rows.map Grid.ofRows
private theorem box12806_4_gram7_run0_eq : (box12806_4_gram3_right.bind (run row12806Orientation.signs 32 0x85b7927642b59785938521b4a15487b3b1839253b2435362b342b04240b1b7a172a14321b7803240213070b885b742b5938553b451b421b4a15487b3b183b24340a25362b342b142b04240b1b7a14321b7803240213085b7a2b542b551b421b487b3b183a073b243b0436592b342a342b142b04270b140b132402130a2b542b5b243b142b04240b1b7a13240213042b521b4b183b243b04240b1321081b742b521b4b183b243b042b7a13240213081b742b587b3b183b243b7a1324081b742b587b3b183b243b043b7a1324081b742b5b154b18342ba81b751b487b3b7a1b2a151bab183814353ba85b4a3b484b3)) = box12806_4_gram7_run0 := by decide +kernel

private def box12806_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram7_run0.bind (run row12806Orientation.signs 32 0x85b7927642b59785938521b4a15487b3b1839253b2435362b342b04240b1b7a172a14321b7803240213070b885b742b5938553b451b421b4a15487b3b183b24340a25362b342b142b04240b1b7a14321b7803240213085b7a2b542b551b421b487b3b183a073b243b0436592b342a342b142b04270b140b132402130a2b542b5b243b142b04240b1b7a13240213042b521b4b183b243b04240b1321081b742b521b4b183b243b042b7a132402130))).map Grid.toRows)
private def box12806_4_gram7_run32 : Option (Grid 12) := box12806_4_gram7_run32Rows.map Grid.ofRows
private theorem box12806_4_gram7_run32_eq : (box12806_4_gram7_run0.bind (run row12806Orientation.signs 32 0x85b7927642b59785938521b4a15487b3b1839253b2435362b342b04240b1b7a172a14321b7803240213070b885b742b5938553b451b421b4a15487b3b183b24340a25362b342b142b04240b1b7a14321b7803240213085b7a2b542b551b421b487b3b183a073b243b0436592b342a342b142b04270b140b132402130a2b542b5b243b142b04240b1b7a13240213042b521b4b183b243b04240b1321081b742b521b4b183b243b042b7a132402130)) = box12806_4_gram7_run32 := by decide +kernel

private def box12806_4_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram7_run32.bind (run row12806Orientation.signs 32 0x85b7927642b59785938521b4a15487b3b1839253b2435362b342b04240b1b7a172a14321b7803240213070b885b742b5938553b451b421b4a15487b3b183b24340a25362b342b142b04240b1b7a14321b7803240213085b7a2b542b551b421b487b3b183a073b243b0436592b342))).map Grid.toRows)
private def box12806_4_gram7_run64 : Option (Grid 12) := box12806_4_gram7_run64Rows.map Grid.ofRows
private theorem box12806_4_gram7_run64_eq : (box12806_4_gram7_run32.bind (run row12806Orientation.signs 32 0x85b7927642b59785938521b4a15487b3b1839253b2435362b342b04240b1b7a172a14321b7803240213070b885b742b5938553b451b421b4a15487b3b183b24340a25362b342b142b04240b1b7a14321b7803240213085b7a2b542b551b421b487b3b183a073b243b0436592b342)) = box12806_4_gram7_run64 := by decide +kernel

private def box12806_4_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram7_run64.bind (run row12806Orientation.signs 23 0x85b7927642b59785938521b4a15487b3b1839253b2435362b342b04240b1b7a172a14321b7803240213070b885b7))).map Grid.toRows)
private def box12806_4_gram7_run96 : Option (Grid 12) := box12806_4_gram7_run96Rows.map Grid.ofRows
private theorem box12806_4_gram7_run96_eq : (box12806_4_gram7_run64.bind (run row12806Orientation.signs 23 0x85b7927642b59785938521b4a15487b3b1839253b2435362b342b04240b1b7a172a14321b7803240213070b885b7)) = box12806_4_gram7_run96 := by decide +kernel

private theorem box12806_4_gram7_run : box12806_4_gram3_right.bind (run row12806Orientation.signs 119 0x85b7927642b59785938521b4a15487b3b1839253b2435362b342b04240b1b7a172a14321b7803240213070b885b742b5938553b451b421b4a15487b3b183b24340a25362b342b142b04240b1b7a14321b7803240213085b7a2b542b551b421b487b3b183a073b243b0436592b342a342b142b04270b140b132402130a2b542b5b243b142b04240b1b7a13240213042b521b4b183b243b04240b1321081b742b521b4b183b243b042b7a13240213081b742b587b3b183b243b7a1324081b742b587b3b183b243b043b7a1324081b742b5b154b18342ba81b751b487b3b7a1b2a151bab183814353ba85b4a3b484b3) = box12806_4_gram7_run96 :=
  run_from_eq row12806Orientation.signs 32 87 0x85b7927642b59785938521b4a15487b3b1839253b2435362b342b04240b1b7a172a14321b7803240213070b885b742b5938553b451b421b4a15487b3b183b24340a25362b342b142b04240b1b7a14321b7803240213085b7a2b542b551b421b487b3b183a073b243b0436592b342a342b142b04270b140b132402130a2b542b5b243b142b04240b1b7a13240213042b521b4b183b243b04240b1321081b742b521b4b183b243b042b7a13240213081b742b587b3b183b243b7a1324081b742b587b3b183b243b043b7a1324081b742b5b154b18342ba81b751b487b3b7a1b2a151bab183814353ba85b4a3b484b3 box12806_4_gram7_run0_eq (run_from_eq row12806Orientation.signs 32 55 0x85b7927642b59785938521b4a15487b3b1839253b2435362b342b04240b1b7a172a14321b7803240213070b885b742b5938553b451b421b4a15487b3b183b24340a25362b342b142b04240b1b7a14321b7803240213085b7a2b542b551b421b487b3b183a073b243b0436592b342a342b142b04270b140b132402130a2b542b5b243b142b04240b1b7a13240213042b521b4b183b243b04240b1321081b742b521b4b183b243b042b7a132402130 box12806_4_gram7_run32_eq (run_from_eq row12806Orientation.signs 32 23 0x85b7927642b59785938521b4a15487b3b1839253b2435362b342b04240b1b7a172a14321b7803240213070b885b742b5938553b451b421b4a15487b3b183b24340a25362b342b142b04240b1b7a14321b7803240213085b7a2b542b551b421b487b3b183a073b243b0436592b342 box12806_4_gram7_run64_eq (box12806_4_gram7_run96_eq)))

private def box12806_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram7_run96 0 0 3 4 (40166394029748) false).map Grid.toRows)
private def box12806_4_gram7_left : Option (Grid 12) := box12806_4_gram7_leftRows.map Grid.ofRows
private theorem box12806_4_gram7_left_eq : splitChild? row12806Orientation.signs box12806_4_gram7_run96 0 0 3 4 (40166394029748) false = box12806_4_gram7_left := by decide +kernel

private def box12806_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram7_run96 0 0 3 4 (40166394029748) true).map Grid.toRows)
private def box12806_4_gram7_right : Option (Grid 12) := box12806_4_gram7_rightRows.map Grid.ofRows
private theorem box12806_4_gram7_right_eq : splitChild? row12806Orientation.signs box12806_4_gram7_run96 0 0 3 4 (40166394029748) true = box12806_4_gram7_right := by decide +kernel

private def box12806_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram7_left.bind (run row12806Orientation.signs 21 0x924121a77296927642b5978521b472a487b3b1834253b24392439143b3429342743274b1b7a1b7803240))).map Grid.toRows)
private def box12806_4_gram8_run0 : Option (Grid 12) := box12806_4_gram8_run0Rows.map Grid.ofRows
private theorem box12806_4_gram8_run0_eq : (box12806_4_gram7_left.bind (run row12806Orientation.signs 21 0x924121a77296927642b5978521b472a487b3b1834253b24392439143b3429342743274b1b7a1b7803240)) = box12806_4_gram8_run0 := by decide +kernel

private theorem box12806_4_gram8_run : box12806_4_gram7_left.bind (run row12806Orientation.signs 21 0x924121a77296927642b5978521b472a487b3b1834253b24392439143b3429342743274b1b7a1b7803240) = box12806_4_gram8_run0 :=
  box12806_4_gram8_run0_eq

def box12806_4_gram8 : Tree 12 := .close 21 0x924121a77296927642b5978521b472a487b3b1834253b24392439143b3429342743274b1b7a1b7803240
private theorem box12806_4_gram8_checked : box12806_4_gram8.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box12806_4_gram8_run (by decide +kernel)

private def box12806_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram7_right.bind (run row12806Orientation.signs 9 0xb38484b38493b34293423241423143212130))).map Grid.toRows)
private def box12806_4_gram9_run0 : Option (Grid 12) := box12806_4_gram9_run0Rows.map Grid.ofRows
private theorem box12806_4_gram9_run0_eq : (box12806_4_gram7_right.bind (run row12806Orientation.signs 9 0xb38484b38493b34293423241423143212130)) = box12806_4_gram9_run0 := by decide +kernel

private theorem box12806_4_gram9_run : box12806_4_gram7_right.bind (run row12806Orientation.signs 9 0xb38484b38493b34293423241423143212130) = box12806_4_gram9_run0 :=
  box12806_4_gram9_run0_eq

def box12806_4_gram9 : Tree 12 := .close 9 0xb38484b38493b34293423241423143212130
private theorem box12806_4_gram9_checked : box12806_4_gram9.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box12806_4_gram9_run (by decide +kernel)

def box12806_4_gram7 : Tree 12 := .split 119 0x85b7927642b59785938521b4a15487b3b1839253b2435362b342b04240b1b7a172a14321b7803240213070b885b742b5938553b451b421b4a15487b3b183b24340a25362b342b142b04240b1b7a14321b7803240213085b7a2b542b551b421b487b3b183a073b243b0436592b342a342b142b04270b140b132402130a2b542b5b243b142b04240b1b7a13240213042b521b4b183b243b04240b1321081b742b521b4b183b243b042b7a13240213081b742b587b3b183b243b7a1324081b742b587b3b183b243b043b7a1324081b742b5b154b18342ba81b751b487b3b7a1b2a151bab183814353ba85b4a3b484b3 3 4 (40166394029748) box12806_4_gram8 box12806_4_gram9
private theorem box12806_4_gram7_checked : box12806_4_gram7.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box12806_4_gram7_run box12806_4_gram7_left_eq box12806_4_gram7_right_eq box12806_4_gram8_checked box12806_4_gram9_checked

def box12806_4_gram3 : Tree 12 := .split 1 0x4031 3 11 (-158702531986861) box12806_4_gram4 box12806_4_gram7
private theorem box12806_4_gram3_checked : box12806_4_gram3.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box12806_4_gram3_run box12806_4_gram3_left_eq box12806_4_gram3_right_eq box12806_4_gram4_checked box12806_4_gram7_checked

private def box12806_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram2_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_4_gram10_run0 : Option (Grid 12) := box12806_4_gram10_run0Rows.map Grid.ofRows
private theorem box12806_4_gram10_run0_eq : (box12806_4_gram2_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_4_gram10_run0 := by decide +kernel

private theorem box12806_4_gram10_run : box12806_4_gram2_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_4_gram10_run0 :=
  box12806_4_gram10_run0_eq

def box12806_4_gram10 : Tree 12 := .close 2 0x43204031
private theorem box12806_4_gram10_checked : box12806_4_gram10.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box12806_4_gram10_run (by decide +kernel)

def box12806_4_gram2 : Tree 12 := .split 1 0x93b8 3 4 (64837470614226) box12806_4_gram3 box12806_4_gram10
private theorem box12806_4_gram2_checked : box12806_4_gram2.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box12806_4_gram2_run box12806_4_gram2_left_eq box12806_4_gram2_right_eq box12806_4_gram3_checked box12806_4_gram10_checked

private def box12806_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram1_right.bind (run row12806Orientation.signs 1 0xb083))).map Grid.toRows)
private def box12806_4_gram11_run0 : Option (Grid 12) := box12806_4_gram11_run0Rows.map Grid.ofRows
private theorem box12806_4_gram11_run0_eq : (box12806_4_gram1_right.bind (run row12806Orientation.signs 1 0xb083)) = box12806_4_gram11_run0 := by decide +kernel

private theorem box12806_4_gram11_run : box12806_4_gram1_right.bind (run row12806Orientation.signs 1 0xb083) = box12806_4_gram11_run0 :=
  box12806_4_gram11_run0_eq

private def box12806_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram11_run0 0 0 3 11 (-64837470614227) false).map Grid.toRows)
private def box12806_4_gram11_left : Option (Grid 12) := box12806_4_gram11_leftRows.map Grid.ofRows
private theorem box12806_4_gram11_left_eq : splitChild? row12806Orientation.signs box12806_4_gram11_run0 0 0 3 11 (-64837470614227) false = box12806_4_gram11_left := by decide +kernel

private def box12806_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram11_run0 0 0 3 11 (-64837470614227) true).map Grid.toRows)
private def box12806_4_gram11_right : Option (Grid 12) := box12806_4_gram11_rightRows.map Grid.ofRows
private theorem box12806_4_gram11_right_eq : splitChild? row12806Orientation.signs box12806_4_gram11_run0 0 0 3 11 (-64837470614227) true = box12806_4_gram11_right := by decide +kernel

private def box12806_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram11_left.bind (run row12806Orientation.signs 2 0x53baa3b4))).map Grid.toRows)
private def box12806_4_gram12_run0 : Option (Grid 12) := box12806_4_gram12_run0Rows.map Grid.ofRows
private theorem box12806_4_gram12_run0_eq : (box12806_4_gram11_left.bind (run row12806Orientation.signs 2 0x53baa3b4)) = box12806_4_gram12_run0 := by decide +kernel

private theorem box12806_4_gram12_run : box12806_4_gram11_left.bind (run row12806Orientation.signs 2 0x53baa3b4) = box12806_4_gram12_run0 :=
  box12806_4_gram12_run0_eq

private def box12806_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram12_run0 0 0 3 4 (64837470614226) false).map Grid.toRows)
private def box12806_4_gram12_left : Option (Grid 12) := box12806_4_gram12_leftRows.map Grid.ofRows
private theorem box12806_4_gram12_left_eq : splitChild? row12806Orientation.signs box12806_4_gram12_run0 0 0 3 4 (64837470614226) false = box12806_4_gram12_left := by decide +kernel

private def box12806_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram12_run0 0 0 3 4 (64837470614226) true).map Grid.toRows)
private def box12806_4_gram12_right : Option (Grid 12) := box12806_4_gram12_rightRows.map Grid.ofRows
private theorem box12806_4_gram12_right_eq : splitChild? row12806Orientation.signs box12806_4_gram12_run0 0 0 3 4 (64837470614226) true = box12806_4_gram12_right := by decide +kernel

private def box12806_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram12_left.bind (run row12806Orientation.signs 6 0x51bab183814384b3a0414031))).map Grid.toRows)
private def box12806_4_gram13_run0 : Option (Grid 12) := box12806_4_gram13_run0Rows.map Grid.ofRows
private theorem box12806_4_gram13_run0_eq : (box12806_4_gram12_left.bind (run row12806Orientation.signs 6 0x51bab183814384b3a0414031)) = box12806_4_gram13_run0 := by decide +kernel

private theorem box12806_4_gram13_run : box12806_4_gram12_left.bind (run row12806Orientation.signs 6 0x51bab183814384b3a0414031) = box12806_4_gram13_run0 :=
  box12806_4_gram13_run0_eq

private def box12806_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram13_run0 0 0 3 11 (-88303735957386) false).map Grid.toRows)
private def box12806_4_gram13_left : Option (Grid 12) := box12806_4_gram13_leftRows.map Grid.ofRows
private theorem box12806_4_gram13_left_eq : splitChild? row12806Orientation.signs box12806_4_gram13_run0 0 0 3 11 (-88303735957386) false = box12806_4_gram13_left := by decide +kernel

private def box12806_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram13_run0 0 0 3 11 (-88303735957386) true).map Grid.toRows)
private def box12806_4_gram13_right : Option (Grid 12) := box12806_4_gram13_rightRows.map Grid.ofRows
private theorem box12806_4_gram13_right_eq : splitChild? row12806Orientation.signs box12806_4_gram13_run0 0 0 3 11 (-88303735957386) true = box12806_4_gram13_right := by decide +kernel

private def box12806_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram13_left.bind (run row12806Orientation.signs 14 0x321032b421b4b1834253b243213032102154814353b451b484b3b183))).map Grid.toRows)
private def box12806_4_gram14_run0 : Option (Grid 12) := box12806_4_gram14_run0Rows.map Grid.ofRows
private theorem box12806_4_gram14_run0_eq : (box12806_4_gram13_left.bind (run row12806Orientation.signs 14 0x321032b421b4b1834253b243213032102154814353b451b484b3b183)) = box12806_4_gram14_run0 := by decide +kernel

private theorem box12806_4_gram14_run : box12806_4_gram13_left.bind (run row12806Orientation.signs 14 0x321032b421b4b1834253b243213032102154814353b451b484b3b183) = box12806_4_gram14_run0 :=
  box12806_4_gram14_run0_eq

def box12806_4_gram14 : Tree 12 := .close 14 0x321032b421b4b1834253b243213032102154814353b451b484b3b183
private theorem box12806_4_gram14_checked : box12806_4_gram14.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box12806_4_gram14_run (by decide +kernel)

private def box12806_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram13_right.bind (run row12806Orientation.signs 10 0xb432324042b5b2a121a042baa0b4b183b243b043))).map Grid.toRows)
private def box12806_4_gram15_run0 : Option (Grid 12) := box12806_4_gram15_run0Rows.map Grid.ofRows
private theorem box12806_4_gram15_run0_eq : (box12806_4_gram13_right.bind (run row12806Orientation.signs 10 0xb432324042b5b2a121a042baa0b4b183b243b043)) = box12806_4_gram15_run0 := by decide +kernel

private theorem box12806_4_gram15_run : box12806_4_gram13_right.bind (run row12806Orientation.signs 10 0xb432324042b5b2a121a042baa0b4b183b243b043) = box12806_4_gram15_run0 :=
  box12806_4_gram15_run0_eq

def box12806_4_gram15 : Tree 12 := .close 10 0xb432324042b5b2a121a042baa0b4b183b243b043
private theorem box12806_4_gram15_checked : box12806_4_gram15.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box12806_4_gram15_run (by decide +kernel)

def box12806_4_gram13 : Tree 12 := .split 6 0x51bab183814384b3a0414031 3 11 (-88303735957386) box12806_4_gram14 box12806_4_gram15
private theorem box12806_4_gram13_checked : box12806_4_gram13.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box12806_4_gram13_run box12806_4_gram13_left_eq box12806_4_gram13_right_eq box12806_4_gram14_checked box12806_4_gram15_checked

private def box12806_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram12_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_4_gram16_run0 : Option (Grid 12) := box12806_4_gram16_run0Rows.map Grid.ofRows
private theorem box12806_4_gram16_run0_eq : (box12806_4_gram12_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_4_gram16_run0 := by decide +kernel

private theorem box12806_4_gram16_run : box12806_4_gram12_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_4_gram16_run0 :=
  box12806_4_gram16_run0_eq

def box12806_4_gram16 : Tree 12 := .close 2 0x43204031
private theorem box12806_4_gram16_checked : box12806_4_gram16.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box12806_4_gram16_run (by decide +kernel)

def box12806_4_gram12 : Tree 12 := .split 2 0x53baa3b4 3 4 (64837470614226) box12806_4_gram13 box12806_4_gram16
private theorem box12806_4_gram12_checked : box12806_4_gram12.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box12806_4_gram12_run box12806_4_gram12_left_eq box12806_4_gram12_right_eq box12806_4_gram13_checked box12806_4_gram16_checked

private def box12806_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram11_right.bind (run row12806Orientation.signs 2 0x53baa3b4))).map Grid.toRows)
private def box12806_4_gram17_run0 : Option (Grid 12) := box12806_4_gram17_run0Rows.map Grid.ofRows
private theorem box12806_4_gram17_run0_eq : (box12806_4_gram11_right.bind (run row12806Orientation.signs 2 0x53baa3b4)) = box12806_4_gram17_run0 := by decide +kernel

private theorem box12806_4_gram17_run : box12806_4_gram11_right.bind (run row12806Orientation.signs 2 0x53baa3b4) = box12806_4_gram17_run0 :=
  box12806_4_gram17_run0_eq

private def box12806_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram17_run0 0 0 3 4 (64837470614226) false).map Grid.toRows)
private def box12806_4_gram17_left : Option (Grid 12) := box12806_4_gram17_leftRows.map Grid.ofRows
private theorem box12806_4_gram17_left_eq : splitChild? row12806Orientation.signs box12806_4_gram17_run0 0 0 3 4 (64837470614226) false = box12806_4_gram17_left := by decide +kernel

private def box12806_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_4_gram17_run0 0 0 3 4 (64837470614226) true).map Grid.toRows)
private def box12806_4_gram17_right : Option (Grid 12) := box12806_4_gram17_rightRows.map Grid.ofRows
private theorem box12806_4_gram17_right_eq : splitChild? row12806Orientation.signs box12806_4_gram17_run0 0 0 3 4 (64837470614226) true = box12806_4_gram17_right := by decide +kernel

private def box12806_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram17_left.bind (run row12806Orientation.signs 13 0x312032b44253324121a042ba53b4a0b4b243b0435341a0414031))).map Grid.toRows)
private def box12806_4_gram18_run0 : Option (Grid 12) := box12806_4_gram18_run0Rows.map Grid.ofRows
private theorem box12806_4_gram18_run0_eq : (box12806_4_gram17_left.bind (run row12806Orientation.signs 13 0x312032b44253324121a042ba53b4a0b4b243b0435341a0414031)) = box12806_4_gram18_run0 := by decide +kernel

private theorem box12806_4_gram18_run : box12806_4_gram17_left.bind (run row12806Orientation.signs 13 0x312032b44253324121a042ba53b4a0b4b243b0435341a0414031) = box12806_4_gram18_run0 :=
  box12806_4_gram18_run0_eq

def box12806_4_gram18 : Tree 12 := .close 13 0x312032b44253324121a042ba53b4a0b4b243b0435341a0414031
private theorem box12806_4_gram18_checked : box12806_4_gram18.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box12806_4_gram18_run (by decide +kernel)

private def box12806_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram17_right.bind (run row12806Orientation.signs 5 0x10b440b3b043b0414031))).map Grid.toRows)
private def box12806_4_gram19_run0 : Option (Grid 12) := box12806_4_gram19_run0Rows.map Grid.ofRows
private theorem box12806_4_gram19_run0_eq : (box12806_4_gram17_right.bind (run row12806Orientation.signs 5 0x10b440b3b043b0414031)) = box12806_4_gram19_run0 := by decide +kernel

private theorem box12806_4_gram19_run : box12806_4_gram17_right.bind (run row12806Orientation.signs 5 0x10b440b3b043b0414031) = box12806_4_gram19_run0 :=
  box12806_4_gram19_run0_eq

def box12806_4_gram19 : Tree 12 := .close 5 0x10b440b3b043b0414031
private theorem box12806_4_gram19_checked : box12806_4_gram19.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box12806_4_gram19_run (by decide +kernel)

def box12806_4_gram17 : Tree 12 := .split 2 0x53baa3b4 3 4 (64837470614226) box12806_4_gram18 box12806_4_gram19
private theorem box12806_4_gram17_checked : box12806_4_gram17.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box12806_4_gram17_run box12806_4_gram17_left_eq box12806_4_gram17_right_eq box12806_4_gram18_checked box12806_4_gram19_checked

def box12806_4_gram11 : Tree 12 := .split 1 0xb083 3 11 (-64837470614227) box12806_4_gram12 box12806_4_gram17
private theorem box12806_4_gram11_checked : box12806_4_gram11.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box12806_4_gram11_run box12806_4_gram11_left_eq box12806_4_gram11_right_eq box12806_4_gram12_checked box12806_4_gram17_checked

def box12806_4_gram1 : Tree 12 := .split 0 0x0 3 11 (-111770001300544) box12806_4_gram2 box12806_4_gram11
private theorem box12806_4_gram1_checked : box12806_4_gram1.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12806_4_gram1_run box12806_4_gram1_left_eq box12806_4_gram1_right_eq box12806_4_gram2_checked box12806_4_gram11_checked

private def box12806_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_4_gram0_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_4_gram20_run0 : Option (Grid 12) := box12806_4_gram20_run0Rows.map Grid.ofRows
private theorem box12806_4_gram20_run0_eq : (box12806_4_gram0_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_4_gram20_run0 := by decide +kernel

private theorem box12806_4_gram20_run : box12806_4_gram0_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_4_gram20_run0 :=
  box12806_4_gram20_run0_eq

def box12806_4_gram20 : Tree 12 := .close 1 0x3041
private theorem box12806_4_gram20_checked : box12806_4_gram20.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box12806_4_gram20_run (by decide +kernel)

def box12806_4_gram0 : Tree 12 := .split 6 0x21303210213032102130b1a4 3 4 (111770001300543) box12806_4_gram1 box12806_4_gram20
private theorem box12806_4_gram0_checked : box12806_4_gram0.checkToFrom row12806Orientation.signs (fun _ => false) box12806_4_start = true :=
  Tree.checkToFrom_split_eq box12806_4_gram0_run box12806_4_gram0_left_eq box12806_4_gram0_right_eq box12806_4_gram1_checked box12806_4_gram20_checked

def box12806_4 : CoherenceTree 12 := .box box12806_4_gram0

theorem box12806_4_checked : box12806_4.withAngles row12806Pattern row12806Orientation.signs row12806Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12806Pattern) (s := row12806Orientation.signs) (cuts := row12806Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12806_4_gram0)
    box12806_4_start_eq box12806_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
