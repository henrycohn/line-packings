module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box09.Bounds

/-! # Gram checks for row 27704 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27704_9_gram42_run : box27704_9_gram0_right.bind (run row27704Orientation.signs 0 0x0) = box27704_9_gram0_right :=
  run_from_zero row27704Orientation.signs 0 box27704_9_gram0_right

private def box27704_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram0_right 0 0 2 3 (88332934911542) false).map Grid.toRows)
private def box27704_9_gram42_left : Option (Grid 12) := box27704_9_gram42_leftRows.map Grid.ofRows
private theorem box27704_9_gram42_left_eq : splitChild? row27704Orientation.signs box27704_9_gram0_right 0 0 2 3 (88332934911542) false = box27704_9_gram42_left := by decide +kernel

private def box27704_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram0_right 0 0 2 3 (88332934911542) true).map Grid.toRows)
private def box27704_9_gram42_right : Option (Grid 12) := box27704_9_gram42_rightRows.map Grid.ofRows
private theorem box27704_9_gram42_right_eq : splitChild? row27704Orientation.signs box27704_9_gram0_right 0 0 2 3 (88332934911542) true = box27704_9_gram42_right := by decide +kernel

private def box27704_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram42_left.bind (run row27704Orientation.signs 1 0x82b3))).map Grid.toRows)
private def box27704_9_gram43_run0 : Option (Grid 12) := box27704_9_gram43_run0Rows.map Grid.ofRows
private theorem box27704_9_gram43_run0_eq : (box27704_9_gram42_left.bind (run row27704Orientation.signs 1 0x82b3)) = box27704_9_gram43_run0 := by decide +kernel

private theorem box27704_9_gram43_run : box27704_9_gram42_left.bind (run row27704Orientation.signs 1 0x82b3) = box27704_9_gram43_run0 :=
  box27704_9_gram43_run0_eq

private def box27704_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram43_run0 0 0 0 8 (162505405643904) false).map Grid.toRows)
private def box27704_9_gram43_left : Option (Grid 12) := box27704_9_gram43_leftRows.map Grid.ofRows
private theorem box27704_9_gram43_left_eq : splitChild? row27704Orientation.signs box27704_9_gram43_run0 0 0 0 8 (162505405643904) false = box27704_9_gram43_left := by decide +kernel

private def box27704_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram43_run0 0 0 0 8 (162505405643904) true).map Grid.toRows)
private def box27704_9_gram43_right : Option (Grid 12) := box27704_9_gram43_rightRows.map Grid.ofRows
private theorem box27704_9_gram43_right_eq : splitChild? row27704Orientation.signs box27704_9_gram43_run0 0 0 0 8 (162505405643904) true = box27704_9_gram43_right := by decide +kernel

private def box27704_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram43_left.bind (run row27704Orientation.signs 2 0xa0839083))).map Grid.toRows)
private def box27704_9_gram44_run0 : Option (Grid 12) := box27704_9_gram44_run0Rows.map Grid.ofRows
private theorem box27704_9_gram44_run0_eq : (box27704_9_gram43_left.bind (run row27704Orientation.signs 2 0xa0839083)) = box27704_9_gram44_run0 := by decide +kernel

private theorem box27704_9_gram44_run : box27704_9_gram43_left.bind (run row27704Orientation.signs 2 0xa0839083) = box27704_9_gram44_run0 :=
  box27704_9_gram44_run0_eq

private def box27704_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram44_run0 0 0 2 3 (55825170886728) false).map Grid.toRows)
private def box27704_9_gram44_left : Option (Grid 12) := box27704_9_gram44_leftRows.map Grid.ofRows
private theorem box27704_9_gram44_left_eq : splitChild? row27704Orientation.signs box27704_9_gram44_run0 0 0 2 3 (55825170886728) false = box27704_9_gram44_left := by decide +kernel

private def box27704_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram44_run0 0 0 2 3 (55825170886728) true).map Grid.toRows)
private def box27704_9_gram44_right : Option (Grid 12) := box27704_9_gram44_rightRows.map Grid.ofRows
private theorem box27704_9_gram44_right_eq : splitChild? row27704Orientation.signs box27704_9_gram44_run0 0 0 2 3 (55825170886728) true = box27704_9_gram44_right := by decide +kernel

private def box27704_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram44_left.bind (run row27704Orientation.signs 5 0xba81b13252b6b2632130))).map Grid.toRows)
private def box27704_9_gram45_run0 : Option (Grid 12) := box27704_9_gram45_run0Rows.map Grid.ofRows
private theorem box27704_9_gram45_run0_eq : (box27704_9_gram44_left.bind (run row27704Orientation.signs 5 0xba81b13252b6b2632130)) = box27704_9_gram45_run0 := by decide +kernel

private theorem box27704_9_gram45_run : box27704_9_gram44_left.bind (run row27704Orientation.signs 5 0xba81b13252b6b2632130) = box27704_9_gram45_run0 :=
  box27704_9_gram45_run0_eq

private def box27704_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram45_run0 0 0 0 8 (140016987361936) false).map Grid.toRows)
private def box27704_9_gram45_left : Option (Grid 12) := box27704_9_gram45_leftRows.map Grid.ofRows
private theorem box27704_9_gram45_left_eq : splitChild? row27704Orientation.signs box27704_9_gram45_run0 0 0 0 8 (140016987361936) false = box27704_9_gram45_left := by decide +kernel

private def box27704_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram45_run0 0 0 0 8 (140016987361936) true).map Grid.toRows)
private def box27704_9_gram45_right : Option (Grid 12) := box27704_9_gram45_rightRows.map Grid.ofRows
private theorem box27704_9_gram45_right_eq : splitChild? row27704Orientation.signs box27704_9_gram45_run0 0 0 0 8 (140016987361936) true = box27704_9_gram45_right := by decide +kernel

private def box27704_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram45_left.bind (run row27704Orientation.signs 7 0x408184909083b481408191808130))).map Grid.toRows)
private def box27704_9_gram46_run0 : Option (Grid 12) := box27704_9_gram46_run0Rows.map Grid.ofRows
private theorem box27704_9_gram46_run0_eq : (box27704_9_gram45_left.bind (run row27704Orientation.signs 7 0x408184909083b481408191808130)) = box27704_9_gram46_run0 := by decide +kernel

private theorem box27704_9_gram46_run : box27704_9_gram45_left.bind (run row27704Orientation.signs 7 0x408184909083b481408191808130) = box27704_9_gram46_run0 :=
  box27704_9_gram46_run0_eq

private def box27704_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram46_run0 0 0 2 3 (39571288874321) false).map Grid.toRows)
private def box27704_9_gram46_left : Option (Grid 12) := box27704_9_gram46_leftRows.map Grid.ofRows
private theorem box27704_9_gram46_left_eq : splitChild? row27704Orientation.signs box27704_9_gram46_run0 0 0 2 3 (39571288874321) false = box27704_9_gram46_left := by decide +kernel

private def box27704_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram46_run0 0 0 2 3 (39571288874321) true).map Grid.toRows)
private def box27704_9_gram46_right : Option (Grid 12) := box27704_9_gram46_rightRows.map Grid.ofRows
private theorem box27704_9_gram46_right_eq : splitChild? row27704Orientation.signs box27704_9_gram46_run0 0 0 2 3 (39571288874321) true = box27704_9_gram46_right := by decide +kernel

private def box27704_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram46_left.bind (run row27704Orientation.signs 32 0xb950954054b0b48242a7a481a2518250a1b5a095ba81854195b054b0b45095405410b053b482b132b0325032b451b0519521542152b39283b263b13242819541823052302130))).map Grid.toRows)
private def box27704_9_gram47_run0 : Option (Grid 12) := box27704_9_gram47_run0Rows.map Grid.ofRows
private theorem box27704_9_gram47_run0_eq : (box27704_9_gram46_left.bind (run row27704Orientation.signs 32 0xb950954054b0b48242a7a481a2518250a1b5a095ba81854195b054b0b45095405410b053b482b132b0325032b451b0519521542152b39283b263b13242819541823052302130)) = box27704_9_gram47_run0 := by decide +kernel

private def box27704_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram47_run0.bind (run row27704Orientation.signs 3 0xb950954054b0))).map Grid.toRows)
private def box27704_9_gram47_run32 : Option (Grid 12) := box27704_9_gram47_run32Rows.map Grid.ofRows
private theorem box27704_9_gram47_run32_eq : (box27704_9_gram47_run0.bind (run row27704Orientation.signs 3 0xb950954054b0)) = box27704_9_gram47_run32 := by decide +kernel

private theorem box27704_9_gram47_run : box27704_9_gram46_left.bind (run row27704Orientation.signs 35 0xb950954054b0b48242a7a481a2518250a1b5a095ba81854195b054b0b45095405410b053b482b132b0325032b451b0519521542152b39283b263b13242819541823052302130) = box27704_9_gram47_run32 :=
  run_from_eq row27704Orientation.signs 32 3 0xb950954054b0b48242a7a481a2518250a1b5a095ba81854195b054b0b45095405410b053b482b132b0325032b451b0519521542152b39283b263b13242819541823052302130 box27704_9_gram47_run0_eq (box27704_9_gram47_run32_eq)

private def box27704_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram47_run32 0 0 0 8 (128772778220952) false).map Grid.toRows)
private def box27704_9_gram47_left : Option (Grid 12) := box27704_9_gram47_leftRows.map Grid.ofRows
private theorem box27704_9_gram47_left_eq : splitChild? row27704Orientation.signs box27704_9_gram47_run32 0 0 0 8 (128772778220952) false = box27704_9_gram47_left := by decide +kernel

private def box27704_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram47_run32 0 0 0 8 (128772778220952) true).map Grid.toRows)
private def box27704_9_gram47_right : Option (Grid 12) := box27704_9_gram47_rightRows.map Grid.ofRows
private theorem box27704_9_gram47_right_eq : splitChild? row27704Orientation.signs box27704_9_gram47_run32 0 0 0 8 (128772778220952) true = box27704_9_gram47_right := by decide +kernel

private def box27704_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram47_left.bind (run row27704Orientation.signs 32 0xa28582b4a27452b385b2b482b382a472a481a28142b052802180b4508250824042a7b296a1b5a28582b4a27452b39283b05385b2b482b382b182b0325032ba81a48154b042b0a4908490b950b4508250954095b842a7b296a1b552b392839083b263b053b482b382b182a481a281a08140818541849082308130))).map Grid.toRows)
private def box27704_9_gram48_run0 : Option (Grid 12) := box27704_9_gram48_run0Rows.map Grid.ofRows
private theorem box27704_9_gram48_run0_eq : (box27704_9_gram47_left.bind (run row27704Orientation.signs 32 0xa28582b4a27452b385b2b482b382a472a481a28142b052802180b4508250824042a7b296a1b5a28582b4a27452b39283b05385b2b482b382b182b0325032ba81a48154b042b0a4908490b950b4508250954095b842a7b296a1b552b392839083b263b053b482b382b182a481a281a08140818541849082308130)) = box27704_9_gram48_run0 := by decide +kernel

private def box27704_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram48_run0.bind (run row27704Orientation.signs 29 0xa28582b4a27452b385b2b482b382a472a481a28142b052802180b4508250824042a7b296a1b5a28582b4a27452b39283b05385b2b482b382b182))).map Grid.toRows)
private def box27704_9_gram48_run32 : Option (Grid 12) := box27704_9_gram48_run32Rows.map Grid.ofRows
private theorem box27704_9_gram48_run32_eq : (box27704_9_gram48_run0.bind (run row27704Orientation.signs 29 0xa28582b4a27452b385b2b482b382a472a481a28142b052802180b4508250824042a7b296a1b5a28582b4a27452b39283b05385b2b482b382b182)) = box27704_9_gram48_run32 := by decide +kernel

private theorem box27704_9_gram48_run : box27704_9_gram47_left.bind (run row27704Orientation.signs 61 0xa28582b4a27452b385b2b482b382a472a481a28142b052802180b4508250824042a7b296a1b5a28582b4a27452b39283b05385b2b482b382b182b0325032ba81a48154b042b0a4908490b950b4508250954095b842a7b296a1b552b392839083b263b053b482b382b182a481a281a08140818541849082308130) = box27704_9_gram48_run32 :=
  run_from_eq row27704Orientation.signs 32 29 0xa28582b4a27452b385b2b482b382a472a481a28142b052802180b4508250824042a7b296a1b5a28582b4a27452b39283b05385b2b482b382b182b0325032ba81a48154b042b0a4908490b950b4508250954095b842a7b296a1b552b392839083b263b053b482b382b182a481a281a08140818541849082308130 box27704_9_gram48_run0_eq (box27704_9_gram48_run32_eq)

def box27704_9_gram48 : Tree 12 := .close 61 0xa28582b4a27452b385b2b482b382a472a481a28142b052802180b4508250824042a7b296a1b5a28582b4a27452b39283b05385b2b482b382b182b0325032ba81a48154b042b0a4908490b950b4508250954095b842a7b296a1b552b392839083b263b053b482b382b182a481a281a08140818541849082308130
private theorem box27704_9_gram48_checked : box27704_9_gram48.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box27704_9_gram48_run (by decide +kernel)

private def box27704_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram47_right.bind (run row27704Orientation.signs 26 0x42a742a5a274a472a481a28154b0a1b5b482ba32a380a274a09142b0a49042a791849083a481a281a08140818490918082508130))).map Grid.toRows)
private def box27704_9_gram49_run0 : Option (Grid 12) := box27704_9_gram49_run0Rows.map Grid.ofRows
private theorem box27704_9_gram49_run0_eq : (box27704_9_gram47_right.bind (run row27704Orientation.signs 26 0x42a742a5a274a472a481a28154b0a1b5b482ba32a380a274a09142b0a49042a791849083a481a281a08140818490918082508130)) = box27704_9_gram49_run0 := by decide +kernel

private theorem box27704_9_gram49_run : box27704_9_gram47_right.bind (run row27704Orientation.signs 26 0x42a742a5a274a472a481a28154b0a1b5b482ba32a380a274a09142b0a49042a791849083a481a281a08140818490918082508130) = box27704_9_gram49_run0 :=
  box27704_9_gram49_run0_eq

def box27704_9_gram49 : Tree 12 := .close 26 0x42a742a5a274a472a481a28154b0a1b5b482ba32a380a274a09142b0a49042a791849083a481a281a08140818490918082508130
private theorem box27704_9_gram49_checked : box27704_9_gram49.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box27704_9_gram49_run (by decide +kernel)

def box27704_9_gram47 : Tree 12 := .split 35 0xb950954054b0b48242a7a481a2518250a1b5a095ba81854195b054b0b45095405410b053b482b132b0325032b451b0519521542152b39283b263b13242819541823052302130 0 8 (128772778220952) box27704_9_gram48 box27704_9_gram49
private theorem box27704_9_gram47_checked : box27704_9_gram47.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box27704_9_gram47_run box27704_9_gram47_left_eq box27704_9_gram47_right_eq box27704_9_gram48_checked box27704_9_gram49_checked

private def box27704_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram46_right.bind (run row27704Orientation.signs 10 0x42a7a274a472a481a281a1b5b132428182302130))).map Grid.toRows)
private def box27704_9_gram50_run0 : Option (Grid 12) := box27704_9_gram50_run0Rows.map Grid.ofRows
private theorem box27704_9_gram50_run0_eq : (box27704_9_gram46_right.bind (run row27704Orientation.signs 10 0x42a7a274a472a481a281a1b5b132428182302130)) = box27704_9_gram50_run0 := by decide +kernel

private theorem box27704_9_gram50_run : box27704_9_gram46_right.bind (run row27704Orientation.signs 10 0x42a7a274a472a481a281a1b5b132428182302130) = box27704_9_gram50_run0 :=
  box27704_9_gram50_run0_eq

def box27704_9_gram50 : Tree 12 := .close 10 0x42a7a274a472a481a281a1b5b132428182302130
private theorem box27704_9_gram50_checked : box27704_9_gram50.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box27704_9_gram50_run (by decide +kernel)

def box27704_9_gram46 : Tree 12 := .split 7 0x408184909083b481408191808130 2 3 (39571288874321) box27704_9_gram47 box27704_9_gram50
private theorem box27704_9_gram46_checked : box27704_9_gram46.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box27704_9_gram46_run box27704_9_gram46_left_eq box27704_9_gram46_right_eq box27704_9_gram47_checked box27704_9_gram50_checked

private def box27704_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram45_right.bind (run row27704Orientation.signs 32 0x6198a2b381939083b4634391a091809140818490a3809140913081939083a091809140818490914091308130a1b5819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140819340919140619340919140913090834081849091808130))).map Grid.toRows)
private def box27704_9_gram51_run0 : Option (Grid 12) := box27704_9_gram51_run0Rows.map Grid.ofRows
private theorem box27704_9_gram51_run0_eq : (box27704_9_gram45_right.bind (run row27704Orientation.signs 32 0x6198a2b381939083b4634391a091809140818490a3809140913081939083a091809140818490914091308130a1b5819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140819340919140619340919140913090834081849091808130)) = box27704_9_gram51_run0 := by decide +kernel

private def box27704_9_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram51_run0.bind (run row27704Orientation.signs 32 0x6198a2b381939083b4634391a091809140818490a3809140913081939083a091809140818490914091308130a1b58193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130))).map Grid.toRows)
private def box27704_9_gram51_run32 : Option (Grid 12) := box27704_9_gram51_run32Rows.map Grid.ofRows
private theorem box27704_9_gram51_run32_eq : (box27704_9_gram51_run0.bind (run row27704Orientation.signs 32 0x6198a2b381939083b4634391a091809140818490a3809140913081939083a091809140818490914091308130a1b58193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130)) = box27704_9_gram51_run32 := by decide +kernel

private def box27704_9_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram51_run32.bind (run row27704Orientation.signs 19 0x6198a2b381939083b4634391a091809140818490a3809140913081939083a091809140818490))).map Grid.toRows)
private def box27704_9_gram51_run64 : Option (Grid 12) := box27704_9_gram51_run64Rows.map Grid.ofRows
private theorem box27704_9_gram51_run64_eq : (box27704_9_gram51_run32.bind (run row27704Orientation.signs 19 0x6198a2b381939083b4634391a091809140818490a3809140913081939083a091809140818490)) = box27704_9_gram51_run64 := by decide +kernel

private theorem box27704_9_gram51_run : box27704_9_gram45_right.bind (run row27704Orientation.signs 83 0x6198a2b381939083b4634391a091809140818490a3809140913081939083a091809140818490914091308130a1b5819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140819340919140619340919140913090834081849091808130) = box27704_9_gram51_run64 :=
  run_from_eq row27704Orientation.signs 32 51 0x6198a2b381939083b4634391a091809140818490a3809140913081939083a091809140818490914091308130a1b5819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140819340919140619340919140913090834081849091808130 box27704_9_gram51_run0_eq (run_from_eq row27704Orientation.signs 32 19 0x6198a2b381939083b4634391a091809140818490a3809140913081939083a091809140818490914091308130a1b58193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130 box27704_9_gram51_run32_eq (box27704_9_gram51_run64_eq))

private def box27704_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram51_run64 0 0 2 3 (39571288874321) false).map Grid.toRows)
private def box27704_9_gram51_left : Option (Grid 12) := box27704_9_gram51_leftRows.map Grid.ofRows
private theorem box27704_9_gram51_left_eq : splitChild? row27704Orientation.signs box27704_9_gram51_run64 0 0 2 3 (39571288874321) false = box27704_9_gram51_left := by decide +kernel

private def box27704_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram51_run64 0 0 2 3 (39571288874321) true).map Grid.toRows)
private def box27704_9_gram51_right : Option (Grid 12) := box27704_9_gram51_rightRows.map Grid.ofRows
private theorem box27704_9_gram51_right_eq : splitChild? row27704Orientation.signs box27704_9_gram51_run64 0 0 2 3 (39571288874321) true = box27704_9_gram51_right := by decide +kernel

private def box27704_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram51_left.bind (run row27704Orientation.signs 32 0x52a7a27452b37563b2637653b3827382a47287427642734264914391a28142b0a480b45082508240914091306198b09842a7a1b5a27481939083ba328632a491a091a981a28140818541804154b042b08490a480a380b45091408230913081305410b09842a7a1b5a2b381939083b053ba32b432b1325032a09180914081b0518490a480a3809140913042a7a1b5a2b352b38193b4839083b263ba32b1326132a091809140818490a480a38091405230913081302130))).map Grid.toRows)
private def box27704_9_gram52_run0 : Option (Grid 12) := box27704_9_gram52_run0Rows.map Grid.ofRows
private theorem box27704_9_gram52_run0_eq : (box27704_9_gram51_left.bind (run row27704Orientation.signs 32 0x52a7a27452b37563b2637653b3827382a47287427642734264914391a28142b0a480b45082508240914091306198b09842a7a1b5a27481939083ba328632a491a091a981a28140818541804154b042b08490a480a380b45091408230913081305410b09842a7a1b5a2b381939083b053ba32b432b1325032a09180914081b0518490a480a3809140913042a7a1b5a2b352b38193b4839083b263ba32b1326132a091809140818490a480a38091405230913081302130)) = box27704_9_gram52_run0 := by decide +kernel

private def box27704_9_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram52_run0.bind (run row27704Orientation.signs 32 0x52a7a27452b37563b2637653b3827382a47287427642734264914391a28142b0a480b45082508240914091306198b09842a7a1b5a27481939083ba328632a491a091a981a28140818541804154b042b08490a480a380b45091408230913081305410b09842a7a1b5a2b381939083b053ba32b432b132))).map Grid.toRows)
private def box27704_9_gram52_run32 : Option (Grid 12) := box27704_9_gram52_run32Rows.map Grid.ofRows
private theorem box27704_9_gram52_run32_eq : (box27704_9_gram52_run0.bind (run row27704Orientation.signs 32 0x52a7a27452b37563b2637653b3827382a47287427642734264914391a28142b0a480b45082508240914091306198b09842a7a1b5a27481939083ba328632a491a091a981a28140818541804154b042b08490a480a380b45091408230913081305410b09842a7a1b5a2b381939083b053ba32b432b132)) = box27704_9_gram52_run32 := by decide +kernel

private def box27704_9_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram52_run32.bind (run row27704Orientation.signs 27 0x52a7a27452b37563b2637653b3827382a47287427642734264914391a28142b0a480b45082508240914091306198b09842a7a1b5a274))).map Grid.toRows)
private def box27704_9_gram52_run64 : Option (Grid 12) := box27704_9_gram52_run64Rows.map Grid.ofRows
private theorem box27704_9_gram52_run64_eq : (box27704_9_gram52_run32.bind (run row27704Orientation.signs 27 0x52a7a27452b37563b2637653b3827382a47287427642734264914391a28142b0a480b45082508240914091306198b09842a7a1b5a274)) = box27704_9_gram52_run64 := by decide +kernel

private theorem box27704_9_gram52_run : box27704_9_gram51_left.bind (run row27704Orientation.signs 91 0x52a7a27452b37563b2637653b3827382a47287427642734264914391a28142b0a480b45082508240914091306198b09842a7a1b5a27481939083ba328632a491a091a981a28140818541804154b042b08490a480a380b45091408230913081305410b09842a7a1b5a2b381939083b053ba32b432b1325032a09180914081b0518490a480a3809140913042a7a1b5a2b352b38193b4839083b263ba32b1326132a091809140818490a480a38091405230913081302130) = box27704_9_gram52_run64 :=
  run_from_eq row27704Orientation.signs 32 59 0x52a7a27452b37563b2637653b3827382a47287427642734264914391a28142b0a480b45082508240914091306198b09842a7a1b5a27481939083ba328632a491a091a981a28140818541804154b042b08490a480a380b45091408230913081305410b09842a7a1b5a2b381939083b053ba32b432b1325032a09180914081b0518490a480a3809140913042a7a1b5a2b352b38193b4839083b263ba32b1326132a091809140818490a480a38091405230913081302130 box27704_9_gram52_run0_eq (run_from_eq row27704Orientation.signs 32 27 0x52a7a27452b37563b2637653b3827382a47287427642734264914391a28142b0a480b45082508240914091306198b09842a7a1b5a27481939083ba328632a491a091a981a28140818541804154b042b08490a480a380b45091408230913081305410b09842a7a1b5a2b381939083b053ba32b432b132 box27704_9_gram52_run32_eq (box27704_9_gram52_run64_eq))

def box27704_9_gram52 : Tree 12 := .close 91 0x52a7a27452b37563b2637653b3827382a47287427642734264914391a28142b0a480b45082508240914091306198b09842a7a1b5a27481939083ba328632a491a091a981a28140818541804154b042b08490a480a380b45091408230913081305410b09842a7a1b5a2b381939083b053ba32b432b1325032a09180914081b0518490a480a3809140913042a7a1b5a2b352b38193b4839083b263ba32b1326132a091809140818490a480a38091405230913081302130
private theorem box27704_9_gram52_checked : box27704_9_gram52.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box27704_9_gram52_run (by decide +kernel)

private def box27704_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram51_right.bind (run row27704Orientation.signs 6 0x42a7a281a480428082302130))).map Grid.toRows)
private def box27704_9_gram53_run0 : Option (Grid 12) := box27704_9_gram53_run0Rows.map Grid.ofRows
private theorem box27704_9_gram53_run0_eq : (box27704_9_gram51_right.bind (run row27704Orientation.signs 6 0x42a7a281a480428082302130)) = box27704_9_gram53_run0 := by decide +kernel

private theorem box27704_9_gram53_run : box27704_9_gram51_right.bind (run row27704Orientation.signs 6 0x42a7a281a480428082302130) = box27704_9_gram53_run0 :=
  box27704_9_gram53_run0_eq

def box27704_9_gram53 : Tree 12 := .close 6 0x42a7a281a480428082302130
private theorem box27704_9_gram53_checked : box27704_9_gram53.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box27704_9_gram53_run (by decide +kernel)

def box27704_9_gram51 : Tree 12 := .split 83 0x6198a2b381939083b4634391a091809140818490a3809140913081939083a091809140818490914091308130a1b5819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140819340919140619340919140913090834081849091808130 2 3 (39571288874321) box27704_9_gram52 box27704_9_gram53
private theorem box27704_9_gram51_checked : box27704_9_gram51.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box27704_9_gram51_run box27704_9_gram51_left_eq box27704_9_gram51_right_eq box27704_9_gram52_checked box27704_9_gram53_checked

def box27704_9_gram45 : Tree 12 := .split 5 0xba81b13252b6b2632130 0 8 (140016987361936) box27704_9_gram46 box27704_9_gram51
private theorem box27704_9_gram45_checked : box27704_9_gram45.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box27704_9_gram45_run box27704_9_gram45_left_eq box27704_9_gram45_right_eq box27704_9_gram46_checked box27704_9_gram51_checked

private def box27704_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram44_right.bind (run row27704Orientation.signs 8 0xa1b5ba81b13282b3b263b28182302130))).map Grid.toRows)
private def box27704_9_gram54_run0 : Option (Grid 12) := box27704_9_gram54_run0Rows.map Grid.ofRows
private theorem box27704_9_gram54_run0_eq : (box27704_9_gram44_right.bind (run row27704Orientation.signs 8 0xa1b5ba81b13282b3b263b28182302130)) = box27704_9_gram54_run0 := by decide +kernel

private theorem box27704_9_gram54_run : box27704_9_gram44_right.bind (run row27704Orientation.signs 8 0xa1b5ba81b13282b3b263b28182302130) = box27704_9_gram54_run0 :=
  box27704_9_gram54_run0_eq

private def box27704_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram54_run0 0 0 0 8 (140016987361936) false).map Grid.toRows)
private def box27704_9_gram54_left : Option (Grid 12) := box27704_9_gram54_leftRows.map Grid.ofRows
private theorem box27704_9_gram54_left_eq : splitChild? row27704Orientation.signs box27704_9_gram54_run0 0 0 0 8 (140016987361936) false = box27704_9_gram54_left := by decide +kernel

private def box27704_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram54_run0 0 0 0 8 (140016987361936) true).map Grid.toRows)
private def box27704_9_gram54_right : Option (Grid 12) := box27704_9_gram54_rightRows.map Grid.ofRows
private theorem box27704_9_gram54_right_eq : splitChild? row27704Orientation.signs box27704_9_gram54_run0 0 0 0 8 (140016987361936) true = box27704_9_gram54_right := by decide +kernel

private def box27704_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram54_left.bind (run row27704Orientation.signs 4 0x9083a08143808130))).map Grid.toRows)
private def box27704_9_gram55_run0 : Option (Grid 12) := box27704_9_gram55_run0Rows.map Grid.ofRows
private theorem box27704_9_gram55_run0_eq : (box27704_9_gram54_left.bind (run row27704Orientation.signs 4 0x9083a08143808130)) = box27704_9_gram55_run0 := by decide +kernel

private theorem box27704_9_gram55_run : box27704_9_gram54_left.bind (run row27704Orientation.signs 4 0x9083a08143808130) = box27704_9_gram55_run0 :=
  box27704_9_gram55_run0_eq

private def box27704_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram55_run0 0 0 2 3 (72079052899135) false).map Grid.toRows)
private def box27704_9_gram55_left : Option (Grid 12) := box27704_9_gram55_leftRows.map Grid.ofRows
private theorem box27704_9_gram55_left_eq : splitChild? row27704Orientation.signs box27704_9_gram55_run0 0 0 2 3 (72079052899135) false = box27704_9_gram55_left := by decide +kernel

private def box27704_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram55_run0 0 0 2 3 (72079052899135) true).map Grid.toRows)
private def box27704_9_gram55_right : Option (Grid 12) := box27704_9_gram55_rightRows.map Grid.ofRows
private theorem box27704_9_gram55_right_eq : splitChild? row27704Orientation.signs box27704_9_gram55_run0 0 0 2 3 (72079052899135) true = box27704_9_gram55_right := by decide +kernel

private def box27704_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram55_left.bind (run row27704Orientation.signs 19 0xa274a472a481a28142a7a1b5b132ba81a281a490a1b5b263a082b132a2814231a28082302130))).map Grid.toRows)
private def box27704_9_gram56_run0 : Option (Grid 12) := box27704_9_gram56_run0Rows.map Grid.ofRows
private theorem box27704_9_gram56_run0_eq : (box27704_9_gram55_left.bind (run row27704Orientation.signs 19 0xa274a472a481a28142a7a1b5b132ba81a281a490a1b5b263a082b132a2814231a28082302130)) = box27704_9_gram56_run0 := by decide +kernel

private theorem box27704_9_gram56_run : box27704_9_gram55_left.bind (run row27704Orientation.signs 19 0xa274a472a481a28142a7a1b5b132ba81a281a490a1b5b263a082b132a2814231a28082302130) = box27704_9_gram56_run0 :=
  box27704_9_gram56_run0_eq

def box27704_9_gram56 : Tree 12 := .close 19 0xa274a472a481a28142a7a1b5b132ba81a281a490a1b5b263a082b132a2814231a28082302130
private theorem box27704_9_gram56_checked : box27704_9_gram56.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram55_left = true :=
  Tree.checkToFrom_close_eq box27704_9_gram56_run (by decide +kernel)

private def box27704_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram55_right.bind (run row27704Orientation.signs 13 0x42a7a274a472a281a490a280a1b5a082b1324281423182302130))).map Grid.toRows)
private def box27704_9_gram57_run0 : Option (Grid 12) := box27704_9_gram57_run0Rows.map Grid.ofRows
private theorem box27704_9_gram57_run0_eq : (box27704_9_gram55_right.bind (run row27704Orientation.signs 13 0x42a7a274a472a281a490a280a1b5a082b1324281423182302130)) = box27704_9_gram57_run0 := by decide +kernel

private theorem box27704_9_gram57_run : box27704_9_gram55_right.bind (run row27704Orientation.signs 13 0x42a7a274a472a281a490a280a1b5a082b1324281423182302130) = box27704_9_gram57_run0 :=
  box27704_9_gram57_run0_eq

def box27704_9_gram57 : Tree 12 := .close 13 0x42a7a274a472a281a490a280a1b5a082b1324281423182302130
private theorem box27704_9_gram57_checked : box27704_9_gram57.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram55_right = true :=
  Tree.checkToFrom_close_eq box27704_9_gram57_run (by decide +kernel)

def box27704_9_gram55 : Tree 12 := .split 4 0x9083a08143808130 2 3 (72079052899135) box27704_9_gram56 box27704_9_gram57
private theorem box27704_9_gram55_checked : box27704_9_gram55.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram54_left = true :=
  Tree.checkToFrom_split_eq box27704_9_gram55_run box27704_9_gram55_left_eq box27704_9_gram55_right_eq box27704_9_gram56_checked box27704_9_gram57_checked

private def box27704_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram54_right.bind (run row27704Orientation.signs 32 0x21a8a1b5a2748193a472ba81a281a4909140b19842a7a1b58193a082b132a2914091a49091409130b2839283a0839083b982a082a29192814081423184904380918082308130))).map Grid.toRows)
private def box27704_9_gram58_run0 : Option (Grid 12) := box27704_9_gram58_run0Rows.map Grid.ofRows
private theorem box27704_9_gram58_run0_eq : (box27704_9_gram54_right.bind (run row27704Orientation.signs 32 0x21a8a1b5a2748193a472ba81a281a4909140b19842a7a1b58193a082b132a2914091a49091409130b2839283a0839083b982a082a29192814081423184904380918082308130)) = box27704_9_gram58_run0 := by decide +kernel

private def box27704_9_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram58_run0.bind (run row27704Orientation.signs 3 0x21a8a1b5a274))).map Grid.toRows)
private def box27704_9_gram58_run32 : Option (Grid 12) := box27704_9_gram58_run32Rows.map Grid.ofRows
private theorem box27704_9_gram58_run32_eq : (box27704_9_gram58_run0.bind (run row27704Orientation.signs 3 0x21a8a1b5a274)) = box27704_9_gram58_run32 := by decide +kernel

private theorem box27704_9_gram58_run : box27704_9_gram54_right.bind (run row27704Orientation.signs 35 0x21a8a1b5a2748193a472ba81a281a4909140b19842a7a1b58193a082b132a2914091a49091409130b2839283a0839083b982a082a29192814081423184904380918082308130) = box27704_9_gram58_run32 :=
  run_from_eq row27704Orientation.signs 32 3 0x21a8a1b5a2748193a472ba81a281a4909140b19842a7a1b58193a082b132a2914091a49091409130b2839283a0839083b982a082a29192814081423184904380918082308130 box27704_9_gram58_run0_eq (box27704_9_gram58_run32_eq)

def box27704_9_gram58 : Tree 12 := .close 35 0x21a8a1b5a2748193a472ba81a281a4909140b19842a7a1b58193a082b132a2914091a49091409130b2839283a0839083b982a082a29192814081423184904380918082308130
private theorem box27704_9_gram58_checked : box27704_9_gram58.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box27704_9_gram58_run (by decide +kernel)

def box27704_9_gram54 : Tree 12 := .split 8 0xa1b5ba81b13282b3b263b28182302130 0 8 (140016987361936) box27704_9_gram55 box27704_9_gram58
private theorem box27704_9_gram54_checked : box27704_9_gram54.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram44_right = true :=
  Tree.checkToFrom_split_eq box27704_9_gram54_run box27704_9_gram54_left_eq box27704_9_gram54_right_eq box27704_9_gram55_checked box27704_9_gram58_checked

def box27704_9_gram44 : Tree 12 := .split 2 0xa0839083 2 3 (55825170886728) box27704_9_gram45 box27704_9_gram54
private theorem box27704_9_gram44_checked : box27704_9_gram44.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box27704_9_gram44_run box27704_9_gram44_left_eq box27704_9_gram44_right_eq box27704_9_gram45_checked box27704_9_gram54_checked

private def box27704_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram43_right.bind (run row27704Orientation.signs 3 0x9140b0839083))).map Grid.toRows)
private def box27704_9_gram59_run0 : Option (Grid 12) := box27704_9_gram59_run0Rows.map Grid.ofRows
private theorem box27704_9_gram59_run0_eq : (box27704_9_gram43_right.bind (run row27704Orientation.signs 3 0x9140b0839083)) = box27704_9_gram59_run0 := by decide +kernel

private theorem box27704_9_gram59_run : box27704_9_gram43_right.bind (run row27704Orientation.signs 3 0x9140b0839083) = box27704_9_gram59_run0 :=
  box27704_9_gram59_run0_eq

private def box27704_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram59_run0 0 0 2 3 (55825170886728) false).map Grid.toRows)
private def box27704_9_gram59_left : Option (Grid 12) := box27704_9_gram59_leftRows.map Grid.ofRows
private theorem box27704_9_gram59_left_eq : splitChild? row27704Orientation.signs box27704_9_gram59_run0 0 0 2 3 (55825170886728) false = box27704_9_gram59_left := by decide +kernel

private def box27704_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram59_run0 0 0 2 3 (55825170886728) true).map Grid.toRows)
private def box27704_9_gram59_right : Option (Grid 12) := box27704_9_gram59_rightRows.map Grid.ofRows
private theorem box27704_9_gram59_right_eq : splitChild? row27704Orientation.signs box27704_9_gram59_run0 0 0 2 3 (55825170886728) true = box27704_9_gram59_right := by decide +kernel

private theorem box27704_9_gram60_run : box27704_9_gram59_left.bind (run row27704Orientation.signs 0 0x0) = box27704_9_gram59_left :=
  run_from_zero row27704Orientation.signs 0 box27704_9_gram59_left

private def box27704_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram59_left 0 0 0 8 (184993823925872) false).map Grid.toRows)
private def box27704_9_gram60_left : Option (Grid 12) := box27704_9_gram60_leftRows.map Grid.ofRows
private theorem box27704_9_gram60_left_eq : splitChild? row27704Orientation.signs box27704_9_gram59_left 0 0 0 8 (184993823925872) false = box27704_9_gram60_left := by decide +kernel

private def box27704_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_9_gram59_left 0 0 0 8 (184993823925872) true).map Grid.toRows)
private def box27704_9_gram60_right : Option (Grid 12) := box27704_9_gram60_rightRows.map Grid.ofRows
private theorem box27704_9_gram60_right_eq : splitChild? row27704Orientation.signs box27704_9_gram59_left 0 0 0 8 (184993823925872) true = box27704_9_gram60_right := by decide +kernel

private def box27704_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram60_left.bind (run row27704Orientation.signs 3 0x109391808130))).map Grid.toRows)
private def box27704_9_gram61_run0 : Option (Grid 12) := box27704_9_gram61_run0Rows.map Grid.ofRows
private theorem box27704_9_gram61_run0_eq : (box27704_9_gram60_left.bind (run row27704Orientation.signs 3 0x109391808130)) = box27704_9_gram61_run0 := by decide +kernel

private theorem box27704_9_gram61_run : box27704_9_gram60_left.bind (run row27704Orientation.signs 3 0x109391808130) = box27704_9_gram61_run0 :=
  box27704_9_gram61_run0_eq

def box27704_9_gram61 : Tree 12 := .close 3 0x109391808130
private theorem box27704_9_gram61_checked : box27704_9_gram61.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram60_left = true :=
  Tree.checkToFrom_close_eq box27704_9_gram61_run (by decide +kernel)

private def box27704_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram60_right.bind (run row27704Orientation.signs 3 0x983191808130))).map Grid.toRows)
private def box27704_9_gram62_run0 : Option (Grid 12) := box27704_9_gram62_run0Rows.map Grid.ofRows
private theorem box27704_9_gram62_run0_eq : (box27704_9_gram60_right.bind (run row27704Orientation.signs 3 0x983191808130)) = box27704_9_gram62_run0 := by decide +kernel

private theorem box27704_9_gram62_run : box27704_9_gram60_right.bind (run row27704Orientation.signs 3 0x983191808130) = box27704_9_gram62_run0 :=
  box27704_9_gram62_run0_eq

def box27704_9_gram62 : Tree 12 := .close 3 0x983191808130
private theorem box27704_9_gram62_checked : box27704_9_gram62.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram60_right = true :=
  Tree.checkToFrom_close_eq box27704_9_gram62_run (by decide +kernel)

def box27704_9_gram60 : Tree 12 := .split 0 0x0 0 8 (184993823925872) box27704_9_gram61 box27704_9_gram62
private theorem box27704_9_gram60_checked : box27704_9_gram60.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram59_left = true :=
  Tree.checkToFrom_split_eq box27704_9_gram60_run box27704_9_gram60_left_eq box27704_9_gram60_right_eq box27704_9_gram61_checked box27704_9_gram62_checked

private def box27704_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram59_right.bind (run row27704Orientation.signs 16 0xb821b230823081302130b32032b8b198b283b982b1328032b281b02182302130))).map Grid.toRows)
private def box27704_9_gram63_run0 : Option (Grid 12) := box27704_9_gram63_run0Rows.map Grid.ofRows
private theorem box27704_9_gram63_run0_eq : (box27704_9_gram59_right.bind (run row27704Orientation.signs 16 0xb821b230823081302130b32032b8b198b283b982b1328032b281b02182302130)) = box27704_9_gram63_run0 := by decide +kernel

private theorem box27704_9_gram63_run : box27704_9_gram59_right.bind (run row27704Orientation.signs 16 0xb821b230823081302130b32032b8b198b283b982b1328032b281b02182302130) = box27704_9_gram63_run0 :=
  box27704_9_gram63_run0_eq

def box27704_9_gram63 : Tree 12 := .close 16 0xb821b230823081302130b32032b8b198b283b982b1328032b281b02182302130
private theorem box27704_9_gram63_checked : box27704_9_gram63.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram59_right = true :=
  Tree.checkToFrom_close_eq box27704_9_gram63_run (by decide +kernel)

def box27704_9_gram59 : Tree 12 := .split 3 0x9140b0839083 2 3 (55825170886728) box27704_9_gram60 box27704_9_gram63
private theorem box27704_9_gram59_checked : box27704_9_gram59.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram43_right = true :=
  Tree.checkToFrom_split_eq box27704_9_gram59_run box27704_9_gram59_left_eq box27704_9_gram59_right_eq box27704_9_gram60_checked box27704_9_gram63_checked

def box27704_9_gram43 : Tree 12 := .split 1 0x82b3 0 8 (162505405643904) box27704_9_gram44 box27704_9_gram59
private theorem box27704_9_gram43_checked : box27704_9_gram43.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box27704_9_gram43_run box27704_9_gram43_left_eq box27704_9_gram43_right_eq box27704_9_gram44_checked box27704_9_gram59_checked

private def box27704_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram42_right.bind (run row27704Orientation.signs 32 0xa0747092a472a0729742a28142314031432197a0a49042a7a1b592839083a092a0827082b13281328032ba81a490a29043808230321082b3b2839283a0839083a182a082b132813280322130321082b3b28321303210b398a298b98282302130))).map Grid.toRows)
private def box27704_9_gram64_run0 : Option (Grid 12) := box27704_9_gram64_run0Rows.map Grid.ofRows
private theorem box27704_9_gram64_run0_eq : (box27704_9_gram42_right.bind (run row27704Orientation.signs 32 0xa0747092a472a0729742a28142314031432197a0a49042a7a1b592839083a092a0827082b13281328032ba81a490a29043808230321082b3b2839283a0839083a182a082b132813280322130321082b3b28321303210b398a298b98282302130)) = box27704_9_gram64_run0 := by decide +kernel

private def box27704_9_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_9_gram64_run0.bind (run row27704Orientation.signs 16 0xa0747092a472a0729742a28142314031432197a0a49042a7a1b592839083a092))).map Grid.toRows)
private def box27704_9_gram64_run32 : Option (Grid 12) := box27704_9_gram64_run32Rows.map Grid.ofRows
private theorem box27704_9_gram64_run32_eq : (box27704_9_gram64_run0.bind (run row27704Orientation.signs 16 0xa0747092a472a0729742a28142314031432197a0a49042a7a1b592839083a092)) = box27704_9_gram64_run32 := by decide +kernel

private theorem box27704_9_gram64_run : box27704_9_gram42_right.bind (run row27704Orientation.signs 48 0xa0747092a472a0729742a28142314031432197a0a49042a7a1b592839083a092a0827082b13281328032ba81a490a29043808230321082b3b2839283a0839083a182a082b132813280322130321082b3b28321303210b398a298b98282302130) = box27704_9_gram64_run32 :=
  run_from_eq row27704Orientation.signs 32 16 0xa0747092a472a0729742a28142314031432197a0a49042a7a1b592839083a092a0827082b13281328032ba81a490a29043808230321082b3b2839283a0839083a182a082b132813280322130321082b3b28321303210b398a298b98282302130 box27704_9_gram64_run0_eq (box27704_9_gram64_run32_eq)

def box27704_9_gram64 : Tree 12 := .close 48 0xa0747092a472a0729742a28142314031432197a0a49042a7a1b592839083a092a0827082b13281328032ba81a490a29043808230321082b3b2839283a0839083a182a082b132813280322130321082b3b28321303210b398a298b98282302130
private theorem box27704_9_gram64_checked : box27704_9_gram64.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box27704_9_gram64_run (by decide +kernel)

def box27704_9_gram42 : Tree 12 := .split 0 0x0 2 3 (88332934911542) box27704_9_gram43 box27704_9_gram64
theorem box27704_9_gram42_checked : box27704_9_gram42.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27704_9_gram42_run box27704_9_gram42_left_eq box27704_9_gram42_right_eq box27704_9_gram43_checked box27704_9_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
