module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box08.Bounds

/-! # Gram checks for row 27704 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27704_8_gram38_run : box27704_8_gram0_right.bind (run row27704Orientation.signs 0 0x0) = box27704_8_gram0_right :=
  run_from_zero row27704Orientation.signs 0 box27704_8_gram0_right

private def box27704_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram0_right 0 0 2 3 (87516924182672) false).map Grid.toRows)
private def box27704_8_gram38_left : Option (Grid 12) := box27704_8_gram38_leftRows.map Grid.ofRows
private theorem box27704_8_gram38_left_eq : splitChild? row27704Orientation.signs box27704_8_gram0_right 0 0 2 3 (87516924182672) false = box27704_8_gram38_left := by decide +kernel

private def box27704_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram0_right 0 0 2 3 (87516924182672) true).map Grid.toRows)
private def box27704_8_gram38_right : Option (Grid 12) := box27704_8_gram38_rightRows.map Grid.ofRows
private theorem box27704_8_gram38_right_eq : splitChild? row27704Orientation.signs box27704_8_gram0_right 0 0 2 3 (87516924182672) true = box27704_8_gram38_right := by decide +kernel

private def box27704_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram38_left.bind (run row27704Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27704_8_gram39_run0 : Option (Grid 12) := box27704_8_gram39_run0Rows.map Grid.ofRows
private theorem box27704_8_gram39_run0_eq : (box27704_8_gram38_left.bind (run row27704Orientation.signs 1 0x2130)) = box27704_8_gram39_run0 := by decide +kernel

private theorem box27704_8_gram39_run : box27704_8_gram38_left.bind (run row27704Orientation.signs 1 0x2130) = box27704_8_gram39_run0 :=
  box27704_8_gram39_run0_eq

private def box27704_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram39_run0 0 0 0 8 (161973164625161) false).map Grid.toRows)
private def box27704_8_gram39_left : Option (Grid 12) := box27704_8_gram39_leftRows.map Grid.ofRows
private theorem box27704_8_gram39_left_eq : splitChild? row27704Orientation.signs box27704_8_gram39_run0 0 0 0 8 (161973164625161) false = box27704_8_gram39_left := by decide +kernel

private def box27704_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram39_run0 0 0 0 8 (161973164625161) true).map Grid.toRows)
private def box27704_8_gram39_right : Option (Grid 12) := box27704_8_gram39_rightRows.map Grid.ofRows
private theorem box27704_8_gram39_right_eq : splitChild? row27704Orientation.signs box27704_8_gram39_run0 0 0 0 8 (161973164625161) true = box27704_8_gram39_right := by decide +kernel

private def box27704_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram39_left.bind (run row27704Orientation.signs 2 0xa0839083))).map Grid.toRows)
private def box27704_8_gram40_run0 : Option (Grid 12) := box27704_8_gram40_run0Rows.map Grid.ofRows
private theorem box27704_8_gram40_run0_eq : (box27704_8_gram39_left.bind (run row27704Orientation.signs 2 0xa0839083)) = box27704_8_gram40_run0 := by decide +kernel

private theorem box27704_8_gram40_run : box27704_8_gram39_left.bind (run row27704Orientation.signs 2 0xa0839083) = box27704_8_gram40_run0 :=
  box27704_8_gram40_run0_eq

private def box27704_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram40_run0 0 0 2 3 (54873979290382) false).map Grid.toRows)
private def box27704_8_gram40_left : Option (Grid 12) := box27704_8_gram40_leftRows.map Grid.ofRows
private theorem box27704_8_gram40_left_eq : splitChild? row27704Orientation.signs box27704_8_gram40_run0 0 0 2 3 (54873979290382) false = box27704_8_gram40_left := by decide +kernel

private def box27704_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram40_run0 0 0 2 3 (54873979290382) true).map Grid.toRows)
private def box27704_8_gram40_right : Option (Grid 12) := box27704_8_gram40_rightRows.map Grid.ofRows
private theorem box27704_8_gram40_right_eq : splitChild? row27704Orientation.signs box27704_8_gram40_run0 0 0 2 3 (54873979290382) true = box27704_8_gram40_right := by decide +kernel

private def box27704_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram40_left.bind (run row27704Orientation.signs 7 0xa1b5ba8152b3b13252b6b2632130))).map Grid.toRows)
private def box27704_8_gram41_run0 : Option (Grid 12) := box27704_8_gram41_run0Rows.map Grid.ofRows
private theorem box27704_8_gram41_run0_eq : (box27704_8_gram40_left.bind (run row27704Orientation.signs 7 0xa1b5ba8152b3b13252b6b2632130)) = box27704_8_gram41_run0 := by decide +kernel

private theorem box27704_8_gram41_run : box27704_8_gram40_left.bind (run row27704Orientation.signs 7 0xa1b5ba8152b3b13252b6b2632130) = box27704_8_gram41_run0 :=
  box27704_8_gram41_run0_eq

private def box27704_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram41_run0 0 0 0 8 (139403343787288) false).map Grid.toRows)
private def box27704_8_gram41_left : Option (Grid 12) := box27704_8_gram41_leftRows.map Grid.ofRows
private theorem box27704_8_gram41_left_eq : splitChild? row27704Orientation.signs box27704_8_gram41_run0 0 0 0 8 (139403343787288) false = box27704_8_gram41_left := by decide +kernel

private def box27704_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram41_run0 0 0 0 8 (139403343787288) true).map Grid.toRows)
private def box27704_8_gram41_right : Option (Grid 12) := box27704_8_gram41_rightRows.map Grid.ofRows
private theorem box27704_8_gram41_right_eq : splitChild? row27704Orientation.signs box27704_8_gram41_run0 0 0 0 8 (139403343787288) true = box27704_8_gram41_right := by decide +kernel

private def box27704_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram41_left.bind (run row27704Orientation.signs 8 0xb481a481408184904380908391808130))).map Grid.toRows)
private def box27704_8_gram42_run0 : Option (Grid 12) := box27704_8_gram42_run0Rows.map Grid.ofRows
private theorem box27704_8_gram42_run0_eq : (box27704_8_gram41_left.bind (run row27704Orientation.signs 8 0xb481a481408184904380908391808130)) = box27704_8_gram42_run0 := by decide +kernel

private theorem box27704_8_gram42_run : box27704_8_gram41_left.bind (run row27704Orientation.signs 8 0xb481a481408184904380908391808130) = box27704_8_gram42_run0 :=
  box27704_8_gram42_run0_eq

private def box27704_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram42_run0 0 0 2 3 (38552506844237) false).map Grid.toRows)
private def box27704_8_gram42_left : Option (Grid 12) := box27704_8_gram42_leftRows.map Grid.ofRows
private theorem box27704_8_gram42_left_eq : splitChild? row27704Orientation.signs box27704_8_gram42_run0 0 0 2 3 (38552506844237) false = box27704_8_gram42_left := by decide +kernel

private def box27704_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram42_run0 0 0 2 3 (38552506844237) true).map Grid.toRows)
private def box27704_8_gram42_right : Option (Grid 12) := box27704_8_gram42_rightRows.map Grid.ofRows
private theorem box27704_8_gram42_right_eq : splitChild? row27704Orientation.signs box27704_8_gram42_run0 0 0 2 3 (38552506844237) true = box27704_8_gram42_right := by decide +kernel

private def box27704_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram42_left.bind (run row27704Orientation.signs 32 0x52a7a27475637382a47276427342a481a28142b0b450824042a7a1b582b4a27443b26492a472ba32a481a281a34154b042a7a1b582b4a274928343b2b482ba81a481a25142b0a490b450825042a7a1b5a095b132ba81a481a081a251854195b054b0b950b45095405410a1b52153b053b482b132b0325032ba81b451b05152b3b263b132428195415421823052302130))).map Grid.toRows)
private def box27704_8_gram43_run0 : Option (Grid 12) := box27704_8_gram43_run0Rows.map Grid.ofRows
private theorem box27704_8_gram43_run0_eq : (box27704_8_gram42_left.bind (run row27704Orientation.signs 32 0x52a7a27475637382a47276427342a481a28142b0b450824042a7a1b582b4a27443b26492a472ba32a481a281a34154b042a7a1b582b4a274928343b2b482ba81a481a25142b0a490b450825042a7a1b5a095b132ba81a481a081a251854195b054b0b950b45095405410a1b52153b053b482b132b0325032ba81b451b05152b3b263b132428195415421823052302130)) = box27704_8_gram43_run0 := by decide +kernel

private def box27704_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram43_run0.bind (run row27704Orientation.signs 32 0x52a7a27475637382a47276427342a481a28142b0b450824042a7a1b582b4a27443b26492a472ba32a481a281a34154b042a7a1b582b4a274928343b2b482ba81a481a25142b0a490b450825042a7a1b5))).map Grid.toRows)
private def box27704_8_gram43_run32 : Option (Grid 12) := box27704_8_gram43_run32Rows.map Grid.ofRows
private theorem box27704_8_gram43_run32_eq : (box27704_8_gram43_run0.bind (run row27704Orientation.signs 32 0x52a7a27475637382a47276427342a481a28142b0b450824042a7a1b582b4a27443b26492a472ba32a481a281a34154b042a7a1b582b4a274928343b2b482ba81a481a25142b0a490b450825042a7a1b5)) = box27704_8_gram43_run32 := by decide +kernel

private def box27704_8_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram43_run32.bind (run row27704Orientation.signs 8 0x52a7a27475637382a47276427342a481))).map Grid.toRows)
private def box27704_8_gram43_run64 : Option (Grid 12) := box27704_8_gram43_run64Rows.map Grid.ofRows
private theorem box27704_8_gram43_run64_eq : (box27704_8_gram43_run32.bind (run row27704Orientation.signs 8 0x52a7a27475637382a47276427342a481)) = box27704_8_gram43_run64 := by decide +kernel

private theorem box27704_8_gram43_run : box27704_8_gram42_left.bind (run row27704Orientation.signs 72 0x52a7a27475637382a47276427342a481a28142b0b450824042a7a1b582b4a27443b26492a472ba32a481a281a34154b042a7a1b582b4a274928343b2b482ba81a481a25142b0a490b450825042a7a1b5a095b132ba81a481a081a251854195b054b0b950b45095405410a1b52153b053b482b132b0325032ba81b451b05152b3b263b132428195415421823052302130) = box27704_8_gram43_run64 :=
  run_from_eq row27704Orientation.signs 32 40 0x52a7a27475637382a47276427342a481a28142b0b450824042a7a1b582b4a27443b26492a472ba32a481a281a34154b042a7a1b582b4a274928343b2b482ba81a481a25142b0a490b450825042a7a1b5a095b132ba81a481a081a251854195b054b0b950b45095405410a1b52153b053b482b132b0325032ba81b451b05152b3b263b132428195415421823052302130 box27704_8_gram43_run0_eq (run_from_eq row27704Orientation.signs 32 8 0x52a7a27475637382a47276427342a481a28142b0b450824042a7a1b582b4a27443b26492a472ba32a481a281a34154b042a7a1b582b4a274928343b2b482ba81a481a25142b0a490b450825042a7a1b5 box27704_8_gram43_run32_eq (box27704_8_gram43_run64_eq))

def box27704_8_gram43 : Tree 12 := .close 72 0x52a7a27475637382a47276427342a481a28142b0b450824042a7a1b582b4a27443b26492a472ba32a481a281a34154b042a7a1b582b4a274928343b2b482ba81a481a25142b0a490b450825042a7a1b5a095b132ba81a481a081a251854195b054b0b950b45095405410a1b52153b053b482b132b0325032ba81b451b05152b3b263b132428195415421823052302130
private theorem box27704_8_gram43_checked : box27704_8_gram43.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box27704_8_gram43_run (by decide +kernel)

private def box27704_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram42_right.bind (run row27704Orientation.signs 11 0xa274a472a481a28142a7a1b5b132a281423182302130))).map Grid.toRows)
private def box27704_8_gram44_run0 : Option (Grid 12) := box27704_8_gram44_run0Rows.map Grid.ofRows
private theorem box27704_8_gram44_run0_eq : (box27704_8_gram42_right.bind (run row27704Orientation.signs 11 0xa274a472a481a28142a7a1b5b132a281423182302130)) = box27704_8_gram44_run0 := by decide +kernel

private theorem box27704_8_gram44_run : box27704_8_gram42_right.bind (run row27704Orientation.signs 11 0xa274a472a481a28142a7a1b5b132a281423182302130) = box27704_8_gram44_run0 :=
  box27704_8_gram44_run0_eq

def box27704_8_gram44 : Tree 12 := .close 11 0xa274a472a481a28142a7a1b5b132a281423182302130
private theorem box27704_8_gram44_checked : box27704_8_gram44.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box27704_8_gram44_run (by decide +kernel)

def box27704_8_gram42 : Tree 12 := .split 8 0xb481a481408184904380908391808130 2 3 (38552506844237) box27704_8_gram43 box27704_8_gram44
private theorem box27704_8_gram42_checked : box27704_8_gram42.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box27704_8_gram42_run box27704_8_gram42_left_eq box27704_8_gram42_right_eq box27704_8_gram43_checked box27704_8_gram44_checked

private def box27704_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram41_right.bind (run row27704Orientation.signs 32 0xa2b381939083a091809140818490a3809140913081939083a09180914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091408193908380914081849091409130819390838091408184909140913081939083809140818490914081934091914040919140913090834081849091808130))).map Grid.toRows)
private def box27704_8_gram45_run0 : Option (Grid 12) := box27704_8_gram45_run0Rows.map Grid.ofRows
private theorem box27704_8_gram45_run0_eq : (box27704_8_gram41_right.bind (run row27704Orientation.signs 32 0xa2b381939083a091809140818490a3809140913081939083a09180914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091408193908380914081849091409130819390838091408184909140913081939083809140818490914081934091914040919140913090834081849091808130)) = box27704_8_gram45_run0 := by decide +kernel

private def box27704_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram45_run0.bind (run row27704Orientation.signs 32 0xa2b381939083a091809140818490a3809140913081939083a091809140818490914091308193908380914081849091409130819390838091408184909140913081939083809140818490))).map Grid.toRows)
private def box27704_8_gram45_run32 : Option (Grid 12) := box27704_8_gram45_run32Rows.map Grid.ofRows
private theorem box27704_8_gram45_run32_eq : (box27704_8_gram45_run0.bind (run row27704Orientation.signs 32 0xa2b381939083a091809140818490a3809140913081939083a091809140818490914091308193908380914081849091409130819390838091408184909140913081939083809140818490)) = box27704_8_gram45_run32 := by decide +kernel

private def box27704_8_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram45_run32.bind (run row27704Orientation.signs 5 0xa2b381939083a0918091))).map Grid.toRows)
private def box27704_8_gram45_run64 : Option (Grid 12) := box27704_8_gram45_run64Rows.map Grid.ofRows
private theorem box27704_8_gram45_run64_eq : (box27704_8_gram45_run32.bind (run row27704Orientation.signs 5 0xa2b381939083a0918091)) = box27704_8_gram45_run64 := by decide +kernel

private theorem box27704_8_gram45_run : box27704_8_gram41_right.bind (run row27704Orientation.signs 69 0xa2b381939083a091809140818490a3809140913081939083a09180914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091408193908380914081849091409130819390838091408184909140913081939083809140818490914081934091914040919140913090834081849091808130) = box27704_8_gram45_run64 :=
  run_from_eq row27704Orientation.signs 32 37 0xa2b381939083a091809140818490a3809140913081939083a09180914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091408193908380914081849091409130819390838091408184909140913081939083809140818490914081934091914040919140913090834081849091808130 box27704_8_gram45_run0_eq (run_from_eq row27704Orientation.signs 32 5 0xa2b381939083a091809140818490a3809140913081939083a091809140818490914091308193908380914081849091409130819390838091408184909140913081939083809140818490 box27704_8_gram45_run32_eq (box27704_8_gram45_run64_eq))

private def box27704_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram45_run64 0 0 2 3 (38552506844237) false).map Grid.toRows)
private def box27704_8_gram45_left : Option (Grid 12) := box27704_8_gram45_leftRows.map Grid.ofRows
private theorem box27704_8_gram45_left_eq : splitChild? row27704Orientation.signs box27704_8_gram45_run64 0 0 2 3 (38552506844237) false = box27704_8_gram45_left := by decide +kernel

private def box27704_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram45_run64 0 0 2 3 (38552506844237) true).map Grid.toRows)
private def box27704_8_gram45_right : Option (Grid 12) := box27704_8_gram45_rightRows.map Grid.ofRows
private theorem box27704_8_gram45_right_eq : splitChild? row27704Orientation.signs box27704_8_gram45_run64 0 0 2 3 (38552506844237) true = box27704_8_gram45_right := by decide +kernel

private def box27704_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram45_left.bind (run row27704Orientation.signs 32 0x52a882a5a274a472a481a281854154b042b0b450825082308130b09842a7a1b5819390832153b053ba32b4325432b13250328091a281b0518541a480a3809140823091308130541042a7a1b5a2b352b38193b4839083b263ba32b13250324391a09180914081b45154218490a480a3804280914082305230913081302130))).map Grid.toRows)
private def box27704_8_gram46_run0 : Option (Grid 12) := box27704_8_gram46_run0Rows.map Grid.ofRows
private theorem box27704_8_gram46_run0_eq : (box27704_8_gram45_left.bind (run row27704Orientation.signs 32 0x52a882a5a274a472a481a281854154b042b0b450825082308130b09842a7a1b5819390832153b053ba32b4325432b13250328091a281b0518541a480a3809140823091308130541042a7a1b5a2b352b38193b4839083b263ba32b13250324391a09180914081b45154218490a480a3804280914082305230913081302130)) = box27704_8_gram46_run0 := by decide +kernel

private def box27704_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram46_run0.bind (run row27704Orientation.signs 31 0x52a882a5a274a472a481a281854154b042b0b450825082308130b09842a7a1b5819390832153b053ba32b4325432b13250328091a281b0518541a480a380))).map Grid.toRows)
private def box27704_8_gram46_run32 : Option (Grid 12) := box27704_8_gram46_run32Rows.map Grid.ofRows
private theorem box27704_8_gram46_run32_eq : (box27704_8_gram46_run0.bind (run row27704Orientation.signs 31 0x52a882a5a274a472a481a281854154b042b0b450825082308130b09842a7a1b5819390832153b053ba32b4325432b13250328091a281b0518541a480a380)) = box27704_8_gram46_run32 := by decide +kernel

private theorem box27704_8_gram46_run : box27704_8_gram45_left.bind (run row27704Orientation.signs 63 0x52a882a5a274a472a481a281854154b042b0b450825082308130b09842a7a1b5819390832153b053ba32b4325432b13250328091a281b0518541a480a3809140823091308130541042a7a1b5a2b352b38193b4839083b263ba32b13250324391a09180914081b45154218490a480a3804280914082305230913081302130) = box27704_8_gram46_run32 :=
  run_from_eq row27704Orientation.signs 32 31 0x52a882a5a274a472a481a281854154b042b0b450825082308130b09842a7a1b5819390832153b053ba32b4325432b13250328091a281b0518541a480a3809140823091308130541042a7a1b5a2b352b38193b4839083b263ba32b13250324391a09180914081b45154218490a480a3804280914082305230913081302130 box27704_8_gram46_run0_eq (box27704_8_gram46_run32_eq)

def box27704_8_gram46 : Tree 12 := .close 63 0x52a882a5a274a472a481a281854154b042b0b450825082308130b09842a7a1b5819390832153b053ba32b4325432b13250328091a281b0518541a480a3809140823091308130541042a7a1b5a2b352b38193b4839083b263ba32b13250324391a09180914081b45154218490a480a3804280914082305230913081302130
private theorem box27704_8_gram46_checked : box27704_8_gram46.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box27704_8_gram46_run (by decide +kernel)

private def box27704_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram45_right.bind (run row27704Orientation.signs 7 0x42a7a274a2814281a48082302130))).map Grid.toRows)
private def box27704_8_gram47_run0 : Option (Grid 12) := box27704_8_gram47_run0Rows.map Grid.ofRows
private theorem box27704_8_gram47_run0_eq : (box27704_8_gram45_right.bind (run row27704Orientation.signs 7 0x42a7a274a2814281a48082302130)) = box27704_8_gram47_run0 := by decide +kernel

private theorem box27704_8_gram47_run : box27704_8_gram45_right.bind (run row27704Orientation.signs 7 0x42a7a274a2814281a48082302130) = box27704_8_gram47_run0 :=
  box27704_8_gram47_run0_eq

def box27704_8_gram47 : Tree 12 := .close 7 0x42a7a274a2814281a48082302130
private theorem box27704_8_gram47_checked : box27704_8_gram47.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box27704_8_gram47_run (by decide +kernel)

def box27704_8_gram45 : Tree 12 := .split 69 0xa2b381939083a091809140818490a3809140913081939083a09180914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091408193908380914081849091409130819390838091408184909140913081939083809140818490914081934091914040919140913090834081849091808130 2 3 (38552506844237) box27704_8_gram46 box27704_8_gram47
private theorem box27704_8_gram45_checked : box27704_8_gram45.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box27704_8_gram45_run box27704_8_gram45_left_eq box27704_8_gram45_right_eq box27704_8_gram46_checked box27704_8_gram47_checked

def box27704_8_gram41 : Tree 12 := .split 7 0xa1b5ba8152b3b13252b6b2632130 0 8 (139403343787288) box27704_8_gram42 box27704_8_gram45
private theorem box27704_8_gram41_checked : box27704_8_gram41.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box27704_8_gram41_run box27704_8_gram41_left_eq box27704_8_gram41_right_eq box27704_8_gram42_checked box27704_8_gram45_checked

private def box27704_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram40_right.bind (run row27704Orientation.signs 8 0xa1b5ba81b13282b3b263b28182302130))).map Grid.toRows)
private def box27704_8_gram48_run0 : Option (Grid 12) := box27704_8_gram48_run0Rows.map Grid.ofRows
private theorem box27704_8_gram48_run0_eq : (box27704_8_gram40_right.bind (run row27704Orientation.signs 8 0xa1b5ba81b13282b3b263b28182302130)) = box27704_8_gram48_run0 := by decide +kernel

private theorem box27704_8_gram48_run : box27704_8_gram40_right.bind (run row27704Orientation.signs 8 0xa1b5ba81b13282b3b263b28182302130) = box27704_8_gram48_run0 :=
  box27704_8_gram48_run0_eq

private def box27704_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram48_run0 0 0 0 8 (139403343787288) false).map Grid.toRows)
private def box27704_8_gram48_left : Option (Grid 12) := box27704_8_gram48_leftRows.map Grid.ofRows
private theorem box27704_8_gram48_left_eq : splitChild? row27704Orientation.signs box27704_8_gram48_run0 0 0 0 8 (139403343787288) false = box27704_8_gram48_left := by decide +kernel

private def box27704_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram48_run0 0 0 0 8 (139403343787288) true).map Grid.toRows)
private def box27704_8_gram48_right : Option (Grid 12) := box27704_8_gram48_rightRows.map Grid.ofRows
private theorem box27704_8_gram48_right_eq : splitChild? row27704Orientation.signs box27704_8_gram48_run0 0 0 0 8 (139403343787288) true = box27704_8_gram48_right := by decide +kernel

private def box27704_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram48_left.bind (run row27704Orientation.signs 2 0x43808130))).map Grid.toRows)
private def box27704_8_gram49_run0 : Option (Grid 12) := box27704_8_gram49_run0Rows.map Grid.ofRows
private theorem box27704_8_gram49_run0_eq : (box27704_8_gram48_left.bind (run row27704Orientation.signs 2 0x43808130)) = box27704_8_gram49_run0 := by decide +kernel

private theorem box27704_8_gram49_run : box27704_8_gram48_left.bind (run row27704Orientation.signs 2 0x43808130) = box27704_8_gram49_run0 :=
  box27704_8_gram49_run0_eq

private def box27704_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram49_run0 0 0 2 3 (71195451736527) false).map Grid.toRows)
private def box27704_8_gram49_left : Option (Grid 12) := box27704_8_gram49_leftRows.map Grid.ofRows
private theorem box27704_8_gram49_left_eq : splitChild? row27704Orientation.signs box27704_8_gram49_run0 0 0 2 3 (71195451736527) false = box27704_8_gram49_left := by decide +kernel

private def box27704_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram49_run0 0 0 2 3 (71195451736527) true).map Grid.toRows)
private def box27704_8_gram49_right : Option (Grid 12) := box27704_8_gram49_rightRows.map Grid.ofRows
private theorem box27704_8_gram49_right_eq : splitChild? row27704Orientation.signs box27704_8_gram49_run0 0 0 2 3 (71195451736527) true = box27704_8_gram49_right := by decide +kernel

private def box27704_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram49_left.bind (run row27704Orientation.signs 10 0x42a7a481a281a490a1b5a082b132423182302130))).map Grid.toRows)
private def box27704_8_gram50_run0 : Option (Grid 12) := box27704_8_gram50_run0Rows.map Grid.ofRows
private theorem box27704_8_gram50_run0_eq : (box27704_8_gram49_left.bind (run row27704Orientation.signs 10 0x42a7a481a281a490a1b5a082b132423182302130)) = box27704_8_gram50_run0 := by decide +kernel

private theorem box27704_8_gram50_run : box27704_8_gram49_left.bind (run row27704Orientation.signs 10 0x42a7a481a281a490a1b5a082b132423182302130) = box27704_8_gram50_run0 :=
  box27704_8_gram50_run0_eq

def box27704_8_gram50 : Tree 12 := .close 10 0x42a7a481a281a490a1b5a082b132423182302130
private theorem box27704_8_gram50_checked : box27704_8_gram50.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box27704_8_gram50_run (by decide +kernel)

private def box27704_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram49_right.bind (run row27704Orientation.signs 10 0x42a7a274a472a281a490a0824281a28082302130))).map Grid.toRows)
private def box27704_8_gram51_run0 : Option (Grid 12) := box27704_8_gram51_run0Rows.map Grid.ofRows
private theorem box27704_8_gram51_run0_eq : (box27704_8_gram49_right.bind (run row27704Orientation.signs 10 0x42a7a274a472a281a490a0824281a28082302130)) = box27704_8_gram51_run0 := by decide +kernel

private theorem box27704_8_gram51_run : box27704_8_gram49_right.bind (run row27704Orientation.signs 10 0x42a7a274a472a281a490a0824281a28082302130) = box27704_8_gram51_run0 :=
  box27704_8_gram51_run0_eq

def box27704_8_gram51 : Tree 12 := .close 10 0x42a7a274a472a281a490a0824281a28082302130
private theorem box27704_8_gram51_checked : box27704_8_gram51.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box27704_8_gram51_run (by decide +kernel)

def box27704_8_gram49 : Tree 12 := .split 2 0x43808130 2 3 (71195451736527) box27704_8_gram50 box27704_8_gram51
private theorem box27704_8_gram49_checked : box27704_8_gram49.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box27704_8_gram49_run box27704_8_gram49_left_eq box27704_8_gram49_right_eq box27704_8_gram50_checked box27704_8_gram51_checked

private def box27704_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram48_right.bind (run row27704Orientation.signs 24 0xa9729742a29142312190924042a74391a2914091a490913091849283a0839083a082a291928142814081918082308130))).map Grid.toRows)
private def box27704_8_gram52_run0 : Option (Grid 12) := box27704_8_gram52_run0Rows.map Grid.ofRows
private theorem box27704_8_gram52_run0_eq : (box27704_8_gram48_right.bind (run row27704Orientation.signs 24 0xa9729742a29142312190924042a74391a2914091a490913091849283a0839083a082a291928142814081918082308130)) = box27704_8_gram52_run0 := by decide +kernel

private theorem box27704_8_gram52_run : box27704_8_gram48_right.bind (run row27704Orientation.signs 24 0xa9729742a29142312190924042a74391a2914091a490913091849283a0839083a082a291928142814081918082308130) = box27704_8_gram52_run0 :=
  box27704_8_gram52_run0_eq

def box27704_8_gram52 : Tree 12 := .close 24 0xa9729742a29142312190924042a74391a2914091a490913091849283a0839083a082a291928142814081918082308130
private theorem box27704_8_gram52_checked : box27704_8_gram52.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box27704_8_gram52_run (by decide +kernel)

def box27704_8_gram48 : Tree 12 := .split 8 0xa1b5ba81b13282b3b263b28182302130 0 8 (139403343787288) box27704_8_gram49 box27704_8_gram52
private theorem box27704_8_gram48_checked : box27704_8_gram48.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram40_right = true :=
  Tree.checkToFrom_split_eq box27704_8_gram48_run box27704_8_gram48_left_eq box27704_8_gram48_right_eq box27704_8_gram49_checked box27704_8_gram52_checked

def box27704_8_gram40 : Tree 12 := .split 2 0xa0839083 2 3 (54873979290382) box27704_8_gram41 box27704_8_gram48
private theorem box27704_8_gram40_checked : box27704_8_gram40.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box27704_8_gram40_run box27704_8_gram40_left_eq box27704_8_gram40_right_eq box27704_8_gram41_checked box27704_8_gram48_checked

private def box27704_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram39_right.bind (run row27704Orientation.signs 6 0xb132b2639140b28390838230))).map Grid.toRows)
private def box27704_8_gram53_run0 : Option (Grid 12) := box27704_8_gram53_run0Rows.map Grid.ofRows
private theorem box27704_8_gram53_run0_eq : (box27704_8_gram39_right.bind (run row27704Orientation.signs 6 0xb132b2639140b28390838230)) = box27704_8_gram53_run0 := by decide +kernel

private theorem box27704_8_gram53_run : box27704_8_gram39_right.bind (run row27704Orientation.signs 6 0xb132b2639140b28390838230) = box27704_8_gram53_run0 :=
  box27704_8_gram53_run0_eq

private def box27704_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram53_run0 0 0 2 3 (54873979290382) false).map Grid.toRows)
private def box27704_8_gram53_left : Option (Grid 12) := box27704_8_gram53_leftRows.map Grid.ofRows
private theorem box27704_8_gram53_left_eq : splitChild? row27704Orientation.signs box27704_8_gram53_run0 0 0 2 3 (54873979290382) false = box27704_8_gram53_left := by decide +kernel

private def box27704_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram53_run0 0 0 2 3 (54873979290382) true).map Grid.toRows)
private def box27704_8_gram53_right : Option (Grid 12) := box27704_8_gram53_rightRows.map Grid.ofRows
private theorem box27704_8_gram53_right_eq : splitChild? row27704Orientation.signs box27704_8_gram53_run0 0 0 2 3 (54873979290382) true = box27704_8_gram53_right := by decide +kernel

private theorem box27704_8_gram54_run : box27704_8_gram53_left.bind (run row27704Orientation.signs 0 0x0) = box27704_8_gram53_left :=
  run_from_zero row27704Orientation.signs 0 box27704_8_gram53_left

private def box27704_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram53_left 0 0 0 8 (184542985463034) false).map Grid.toRows)
private def box27704_8_gram54_left : Option (Grid 12) := box27704_8_gram54_leftRows.map Grid.ofRows
private theorem box27704_8_gram54_left_eq : splitChild? row27704Orientation.signs box27704_8_gram53_left 0 0 0 8 (184542985463034) false = box27704_8_gram54_left := by decide +kernel

private def box27704_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram53_left 0 0 0 8 (184542985463034) true).map Grid.toRows)
private def box27704_8_gram54_right : Option (Grid 12) := box27704_8_gram54_rightRows.map Grid.ofRows
private theorem box27704_8_gram54_right_eq : splitChild? row27704Orientation.signs box27704_8_gram53_left 0 0 0 8 (184542985463034) true = box27704_8_gram54_right := by decide +kernel

private def box27704_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram54_left.bind (run row27704Orientation.signs 3 0x109391808130))).map Grid.toRows)
private def box27704_8_gram55_run0 : Option (Grid 12) := box27704_8_gram55_run0Rows.map Grid.ofRows
private theorem box27704_8_gram55_run0_eq : (box27704_8_gram54_left.bind (run row27704Orientation.signs 3 0x109391808130)) = box27704_8_gram55_run0 := by decide +kernel

private theorem box27704_8_gram55_run : box27704_8_gram54_left.bind (run row27704Orientation.signs 3 0x109391808130) = box27704_8_gram55_run0 :=
  box27704_8_gram55_run0_eq

def box27704_8_gram55 : Tree 12 := .close 3 0x109391808130
private theorem box27704_8_gram55_checked : box27704_8_gram55.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram54_left = true :=
  Tree.checkToFrom_close_eq box27704_8_gram55_run (by decide +kernel)

private def box27704_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram54_right.bind (run row27704Orientation.signs 3 0x983191808130))).map Grid.toRows)
private def box27704_8_gram56_run0 : Option (Grid 12) := box27704_8_gram56_run0Rows.map Grid.ofRows
private theorem box27704_8_gram56_run0_eq : (box27704_8_gram54_right.bind (run row27704Orientation.signs 3 0x983191808130)) = box27704_8_gram56_run0 := by decide +kernel

private theorem box27704_8_gram56_run : box27704_8_gram54_right.bind (run row27704Orientation.signs 3 0x983191808130) = box27704_8_gram56_run0 :=
  box27704_8_gram56_run0_eq

def box27704_8_gram56 : Tree 12 := .close 3 0x983191808130
private theorem box27704_8_gram56_checked : box27704_8_gram56.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box27704_8_gram56_run (by decide +kernel)

def box27704_8_gram54 : Tree 12 := .split 0 0x0 0 8 (184542985463034) box27704_8_gram55 box27704_8_gram56
private theorem box27704_8_gram54_checked : box27704_8_gram54.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram53_left = true :=
  Tree.checkToFrom_split_eq box27704_8_gram54_run box27704_8_gram54_left_eq box27704_8_gram54_right_eq box27704_8_gram55_checked box27704_8_gram56_checked

private def box27704_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram53_right.bind (run row27704Orientation.signs 7 0xb23032b8b283b083b02182302130))).map Grid.toRows)
private def box27704_8_gram57_run0 : Option (Grid 12) := box27704_8_gram57_run0Rows.map Grid.ofRows
private theorem box27704_8_gram57_run0_eq : (box27704_8_gram53_right.bind (run row27704Orientation.signs 7 0xb23032b8b283b083b02182302130)) = box27704_8_gram57_run0 := by decide +kernel

private theorem box27704_8_gram57_run : box27704_8_gram53_right.bind (run row27704Orientation.signs 7 0xb23032b8b283b083b02182302130) = box27704_8_gram57_run0 :=
  box27704_8_gram57_run0_eq

def box27704_8_gram57 : Tree 12 := .close 7 0xb23032b8b283b083b02182302130
private theorem box27704_8_gram57_checked : box27704_8_gram57.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box27704_8_gram57_run (by decide +kernel)

def box27704_8_gram53 : Tree 12 := .split 6 0xb132b2639140b28390838230 2 3 (54873979290382) box27704_8_gram54 box27704_8_gram57
private theorem box27704_8_gram53_checked : box27704_8_gram53.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram39_right = true :=
  Tree.checkToFrom_split_eq box27704_8_gram53_run box27704_8_gram53_left_eq box27704_8_gram53_right_eq box27704_8_gram54_checked box27704_8_gram57_checked

def box27704_8_gram39 : Tree 12 := .split 1 0x2130 0 8 (161973164625161) box27704_8_gram40 box27704_8_gram53
private theorem box27704_8_gram39_checked : box27704_8_gram39.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram38_left = true :=
  Tree.checkToFrom_split_eq box27704_8_gram39_run box27704_8_gram39_left_eq box27704_8_gram39_right_eq box27704_8_gram40_checked box27704_8_gram53_checked

private def box27704_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram38_right.bind (run row27704Orientation.signs 32 0xa0747092a472a0729742a28142314031432197a0a49042a7a1b592839083a092a0827082b13281328032ba81a490a290438082302130321082b3b2839283a0839083a192a082b132913280322130321082b3b283928321303210b398a298b98282302130))).map Grid.toRows)
private def box27704_8_gram58_run0 : Option (Grid 12) := box27704_8_gram58_run0Rows.map Grid.ofRows
private theorem box27704_8_gram58_run0_eq : (box27704_8_gram38_right.bind (run row27704Orientation.signs 32 0xa0747092a472a0729742a28142314031432197a0a49042a7a1b592839083a092a0827082b13281328032ba81a490a290438082302130321082b3b2839283a0839083a192a082b132913280322130321082b3b283928321303210b398a298b98282302130)) = box27704_8_gram58_run0 := by decide +kernel

private def box27704_8_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram58_run0.bind (run row27704Orientation.signs 18 0xa0747092a472a0729742a28142314031432197a0a49042a7a1b592839083a092a0827082))).map Grid.toRows)
private def box27704_8_gram58_run32 : Option (Grid 12) := box27704_8_gram58_run32Rows.map Grid.ofRows
private theorem box27704_8_gram58_run32_eq : (box27704_8_gram58_run0.bind (run row27704Orientation.signs 18 0xa0747092a472a0729742a28142314031432197a0a49042a7a1b592839083a092a0827082)) = box27704_8_gram58_run32 := by decide +kernel

private theorem box27704_8_gram58_run : box27704_8_gram38_right.bind (run row27704Orientation.signs 50 0xa0747092a472a0729742a28142314031432197a0a49042a7a1b592839083a092a0827082b13281328032ba81a490a290438082302130321082b3b2839283a0839083a192a082b132913280322130321082b3b283928321303210b398a298b98282302130) = box27704_8_gram58_run32 :=
  run_from_eq row27704Orientation.signs 32 18 0xa0747092a472a0729742a28142314031432197a0a49042a7a1b592839083a092a0827082b13281328032ba81a490a290438082302130321082b3b2839283a0839083a192a082b132913280322130321082b3b283928321303210b398a298b98282302130 box27704_8_gram58_run0_eq (box27704_8_gram58_run32_eq)

def box27704_8_gram58 : Tree 12 := .close 50 0xa0747092a472a0729742a28142314031432197a0a49042a7a1b592839083a092a0827082b13281328032ba81a490a290438082302130321082b3b2839283a0839083a192a082b132913280322130321082b3b283928321303210b398a298b98282302130
private theorem box27704_8_gram58_checked : box27704_8_gram58.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box27704_8_gram58_run (by decide +kernel)

def box27704_8_gram38 : Tree 12 := .split 0 0x0 2 3 (87516924182672) box27704_8_gram39 box27704_8_gram58
theorem box27704_8_gram38_checked : box27704_8_gram38.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27704_8_gram38_run box27704_8_gram38_left_eq box27704_8_gram38_right_eq box27704_8_gram39_checked box27704_8_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
