module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box07.Bounds

/-! # Gram checks for row 27704 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27704_7_gram32_run : box27704_7_gram0_right.bind (run row27704Orientation.signs 0 0x0) = box27704_7_gram0_right :=
  run_from_zero row27704Orientation.signs 0 box27704_7_gram0_right

private def box27704_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram0_right 0 0 2 3 (86702369746827) false).map Grid.toRows)
private def box27704_7_gram32_left : Option (Grid 12) := box27704_7_gram32_leftRows.map Grid.ofRows
private theorem box27704_7_gram32_left_eq : splitChild? row27704Orientation.signs box27704_7_gram0_right 0 0 2 3 (86702369746827) false = box27704_7_gram32_left := by decide +kernel

private def box27704_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram0_right 0 0 2 3 (86702369746827) true).map Grid.toRows)
private def box27704_7_gram32_right : Option (Grid 12) := box27704_7_gram32_rightRows.map Grid.ofRows
private theorem box27704_7_gram32_right_eq : splitChild? row27704Orientation.signs box27704_7_gram0_right 0 0 2 3 (86702369746827) true = box27704_7_gram32_right := by decide +kernel

private def box27704_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram32_left.bind (run row27704Orientation.signs 2 0x82b32130))).map Grid.toRows)
private def box27704_7_gram33_run0 : Option (Grid 12) := box27704_7_gram33_run0Rows.map Grid.ofRows
private theorem box27704_7_gram33_run0_eq : (box27704_7_gram32_left.bind (run row27704Orientation.signs 2 0x82b32130)) = box27704_7_gram33_run0 := by decide +kernel

private theorem box27704_7_gram33_run : box27704_7_gram32_left.bind (run row27704Orientation.signs 2 0x82b32130) = box27704_7_gram33_run0 :=
  box27704_7_gram33_run0_eq

private def box27704_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram33_run0 0 0 0 8 (161441581636485) false).map Grid.toRows)
private def box27704_7_gram33_left : Option (Grid 12) := box27704_7_gram33_leftRows.map Grid.ofRows
private theorem box27704_7_gram33_left_eq : splitChild? row27704Orientation.signs box27704_7_gram33_run0 0 0 0 8 (161441581636485) false = box27704_7_gram33_left := by decide +kernel

private def box27704_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram33_run0 0 0 0 8 (161441581636485) true).map Grid.toRows)
private def box27704_7_gram33_right : Option (Grid 12) := box27704_7_gram33_rightRows.map Grid.ofRows
private theorem box27704_7_gram33_right_eq : splitChild? row27704Orientation.signs box27704_7_gram33_run0 0 0 0 8 (161441581636485) true = box27704_7_gram33_right := by decide +kernel

private def box27704_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram33_left.bind (run row27704Orientation.signs 1 0x9083))).map Grid.toRows)
private def box27704_7_gram34_run0 : Option (Grid 12) := box27704_7_gram34_run0Rows.map Grid.ofRows
private theorem box27704_7_gram34_run0_eq : (box27704_7_gram33_left.bind (run row27704Orientation.signs 1 0x9083)) = box27704_7_gram34_run0 := by decide +kernel

private theorem box27704_7_gram34_run : box27704_7_gram33_left.bind (run row27704Orientation.signs 1 0x9083) = box27704_7_gram34_run0 :=
  box27704_7_gram34_run0_eq

private def box27704_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram34_run0 0 0 2 3 (53924485609803) false).map Grid.toRows)
private def box27704_7_gram34_left : Option (Grid 12) := box27704_7_gram34_leftRows.map Grid.ofRows
private theorem box27704_7_gram34_left_eq : splitChild? row27704Orientation.signs box27704_7_gram34_run0 0 0 2 3 (53924485609803) false = box27704_7_gram34_left := by decide +kernel

private def box27704_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram34_run0 0 0 2 3 (53924485609803) true).map Grid.toRows)
private def box27704_7_gram34_right : Option (Grid 12) := box27704_7_gram34_rightRows.map Grid.ofRows
private theorem box27704_7_gram34_right_eq : splitChild? row27704Orientation.signs box27704_7_gram34_run0 0 0 2 3 (53924485609803) true = box27704_7_gram34_right := by decide +kernel

private def box27704_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram34_left.bind (run row27704Orientation.signs 7 0xa1b5ba815263b13252b6b2632130))).map Grid.toRows)
private def box27704_7_gram35_run0 : Option (Grid 12) := box27704_7_gram35_run0Rows.map Grid.ofRows
private theorem box27704_7_gram35_run0_eq : (box27704_7_gram34_left.bind (run row27704Orientation.signs 7 0xa1b5ba815263b13252b6b2632130)) = box27704_7_gram35_run0 := by decide +kernel

private theorem box27704_7_gram35_run : box27704_7_gram34_left.bind (run row27704Orientation.signs 7 0xa1b5ba815263b13252b6b2632130) = box27704_7_gram35_run0 :=
  box27704_7_gram35_run0_eq

private def box27704_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram35_run0 0 0 0 8 (138790687257739) false).map Grid.toRows)
private def box27704_7_gram35_left : Option (Grid 12) := box27704_7_gram35_leftRows.map Grid.ofRows
private theorem box27704_7_gram35_left_eq : splitChild? row27704Orientation.signs box27704_7_gram35_run0 0 0 0 8 (138790687257739) false = box27704_7_gram35_left := by decide +kernel

private def box27704_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram35_run0 0 0 0 8 (138790687257739) true).map Grid.toRows)
private def box27704_7_gram35_right : Option (Grid 12) := box27704_7_gram35_rightRows.map Grid.ofRows
private theorem box27704_7_gram35_right_eq : splitChild? row27704Orientation.signs box27704_7_gram35_run0 0 0 0 8 (138790687257739) true = box27704_7_gram35_right := by decide +kernel

private def box27704_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram35_left.bind (run row27704Orientation.signs 9 0x40818490438091809083b481a48140818130))).map Grid.toRows)
private def box27704_7_gram36_run0 : Option (Grid 12) := box27704_7_gram36_run0Rows.map Grid.ofRows
private theorem box27704_7_gram36_run0_eq : (box27704_7_gram35_left.bind (run row27704Orientation.signs 9 0x40818490438091809083b481a48140818130)) = box27704_7_gram36_run0 := by decide +kernel

private theorem box27704_7_gram36_run : box27704_7_gram35_left.bind (run row27704Orientation.signs 9 0x40818490438091809083b481a48140818130) = box27704_7_gram36_run0 :=
  box27704_7_gram36_run0_eq

private def box27704_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram36_run0 0 0 2 3 (37535543541291) false).map Grid.toRows)
private def box27704_7_gram36_left : Option (Grid 12) := box27704_7_gram36_leftRows.map Grid.ofRows
private theorem box27704_7_gram36_left_eq : splitChild? row27704Orientation.signs box27704_7_gram36_run0 0 0 2 3 (37535543541291) false = box27704_7_gram36_left := by decide +kernel

private def box27704_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram36_run0 0 0 2 3 (37535543541291) true).map Grid.toRows)
private def box27704_7_gram36_right : Option (Grid 12) := box27704_7_gram36_rightRows.map Grid.ofRows
private theorem box27704_7_gram36_right_eq : splitChild? row27704Orientation.signs box27704_7_gram36_run0 0 0 2 3 (37535543541291) true = box27704_7_gram36_right := by decide +kernel

private def box27704_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram36_left.bind (run row27704Orientation.signs 32 0x82a5a28582b4a27452b385b2b482b382a472a481a281824042a7b296a1b582b4a2749283b132ba81a481a251854142b0b950b45082509540541042a7a1b52153b053b482b132b0325032ba81a481b451a251b051854195215410a1b552b39283b263b132503242819541823052302130))).map Grid.toRows)
private def box27704_7_gram37_run0 : Option (Grid 12) := box27704_7_gram37_run0Rows.map Grid.ofRows
private theorem box27704_7_gram37_run0_eq : (box27704_7_gram36_left.bind (run row27704Orientation.signs 32 0x82a5a28582b4a27452b385b2b482b382a472a481a281824042a7b296a1b582b4a2749283b132ba81a481a251854142b0b950b45082509540541042a7a1b52153b053b482b132b0325032ba81a481b451a251b051854195215410a1b552b39283b263b132503242819541823052302130)) = box27704_7_gram37_run0 := by decide +kernel

private def box27704_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram37_run0.bind (run row27704Orientation.signs 24 0x82a5a28582b4a27452b385b2b482b382a472a481a281824042a7b296a1b582b4a2749283b132ba81a481a251854142b0))).map Grid.toRows)
private def box27704_7_gram37_run32 : Option (Grid 12) := box27704_7_gram37_run32Rows.map Grid.ofRows
private theorem box27704_7_gram37_run32_eq : (box27704_7_gram37_run0.bind (run row27704Orientation.signs 24 0x82a5a28582b4a27452b385b2b482b382a472a481a281824042a7b296a1b582b4a2749283b132ba81a481a251854142b0)) = box27704_7_gram37_run32 := by decide +kernel

private theorem box27704_7_gram37_run : box27704_7_gram36_left.bind (run row27704Orientation.signs 56 0x82a5a28582b4a27452b385b2b482b382a472a481a281824042a7b296a1b582b4a2749283b132ba81a481a251854142b0b950b45082509540541042a7a1b52153b053b482b132b0325032ba81a481b451a251b051854195215410a1b552b39283b263b132503242819541823052302130) = box27704_7_gram37_run32 :=
  run_from_eq row27704Orientation.signs 32 24 0x82a5a28582b4a27452b385b2b482b382a472a481a281824042a7b296a1b582b4a2749283b132ba81a481a251854142b0b950b45082509540541042a7a1b52153b053b482b132b0325032ba81a481b451a251b051854195215410a1b552b39283b263b132503242819541823052302130 box27704_7_gram37_run0_eq (box27704_7_gram37_run32_eq)

def box27704_7_gram37 : Tree 12 := .close 56 0x82a5a28582b4a27452b385b2b482b382a472a481a281824042a7b296a1b582b4a2749283b132ba81a481a251854142b0b950b45082509540541042a7a1b52153b053b482b132b0325032ba81a481b451a251b051854195215410a1b552b39283b263b132503242819541823052302130
private theorem box27704_7_gram37_checked : box27704_7_gram37.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box27704_7_gram37_run (by decide +kernel)

private def box27704_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram36_right.bind (run row27704Orientation.signs 9 0x8421824042a7a274a472a281423182302130))).map Grid.toRows)
private def box27704_7_gram38_run0 : Option (Grid 12) := box27704_7_gram38_run0Rows.map Grid.ofRows
private theorem box27704_7_gram38_run0_eq : (box27704_7_gram36_right.bind (run row27704Orientation.signs 9 0x8421824042a7a274a472a281423182302130)) = box27704_7_gram38_run0 := by decide +kernel

private theorem box27704_7_gram38_run : box27704_7_gram36_right.bind (run row27704Orientation.signs 9 0x8421824042a7a274a472a281423182302130) = box27704_7_gram38_run0 :=
  box27704_7_gram38_run0_eq

def box27704_7_gram38 : Tree 12 := .close 9 0x8421824042a7a274a472a281423182302130
private theorem box27704_7_gram38_checked : box27704_7_gram38.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box27704_7_gram38_run (by decide +kernel)

def box27704_7_gram36 : Tree 12 := .split 9 0x40818490438091809083b481a48140818130 2 3 (37535543541291) box27704_7_gram37 box27704_7_gram38
private theorem box27704_7_gram36_checked : box27704_7_gram36.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram35_left = true :=
  Tree.checkToFrom_split_eq box27704_7_gram36_run box27704_7_gram36_left_eq box27704_7_gram36_right_eq box27704_7_gram37_checked box27704_7_gram38_checked

private def box27704_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram35_right.bind (run row27704Orientation.signs 32 0x42a7a1b5a2b38193b483ba324391a091a480a38091409130a2b39083a091809140818490a3809140913081939083a09180914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130908380918193908380914081849091409130819390838091408184909140819340919140409191409130a08390834081849091808130))).map Grid.toRows)
private def box27704_7_gram39_run0 : Option (Grid 12) := box27704_7_gram39_run0Rows.map Grid.ofRows
private theorem box27704_7_gram39_run0_eq : (box27704_7_gram35_right.bind (run row27704Orientation.signs 32 0x42a7a1b5a2b38193b483ba324391a091a480a38091409130a2b39083a091809140818490a3809140913081939083a09180914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130908380918193908380914081849091409130819390838091408184909140819340919140409191409130a08390834081849091808130)) = box27704_7_gram39_run0 := by decide +kernel

private def box27704_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram39_run0.bind (run row27704Orientation.signs 32 0x42a7a1b5a2b38193b483ba324391a091a480a38091409130a2b39083a091809140818490a3809140913081939083a091809140818490914091308193908380914081849091409130819390838091408184909140913081939083))).map Grid.toRows)
private def box27704_7_gram39_run32 : Option (Grid 12) := box27704_7_gram39_run32Rows.map Grid.ofRows
private theorem box27704_7_gram39_run32_eq : (box27704_7_gram39_run0.bind (run row27704Orientation.signs 32 0x42a7a1b5a2b38193b483ba324391a091a480a38091409130a2b39083a091809140818490a3809140913081939083a091809140818490914091308193908380914081849091409130819390838091408184909140913081939083)) = box27704_7_gram39_run32 := by decide +kernel

private def box27704_7_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram39_run32.bind (run row27704Orientation.signs 13 0x42a7a1b5a2b38193b483ba324391a091a480a38091409130a2b3))).map Grid.toRows)
private def box27704_7_gram39_run64 : Option (Grid 12) := box27704_7_gram39_run64Rows.map Grid.ofRows
private theorem box27704_7_gram39_run64_eq : (box27704_7_gram39_run32.bind (run row27704Orientation.signs 13 0x42a7a1b5a2b38193b483ba324391a091a480a38091409130a2b3)) = box27704_7_gram39_run64 := by decide +kernel

private theorem box27704_7_gram39_run : box27704_7_gram35_right.bind (run row27704Orientation.signs 77 0x42a7a1b5a2b38193b483ba324391a091a480a38091409130a2b39083a091809140818490a3809140913081939083a09180914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130908380918193908380914081849091409130819390838091408184909140819340919140409191409130a08390834081849091808130) = box27704_7_gram39_run64 :=
  run_from_eq row27704Orientation.signs 32 45 0x42a7a1b5a2b38193b483ba324391a091a480a38091409130a2b39083a091809140818490a3809140913081939083a09180914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130908380918193908380914081849091409130819390838091408184909140819340919140409191409130a08390834081849091808130 box27704_7_gram39_run0_eq (run_from_eq row27704Orientation.signs 32 13 0x42a7a1b5a2b38193b483ba324391a091a480a38091409130a2b39083a091809140818490a3809140913081939083a091809140818490914091308193908380914081849091409130819390838091408184909140913081939083 box27704_7_gram39_run32_eq (box27704_7_gram39_run64_eq))

private def box27704_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram39_run64 0 0 2 3 (37535543541291) false).map Grid.toRows)
private def box27704_7_gram39_left : Option (Grid 12) := box27704_7_gram39_leftRows.map Grid.ofRows
private theorem box27704_7_gram39_left_eq : splitChild? row27704Orientation.signs box27704_7_gram39_run64 0 0 2 3 (37535543541291) false = box27704_7_gram39_left := by decide +kernel

private def box27704_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram39_run64 0 0 2 3 (37535543541291) true).map Grid.toRows)
private def box27704_7_gram39_right : Option (Grid 12) := box27704_7_gram39_rightRows.map Grid.ofRows
private theorem box27704_7_gram39_right_eq : splitChild? row27704Orientation.signs box27704_7_gram39_run64 0 0 2 3 (37535543541291) true = box27704_7_gram39_right := by decide +kernel

private def box27704_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram39_left.bind (run row27704Orientation.signs 32 0xb053b382b0425091534195b054b042b0b450b94095408240b420b09842a7b053b432543250328091a481a281b451b051953142a7a1b5a2b352b3b263ba32b13254214280823052302130))).map Grid.toRows)
private def box27704_7_gram40_run0 : Option (Grid 12) := box27704_7_gram40_run0Rows.map Grid.ofRows
private theorem box27704_7_gram40_run0_eq : (box27704_7_gram39_left.bind (run row27704Orientation.signs 32 0xb053b382b0425091534195b054b042b0b450b94095408240b420b09842a7b053b432543250328091a481a281b451b051953142a7a1b5a2b352b3b263ba32b13254214280823052302130)) = box27704_7_gram40_run0 := by decide +kernel

private def box27704_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram40_run0.bind (run row27704Orientation.signs 5 0xb053b382b04250915341))).map Grid.toRows)
private def box27704_7_gram40_run32 : Option (Grid 12) := box27704_7_gram40_run32Rows.map Grid.ofRows
private theorem box27704_7_gram40_run32_eq : (box27704_7_gram40_run0.bind (run row27704Orientation.signs 5 0xb053b382b04250915341)) = box27704_7_gram40_run32 := by decide +kernel

private theorem box27704_7_gram40_run : box27704_7_gram39_left.bind (run row27704Orientation.signs 37 0xb053b382b0425091534195b054b042b0b450b94095408240b420b09842a7b053b432543250328091a481a281b451b051953142a7a1b5a2b352b3b263ba32b13254214280823052302130) = box27704_7_gram40_run32 :=
  run_from_eq row27704Orientation.signs 32 5 0xb053b382b0425091534195b054b042b0b450b94095408240b420b09842a7b053b432543250328091a481a281b451b051953142a7a1b5a2b352b3b263ba32b13254214280823052302130 box27704_7_gram40_run0_eq (box27704_7_gram40_run32_eq)

def box27704_7_gram40 : Tree 12 := .close 37 0xb053b382b0425091534195b054b042b0b450b94095408240b420b09842a7b053b432543250328091a481a281b451b051953142a7a1b5a2b352b3b263ba32b13254214280823052302130
private theorem box27704_7_gram40_checked : box27704_7_gram40.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram39_left = true :=
  Tree.checkToFrom_close_eq box27704_7_gram40_run (by decide +kernel)

private def box27704_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram39_right.bind (run row27704Orientation.signs 7 0xa274a472a2814231a48082302130))).map Grid.toRows)
private def box27704_7_gram41_run0 : Option (Grid 12) := box27704_7_gram41_run0Rows.map Grid.ofRows
private theorem box27704_7_gram41_run0_eq : (box27704_7_gram39_right.bind (run row27704Orientation.signs 7 0xa274a472a2814231a48082302130)) = box27704_7_gram41_run0 := by decide +kernel

private theorem box27704_7_gram41_run : box27704_7_gram39_right.bind (run row27704Orientation.signs 7 0xa274a472a2814231a48082302130) = box27704_7_gram41_run0 :=
  box27704_7_gram41_run0_eq

def box27704_7_gram41 : Tree 12 := .close 7 0xa274a472a2814231a48082302130
private theorem box27704_7_gram41_checked : box27704_7_gram41.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram39_right = true :=
  Tree.checkToFrom_close_eq box27704_7_gram41_run (by decide +kernel)

def box27704_7_gram39 : Tree 12 := .split 77 0x42a7a1b5a2b38193b483ba324391a091a480a38091409130a2b39083a091809140818490a3809140913081939083a09180914081849091409130819390838091408184909140913081939083809140818490914091308193908380914081849091409130908380918193908380914081849091409130819390838091408184909140819340919140409191409130a08390834081849091808130 2 3 (37535543541291) box27704_7_gram40 box27704_7_gram41
private theorem box27704_7_gram39_checked : box27704_7_gram39.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram35_right = true :=
  Tree.checkToFrom_split_eq box27704_7_gram39_run box27704_7_gram39_left_eq box27704_7_gram39_right_eq box27704_7_gram40_checked box27704_7_gram41_checked

def box27704_7_gram35 : Tree 12 := .split 7 0xa1b5ba815263b13252b6b2632130 0 8 (138790687257739) box27704_7_gram36 box27704_7_gram39
private theorem box27704_7_gram35_checked : box27704_7_gram35.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box27704_7_gram35_run box27704_7_gram35_left_eq box27704_7_gram35_right_eq box27704_7_gram36_checked box27704_7_gram39_checked

private def box27704_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram34_right.bind (run row27704Orientation.signs 9 0xa1b5ba81b13282b39283b263b28182302130))).map Grid.toRows)
private def box27704_7_gram42_run0 : Option (Grid 12) := box27704_7_gram42_run0Rows.map Grid.ofRows
private theorem box27704_7_gram42_run0_eq : (box27704_7_gram34_right.bind (run row27704Orientation.signs 9 0xa1b5ba81b13282b39283b263b28182302130)) = box27704_7_gram42_run0 := by decide +kernel

private theorem box27704_7_gram42_run : box27704_7_gram34_right.bind (run row27704Orientation.signs 9 0xa1b5ba81b13282b39283b263b28182302130) = box27704_7_gram42_run0 :=
  box27704_7_gram42_run0_eq

private def box27704_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram42_run0 0 0 0 8 (138790687257739) false).map Grid.toRows)
private def box27704_7_gram42_left : Option (Grid 12) := box27704_7_gram42_leftRows.map Grid.ofRows
private theorem box27704_7_gram42_left_eq : splitChild? row27704Orientation.signs box27704_7_gram42_run0 0 0 0 8 (138790687257739) false = box27704_7_gram42_left := by decide +kernel

private def box27704_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram42_run0 0 0 0 8 (138790687257739) true).map Grid.toRows)
private def box27704_7_gram42_right : Option (Grid 12) := box27704_7_gram42_rightRows.map Grid.ofRows
private theorem box27704_7_gram42_right_eq : splitChild? row27704Orientation.signs box27704_7_gram42_run0 0 0 0 8 (138790687257739) true = box27704_7_gram42_right := by decide +kernel

private def box27704_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram42_left.bind (run row27704Orientation.signs 6 0x8490a2914380918090838130))).map Grid.toRows)
private def box27704_7_gram43_run0 : Option (Grid 12) := box27704_7_gram43_run0Rows.map Grid.ofRows
private theorem box27704_7_gram43_run0_eq : (box27704_7_gram42_left.bind (run row27704Orientation.signs 6 0x8490a2914380918090838130)) = box27704_7_gram43_run0 := by decide +kernel

private theorem box27704_7_gram43_run : box27704_7_gram42_left.bind (run row27704Orientation.signs 6 0x8490a2914380918090838130) = box27704_7_gram43_run0 :=
  box27704_7_gram43_run0_eq

private def box27704_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram43_run0 0 0 2 3 (70313427678315) false).map Grid.toRows)
private def box27704_7_gram43_left : Option (Grid 12) := box27704_7_gram43_leftRows.map Grid.ofRows
private theorem box27704_7_gram43_left_eq : splitChild? row27704Orientation.signs box27704_7_gram43_run0 0 0 2 3 (70313427678315) false = box27704_7_gram43_left := by decide +kernel

private def box27704_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram43_run0 0 0 2 3 (70313427678315) true).map Grid.toRows)
private def box27704_7_gram43_right : Option (Grid 12) := box27704_7_gram43_rightRows.map Grid.ofRows
private theorem box27704_7_gram43_right_eq : splitChild? row27704Orientation.signs box27704_7_gram43_run0 0 0 2 3 (70313427678315) true = box27704_7_gram43_right := by decide +kernel

private def box27704_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram43_left.bind (run row27704Orientation.signs 6 0x42a7a481a281a1b5b1324231))).map Grid.toRows)
private def box27704_7_gram44_run0 : Option (Grid 12) := box27704_7_gram44_run0Rows.map Grid.ofRows
private theorem box27704_7_gram44_run0_eq : (box27704_7_gram43_left.bind (run row27704Orientation.signs 6 0x42a7a481a281a1b5b1324231)) = box27704_7_gram44_run0 := by decide +kernel

private theorem box27704_7_gram44_run : box27704_7_gram43_left.bind (run row27704Orientation.signs 6 0x42a7a481a281a1b5b1324231) = box27704_7_gram44_run0 :=
  box27704_7_gram44_run0_eq

def box27704_7_gram44 : Tree 12 := .close 6 0x42a7a481a281a1b5b1324231
private theorem box27704_7_gram44_checked : box27704_7_gram44.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram43_left = true :=
  Tree.checkToFrom_close_eq box27704_7_gram44_run (by decide +kernel)

private def box27704_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram43_right.bind (run row27704Orientation.signs 10 0xa274a480a094a082a472a2814281423182302130))).map Grid.toRows)
private def box27704_7_gram45_run0 : Option (Grid 12) := box27704_7_gram45_run0Rows.map Grid.ofRows
private theorem box27704_7_gram45_run0_eq : (box27704_7_gram43_right.bind (run row27704Orientation.signs 10 0xa274a480a094a082a472a2814281423182302130)) = box27704_7_gram45_run0 := by decide +kernel

private theorem box27704_7_gram45_run : box27704_7_gram43_right.bind (run row27704Orientation.signs 10 0xa274a480a094a082a472a2814281423182302130) = box27704_7_gram45_run0 :=
  box27704_7_gram45_run0_eq

def box27704_7_gram45 : Tree 12 := .close 10 0xa274a480a094a082a472a2814281423182302130
private theorem box27704_7_gram45_checked : box27704_7_gram45.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box27704_7_gram45_run (by decide +kernel)

def box27704_7_gram43 : Tree 12 := .split 6 0x8490a2914380918090838130 2 3 (70313427678315) box27704_7_gram44 box27704_7_gram45
private theorem box27704_7_gram43_checked : box27704_7_gram43.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box27704_7_gram43_run box27704_7_gram43_left_eq box27704_7_gram43_right_eq box27704_7_gram44_checked box27704_7_gram45_checked

private def box27704_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram42_right.bind (run row27704Orientation.signs 20 0x842042a7a274a472a28142814081a4908490a0839083a082a2919281408142314380918082308130))).map Grid.toRows)
private def box27704_7_gram46_run0 : Option (Grid 12) := box27704_7_gram46_run0Rows.map Grid.ofRows
private theorem box27704_7_gram46_run0_eq : (box27704_7_gram42_right.bind (run row27704Orientation.signs 20 0x842042a7a274a472a28142814081a4908490a0839083a082a2919281408142314380918082308130)) = box27704_7_gram46_run0 := by decide +kernel

private theorem box27704_7_gram46_run : box27704_7_gram42_right.bind (run row27704Orientation.signs 20 0x842042a7a274a472a28142814081a4908490a0839083a082a2919281408142314380918082308130) = box27704_7_gram46_run0 :=
  box27704_7_gram46_run0_eq

def box27704_7_gram46 : Tree 12 := .close 20 0x842042a7a274a472a28142814081a4908490a0839083a082a2919281408142314380918082308130
private theorem box27704_7_gram46_checked : box27704_7_gram46.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box27704_7_gram46_run (by decide +kernel)

def box27704_7_gram42 : Tree 12 := .split 9 0xa1b5ba81b13282b39283b263b28182302130 0 8 (138790687257739) box27704_7_gram43 box27704_7_gram46
private theorem box27704_7_gram42_checked : box27704_7_gram42.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box27704_7_gram42_run box27704_7_gram42_left_eq box27704_7_gram42_right_eq box27704_7_gram43_checked box27704_7_gram46_checked

def box27704_7_gram34 : Tree 12 := .split 1 0x9083 2 3 (53924485609803) box27704_7_gram35 box27704_7_gram42
private theorem box27704_7_gram34_checked : box27704_7_gram34.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box27704_7_gram34_run box27704_7_gram34_left_eq box27704_7_gram34_right_eq box27704_7_gram35_checked box27704_7_gram42_checked

private def box27704_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram33_right.bind (run row27704Orientation.signs 6 0xb132b2639140b28390838230))).map Grid.toRows)
private def box27704_7_gram47_run0 : Option (Grid 12) := box27704_7_gram47_run0Rows.map Grid.ofRows
private theorem box27704_7_gram47_run0_eq : (box27704_7_gram33_right.bind (run row27704Orientation.signs 6 0xb132b2639140b28390838230)) = box27704_7_gram47_run0 := by decide +kernel

private theorem box27704_7_gram47_run : box27704_7_gram33_right.bind (run row27704Orientation.signs 6 0xb132b2639140b28390838230) = box27704_7_gram47_run0 :=
  box27704_7_gram47_run0_eq

private def box27704_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram47_run0 0 0 2 3 (53924485609803) false).map Grid.toRows)
private def box27704_7_gram47_left : Option (Grid 12) := box27704_7_gram47_leftRows.map Grid.ofRows
private theorem box27704_7_gram47_left_eq : splitChild? row27704Orientation.signs box27704_7_gram47_run0 0 0 2 3 (53924485609803) false = box27704_7_gram47_left := by decide +kernel

private def box27704_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram47_run0 0 0 2 3 (53924485609803) true).map Grid.toRows)
private def box27704_7_gram47_right : Option (Grid 12) := box27704_7_gram47_rightRows.map Grid.ofRows
private theorem box27704_7_gram47_right_eq : splitChild? row27704Orientation.signs box27704_7_gram47_run0 0 0 2 3 (53924485609803) true = box27704_7_gram47_right := by decide +kernel

private theorem box27704_7_gram48_run : box27704_7_gram47_left.bind (run row27704Orientation.signs 0 0x0) = box27704_7_gram47_left :=
  run_from_zero row27704Orientation.signs 0 box27704_7_gram47_left

private def box27704_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram47_left 0 0 0 8 (184092476015230) false).map Grid.toRows)
private def box27704_7_gram48_left : Option (Grid 12) := box27704_7_gram48_leftRows.map Grid.ofRows
private theorem box27704_7_gram48_left_eq : splitChild? row27704Orientation.signs box27704_7_gram47_left 0 0 0 8 (184092476015230) false = box27704_7_gram48_left := by decide +kernel

private def box27704_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram47_left 0 0 0 8 (184092476015230) true).map Grid.toRows)
private def box27704_7_gram48_right : Option (Grid 12) := box27704_7_gram48_rightRows.map Grid.ofRows
private theorem box27704_7_gram48_right_eq : splitChild? row27704Orientation.signs box27704_7_gram47_left 0 0 0 8 (184092476015230) true = box27704_7_gram48_right := by decide +kernel

private def box27704_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram48_left.bind (run row27704Orientation.signs 3 0x109391808130))).map Grid.toRows)
private def box27704_7_gram49_run0 : Option (Grid 12) := box27704_7_gram49_run0Rows.map Grid.ofRows
private theorem box27704_7_gram49_run0_eq : (box27704_7_gram48_left.bind (run row27704Orientation.signs 3 0x109391808130)) = box27704_7_gram49_run0 := by decide +kernel

private theorem box27704_7_gram49_run : box27704_7_gram48_left.bind (run row27704Orientation.signs 3 0x109391808130) = box27704_7_gram49_run0 :=
  box27704_7_gram49_run0_eq

def box27704_7_gram49 : Tree 12 := .close 3 0x109391808130
private theorem box27704_7_gram49_checked : box27704_7_gram49.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram48_left = true :=
  Tree.checkToFrom_close_eq box27704_7_gram49_run (by decide +kernel)

private def box27704_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram48_right.bind (run row27704Orientation.signs 3 0x983191808130))).map Grid.toRows)
private def box27704_7_gram50_run0 : Option (Grid 12) := box27704_7_gram50_run0Rows.map Grid.ofRows
private theorem box27704_7_gram50_run0_eq : (box27704_7_gram48_right.bind (run row27704Orientation.signs 3 0x983191808130)) = box27704_7_gram50_run0 := by decide +kernel

private theorem box27704_7_gram50_run : box27704_7_gram48_right.bind (run row27704Orientation.signs 3 0x983191808130) = box27704_7_gram50_run0 :=
  box27704_7_gram50_run0_eq

def box27704_7_gram50 : Tree 12 := .close 3 0x983191808130
private theorem box27704_7_gram50_checked : box27704_7_gram50.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box27704_7_gram50_run (by decide +kernel)

def box27704_7_gram48 : Tree 12 := .split 0 0x0 0 8 (184092476015230) box27704_7_gram49 box27704_7_gram50
private theorem box27704_7_gram48_checked : box27704_7_gram48.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram47_left = true :=
  Tree.checkToFrom_split_eq box27704_7_gram48_run box27704_7_gram48_left_eq box27704_7_gram48_right_eq box27704_7_gram49_checked box27704_7_gram50_checked

private def box27704_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram47_right.bind (run row27704Orientation.signs 8 0xb23032b8b283b083b382b02182302130))).map Grid.toRows)
private def box27704_7_gram51_run0 : Option (Grid 12) := box27704_7_gram51_run0Rows.map Grid.ofRows
private theorem box27704_7_gram51_run0_eq : (box27704_7_gram47_right.bind (run row27704Orientation.signs 8 0xb23032b8b283b083b382b02182302130)) = box27704_7_gram51_run0 := by decide +kernel

private theorem box27704_7_gram51_run : box27704_7_gram47_right.bind (run row27704Orientation.signs 8 0xb23032b8b283b083b382b02182302130) = box27704_7_gram51_run0 :=
  box27704_7_gram51_run0_eq

def box27704_7_gram51 : Tree 12 := .close 8 0xb23032b8b283b083b382b02182302130
private theorem box27704_7_gram51_checked : box27704_7_gram51.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box27704_7_gram51_run (by decide +kernel)

def box27704_7_gram47 : Tree 12 := .split 6 0xb132b2639140b28390838230 2 3 (53924485609803) box27704_7_gram48 box27704_7_gram51
private theorem box27704_7_gram47_checked : box27704_7_gram47.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box27704_7_gram47_run box27704_7_gram47_left_eq box27704_7_gram47_right_eq box27704_7_gram48_checked box27704_7_gram51_checked

def box27704_7_gram33 : Tree 12 := .split 2 0x82b32130 0 8 (161441581636485) box27704_7_gram34 box27704_7_gram47
private theorem box27704_7_gram33_checked : box27704_7_gram33.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box27704_7_gram33_run box27704_7_gram33_left_eq box27704_7_gram33_right_eq box27704_7_gram34_checked box27704_7_gram47_checked

private def box27704_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram32_right.bind (run row27704Orientation.signs 32 0xa472a28142314321a49042a7a1b5a092a082b1328132ba81a490a290438082302130321082b3b2839283a0839083a192a082b132913280322130321082b3b283928321303210b398a298b98282302130))).map Grid.toRows)
private def box27704_7_gram52_run0 : Option (Grid 12) := box27704_7_gram52_run0Rows.map Grid.ofRows
private theorem box27704_7_gram52_run0_eq : (box27704_7_gram32_right.bind (run row27704Orientation.signs 32 0xa472a28142314321a49042a7a1b5a092a082b1328132ba81a490a290438082302130321082b3b2839283a0839083a192a082b132913280322130321082b3b283928321303210b398a298b98282302130)) = box27704_7_gram52_run0 := by decide +kernel

private def box27704_7_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram52_run0.bind (run row27704Orientation.signs 8 0xa472a28142314321a49042a7a1b5a092))).map Grid.toRows)
private def box27704_7_gram52_run32 : Option (Grid 12) := box27704_7_gram52_run32Rows.map Grid.ofRows
private theorem box27704_7_gram52_run32_eq : (box27704_7_gram52_run0.bind (run row27704Orientation.signs 8 0xa472a28142314321a49042a7a1b5a092)) = box27704_7_gram52_run32 := by decide +kernel

private theorem box27704_7_gram52_run : box27704_7_gram32_right.bind (run row27704Orientation.signs 40 0xa472a28142314321a49042a7a1b5a092a082b1328132ba81a490a290438082302130321082b3b2839283a0839083a192a082b132913280322130321082b3b283928321303210b398a298b98282302130) = box27704_7_gram52_run32 :=
  run_from_eq row27704Orientation.signs 32 8 0xa472a28142314321a49042a7a1b5a092a082b1328132ba81a490a290438082302130321082b3b2839283a0839083a192a082b132913280322130321082b3b283928321303210b398a298b98282302130 box27704_7_gram52_run0_eq (box27704_7_gram52_run32_eq)

def box27704_7_gram52 : Tree 12 := .close 40 0xa472a28142314321a49042a7a1b5a092a082b1328132ba81a490a290438082302130321082b3b2839283a0839083a192a082b132913280322130321082b3b283928321303210b398a298b98282302130
private theorem box27704_7_gram52_checked : box27704_7_gram52.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box27704_7_gram52_run (by decide +kernel)

def box27704_7_gram32 : Tree 12 := .split 0 0x0 2 3 (86702369746827) box27704_7_gram33 box27704_7_gram52
theorem box27704_7_gram32_checked : box27704_7_gram32.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27704_7_gram32_run box27704_7_gram32_left_eq box27704_7_gram32_right_eq box27704_7_gram33_checked box27704_7_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
