module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box06.Bounds

/-! # Gram checks for row 27704 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27704_6_gram28_run : box27704_6_gram0_right.bind (run row27704Orientation.signs 0 0x0) = box27704_6_gram0_right :=
  run_from_zero row27704Orientation.signs 0 box27704_6_gram0_right

private def box27704_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram0_right 0 0 2 3 (85889271598495) false).map Grid.toRows)
private def box27704_6_gram28_left : Option (Grid 12) := box27704_6_gram28_leftRows.map Grid.ofRows
private theorem box27704_6_gram28_left_eq : splitChild? row27704Orientation.signs box27704_6_gram0_right 0 0 2 3 (85889271598495) false = box27704_6_gram28_left := by decide +kernel

private def box27704_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram0_right 0 0 2 3 (85889271598495) true).map Grid.toRows)
private def box27704_6_gram28_right : Option (Grid 12) := box27704_6_gram28_rightRows.map Grid.ofRows
private theorem box27704_6_gram28_right_eq : splitChild? row27704Orientation.signs box27704_6_gram0_right 0 0 2 3 (85889271598495) true = box27704_6_gram28_right := by decide +kernel

private def box27704_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram28_left.bind (run row27704Orientation.signs 2 0x82b32130))).map Grid.toRows)
private def box27704_6_gram29_run0 : Option (Grid 12) := box27704_6_gram29_run0Rows.map Grid.ofRows
private theorem box27704_6_gram29_run0_eq : (box27704_6_gram28_left.bind (run row27704Orientation.signs 2 0x82b32130)) = box27704_6_gram29_run0 := by decide +kernel

private theorem box27704_6_gram29_run : box27704_6_gram28_left.bind (run row27704Orientation.signs 2 0x82b32130) = box27704_6_gram29_run0 :=
  box27704_6_gram29_run0_eq

private def box27704_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram29_run0 0 0 0 8 (160910657686000) false).map Grid.toRows)
private def box27704_6_gram29_left : Option (Grid 12) := box27704_6_gram29_leftRows.map Grid.ofRows
private theorem box27704_6_gram29_left_eq : splitChild? row27704Orientation.signs box27704_6_gram29_run0 0 0 0 8 (160910657686000) false = box27704_6_gram29_left := by decide +kernel

private def box27704_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram29_run0 0 0 0 8 (160910657686000) true).map Grid.toRows)
private def box27704_6_gram29_right : Option (Grid 12) := box27704_6_gram29_rightRows.map Grid.ofRows
private theorem box27704_6_gram29_right_eq : splitChild? row27704Orientation.signs box27704_6_gram29_run0 0 0 0 8 (160910657686000) true = box27704_6_gram29_right := by decide +kernel

private def box27704_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram29_left.bind (run row27704Orientation.signs 2 0xa0839083))).map Grid.toRows)
private def box27704_6_gram30_run0 : Option (Grid 12) := box27704_6_gram30_run0Rows.map Grid.ofRows
private theorem box27704_6_gram30_run0_eq : (box27704_6_gram29_left.bind (run row27704Orientation.signs 2 0xa0839083)) = box27704_6_gram30_run0 := by decide +kernel

private theorem box27704_6_gram30_run : box27704_6_gram29_left.bind (run row27704Orientation.signs 2 0xa0839083) = box27704_6_gram30_run0 :=
  box27704_6_gram30_run0_eq

private def box27704_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram30_run0 0 0 2 3 (52976689842236) false).map Grid.toRows)
private def box27704_6_gram30_left : Option (Grid 12) := box27704_6_gram30_leftRows.map Grid.ofRows
private theorem box27704_6_gram30_left_eq : splitChild? row27704Orientation.signs box27704_6_gram30_run0 0 0 2 3 (52976689842236) false = box27704_6_gram30_left := by decide +kernel

private def box27704_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram30_run0 0 0 2 3 (52976689842236) true).map Grid.toRows)
private def box27704_6_gram30_right : Option (Grid 12) := box27704_6_gram30_rightRows.map Grid.ofRows
private theorem box27704_6_gram30_right_eq : splitChild? row27704Orientation.signs box27704_6_gram30_run0 0 0 2 3 (52976689842236) true = box27704_6_gram30_right := by decide +kernel

private def box27704_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram30_left.bind (run row27704Orientation.signs 8 0xa1b5ba81b05152b3b13252b6b2632130))).map Grid.toRows)
private def box27704_6_gram31_run0 : Option (Grid 12) := box27704_6_gram31_run0Rows.map Grid.ofRows
private theorem box27704_6_gram31_run0_eq : (box27704_6_gram30_left.bind (run row27704Orientation.signs 8 0xa1b5ba81b05152b3b13252b6b2632130)) = box27704_6_gram31_run0 := by decide +kernel

private theorem box27704_6_gram31_run : box27704_6_gram30_left.bind (run row27704Orientation.signs 8 0xa1b5ba81b05152b3b13252b6b2632130) = box27704_6_gram31_run0 :=
  box27704_6_gram31_run0_eq

private def box27704_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram31_run0 0 0 0 8 (138179019285479) false).map Grid.toRows)
private def box27704_6_gram31_left : Option (Grid 12) := box27704_6_gram31_leftRows.map Grid.ofRows
private theorem box27704_6_gram31_left_eq : splitChild? row27704Orientation.signs box27704_6_gram31_run0 0 0 0 8 (138179019285479) false = box27704_6_gram31_left := by decide +kernel

private def box27704_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram31_run0 0 0 0 8 (138179019285479) true).map Grid.toRows)
private def box27704_6_gram31_right : Option (Grid 12) := box27704_6_gram31_rightRows.map Grid.ofRows
private theorem box27704_6_gram31_right_eq : splitChild? row27704Orientation.signs box27704_6_gram31_run0 0 0 0 8 (138179019285479) true = box27704_6_gram31_right := by decide +kernel

private def box27704_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram31_left.bind (run row27704Orientation.signs 4 0xb481a48143808130))).map Grid.toRows)
private def box27704_6_gram32_run0 : Option (Grid 12) := box27704_6_gram32_run0Rows.map Grid.ofRows
private theorem box27704_6_gram32_run0_eq : (box27704_6_gram31_left.bind (run row27704Orientation.signs 4 0xb481a48143808130)) = box27704_6_gram32_run0 := by decide +kernel

private theorem box27704_6_gram32_run : box27704_6_gram31_left.bind (run row27704Orientation.signs 4 0xb481a48143808130) = box27704_6_gram32_run0 :=
  box27704_6_gram32_run0_eq

private def box27704_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram32_run0 0 0 2 3 (36520398964107) false).map Grid.toRows)
private def box27704_6_gram32_left : Option (Grid 12) := box27704_6_gram32_leftRows.map Grid.ofRows
private theorem box27704_6_gram32_left_eq : splitChild? row27704Orientation.signs box27704_6_gram32_run0 0 0 2 3 (36520398964107) false = box27704_6_gram32_left := by decide +kernel

private def box27704_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram32_run0 0 0 2 3 (36520398964107) true).map Grid.toRows)
private def box27704_6_gram32_right : Option (Grid 12) := box27704_6_gram32_rightRows.map Grid.ofRows
private theorem box27704_6_gram32_right_eq : splitChild? row27704Orientation.signs box27704_6_gram32_run0 0 0 2 3 (36520398964107) true = box27704_6_gram32_right := by decide +kernel

private def box27704_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram32_left.bind (run row27704Orientation.signs 32 0x52a882a5a28582b4a27485b2a472a251854142b0b4508250541042a7a1b52153b053b482b132b0325032ba81a481a2518541541042a7a2b5a1b552b3b263b1325032b4515421823052302130))).map Grid.toRows)
private def box27704_6_gram33_run0 : Option (Grid 12) := box27704_6_gram33_run0Rows.map Grid.ofRows
private theorem box27704_6_gram33_run0_eq : (box27704_6_gram32_left.bind (run row27704Orientation.signs 32 0x52a882a5a28582b4a27485b2a472a251854142b0b4508250541042a7a1b52153b053b482b132b0325032ba81a481a2518541541042a7a2b5a1b552b3b263b1325032b4515421823052302130)) = box27704_6_gram33_run0 := by decide +kernel

private def box27704_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram33_run0.bind (run row27704Orientation.signs 6 0x52a882a5a28582b4a27485b2))).map Grid.toRows)
private def box27704_6_gram33_run32 : Option (Grid 12) := box27704_6_gram33_run32Rows.map Grid.ofRows
private theorem box27704_6_gram33_run32_eq : (box27704_6_gram33_run0.bind (run row27704Orientation.signs 6 0x52a882a5a28582b4a27485b2)) = box27704_6_gram33_run32 := by decide +kernel

private theorem box27704_6_gram33_run : box27704_6_gram32_left.bind (run row27704Orientation.signs 38 0x52a882a5a28582b4a27485b2a472a251854142b0b4508250541042a7a1b52153b053b482b132b0325032ba81a481a2518541541042a7a2b5a1b552b3b263b1325032b4515421823052302130) = box27704_6_gram33_run32 :=
  run_from_eq row27704Orientation.signs 32 6 0x52a882a5a28582b4a27485b2a472a251854142b0b4508250541042a7a1b52153b053b482b132b0325032ba81a481a2518541541042a7a2b5a1b552b3b263b1325032b4515421823052302130 box27704_6_gram33_run0_eq (box27704_6_gram33_run32_eq)

def box27704_6_gram33 : Tree 12 := .close 38 0x52a882a5a28582b4a27485b2a472a251854142b0b4508250541042a7a1b52153b053b482b132b0325032ba81a481a2518541541042a7a2b5a1b552b3b263b1325032b4515421823052302130
private theorem box27704_6_gram33_checked : box27704_6_gram33.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box27704_6_gram33_run (by decide +kernel)

private def box27704_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram32_right.bind (run row27704Orientation.signs 5 0x42a7a281423182302130))).map Grid.toRows)
private def box27704_6_gram34_run0 : Option (Grid 12) := box27704_6_gram34_run0Rows.map Grid.ofRows
private theorem box27704_6_gram34_run0_eq : (box27704_6_gram32_right.bind (run row27704Orientation.signs 5 0x42a7a281423182302130)) = box27704_6_gram34_run0 := by decide +kernel

private theorem box27704_6_gram34_run : box27704_6_gram32_right.bind (run row27704Orientation.signs 5 0x42a7a281423182302130) = box27704_6_gram34_run0 :=
  box27704_6_gram34_run0_eq

def box27704_6_gram34 : Tree 12 := .close 5 0x42a7a281423182302130
private theorem box27704_6_gram34_checked : box27704_6_gram34.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box27704_6_gram34_run (by decide +kernel)

def box27704_6_gram32 : Tree 12 := .split 4 0xb481a48143808130 2 3 (36520398964107) box27704_6_gram33 box27704_6_gram34
private theorem box27704_6_gram32_checked : box27704_6_gram32.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box27704_6_gram32_run box27704_6_gram32_left_eq box27704_6_gram32_right_eq box27704_6_gram33_checked box27704_6_gram34_checked

private def box27704_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram31_right.bind (run row27704Orientation.signs 32 0x42a7a1b5a2b38193b4839083ba32a0918091a38091409130a1b581939083ba32a091809140818490a480a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b581939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a3809140a2b38193a0914031a38091404391a09140919140913090834081849091808130))).map Grid.toRows)
private def box27704_6_gram35_run0 : Option (Grid 12) := box27704_6_gram35_run0Rows.map Grid.ofRows
private theorem box27704_6_gram35_run0_eq : (box27704_6_gram31_right.bind (run row27704Orientation.signs 32 0x42a7a1b5a2b38193b4839083ba32a0918091a38091409130a1b581939083ba32a091809140818490a480a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b581939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a3809140a2b38193a0914031a38091404391a09140919140913090834081849091808130)) = box27704_6_gram35_run0 := by decide +kernel

private def box27704_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram35_run0.bind (run row27704Orientation.signs 32 0x42a7a1b5a2b38193b4839083ba32a0918091a38091409130a1b581939083ba32a091809140818490a480a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b581939083ba32a0918091))).map Grid.toRows)
private def box27704_6_gram35_run32 : Option (Grid 12) := box27704_6_gram35_run32Rows.map Grid.ofRows
private theorem box27704_6_gram35_run32_eq : (box27704_6_gram35_run0.bind (run row27704Orientation.signs 32 0x42a7a1b5a2b38193b4839083ba32a0918091a38091409130a1b581939083ba32a091809140818490a480a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b581939083ba32a0918091)) = box27704_6_gram35_run32 := by decide +kernel

private def box27704_6_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram35_run32.bind (run row27704Orientation.signs 32 0x42a7a1b5a2b38193b4839083ba32a0918091a38091409130a1b581939083ba32a091809140818490a480a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a380))).map Grid.toRows)
private def box27704_6_gram35_run64 : Option (Grid 12) := box27704_6_gram35_run64Rows.map Grid.ofRows
private theorem box27704_6_gram35_run64_eq : (box27704_6_gram35_run32.bind (run row27704Orientation.signs 32 0x42a7a1b5a2b38193b4839083ba32a0918091a38091409130a1b581939083ba32a091809140818490a480a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a380)) = box27704_6_gram35_run64 := by decide +kernel

private def box27704_6_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram35_run64.bind (run row27704Orientation.signs 26 0x42a7a1b5a2b38193b4839083ba32a0918091a38091409130a1b581939083ba32a091809140818490a480a38091409130a1b5a2b3))).map Grid.toRows)
private def box27704_6_gram35_run96 : Option (Grid 12) := box27704_6_gram35_run96Rows.map Grid.ofRows
private theorem box27704_6_gram35_run96_eq : (box27704_6_gram35_run64.bind (run row27704Orientation.signs 26 0x42a7a1b5a2b38193b4839083ba32a0918091a38091409130a1b581939083ba32a091809140818490a480a38091409130a1b5a2b3)) = box27704_6_gram35_run96 := by decide +kernel

private theorem box27704_6_gram35_run : box27704_6_gram31_right.bind (run row27704Orientation.signs 122 0x42a7a1b5a2b38193b4839083ba32a0918091a38091409130a1b581939083ba32a091809140818490a480a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b581939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a3809140a2b38193a0914031a38091404391a09140919140913090834081849091808130) = box27704_6_gram35_run96 :=
  run_from_eq row27704Orientation.signs 32 90 0x42a7a1b5a2b38193b4839083ba32a0918091a38091409130a1b581939083ba32a091809140818490a480a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b581939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a3809140a2b38193a0914031a38091404391a09140919140913090834081849091808130 box27704_6_gram35_run0_eq (run_from_eq row27704Orientation.signs 32 58 0x42a7a1b5a2b38193b4839083ba32a0918091a38091409130a1b581939083ba32a091809140818490a480a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b581939083ba32a0918091 box27704_6_gram35_run32_eq (run_from_eq row27704Orientation.signs 32 26 0x42a7a1b5a2b38193b4839083ba32a0918091a38091409130a1b581939083ba32a091809140818490a480a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a380 box27704_6_gram35_run64_eq (box27704_6_gram35_run96_eq)))

private def box27704_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram35_run96 0 0 2 3 (36520398964107) false).map Grid.toRows)
private def box27704_6_gram35_left : Option (Grid 12) := box27704_6_gram35_leftRows.map Grid.ofRows
private theorem box27704_6_gram35_left_eq : splitChild? row27704Orientation.signs box27704_6_gram35_run96 0 0 2 3 (36520398964107) false = box27704_6_gram35_left := by decide +kernel

private def box27704_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram35_run96 0 0 2 3 (36520398964107) true).map Grid.toRows)
private def box27704_6_gram35_right : Option (Grid 12) := box27704_6_gram35_rightRows.map Grid.ofRows
private theorem box27704_6_gram35_right_eq : splitChild? row27704Orientation.signs box27704_6_gram35_run96 0 0 2 3 (36520398964107) true = box27704_6_gram35_right := by decide +kernel

private def box27704_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram35_left.bind (run row27704Orientation.signs 26 0xb053b382b042b4508240b420b09842a7a2b39083b263b053ba32b43250328091a281b4515421a480a38042809140823091302130))).map Grid.toRows)
private def box27704_6_gram36_run0 : Option (Grid 12) := box27704_6_gram36_run0Rows.map Grid.ofRows
private theorem box27704_6_gram36_run0_eq : (box27704_6_gram35_left.bind (run row27704Orientation.signs 26 0xb053b382b042b4508240b420b09842a7a2b39083b263b053ba32b43250328091a281b4515421a480a38042809140823091302130)) = box27704_6_gram36_run0 := by decide +kernel

private theorem box27704_6_gram36_run : box27704_6_gram35_left.bind (run row27704Orientation.signs 26 0xb053b382b042b4508240b420b09842a7a2b39083b263b053ba32b43250328091a281b4515421a480a38042809140823091302130) = box27704_6_gram36_run0 :=
  box27704_6_gram36_run0_eq

def box27704_6_gram36 : Tree 12 := .close 26 0xb053b382b042b4508240b420b09842a7a2b39083b263b053ba32b43250328091a281b4515421a480a38042809140823091302130
private theorem box27704_6_gram36_checked : box27704_6_gram36.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box27704_6_gram36_run (by decide +kernel)

private def box27704_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram35_right.bind (run row27704Orientation.signs 6 0xa274a472a281428082302130))).map Grid.toRows)
private def box27704_6_gram37_run0 : Option (Grid 12) := box27704_6_gram37_run0Rows.map Grid.ofRows
private theorem box27704_6_gram37_run0_eq : (box27704_6_gram35_right.bind (run row27704Orientation.signs 6 0xa274a472a281428082302130)) = box27704_6_gram37_run0 := by decide +kernel

private theorem box27704_6_gram37_run : box27704_6_gram35_right.bind (run row27704Orientation.signs 6 0xa274a472a281428082302130) = box27704_6_gram37_run0 :=
  box27704_6_gram37_run0_eq

def box27704_6_gram37 : Tree 12 := .close 6 0xa274a472a281428082302130
private theorem box27704_6_gram37_checked : box27704_6_gram37.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box27704_6_gram37_run (by decide +kernel)

def box27704_6_gram35 : Tree 12 := .split 122 0x42a7a1b5a2b38193b4839083ba32a0918091a38091409130a1b581939083ba32a091809140818490a480a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a38091409130a1b581939083ba32a091809140818490a38091409130a1b5a2b381939083ba32a091809140818490a3809140a2b38193a0914031a38091404391a09140919140913090834081849091808130 2 3 (36520398964107) box27704_6_gram36 box27704_6_gram37
private theorem box27704_6_gram35_checked : box27704_6_gram35.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box27704_6_gram35_run box27704_6_gram35_left_eq box27704_6_gram35_right_eq box27704_6_gram36_checked box27704_6_gram37_checked

def box27704_6_gram31 : Tree 12 := .split 8 0xa1b5ba81b05152b3b13252b6b2632130 0 8 (138179019285479) box27704_6_gram32 box27704_6_gram35
private theorem box27704_6_gram31_checked : box27704_6_gram31.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box27704_6_gram31_run box27704_6_gram31_left_eq box27704_6_gram31_right_eq box27704_6_gram32_checked box27704_6_gram35_checked

private def box27704_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram30_right.bind (run row27704Orientation.signs 7 0xa1b5ba81b132b263b28182302130))).map Grid.toRows)
private def box27704_6_gram38_run0 : Option (Grid 12) := box27704_6_gram38_run0Rows.map Grid.ofRows
private theorem box27704_6_gram38_run0_eq : (box27704_6_gram30_right.bind (run row27704Orientation.signs 7 0xa1b5ba81b132b263b28182302130)) = box27704_6_gram38_run0 := by decide +kernel

private theorem box27704_6_gram38_run : box27704_6_gram30_right.bind (run row27704Orientation.signs 7 0xa1b5ba81b132b263b28182302130) = box27704_6_gram38_run0 :=
  box27704_6_gram38_run0_eq

private def box27704_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram38_run0 0 0 0 8 (138179019285479) false).map Grid.toRows)
private def box27704_6_gram38_left : Option (Grid 12) := box27704_6_gram38_leftRows.map Grid.ofRows
private theorem box27704_6_gram38_left_eq : splitChild? row27704Orientation.signs box27704_6_gram38_run0 0 0 0 8 (138179019285479) false = box27704_6_gram38_left := by decide +kernel

private def box27704_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram38_run0 0 0 0 8 (138179019285479) true).map Grid.toRows)
private def box27704_6_gram38_right : Option (Grid 12) := box27704_6_gram38_rightRows.map Grid.ofRows
private theorem box27704_6_gram38_right_eq : splitChild? row27704Orientation.signs box27704_6_gram38_run0 0 0 0 8 (138179019285479) true = box27704_6_gram38_right := by decide +kernel

private def box27704_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram38_left.bind (run row27704Orientation.signs 18 0xa084a082a472a072a281824042a7a48142818490408184909083a2814081a28082308130))).map Grid.toRows)
private def box27704_6_gram39_run0 : Option (Grid 12) := box27704_6_gram39_run0Rows.map Grid.ofRows
private theorem box27704_6_gram39_run0_eq : (box27704_6_gram38_left.bind (run row27704Orientation.signs 18 0xa084a082a472a072a281824042a7a48142818490408184909083a2814081a28082308130)) = box27704_6_gram39_run0 := by decide +kernel

private theorem box27704_6_gram39_run : box27704_6_gram38_left.bind (run row27704Orientation.signs 18 0xa084a082a472a072a281824042a7a48142818490408184909083a2814081a28082308130) = box27704_6_gram39_run0 :=
  box27704_6_gram39_run0_eq

def box27704_6_gram39 : Tree 12 := .close 18 0xa084a082a472a072a281824042a7a48142818490408184909083a2814081a28082308130
private theorem box27704_6_gram39_checked : box27704_6_gram39.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box27704_6_gram39_run (by decide +kernel)

private def box27704_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram38_right.bind (run row27704Orientation.signs 16 0x42a7a274a472a2814281a4908490a280a0839083a08242314380a28082308130))).map Grid.toRows)
private def box27704_6_gram40_run0 : Option (Grid 12) := box27704_6_gram40_run0Rows.map Grid.ofRows
private theorem box27704_6_gram40_run0_eq : (box27704_6_gram38_right.bind (run row27704Orientation.signs 16 0x42a7a274a472a2814281a4908490a280a0839083a08242314380a28082308130)) = box27704_6_gram40_run0 := by decide +kernel

private theorem box27704_6_gram40_run : box27704_6_gram38_right.bind (run row27704Orientation.signs 16 0x42a7a274a472a2814281a4908490a280a0839083a08242314380a28082308130) = box27704_6_gram40_run0 :=
  box27704_6_gram40_run0_eq

def box27704_6_gram40 : Tree 12 := .close 16 0x42a7a274a472a2814281a4908490a280a0839083a08242314380a28082308130
private theorem box27704_6_gram40_checked : box27704_6_gram40.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box27704_6_gram40_run (by decide +kernel)

def box27704_6_gram38 : Tree 12 := .split 7 0xa1b5ba81b132b263b28182302130 0 8 (138179019285479) box27704_6_gram39 box27704_6_gram40
private theorem box27704_6_gram38_checked : box27704_6_gram38.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box27704_6_gram38_run box27704_6_gram38_left_eq box27704_6_gram38_right_eq box27704_6_gram39_checked box27704_6_gram40_checked

def box27704_6_gram30 : Tree 12 := .split 2 0xa0839083 2 3 (52976689842236) box27704_6_gram31 box27704_6_gram38
private theorem box27704_6_gram30_checked : box27704_6_gram30.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box27704_6_gram30_run box27704_6_gram30_left_eq box27704_6_gram30_right_eq box27704_6_gram31_checked box27704_6_gram38_checked

private def box27704_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram29_right.bind (run row27704Orientation.signs 6 0xb132b2639140b28390838230))).map Grid.toRows)
private def box27704_6_gram41_run0 : Option (Grid 12) := box27704_6_gram41_run0Rows.map Grid.ofRows
private theorem box27704_6_gram41_run0_eq : (box27704_6_gram29_right.bind (run row27704Orientation.signs 6 0xb132b2639140b28390838230)) = box27704_6_gram41_run0 := by decide +kernel

private theorem box27704_6_gram41_run : box27704_6_gram29_right.bind (run row27704Orientation.signs 6 0xb132b2639140b28390838230) = box27704_6_gram41_run0 :=
  box27704_6_gram41_run0_eq

private def box27704_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram41_run0 0 0 2 3 (52976689842236) false).map Grid.toRows)
private def box27704_6_gram41_left : Option (Grid 12) := box27704_6_gram41_leftRows.map Grid.ofRows
private theorem box27704_6_gram41_left_eq : splitChild? row27704Orientation.signs box27704_6_gram41_run0 0 0 2 3 (52976689842236) false = box27704_6_gram41_left := by decide +kernel

private def box27704_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram41_run0 0 0 2 3 (52976689842236) true).map Grid.toRows)
private def box27704_6_gram41_right : Option (Grid 12) := box27704_6_gram41_rightRows.map Grid.ofRows
private theorem box27704_6_gram41_right_eq : splitChild? row27704Orientation.signs box27704_6_gram41_run0 0 0 2 3 (52976689842236) true = box27704_6_gram41_right := by decide +kernel

private theorem box27704_6_gram42_run : box27704_6_gram41_left.bind (run row27704Orientation.signs 0 0x0) = box27704_6_gram41_left :=
  run_from_zero row27704Orientation.signs 0 box27704_6_gram41_left

private def box27704_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram41_left 0 0 0 8 (183642296086521) false).map Grid.toRows)
private def box27704_6_gram42_left : Option (Grid 12) := box27704_6_gram42_leftRows.map Grid.ofRows
private theorem box27704_6_gram42_left_eq : splitChild? row27704Orientation.signs box27704_6_gram41_left 0 0 0 8 (183642296086521) false = box27704_6_gram42_left := by decide +kernel

private def box27704_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram41_left 0 0 0 8 (183642296086521) true).map Grid.toRows)
private def box27704_6_gram42_right : Option (Grid 12) := box27704_6_gram42_rightRows.map Grid.ofRows
private theorem box27704_6_gram42_right_eq : splitChild? row27704Orientation.signs box27704_6_gram41_left 0 0 0 8 (183642296086521) true = box27704_6_gram42_right := by decide +kernel

private def box27704_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram42_left.bind (run row27704Orientation.signs 3 0x109391808130))).map Grid.toRows)
private def box27704_6_gram43_run0 : Option (Grid 12) := box27704_6_gram43_run0Rows.map Grid.ofRows
private theorem box27704_6_gram43_run0_eq : (box27704_6_gram42_left.bind (run row27704Orientation.signs 3 0x109391808130)) = box27704_6_gram43_run0 := by decide +kernel

private theorem box27704_6_gram43_run : box27704_6_gram42_left.bind (run row27704Orientation.signs 3 0x109391808130) = box27704_6_gram43_run0 :=
  box27704_6_gram43_run0_eq

def box27704_6_gram43 : Tree 12 := .close 3 0x109391808130
private theorem box27704_6_gram43_checked : box27704_6_gram43.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram42_left = true :=
  Tree.checkToFrom_close_eq box27704_6_gram43_run (by decide +kernel)

private def box27704_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram42_right.bind (run row27704Orientation.signs 3 0x983191808130))).map Grid.toRows)
private def box27704_6_gram44_run0 : Option (Grid 12) := box27704_6_gram44_run0Rows.map Grid.ofRows
private theorem box27704_6_gram44_run0_eq : (box27704_6_gram42_right.bind (run row27704Orientation.signs 3 0x983191808130)) = box27704_6_gram44_run0 := by decide +kernel

private theorem box27704_6_gram44_run : box27704_6_gram42_right.bind (run row27704Orientation.signs 3 0x983191808130) = box27704_6_gram44_run0 :=
  box27704_6_gram44_run0_eq

def box27704_6_gram44 : Tree 12 := .close 3 0x983191808130
private theorem box27704_6_gram44_checked : box27704_6_gram44.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box27704_6_gram44_run (by decide +kernel)

def box27704_6_gram42 : Tree 12 := .split 0 0x0 0 8 (183642296086521) box27704_6_gram43 box27704_6_gram44
private theorem box27704_6_gram42_checked : box27704_6_gram42.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box27704_6_gram42_run box27704_6_gram42_left_eq box27704_6_gram42_right_eq box27704_6_gram43_checked box27704_6_gram44_checked

private def box27704_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram41_right.bind (run row27704Orientation.signs 12 0xb83232b0b2308230b32032b8b283b083b382b02182302130))).map Grid.toRows)
private def box27704_6_gram45_run0 : Option (Grid 12) := box27704_6_gram45_run0Rows.map Grid.ofRows
private theorem box27704_6_gram45_run0_eq : (box27704_6_gram41_right.bind (run row27704Orientation.signs 12 0xb83232b0b2308230b32032b8b283b083b382b02182302130)) = box27704_6_gram45_run0 := by decide +kernel

private theorem box27704_6_gram45_run : box27704_6_gram41_right.bind (run row27704Orientation.signs 12 0xb83232b0b2308230b32032b8b283b083b382b02182302130) = box27704_6_gram45_run0 :=
  box27704_6_gram45_run0_eq

def box27704_6_gram45 : Tree 12 := .close 12 0xb83232b0b2308230b32032b8b283b083b382b02182302130
private theorem box27704_6_gram45_checked : box27704_6_gram45.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box27704_6_gram45_run (by decide +kernel)

def box27704_6_gram41 : Tree 12 := .split 6 0xb132b2639140b28390838230 2 3 (52976689842236) box27704_6_gram42 box27704_6_gram45
private theorem box27704_6_gram41_checked : box27704_6_gram41.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box27704_6_gram41_run box27704_6_gram41_left_eq box27704_6_gram41_right_eq box27704_6_gram42_checked box27704_6_gram45_checked

def box27704_6_gram29 : Tree 12 := .split 2 0x82b32130 0 8 (160910657686000) box27704_6_gram30 box27704_6_gram41
private theorem box27704_6_gram29_checked : box27704_6_gram29.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box27704_6_gram29_run box27704_6_gram29_left_eq box27704_6_gram29_right_eq box27704_6_gram30_checked box27704_6_gram41_checked

private def box27704_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram28_right.bind (run row27704Orientation.signs 32 0xa472a28142314321a4902130321042a7a1b5a092a082b1328132ba81a490a290438082302130321082b3b283a0839083a192a082b132913280322130321082b3b283928321303210a29882302130))).map Grid.toRows)
private def box27704_6_gram46_run0 : Option (Grid 12) := box27704_6_gram46_run0Rows.map Grid.ofRows
private theorem box27704_6_gram46_run0_eq : (box27704_6_gram28_right.bind (run row27704Orientation.signs 32 0xa472a28142314321a4902130321042a7a1b5a092a082b1328132ba81a490a290438082302130321082b3b283a0839083a192a082b132913280322130321082b3b283928321303210a29882302130)) = box27704_6_gram46_run0 := by decide +kernel

private def box27704_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram46_run0.bind (run row27704Orientation.signs 7 0xa472a28142314321a49021303210))).map Grid.toRows)
private def box27704_6_gram46_run32 : Option (Grid 12) := box27704_6_gram46_run32Rows.map Grid.ofRows
private theorem box27704_6_gram46_run32_eq : (box27704_6_gram46_run0.bind (run row27704Orientation.signs 7 0xa472a28142314321a49021303210)) = box27704_6_gram46_run32 := by decide +kernel

private theorem box27704_6_gram46_run : box27704_6_gram28_right.bind (run row27704Orientation.signs 39 0xa472a28142314321a4902130321042a7a1b5a092a082b1328132ba81a490a290438082302130321082b3b283a0839083a192a082b132913280322130321082b3b283928321303210a29882302130) = box27704_6_gram46_run32 :=
  run_from_eq row27704Orientation.signs 32 7 0xa472a28142314321a4902130321042a7a1b5a092a082b1328132ba81a490a290438082302130321082b3b283a0839083a192a082b132913280322130321082b3b283928321303210a29882302130 box27704_6_gram46_run0_eq (box27704_6_gram46_run32_eq)

def box27704_6_gram46 : Tree 12 := .close 39 0xa472a28142314321a4902130321042a7a1b5a092a082b1328132ba81a490a290438082302130321082b3b283a0839083a192a082b132913280322130321082b3b283928321303210a29882302130
private theorem box27704_6_gram46_checked : box27704_6_gram46.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box27704_6_gram46_run (by decide +kernel)

def box27704_6_gram28 : Tree 12 := .split 0 0x0 2 3 (85889271598495) box27704_6_gram29 box27704_6_gram46
theorem box27704_6_gram28_checked : box27704_6_gram28.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27704_6_gram28_run box27704_6_gram28_left_eq box27704_6_gram28_right_eq box27704_6_gram29_checked box27704_6_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
