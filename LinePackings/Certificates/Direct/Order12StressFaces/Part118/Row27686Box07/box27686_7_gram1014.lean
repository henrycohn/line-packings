module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram958_right.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_7_gram1014_run0 : Option (Grid 12) := box27686_7_gram1014_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1014_run0_eq : (box27686_7_gram958_right.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_7_gram1014_run0 := by decide +kernel

private theorem box27686_7_gram1014_run : box27686_7_gram958_right.bind (run row27686Orientation.signs 1 0x61a5) = box27686_7_gram1014_run0 :=
  box27686_7_gram1014_run0_eq

private def box27686_7_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1014_run0 0 0 1 7 (-88587517800908) false).map Grid.toRows)
private def box27686_7_gram1014_left : Option (Grid 12) := box27686_7_gram1014_leftRows.map Grid.ofRows
private theorem box27686_7_gram1014_left_eq : splitChild? row27686Orientation.signs box27686_7_gram1014_run0 0 0 1 7 (-88587517800908) false = box27686_7_gram1014_left := by decide +kernel

private def box27686_7_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1014_run0 0 0 1 7 (-88587517800908) true).map Grid.toRows)
private def box27686_7_gram1014_right : Option (Grid 12) := box27686_7_gram1014_rightRows.map Grid.ofRows
private theorem box27686_7_gram1014_right_eq : splitChild? row27686Orientation.signs box27686_7_gram1014_run0 0 0 1 7 (-88587517800908) true = box27686_7_gram1014_right := by decide +kernel

private def box27686_7_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1014_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531))).map Grid.toRows)
private def box27686_7_gram1015_run0 : Option (Grid 12) := box27686_7_gram1015_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1015_run0_eq : (box27686_7_gram1014_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531)) = box27686_7_gram1015_run0 := by decide +kernel

private theorem box27686_7_gram1015_run : box27686_7_gram1014_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531) = box27686_7_gram1015_run0 :=
  box27686_7_gram1015_run0_eq

def box27686_7_gram1015 : Tree 12 := .close 5 0x71a5a175719491737531
private theorem box27686_7_gram1015_checked : box27686_7_gram1015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1014_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1015_run (by decide +kernel)

private theorem box27686_7_gram1016_run : box27686_7_gram1014_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram1014_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram1014_right

private def box27686_7_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1014_right 0 0 3 7 (157014079133658) false).map Grid.toRows)
private def box27686_7_gram1016_left : Option (Grid 12) := box27686_7_gram1016_leftRows.map Grid.ofRows
private theorem box27686_7_gram1016_left_eq : splitChild? row27686Orientation.signs box27686_7_gram1014_right 0 0 3 7 (157014079133658) false = box27686_7_gram1016_left := by decide +kernel

private def box27686_7_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1014_right 0 0 3 7 (157014079133658) true).map Grid.toRows)
private def box27686_7_gram1016_right : Option (Grid 12) := box27686_7_gram1016_rightRows.map Grid.ofRows
private theorem box27686_7_gram1016_right_eq : splitChild? row27686Orientation.signs box27686_7_gram1014_right 0 0 3 7 (157014079133658) true = box27686_7_gram1016_right := by decide +kernel

private theorem box27686_7_gram1017_run : box27686_7_gram1016_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram1016_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram1016_left

private def box27686_7_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1016_left 0 0 1 10 (158290810099673) false).map Grid.toRows)
private def box27686_7_gram1017_left : Option (Grid 12) := box27686_7_gram1017_leftRows.map Grid.ofRows
private theorem box27686_7_gram1017_left_eq : splitChild? row27686Orientation.signs box27686_7_gram1016_left 0 0 1 10 (158290810099673) false = box27686_7_gram1017_left := by decide +kernel

private def box27686_7_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1016_left 0 0 1 10 (158290810099673) true).map Grid.toRows)
private def box27686_7_gram1017_right : Option (Grid 12) := box27686_7_gram1017_rightRows.map Grid.ofRows
private theorem box27686_7_gram1017_right_eq : splitChild? row27686Orientation.signs box27686_7_gram1016_left 0 0 1 10 (158290810099673) true = box27686_7_gram1017_right := by decide +kernel

private theorem box27686_7_gram1018_run : box27686_7_gram1017_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram1017_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram1017_left

private def box27686_7_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1017_left 0 0 1 7 (-52976938950434) false).map Grid.toRows)
private def box27686_7_gram1018_left : Option (Grid 12) := box27686_7_gram1018_leftRows.map Grid.ofRows
private theorem box27686_7_gram1018_left_eq : splitChild? row27686Orientation.signs box27686_7_gram1017_left 0 0 1 7 (-52976938950434) false = box27686_7_gram1018_left := by decide +kernel

private def box27686_7_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1017_left 0 0 1 7 (-52976938950434) true).map Grid.toRows)
private def box27686_7_gram1018_right : Option (Grid 12) := box27686_7_gram1018_rightRows.map Grid.ofRows
private theorem box27686_7_gram1018_right_eq : splitChild? row27686Orientation.signs box27686_7_gram1017_left 0 0 1 7 (-52976938950434) true = box27686_7_gram1018_right := by decide +kernel

private def box27686_7_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1018_left.bind (run row27686Orientation.signs 17 0xa372602121303210a27321303210a351923021303210213075a1a471327187317531))).map Grid.toRows)
private def box27686_7_gram1019_run0 : Option (Grid 12) := box27686_7_gram1019_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1019_run0_eq : (box27686_7_gram1018_left.bind (run row27686Orientation.signs 17 0xa372602121303210a27321303210a351923021303210213075a1a471327187317531)) = box27686_7_gram1019_run0 := by decide +kernel

private theorem box27686_7_gram1019_run : box27686_7_gram1018_left.bind (run row27686Orientation.signs 17 0xa372602121303210a27321303210a351923021303210213075a1a471327187317531) = box27686_7_gram1019_run0 :=
  box27686_7_gram1019_run0_eq

private def box27686_7_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1019_run0 0 0 3 7 (132888305317364) false).map Grid.toRows)
private def box27686_7_gram1019_left : Option (Grid 12) := box27686_7_gram1019_leftRows.map Grid.ofRows
private theorem box27686_7_gram1019_left_eq : splitChild? row27686Orientation.signs box27686_7_gram1019_run0 0 0 3 7 (132888305317364) false = box27686_7_gram1019_left := by decide +kernel

private def box27686_7_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1019_run0 0 0 3 7 (132888305317364) true).map Grid.toRows)
private def box27686_7_gram1019_right : Option (Grid 12) := box27686_7_gram1019_rightRows.map Grid.ofRows
private theorem box27686_7_gram1019_right_eq : splitChild? row27686Orientation.signs box27686_7_gram1019_run0 0 0 3 7 (132888305317364) true = box27686_7_gram1019_right := by decide +kernel

private def box27686_7_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1019_left.bind (run row27686Orientation.signs 17 0x9541543143a7a451543143a7a451543143a7a451543143a7a451543143a750737031))).map Grid.toRows)
private def box27686_7_gram1020_run0 : Option (Grid 12) := box27686_7_gram1020_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1020_run0_eq : (box27686_7_gram1019_left.bind (run row27686Orientation.signs 17 0x9541543143a7a451543143a7a451543143a7a451543143a7a451543143a750737031)) = box27686_7_gram1020_run0 := by decide +kernel

private theorem box27686_7_gram1020_run : box27686_7_gram1019_left.bind (run row27686Orientation.signs 17 0x9541543143a7a451543143a7a451543143a7a451543143a7a451543143a750737031) = box27686_7_gram1020_run0 :=
  box27686_7_gram1020_run0_eq

private def box27686_7_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1020_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram1020_left : Option (Grid 12) := box27686_7_gram1020_leftRows.map Grid.ofRows
private theorem box27686_7_gram1020_left_eq : splitChild? row27686Orientation.signs box27686_7_gram1020_run0 0 0 1 10 (134803401766387) false = box27686_7_gram1020_left := by decide +kernel

private def box27686_7_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1020_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram1020_right : Option (Grid 12) := box27686_7_gram1020_rightRows.map Grid.ofRows
private theorem box27686_7_gram1020_right_eq : splitChild? row27686Orientation.signs box27686_7_gram1020_run0 0 0 1 10 (134803401766387) true = box27686_7_gram1020_right := by decide +kernel

private def box27686_7_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1020_left.bind (run row27686Orientation.signs 32 0x43a7a451a3515341543143a7a451a3515341543143a7a451a3515341543143a742a1a451a3515341543143a7a451a3515341543143a7a451a3515341543143a7a351534143a7a451a3515341543143a7a451a3515341543143a7a451a35143515341543143a75471a451a3515341543184a743a775a154a1a471a271a351))).map Grid.toRows)
private def box27686_7_gram1021_run0 : Option (Grid 12) := box27686_7_gram1021_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1021_run0_eq : (box27686_7_gram1020_left.bind (run row27686Orientation.signs 32 0x43a7a451a3515341543143a7a451a3515341543143a7a451a3515341543143a742a1a451a3515341543143a7a451a3515341543143a7a451a3515341543143a7a351534143a7a451a3515341543143a7a451a3515341543143a7a451a35143515341543143a75471a451a3515341543184a743a775a154a1a471a271a351)) = box27686_7_gram1021_run0 := by decide +kernel

private def box27686_7_gram1021_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1021_run0.bind (run row27686Orientation.signs 31 0x43a7a451a3515341543143a7a451a3515341543143a7a451a3515341543143a742a1a451a3515341543143a7a451a3515341543143a7a451a35153415431))).map Grid.toRows)
private def box27686_7_gram1021_run32 : Option (Grid 12) := box27686_7_gram1021_run32Rows.map Grid.ofRows
private theorem box27686_7_gram1021_run32_eq : (box27686_7_gram1021_run0.bind (run row27686Orientation.signs 31 0x43a7a451a3515341543143a7a451a3515341543143a7a451a3515341543143a742a1a451a3515341543143a7a451a3515341543143a7a451a35153415431)) = box27686_7_gram1021_run32 := by decide +kernel

private theorem box27686_7_gram1021_run : box27686_7_gram1020_left.bind (run row27686Orientation.signs 63 0x43a7a451a3515341543143a7a451a3515341543143a7a451a3515341543143a742a1a451a3515341543143a7a451a3515341543143a7a451a3515341543143a7a351534143a7a451a3515341543143a7a451a3515341543143a7a451a35143515341543143a75471a451a3515341543184a743a775a154a1a471a271a351) = box27686_7_gram1021_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x43a7a451a3515341543143a7a451a3515341543143a7a451a3515341543143a742a1a451a3515341543143a7a451a3515341543143a7a451a3515341543143a7a351534143a7a451a3515341543143a7a451a3515341543143a7a451a35143515341543143a75471a451a3515341543184a743a775a154a1a471a271a351 box27686_7_gram1021_run0_eq (box27686_7_gram1021_run32_eq)

private def box27686_7_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1021_run32 0 0 1 7 (-70782228375671) false).map Grid.toRows)
private def box27686_7_gram1021_left : Option (Grid 12) := box27686_7_gram1021_leftRows.map Grid.ofRows
private theorem box27686_7_gram1021_left_eq : splitChild? row27686Orientation.signs box27686_7_gram1021_run32 0 0 1 7 (-70782228375671) false = box27686_7_gram1021_left := by decide +kernel

private def box27686_7_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1021_run32 0 0 1 7 (-70782228375671) true).map Grid.toRows)
private def box27686_7_gram1021_right : Option (Grid 12) := box27686_7_gram1021_rightRows.map Grid.ofRows
private theorem box27686_7_gram1021_right_eq : splitChild? row27686Orientation.signs box27686_7_gram1021_run32 0 0 1 7 (-70782228375671) true = box27686_7_gram1021_right := by decide +kernel

private def box27686_7_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1021_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_7_gram1022_run0 : Option (Grid 12) := box27686_7_gram1022_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1022_run0_eq : (box27686_7_gram1021_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_7_gram1022_run0 := by decide +kernel

private theorem box27686_7_gram1022_run : box27686_7_gram1021_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_7_gram1022_run0 :=
  box27686_7_gram1022_run0_eq

def box27686_7_gram1022 : Tree 12 := .close 2 0xa7517531
private theorem box27686_7_gram1022_checked : box27686_7_gram1022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1021_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1022_run (by decide +kernel)

private def box27686_7_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1021_right.bind (run row27686Orientation.signs 32 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840862086b985a743a782a787a5a1756084975364538543804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a980a480984095408620632086b985a743a782a787a5a175819385439143804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a480984085a743a7a1758493a983975376539143804387a175a1a47154715371a271a35173514351a0515031403184a0a4909540632043a7a375a17587a3a9838043607275a19571a47154715371a451a35173514351a051705154315031403198a084a0a94043a7a375a175a07397539143804375a1a47154715371a4514351a0515431403184a043a7a375a175a07380736472a37275a1a4715471a37163715371a2714271a451a051543170314031))).map Grid.toRows)
private def box27686_7_gram1023_run0 : Option (Grid 12) := box27686_7_gram1023_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1023_run0_eq : (box27686_7_gram1021_right.bind (run row27686Orientation.signs 32 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840862086b985a743a782a787a5a1756084975364538543804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a980a480984095408620632086b985a743a782a787a5a175819385439143804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a480984085a743a7a1758493a983975376539143804387a175a1a47154715371a271a35173514351a0515031403184a0a4909540632043a7a375a17587a3a9838043607275a19571a47154715371a451a35173514351a051705154315031403198a084a0a94043a7a375a175a07397539143804375a1a47154715371a4514351a0515431403184a043a7a375a175a07380736472a37275a1a4715471a37163715371a2714271a451a051543170314031)) = box27686_7_gram1023_run0 := by decide +kernel

private def box27686_7_gram1023_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1023_run0.bind (run row27686Orientation.signs 32 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840862086b985a743a782a787a5a1756084975364538543804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a980a480984095408620632086b985a743a782a787a5a175819385439143804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a480984085a743a7a1758493a983975376539143804387a175a1a47154715371a271a35173514351a0515031403184a0a4909540632043a7a375a17587a3a9838043607275a19571a47154715371a451a35173514351a051705154315031403198a084a0a94043a7a375a175a0739753))).map Grid.toRows)
private def box27686_7_gram1023_run32 : Option (Grid 12) := box27686_7_gram1023_run32Rows.map Grid.ofRows
private theorem box27686_7_gram1023_run32_eq : (box27686_7_gram1023_run0.bind (run row27686Orientation.signs 32 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840862086b985a743a782a787a5a1756084975364538543804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a980a480984095408620632086b985a743a782a787a5a175819385439143804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a480984085a743a7a1758493a983975376539143804387a175a1a47154715371a271a35173514351a0515031403184a0a4909540632043a7a375a17587a3a9838043607275a19571a47154715371a451a35173514351a051705154315031403198a084a0a94043a7a375a175a0739753)) = box27686_7_gram1023_run32 := by decide +kernel

private def box27686_7_gram1023_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1023_run32.bind (run row27686Orientation.signs 32 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840862086b985a743a782a787a5a1756084975364538543804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a980a480984095408620632086b985a743a782a787a5a175819385439143804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a480984085a743a7a1758493a983975376539143804387a175a1a47154715371a271a35173514351a0515031403184a0))).map Grid.toRows)
private def box27686_7_gram1023_run64 : Option (Grid 12) := box27686_7_gram1023_run64Rows.map Grid.ofRows
private theorem box27686_7_gram1023_run64_eq : (box27686_7_gram1023_run32.bind (run row27686Orientation.signs 32 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840862086b985a743a782a787a5a1756084975364538543804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a980a480984095408620632086b985a743a782a787a5a175819385439143804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a480984085a743a7a1758493a983975376539143804387a175a1a47154715371a271a35173514351a0515031403184a0)) = box27686_7_gram1023_run64 := by decide +kernel

private def box27686_7_gram1023_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1023_run64.bind (run row27686Orientation.signs 32 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840862086b985a743a782a787a5a1756084975364538543804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a980a480984095408620632086b985a743a782a787a5a175819385439143804376929672607275a1a47154715371a271a35173514351a05170518741))).map Grid.toRows)
private def box27686_7_gram1023_run96 : Option (Grid 12) := box27686_7_gram1023_run96Rows.map Grid.ofRows
private theorem box27686_7_gram1023_run96_eq : (box27686_7_gram1023_run64.bind (run row27686Orientation.signs 32 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840862086b985a743a782a787a5a1756084975364538543804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a980a480984095408620632086b985a743a782a787a5a175819385439143804376929672607275a1a47154715371a271a35173514351a05170518741)) = box27686_7_gram1023_run96 := by decide +kernel

private def box27686_7_gram1023_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1023_run96.bind (run row27686Orientation.signs 32 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840862086b985a743a782a787a5a1756084975364538543804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a0))).map Grid.toRows)
private def box27686_7_gram1023_run128 : Option (Grid 12) := box27686_7_gram1023_run128Rows.map Grid.ofRows
private theorem box27686_7_gram1023_run128_eq : (box27686_7_gram1023_run96.bind (run row27686Orientation.signs 32 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840862086b985a743a782a787a5a1756084975364538543804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a0)) = box27686_7_gram1023_run128 := by decide +kernel

private def box27686_7_gram1023_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1023_run128.bind (run row27686Orientation.signs 32 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840))).map Grid.toRows)
private def box27686_7_gram1023_run160 : Option (Grid 12) := box27686_7_gram1023_run160Rows.map Grid.ofRows
private theorem box27686_7_gram1023_run160_eq : (box27686_7_gram1023_run128.bind (run row27686Orientation.signs 32 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840)) = box27686_7_gram1023_run160 := by decide +kernel

private def box27686_7_gram1023_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1023_run160.bind (run row27686Orientation.signs 3 0x846264718261))).map Grid.toRows)
private def box27686_7_gram1023_run192 : Option (Grid 12) := box27686_7_gram1023_run192Rows.map Grid.ofRows
private theorem box27686_7_gram1023_run192_eq : (box27686_7_gram1023_run160.bind (run row27686Orientation.signs 3 0x846264718261)) = box27686_7_gram1023_run192 := by decide +kernel

private theorem box27686_7_gram1023_run : box27686_7_gram1021_right.bind (run row27686Orientation.signs 195 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840862086b985a743a782a787a5a1756084975364538543804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a980a480984095408620632086b985a743a782a787a5a175819385439143804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a480984085a743a7a1758493a983975376539143804387a175a1a47154715371a271a35173514351a0515031403184a0a4909540632043a7a375a17587a3a9838043607275a19571a47154715371a451a35173514351a051705154315031403198a084a0a94043a7a375a175a07397539143804375a1a47154715371a4514351a0515431403184a043a7a375a175a07380736472a37275a1a4715471a37163715371a2714271a451a051543170314031) = box27686_7_gram1023_run192 :=
  run_from_eq row27686Orientation.signs 32 163 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840862086b985a743a782a787a5a1756084975364538543804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a980a480984095408620632086b985a743a782a787a5a175819385439143804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a480984085a743a7a1758493a983975376539143804387a175a1a47154715371a271a35173514351a0515031403184a0a4909540632043a7a375a17587a3a9838043607275a19571a47154715371a451a35173514351a051705154315031403198a084a0a94043a7a375a175a07397539143804375a1a47154715371a4514351a0515431403184a043a7a375a175a07380736472a37275a1a4715471a37163715371a2714271a451a051543170314031 box27686_7_gram1023_run0_eq (run_from_eq row27686Orientation.signs 32 131 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840862086b985a743a782a787a5a1756084975364538543804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a980a480984095408620632086b985a743a782a787a5a175819385439143804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a480984085a743a7a1758493a983975376539143804387a175a1a47154715371a271a35173514351a0515031403184a0a4909540632043a7a375a17587a3a9838043607275a19571a47154715371a451a35173514351a051705154315031403198a084a0a94043a7a375a175a0739753 box27686_7_gram1023_run32_eq (run_from_eq row27686Orientation.signs 32 99 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840862086b985a743a782a787a5a1756084975364538543804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a980a480984095408620632086b985a743a782a787a5a175819385439143804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a480984085a743a7a1758493a983975376539143804387a175a1a47154715371a271a35173514351a0515031403184a0 box27686_7_gram1023_run64_eq (run_from_eq row27686Orientation.signs 32 67 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840862086b985a743a782a787a5a1756084975364538543804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a980a480984095408620632086b985a743a782a787a5a175819385439143804376929672607275a1a47154715371a271a35173514351a05170518741 box27686_7_gram1023_run96_eq (run_from_eq row27686Orientation.signs 32 35 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840862086b985a743a782a787a5a1756084975364538543804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a0 box27686_7_gram1023_run128_eq (run_from_eq row27686Orientation.signs 32 3 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840 box27686_7_gram1023_run160_eq (box27686_7_gram1023_run192_eq))))))

def box27686_7_gram1023 : Tree 12 := .close 195 0x8462647182618621762184a082a064806150762086b960a996b842a7a685819385439143804396726072a4714351a051705154315031403184a092a08490a980a480a9409840862086b985a743a782a787a5a1756084975364538543804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a980a480984095408620632086b985a743a782a787a5a175819385439143804376929672607275a1a47154715371a271a35173514351a05170518741543192315031403184a092a082a08490a480984085a743a7a1758493a983975376539143804387a175a1a47154715371a271a35173514351a0515031403184a0a4909540632043a7a375a17587a3a9838043607275a19571a47154715371a451a35173514351a051705154315031403198a084a0a94043a7a375a175a07397539143804375a1a47154715371a4514351a0515431403184a043a7a375a175a07380736472a37275a1a4715471a37163715371a2714271a451a051543170314031
private theorem box27686_7_gram1023_checked : box27686_7_gram1023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1021_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1023_run (by decide +kernel)

def box27686_7_gram1021 : Tree 12 := .split 63 0x43a7a451a3515341543143a7a451a3515341543143a7a451a3515341543143a742a1a451a3515341543143a7a451a3515341543143a7a451a3515341543143a7a351534143a7a451a3515341543143a7a451a3515341543143a7a451a35143515341543143a75471a451a3515341543184a743a775a154a1a471a271a351 1 7 (-70782228375671) box27686_7_gram1022 box27686_7_gram1023
private theorem box27686_7_gram1021_checked : box27686_7_gram1021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1020_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram1021_run box27686_7_gram1021_left_eq box27686_7_gram1021_right_eq box27686_7_gram1022_checked box27686_7_gram1023_checked

private def box27686_7_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1020_right.bind (run row27686Orientation.signs 8 0x41a771a5a475a17575a154a1a471a451))).map Grid.toRows)
private def box27686_7_gram1024_run0 : Option (Grid 12) := box27686_7_gram1024_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1024_run0_eq : (box27686_7_gram1020_right.bind (run row27686Orientation.signs 8 0x41a771a5a475a17575a154a1a471a451)) = box27686_7_gram1024_run0 := by decide +kernel

private theorem box27686_7_gram1024_run : box27686_7_gram1020_right.bind (run row27686Orientation.signs 8 0x41a771a5a475a17575a154a1a471a451) = box27686_7_gram1024_run0 :=
  box27686_7_gram1024_run0_eq

def box27686_7_gram1024 : Tree 12 := .close 8 0x41a771a5a475a17575a154a1a471a451
private theorem box27686_7_gram1024_checked : box27686_7_gram1024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1020_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1024_run (by decide +kernel)

def box27686_7_gram1020 : Tree 12 := .split 17 0x9541543143a7a451543143a7a451543143a7a451543143a7a451543143a750737031 1 10 (134803401766387) box27686_7_gram1021 box27686_7_gram1024
private theorem box27686_7_gram1020_checked : box27686_7_gram1020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1019_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram1020_run box27686_7_gram1020_left_eq box27686_7_gram1020_right_eq box27686_7_gram1021_checked box27686_7_gram1024_checked

private def box27686_7_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1019_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_7_gram1025_run0 : Option (Grid 12) := box27686_7_gram1025_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1025_run0_eq : (box27686_7_gram1019_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_7_gram1025_run0 := by decide +kernel

private theorem box27686_7_gram1025_run : box27686_7_gram1019_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_7_gram1025_run0 :=
  box27686_7_gram1025_run0_eq

def box27686_7_gram1025 : Tree 12 := .close 2 0xa1757531
private theorem box27686_7_gram1025_checked : box27686_7_gram1025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1019_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1025_run (by decide +kernel)

def box27686_7_gram1019 : Tree 12 := .split 17 0xa372602121303210a27321303210a351923021303210213075a1a471327187317531 3 7 (132888305317364) box27686_7_gram1020 box27686_7_gram1025
private theorem box27686_7_gram1019_checked : box27686_7_gram1019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1018_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram1019_run box27686_7_gram1019_left_eq box27686_7_gram1019_right_eq box27686_7_gram1020_checked box27686_7_gram1025_checked

private theorem box27686_7_gram1026_run : box27686_7_gram1018_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram1018_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram1018_right

private def box27686_7_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1018_right 0 0 3 7 (132888305317364) false).map Grid.toRows)
private def box27686_7_gram1026_left : Option (Grid 12) := box27686_7_gram1026_leftRows.map Grid.ofRows
private theorem box27686_7_gram1026_left_eq : splitChild? row27686Orientation.signs box27686_7_gram1018_right 0 0 3 7 (132888305317364) false = box27686_7_gram1026_left := by decide +kernel

private def box27686_7_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1018_right 0 0 3 7 (132888305317364) true).map Grid.toRows)
private def box27686_7_gram1026_right : Option (Grid 12) := box27686_7_gram1026_rightRows.map Grid.ofRows
private theorem box27686_7_gram1026_right_eq : splitChild? row27686Orientation.signs box27686_7_gram1018_right 0 0 3 7 (132888305317364) true = box27686_7_gram1026_right := by decide +kernel

private theorem box27686_7_gram1027_run : box27686_7_gram1026_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram1026_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram1026_left

private def box27686_7_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1026_left 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram1027_left : Option (Grid 12) := box27686_7_gram1027_leftRows.map Grid.ofRows
private theorem box27686_7_gram1027_left_eq : splitChild? row27686Orientation.signs box27686_7_gram1026_left 0 0 1 10 (134803401766387) false = box27686_7_gram1027_left := by decide +kernel

private def box27686_7_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1026_left 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram1027_right : Option (Grid 12) := box27686_7_gram1027_rightRows.map Grid.ofRows
private theorem box27686_7_gram1027_right_eq : splitChild? row27686Orientation.signs box27686_7_gram1026_left 0 0 1 10 (134803401766387) true = box27686_7_gram1027_right := by decide +kernel

private theorem box27686_7_gram1028_run : box27686_7_gram1027_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram1027_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram1027_left

private def box27686_7_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1027_left 0 0 1 7 (-35171649525197) false).map Grid.toRows)
private def box27686_7_gram1028_left : Option (Grid 12) := box27686_7_gram1028_leftRows.map Grid.ofRows
private theorem box27686_7_gram1028_left_eq : splitChild? row27686Orientation.signs box27686_7_gram1027_left 0 0 1 7 (-35171649525197) false = box27686_7_gram1028_left := by decide +kernel

private def box27686_7_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1027_left 0 0 1 7 (-35171649525197) true).map Grid.toRows)
private def box27686_7_gram1028_right : Option (Grid 12) := box27686_7_gram1028_rightRows.map Grid.ofRows
private theorem box27686_7_gram1028_right_eq : splitChild? row27686Orientation.signs box27686_7_gram1027_left 0 0 1 7 (-35171649525197) true = box27686_7_gram1028_right := by decide +kernel

private def box27686_7_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1028_left.bind (run row27686Orientation.signs 10 0x327092307051a941a273507375a1a471a3717031))).map Grid.toRows)
private def box27686_7_gram1029_run0 : Option (Grid 12) := box27686_7_gram1029_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1029_run0_eq : (box27686_7_gram1028_left.bind (run row27686Orientation.signs 10 0x327092307051a941a273507375a1a471a3717031)) = box27686_7_gram1029_run0 := by decide +kernel

private theorem box27686_7_gram1029_run : box27686_7_gram1028_left.bind (run row27686Orientation.signs 10 0x327092307051a941a273507375a1a471a3717031) = box27686_7_gram1029_run0 :=
  box27686_7_gram1029_run0_eq

private def box27686_7_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1029_run0 0 0 3 7 (120825418409217) false).map Grid.toRows)
private def box27686_7_gram1029_left : Option (Grid 12) := box27686_7_gram1029_leftRows.map Grid.ofRows
private theorem box27686_7_gram1029_left_eq : splitChild? row27686Orientation.signs box27686_7_gram1029_run0 0 0 3 7 (120825418409217) false = box27686_7_gram1029_left := by decide +kernel

private def box27686_7_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1029_run0 0 0 3 7 (120825418409217) true).map Grid.toRows)
private def box27686_7_gram1029_right : Option (Grid 12) := box27686_7_gram1029_rightRows.map Grid.ofRows
private theorem box27686_7_gram1029_right_eq : splitChild? row27686Orientation.signs box27686_7_gram1029_run0 0 0 3 7 (120825418409217) true = box27686_7_gram1029_right := by decide +kernel

private def box27686_7_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1029_left.bind (run row27686Orientation.signs 5 0x213032a7a37170313270))).map Grid.toRows)
private def box27686_7_gram1030_run0 : Option (Grid 12) := box27686_7_gram1030_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1030_run0_eq : (box27686_7_gram1029_left.bind (run row27686Orientation.signs 5 0x213032a7a37170313270)) = box27686_7_gram1030_run0 := by decide +kernel

private theorem box27686_7_gram1030_run : box27686_7_gram1029_left.bind (run row27686Orientation.signs 5 0x213032a7a37170313270) = box27686_7_gram1030_run0 :=
  box27686_7_gram1030_run0_eq

private def box27686_7_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1030_run0 0 0 1 10 (123059697599744) false).map Grid.toRows)
private def box27686_7_gram1030_left : Option (Grid 12) := box27686_7_gram1030_leftRows.map Grid.ofRows
private theorem box27686_7_gram1030_left_eq : splitChild? row27686Orientation.signs box27686_7_gram1030_run0 0 0 1 10 (123059697599744) false = box27686_7_gram1030_left := by decide +kernel

private def box27686_7_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1030_run0 0 0 1 10 (123059697599744) true).map Grid.toRows)
private def box27686_7_gram1030_right : Option (Grid 12) := box27686_7_gram1030_rightRows.map Grid.ofRows
private theorem box27686_7_gram1030_right_eq : splitChild? row27686Orientation.signs box27686_7_gram1030_run0 0 0 1 10 (123059697599744) true = box27686_7_gram1030_right := by decide +kernel

private def box27686_7_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1030_left.bind (run row27686Orientation.signs 32 0x98407692967292a0a271602184a08490a980a94021309753a0519541503184a0327097838073914387a1547153717051403198a0a94043a787a3a073807376a275a142a1a471a371a271a051))).map Grid.toRows)
private def box27686_7_gram1031_run0 : Option (Grid 12) := box27686_7_gram1031_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1031_run0_eq : (box27686_7_gram1030_left.bind (run row27686Orientation.signs 32 0x98407692967292a0a271602184a08490a980a94021309753a0519541503184a0327097838073914387a1547153717051403198a0a94043a787a3a073807376a275a142a1a471a371a271a051)) = box27686_7_gram1031_run0 := by decide +kernel

private def box27686_7_gram1031_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1031_run0.bind (run row27686Orientation.signs 6 0x98407692967292a0a2716021))).map Grid.toRows)
private def box27686_7_gram1031_run32 : Option (Grid 12) := box27686_7_gram1031_run32Rows.map Grid.ofRows
private theorem box27686_7_gram1031_run32_eq : (box27686_7_gram1031_run0.bind (run row27686Orientation.signs 6 0x98407692967292a0a2716021)) = box27686_7_gram1031_run32 := by decide +kernel

private theorem box27686_7_gram1031_run : box27686_7_gram1030_left.bind (run row27686Orientation.signs 38 0x98407692967292a0a271602184a08490a980a94021309753a0519541503184a0327097838073914387a1547153717051403198a0a94043a787a3a073807376a275a142a1a471a371a271a051) = box27686_7_gram1031_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98407692967292a0a271602184a08490a980a94021309753a0519541503184a0327097838073914387a1547153717051403198a0a94043a787a3a073807376a275a142a1a471a371a271a051 box27686_7_gram1031_run0_eq (box27686_7_gram1031_run32_eq)

private def box27686_7_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1031_run32 0 0 1 7 (-44074294237816) false).map Grid.toRows)
private def box27686_7_gram1031_left : Option (Grid 12) := box27686_7_gram1031_leftRows.map Grid.ofRows
private theorem box27686_7_gram1031_left_eq : splitChild? row27686Orientation.signs box27686_7_gram1031_run32 0 0 1 7 (-44074294237816) false = box27686_7_gram1031_left := by decide +kernel

private def box27686_7_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1031_run32 0 0 1 7 (-44074294237816) true).map Grid.toRows)
private def box27686_7_gram1031_right : Option (Grid 12) := box27686_7_gram1031_rightRows.map Grid.ofRows
private theorem box27686_7_gram1031_right_eq : splitChild? row27686Orientation.signs box27686_7_gram1031_run32 0 0 1 7 (-44074294237816) true = box27686_7_gram1031_right := by decide +kernel

private def box27686_7_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1031_left.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b861758193984386438043769264929672647260726352615252a152714271a051705197419231503184a092a0a9803270a9402130632086b943a742a732a7a67591749783a073807376929672607287a175a1a471a37163715371a2717051974175317031))).map Grid.toRows)
private def box27686_7_gram1032_run0 : Option (Grid 12) := box27686_7_gram1032_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1032_run0_eq : (box27686_7_gram1031_left.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b861758193984386438043769264929672647260726352615252a152714271a051705197419231503184a092a0a9803270a9402130632086b943a742a732a7a67591749783a073807376929672607287a175a1a471a37163715371a2717051974175317031)) = box27686_7_gram1032_run0 := by decide +kernel

private def box27686_7_gram1032_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1032_run0.bind (run row27686Orientation.signs 24 0x76217680618086b960a996b861758193984386438043769264929672647260726352615252a152714271a05170519741))).map Grid.toRows)
private def box27686_7_gram1032_run32 : Option (Grid 12) := box27686_7_gram1032_run32Rows.map Grid.ofRows
private theorem box27686_7_gram1032_run32_eq : (box27686_7_gram1032_run0.bind (run row27686Orientation.signs 24 0x76217680618086b960a996b861758193984386438043769264929672647260726352615252a152714271a05170519741)) = box27686_7_gram1032_run32 := by decide +kernel

private theorem box27686_7_gram1032_run : box27686_7_gram1031_left.bind (run row27686Orientation.signs 56 0x76217680618086b960a996b861758193984386438043769264929672647260726352615252a152714271a051705197419231503184a092a0a9803270a9402130632086b943a742a732a7a67591749783a073807376929672607287a175a1a471a37163715371a2717051974175317031) = box27686_7_gram1032_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x76217680618086b960a996b861758193984386438043769264929672647260726352615252a152714271a051705197419231503184a092a0a9803270a9402130632086b943a742a732a7a67591749783a073807376929672607287a175a1a471a37163715371a2717051974175317031 box27686_7_gram1032_run0_eq (box27686_7_gram1032_run32_eq)

def box27686_7_gram1032 : Tree 12 := .close 56 0x76217680618086b960a996b861758193984386438043769264929672647260726352615252a152714271a051705197419231503184a092a0a9803270a9402130632086b943a742a732a7a67591749783a073807376929672607287a175a1a471a37163715371a2717051974175317031
private theorem box27686_7_gram1032_checked : box27686_7_gram1032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1031_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1032_run (by decide +kernel)

private def box27686_7_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1031_right.bind (run row27686Orientation.signs 29 0x98b696a586a598a395a385a3a983a6539543a372635254715371a27152715231a32121306320321043a732a721a775a18571a471a3714371a271))).map Grid.toRows)
private def box27686_7_gram1033_run0 : Option (Grid 12) := box27686_7_gram1033_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1033_run0_eq : (box27686_7_gram1031_right.bind (run row27686Orientation.signs 29 0x98b696a586a598a395a385a3a983a6539543a372635254715371a27152715231a32121306320321043a732a721a775a18571a471a3714371a271)) = box27686_7_gram1033_run0 := by decide +kernel

private theorem box27686_7_gram1033_run : box27686_7_gram1031_right.bind (run row27686Orientation.signs 29 0x98b696a586a598a395a385a3a983a6539543a372635254715371a27152715231a32121306320321043a732a721a775a18571a471a3714371a271) = box27686_7_gram1033_run0 :=
  box27686_7_gram1033_run0_eq

def box27686_7_gram1033 : Tree 12 := .close 29 0x98b696a586a598a395a385a3a983a6539543a372635254715371a27152715231a32121306320321043a732a721a775a18571a471a3714371a271
private theorem box27686_7_gram1033_checked : box27686_7_gram1033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1031_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1033_run (by decide +kernel)

def box27686_7_gram1031 : Tree 12 := .split 38 0x98407692967292a0a271602184a08490a980a94021309753a0519541503184a0327097838073914387a1547153717051403198a0a94043a787a3a073807376a275a142a1a471a371a271a051 1 7 (-44074294237816) box27686_7_gram1032 box27686_7_gram1033
private theorem box27686_7_gram1031_checked : box27686_7_gram1031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1030_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram1031_run box27686_7_gram1031_left_eq box27686_7_gram1031_right_eq box27686_7_gram1032_checked box27686_7_gram1033_checked

private def box27686_7_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1030_right.bind (run row27686Orientation.signs 11 0x10a3a372321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_7_gram1034_run0 : Option (Grid 12) := box27686_7_gram1034_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1034_run0_eq : (box27686_7_gram1030_right.bind (run row27686Orientation.signs 11 0x10a3a372321021a7a2712130321032a721a7a371a271)) = box27686_7_gram1034_run0 := by decide +kernel

private theorem box27686_7_gram1034_run : box27686_7_gram1030_right.bind (run row27686Orientation.signs 11 0x10a3a372321021a7a2712130321032a721a7a371a271) = box27686_7_gram1034_run0 :=
  box27686_7_gram1034_run0_eq

def box27686_7_gram1034 : Tree 12 := .close 11 0x10a3a372321021a7a2712130321032a721a7a371a271
private theorem box27686_7_gram1034_checked : box27686_7_gram1034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1030_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1034_run (by decide +kernel)

def box27686_7_gram1030 : Tree 12 := .split 5 0x213032a7a37170313270 1 10 (123059697599744) box27686_7_gram1031 box27686_7_gram1034
private theorem box27686_7_gram1030_checked : box27686_7_gram1030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1029_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram1030_run box27686_7_gram1030_left_eq box27686_7_gram1030_right_eq box27686_7_gram1031_checked box27686_7_gram1034_checked

private def box27686_7_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1029_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a761a580739753914387a2a37282a19571a271a62184a082a021306320321043a7a0739753a3726152a2715271a05140519541543152315031849098308230213084a732a780735471a37153714371873175317031))).map Grid.toRows)
private def box27686_7_gram1035_run0 : Option (Grid 12) := box27686_7_gram1035_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1035_run0_eq : (box27686_7_gram1029_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a761a580739753914387a2a37282a19571a271a62184a082a021306320321043a7a0739753a3726152a2715271a05140519541543152315031849098308230213084a732a780735471a37153714371873175317031)) = box27686_7_gram1035_run0 := by decide +kernel

private def box27686_7_gram1035_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1035_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a761a580739753914387a2a37282a19571a271a621))).map Grid.toRows)
private def box27686_7_gram1035_run32 : Option (Grid 12) := box27686_7_gram1035_run32Rows.map Grid.ofRows
private theorem box27686_7_gram1035_run32_eq : (box27686_7_gram1035_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a761a580739753914387a2a37282a19571a271a621)) = box27686_7_gram1035_run32 := by decide +kernel

private theorem box27686_7_gram1035_run : box27686_7_gram1029_right.bind (run row27686Orientation.signs 59 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a761a580739753914387a2a37282a19571a271a62184a082a021306320321043a7a0739753a3726152a2715271a05140519541543152315031849098308230213084a732a780735471a37153714371873175317031) = box27686_7_gram1035_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a761a580739753914387a2a37282a19571a271a62184a082a021306320321043a7a0739753a3726152a2715271a05140519541543152315031849098308230213084a732a780735471a37153714371873175317031 box27686_7_gram1035_run0_eq (box27686_7_gram1035_run32_eq)

def box27686_7_gram1035 : Tree 12 := .close 59 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a761a580739753914387a2a37282a19571a271a62184a082a021306320321043a7a0739753a3726152a2715271a05140519541543152315031849098308230213084a732a780735471a37153714371873175317031
private theorem box27686_7_gram1035_checked : box27686_7_gram1035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1029_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1035_run (by decide +kernel)

def box27686_7_gram1029 : Tree 12 := .split 10 0x327092307051a941a273507375a1a471a3717031 3 7 (120825418409217) box27686_7_gram1030 box27686_7_gram1035
private theorem box27686_7_gram1029_checked : box27686_7_gram1029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1028_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram1029_run box27686_7_gram1029_left_eq box27686_7_gram1029_right_eq box27686_7_gram1030_checked box27686_7_gram1035_checked

private def box27686_7_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1028_right.bind (run row27686Orientation.signs 15 0x321032a7a3212130321021a7a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_7_gram1036_run0 : Option (Grid 12) := box27686_7_gram1036_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1036_run0_eq : (box27686_7_gram1028_right.bind (run row27686Orientation.signs 15 0x321032a7a3212130321021a7a2712130321021a7a271213032a7a273a371)) = box27686_7_gram1036_run0 := by decide +kernel

private theorem box27686_7_gram1036_run : box27686_7_gram1028_right.bind (run row27686Orientation.signs 15 0x321032a7a3212130321021a7a2712130321021a7a271213032a7a273a371) = box27686_7_gram1036_run0 :=
  box27686_7_gram1036_run0_eq

def box27686_7_gram1036 : Tree 12 := .close 15 0x321032a7a3212130321021a7a2712130321021a7a271213032a7a273a371
private theorem box27686_7_gram1036_checked : box27686_7_gram1036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1028_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1036_run (by decide +kernel)

def box27686_7_gram1028 : Tree 12 := .split 0 0x0 1 7 (-35171649525197) box27686_7_gram1029 box27686_7_gram1036
private theorem box27686_7_gram1028_checked : box27686_7_gram1028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1027_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram1028_run box27686_7_gram1028_left_eq box27686_7_gram1028_right_eq box27686_7_gram1029_checked box27686_7_gram1036_checked

private def box27686_7_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1027_right.bind (run row27686Orientation.signs 18 0x2130321032a7a3515341213043a7a372a271321021303210213032a7a27354a1a471a351))).map Grid.toRows)
private def box27686_7_gram1037_run0 : Option (Grid 12) := box27686_7_gram1037_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1037_run0_eq : (box27686_7_gram1027_right.bind (run row27686Orientation.signs 18 0x2130321032a7a3515341213043a7a372a271321021303210213032a7a27354a1a471a351)) = box27686_7_gram1037_run0 := by decide +kernel

private theorem box27686_7_gram1037_run : box27686_7_gram1027_right.bind (run row27686Orientation.signs 18 0x2130321032a7a3515341213043a7a372a271321021303210213032a7a27354a1a471a351) = box27686_7_gram1037_run0 :=
  box27686_7_gram1037_run0_eq

private def box27686_7_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1037_run0 0 0 1 7 (-35171649525197) false).map Grid.toRows)
private def box27686_7_gram1037_left : Option (Grid 12) := box27686_7_gram1037_leftRows.map Grid.ofRows
private theorem box27686_7_gram1037_left_eq : splitChild? row27686Orientation.signs box27686_7_gram1037_run0 0 0 1 7 (-35171649525197) false = box27686_7_gram1037_left := by decide +kernel

private def box27686_7_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1037_run0 0 0 1 7 (-35171649525197) true).map Grid.toRows)
private def box27686_7_gram1037_right : Option (Grid 12) := box27686_7_gram1037_rightRows.map Grid.ofRows
private theorem box27686_7_gram1037_right_eq : splitChild? row27686Orientation.signs box27686_7_gram1037_run0 0 0 1 7 (-35171649525197) true = box27686_7_gram1037_right := by decide +kernel

private def box27686_7_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1037_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210))).map Grid.toRows)
private def box27686_7_gram1038_run0 : Option (Grid 12) := box27686_7_gram1038_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1038_run0_eq : (box27686_7_gram1037_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210)) = box27686_7_gram1038_run0 := by decide +kernel

private theorem box27686_7_gram1038_run : box27686_7_gram1037_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210) = box27686_7_gram1038_run0 :=
  box27686_7_gram1038_run0_eq

def box27686_7_gram1038 : Tree 12 := .close 7 0x312032a721a7a371a27121303210
private theorem box27686_7_gram1038_checked : box27686_7_gram1038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1037_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1038_run (by decide +kernel)

private def box27686_7_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1037_right.bind (run row27686Orientation.signs 4 0x321032a721a7a371))).map Grid.toRows)
private def box27686_7_gram1039_run0 : Option (Grid 12) := box27686_7_gram1039_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1039_run0_eq : (box27686_7_gram1037_right.bind (run row27686Orientation.signs 4 0x321032a721a7a371)) = box27686_7_gram1039_run0 := by decide +kernel

private theorem box27686_7_gram1039_run : box27686_7_gram1037_right.bind (run row27686Orientation.signs 4 0x321032a721a7a371) = box27686_7_gram1039_run0 :=
  box27686_7_gram1039_run0_eq

def box27686_7_gram1039 : Tree 12 := .close 4 0x321032a721a7a371
private theorem box27686_7_gram1039_checked : box27686_7_gram1039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1037_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1039_run (by decide +kernel)

def box27686_7_gram1037 : Tree 12 := .split 18 0x2130321032a7a3515341213043a7a372a271321021303210213032a7a27354a1a471a351 1 7 (-35171649525197) box27686_7_gram1038 box27686_7_gram1039
private theorem box27686_7_gram1037_checked : box27686_7_gram1037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1027_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram1037_run box27686_7_gram1037_left_eq box27686_7_gram1037_right_eq box27686_7_gram1038_checked box27686_7_gram1039_checked

def box27686_7_gram1027 : Tree 12 := .split 0 0x0 1 10 (134803401766387) box27686_7_gram1028 box27686_7_gram1037
private theorem box27686_7_gram1027_checked : box27686_7_gram1027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1026_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram1027_run box27686_7_gram1027_left_eq box27686_7_gram1027_right_eq box27686_7_gram1028_checked box27686_7_gram1037_checked

private def box27686_7_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1026_right.bind (run row27686Orientation.signs 32 0x43a732a782a3a3212130321032a7a3212130321032a75043a372a27154314031a3212130321043a732a7a372a2718271a451a3212130321032a75431a3212130321043a732a7a271a3212130321032a7a3212130321032a7a32121303210a27121303210a27321303210213032a7a9748273a371327197318731))).map Grid.toRows)
private def box27686_7_gram1040_run0 : Option (Grid 12) := box27686_7_gram1040_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1040_run0_eq : (box27686_7_gram1026_right.bind (run row27686Orientation.signs 32 0x43a732a782a3a3212130321032a7a3212130321032a75043a372a27154314031a3212130321043a732a7a372a2718271a451a3212130321032a75431a3212130321043a732a7a271a3212130321032a7a3212130321032a7a32121303210a27121303210a27321303210213032a7a9748273a371327197318731)) = box27686_7_gram1040_run0 := by decide +kernel

private def box27686_7_gram1040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1040_run0.bind (run row27686Orientation.signs 29 0x43a732a782a3a3212130321032a7a3212130321032a75043a372a27154314031a3212130321043a732a7a372a2718271a451a3212130321032a7))).map Grid.toRows)
private def box27686_7_gram1040_run32 : Option (Grid 12) := box27686_7_gram1040_run32Rows.map Grid.ofRows
private theorem box27686_7_gram1040_run32_eq : (box27686_7_gram1040_run0.bind (run row27686Orientation.signs 29 0x43a732a782a3a3212130321032a7a3212130321032a75043a372a27154314031a3212130321043a732a7a372a2718271a451a3212130321032a7)) = box27686_7_gram1040_run32 := by decide +kernel

private theorem box27686_7_gram1040_run : box27686_7_gram1026_right.bind (run row27686Orientation.signs 61 0x43a732a782a3a3212130321032a7a3212130321032a75043a372a27154314031a3212130321043a732a7a372a2718271a451a3212130321032a75431a3212130321043a732a7a271a3212130321032a7a3212130321032a7a32121303210a27121303210a27321303210213032a7a9748273a371327197318731) = box27686_7_gram1040_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x43a732a782a3a3212130321032a7a3212130321032a75043a372a27154314031a3212130321043a732a7a372a2718271a451a3212130321032a75431a3212130321043a732a7a271a3212130321032a7a3212130321032a7a32121303210a27121303210a27321303210213032a7a9748273a371327197318731 box27686_7_gram1040_run0_eq (box27686_7_gram1040_run32_eq)

private def box27686_7_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1040_run32 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram1040_left : Option (Grid 12) := box27686_7_gram1040_leftRows.map Grid.ofRows
private theorem box27686_7_gram1040_left_eq : splitChild? row27686Orientation.signs box27686_7_gram1040_run32 0 0 1 10 (134803401766387) false = box27686_7_gram1040_left := by decide +kernel

private def box27686_7_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1040_run32 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram1040_right : Option (Grid 12) := box27686_7_gram1040_rightRows.map Grid.ofRows
private theorem box27686_7_gram1040_right_eq : splitChild? row27686Orientation.signs box27686_7_gram1040_run32 0 0 1 10 (134803401766387) true = box27686_7_gram1040_right := by decide +kernel

private def box27686_7_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1040_left.bind (run row27686Orientation.signs 32 0x86218230213086b996b832a798b661a5967582a39753a372a27195415431a62186217621a321532198a0a94082302130321043a732a782a38073914387a270a2a3726152a032703275a154a182a152a1a271a451a051543152314031a321a0214390823021303210))).map Grid.toRows)
private def box27686_7_gram1041_run0 : Option (Grid 12) := box27686_7_gram1041_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1041_run0_eq : (box27686_7_gram1040_left.bind (run row27686Orientation.signs 32 0x86218230213086b996b832a798b661a5967582a39753a372a27195415431a62186217621a321532198a0a94082302130321043a732a782a38073914387a270a2a3726152a032703275a154a182a152a1a271a451a051543152314031a321a0214390823021303210)) = box27686_7_gram1041_run0 := by decide +kernel

private def box27686_7_gram1041_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1041_run0.bind (run row27686Orientation.signs 20 0x86218230213086b996b832a798b661a5967582a39753a372a27195415431a62186217621a3215321))).map Grid.toRows)
private def box27686_7_gram1041_run32 : Option (Grid 12) := box27686_7_gram1041_run32Rows.map Grid.ofRows
private theorem box27686_7_gram1041_run32_eq : (box27686_7_gram1041_run0.bind (run row27686Orientation.signs 20 0x86218230213086b996b832a798b661a5967582a39753a372a27195415431a62186217621a3215321)) = box27686_7_gram1041_run32 := by decide +kernel

private theorem box27686_7_gram1041_run : box27686_7_gram1040_left.bind (run row27686Orientation.signs 52 0x86218230213086b996b832a798b661a5967582a39753a372a27195415431a62186217621a321532198a0a94082302130321043a732a782a38073914387a270a2a3726152a032703275a154a182a152a1a271a451a051543152314031a321a0214390823021303210) = box27686_7_gram1041_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x86218230213086b996b832a798b661a5967582a39753a372a27195415431a62186217621a321532198a0a94082302130321043a732a782a38073914387a270a2a3726152a032703275a154a182a152a1a271a451a051543152314031a321a0214390823021303210 box27686_7_gram1041_run0_eq (box27686_7_gram1041_run32_eq)

def box27686_7_gram1041 : Tree 12 := .close 52 0x86218230213086b996b832a798b661a5967582a39753a372a27195415431a62186217621a321532198a0a94082302130321043a732a782a38073914387a270a2a3726152a032703275a154a182a152a1a271a451a051543152314031a321a0214390823021303210
private theorem box27686_7_gram1041_checked : box27686_7_gram1041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1040_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1041_run (by decide +kernel)

private def box27686_7_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1040_right.bind (run row27686Orientation.signs 5 0x321032a721a7a271a321))).map Grid.toRows)
private def box27686_7_gram1042_run0 : Option (Grid 12) := box27686_7_gram1042_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1042_run0_eq : (box27686_7_gram1040_right.bind (run row27686Orientation.signs 5 0x321032a721a7a271a321)) = box27686_7_gram1042_run0 := by decide +kernel

private theorem box27686_7_gram1042_run : box27686_7_gram1040_right.bind (run row27686Orientation.signs 5 0x321032a721a7a271a321) = box27686_7_gram1042_run0 :=
  box27686_7_gram1042_run0_eq

def box27686_7_gram1042 : Tree 12 := .close 5 0x321032a721a7a271a321
private theorem box27686_7_gram1042_checked : box27686_7_gram1042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1040_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1042_run (by decide +kernel)

def box27686_7_gram1040 : Tree 12 := .split 61 0x43a732a782a3a3212130321032a7a3212130321032a75043a372a27154314031a3212130321043a732a7a372a2718271a451a3212130321032a75431a3212130321043a732a7a271a3212130321032a7a3212130321032a7a32121303210a27121303210a27321303210213032a7a9748273a371327197318731 1 10 (134803401766387) box27686_7_gram1041 box27686_7_gram1042
private theorem box27686_7_gram1040_checked : box27686_7_gram1040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1026_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram1040_run box27686_7_gram1040_left_eq box27686_7_gram1040_right_eq box27686_7_gram1041_checked box27686_7_gram1042_checked

def box27686_7_gram1026 : Tree 12 := .split 0 0x0 3 7 (132888305317364) box27686_7_gram1027 box27686_7_gram1040
private theorem box27686_7_gram1026_checked : box27686_7_gram1026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1018_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram1026_run box27686_7_gram1026_left_eq box27686_7_gram1026_right_eq box27686_7_gram1027_checked box27686_7_gram1040_checked

def box27686_7_gram1018 : Tree 12 := .split 0 0x0 1 7 (-52976938950434) box27686_7_gram1019 box27686_7_gram1026
private theorem box27686_7_gram1018_checked : box27686_7_gram1018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1017_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram1018_run box27686_7_gram1018_left_eq box27686_7_gram1018_right_eq box27686_7_gram1019_checked box27686_7_gram1026_checked

private def box27686_7_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1017_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_7_gram1043_run0 : Option (Grid 12) := box27686_7_gram1043_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1043_run0_eq : (box27686_7_gram1017_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_7_gram1043_run0 := by decide +kernel

private theorem box27686_7_gram1043_run : box27686_7_gram1017_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_7_gram1043_run0 :=
  box27686_7_gram1043_run0_eq

def box27686_7_gram1043 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_7_gram1043_checked : box27686_7_gram1043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1017_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1043_run (by decide +kernel)

def box27686_7_gram1017 : Tree 12 := .split 0 0x0 1 10 (158290810099673) box27686_7_gram1018 box27686_7_gram1043
private theorem box27686_7_gram1017_checked : box27686_7_gram1017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1016_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram1017_run box27686_7_gram1017_left_eq box27686_7_gram1017_right_eq box27686_7_gram1018_checked box27686_7_gram1043_checked

private def box27686_7_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram1016_right.bind (run row27686Orientation.signs 6 0x71a5a1757193917397317531))).map Grid.toRows)
private def box27686_7_gram1044_run0 : Option (Grid 12) := box27686_7_gram1044_run0Rows.map Grid.ofRows
private theorem box27686_7_gram1044_run0_eq : (box27686_7_gram1016_right.bind (run row27686Orientation.signs 6 0x71a5a1757193917397317531)) = box27686_7_gram1044_run0 := by decide +kernel

private theorem box27686_7_gram1044_run : box27686_7_gram1016_right.bind (run row27686Orientation.signs 6 0x71a5a1757193917397317531) = box27686_7_gram1044_run0 :=
  box27686_7_gram1044_run0_eq

def box27686_7_gram1044 : Tree 12 := .close 6 0x71a5a1757193917397317531
private theorem box27686_7_gram1044_checked : box27686_7_gram1044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1016_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram1044_run (by decide +kernel)

def box27686_7_gram1016 : Tree 12 := .split 0 0x0 3 7 (157014079133658) box27686_7_gram1017 box27686_7_gram1044
private theorem box27686_7_gram1016_checked : box27686_7_gram1016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram1014_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram1016_run box27686_7_gram1016_left_eq box27686_7_gram1016_right_eq box27686_7_gram1017_checked box27686_7_gram1044_checked

def box27686_7_gram1014 : Tree 12 := .split 1 0x61a5 1 7 (-88587517800908) box27686_7_gram1015 box27686_7_gram1016
theorem box27686_7_gram1014_checked : box27686_7_gram1014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram958_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram1014_run box27686_7_gram1014_left_eq box27686_7_gram1014_right_eq box27686_7_gram1015_checked box27686_7_gram1016_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
