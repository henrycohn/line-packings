module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_0_gram816_run : box17503_0_gram815_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram815_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram815_left

private def box17503_0_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram815_left 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram816_left : Option (Grid 11) := box17503_0_gram816_leftRows.map Grid.ofRows
private theorem box17503_0_gram816_left_eq : splitChild? row17503Orientation.signs box17503_0_gram815_left 0 0 1 8 (169508286910362) false = box17503_0_gram816_left := by decide +kernel

private def box17503_0_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram815_left 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram816_right : Option (Grid 11) := box17503_0_gram816_rightRows.map Grid.ofRows
private theorem box17503_0_gram816_right_eq : splitChild? row17503Orientation.signs box17503_0_gram815_left 0 0 1 8 (169508286910362) true = box17503_0_gram816_right := by decide +kernel

private def box17503_0_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram816_left.bind (run row17503Orientation.signs 5 0x938184a554a151a88031))).map Grid.toRows)
private def box17503_0_gram817_run0 : Option (Grid 11) := box17503_0_gram817_run0Rows.map Grid.ofRows
private theorem box17503_0_gram817_run0_eq : (box17503_0_gram816_left.bind (run row17503Orientation.signs 5 0x938184a554a151a88031)) = box17503_0_gram817_run0 := by decide +kernel

private theorem box17503_0_gram817_run : box17503_0_gram816_left.bind (run row17503Orientation.signs 5 0x938184a554a151a88031) = box17503_0_gram817_run0 :=
  box17503_0_gram817_run0_eq

private def box17503_0_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram817_run0 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram817_left : Option (Grid 11) := box17503_0_gram817_leftRows.map Grid.ofRows
private theorem box17503_0_gram817_left_eq : splitChild? row17503Orientation.signs box17503_0_gram817_run0 0 0 1 10 (155628454705762) false = box17503_0_gram817_left := by decide +kernel

private def box17503_0_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram817_run0 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram817_right : Option (Grid 11) := box17503_0_gram817_rightRows.map Grid.ofRows
private theorem box17503_0_gram817_right_eq : splitChild? row17503Orientation.signs box17503_0_gram817_run0 0 0 1 10 (155628454705762) true = box17503_0_gram817_right := by decide +kernel

private def box17503_0_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram817_left.bind (run row17503Orientation.signs 8 0x93a8a94182a0a285918382a093a8a285a94182a0a285918382a050a193814381a25151a8918484a140a1a381a081a371))).map Grid.toRows)
private def box17503_0_gram818_run0 : Option (Grid 11) := box17503_0_gram818_run0Rows.map Grid.ofRows
private theorem box17503_0_gram818_run0_eq : (box17503_0_gram817_left.bind (run row17503Orientation.signs 8 0x93a8a94182a0a285918382a093a8a285a94182a0a285918382a050a193814381a25151a8918484a140a1a381a081a371)) = box17503_0_gram818_run0 := by decide +kernel

private def box17503_0_gram818_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram818_run0.bind (run row17503Orientation.signs 8 0x93a8a94182a0a285918382a093a8a285a94182a0a285918382a050a193814381))).map Grid.toRows)
private def box17503_0_gram818_run8 : Option (Grid 11) := box17503_0_gram818_run8Rows.map Grid.ofRows
private theorem box17503_0_gram818_run8_eq : (box17503_0_gram818_run0.bind (run row17503Orientation.signs 8 0x93a8a94182a0a285918382a093a8a285a94182a0a285918382a050a193814381)) = box17503_0_gram818_run8 := by decide +kernel

private def box17503_0_gram818_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram818_run8.bind (run row17503Orientation.signs 8 0x93a8a94182a0a285918382a093a8a285))).map Grid.toRows)
private def box17503_0_gram818_run16 : Option (Grid 11) := box17503_0_gram818_run16Rows.map Grid.ofRows
private theorem box17503_0_gram818_run16_eq : (box17503_0_gram818_run8.bind (run row17503Orientation.signs 8 0x93a8a94182a0a285918382a093a8a285)) = box17503_0_gram818_run16 := by decide +kernel

private theorem box17503_0_gram818_run : box17503_0_gram817_left.bind (run row17503Orientation.signs 24 0x93a8a94182a0a285918382a093a8a285a94182a0a285918382a050a193814381a25151a8918484a140a1a381a081a371) = box17503_0_gram818_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x93a8a94182a0a285918382a093a8a285a94182a0a285918382a050a193814381a25151a8918484a140a1a381a081a371 box17503_0_gram818_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x93a8a94182a0a285918382a093a8a285a94182a0a285918382a050a193814381 box17503_0_gram818_run8_eq (box17503_0_gram818_run16_eq))

private def box17503_0_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram818_run16 0 0 8 10 (-25564640403813) false).map Grid.toRows)
private def box17503_0_gram818_left : Option (Grid 11) := box17503_0_gram818_leftRows.map Grid.ofRows
private theorem box17503_0_gram818_left_eq : splitChild? row17503Orientation.signs box17503_0_gram818_run16 0 0 8 10 (-25564640403813) false = box17503_0_gram818_left := by decide +kernel

private def box17503_0_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram818_run16 0 0 8 10 (-25564640403813) true).map Grid.toRows)
private def box17503_0_gram818_right : Option (Grid 11) := box17503_0_gram818_rightRows.map Grid.ofRows
private theorem box17503_0_gram818_right_eq : splitChild? row17503Orientation.signs box17503_0_gram818_run16 0 0 8 10 (-25564640403813) true = box17503_0_gram818_right := by decide +kernel

private def box17503_0_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram818_left.bind (run row17503Orientation.signs 8 0x80949052903192a89285954354a1a94153a850a8a2859183))).map Grid.toRows)
private def box17503_0_gram819_run0 : Option (Grid 11) := box17503_0_gram819_run0Rows.map Grid.ofRows
private theorem box17503_0_gram819_run0_eq : (box17503_0_gram818_left.bind (run row17503Orientation.signs 8 0x80949052903192a89285954354a1a94153a850a8a2859183)) = box17503_0_gram819_run0 := by decide +kernel

private def box17503_0_gram819_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram819_run0.bind (run row17503Orientation.signs 4 0x80949052903192a8))).map Grid.toRows)
private def box17503_0_gram819_run8 : Option (Grid 11) := box17503_0_gram819_run8Rows.map Grid.ofRows
private theorem box17503_0_gram819_run8_eq : (box17503_0_gram819_run0.bind (run row17503Orientation.signs 4 0x80949052903192a8)) = box17503_0_gram819_run8 := by decide +kernel

private theorem box17503_0_gram819_run : box17503_0_gram818_left.bind (run row17503Orientation.signs 12 0x80949052903192a89285954354a1a94153a850a8a2859183) = box17503_0_gram819_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x80949052903192a89285954354a1a94153a850a8a2859183 box17503_0_gram819_run0_eq (box17503_0_gram819_run8_eq)

def box17503_0_gram819 : Tree 11 := .close 12 0x80949052903192a89285954354a1a94153a850a8a2859183
private theorem box17503_0_gram819_checked : box17503_0_gram819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram818_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram819_run (by decide +kernel)

private def box17503_0_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram818_right.bind (run row17503Orientation.signs 8 0x9052903193a892a850a8928591a49543a98254a150a1a941923182a021a093a853a851a8a285918484a1a08182a0))).map Grid.toRows)
private def box17503_0_gram820_run0 : Option (Grid 11) := box17503_0_gram820_run0Rows.map Grid.ofRows
private theorem box17503_0_gram820_run0_eq : (box17503_0_gram818_right.bind (run row17503Orientation.signs 8 0x9052903193a892a850a8928591a49543a98254a150a1a941923182a021a093a853a851a8a285918484a1a08182a0)) = box17503_0_gram820_run0 := by decide +kernel

private def box17503_0_gram820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram820_run0.bind (run row17503Orientation.signs 8 0x9052903193a892a850a8928591a49543a98254a150a1a941923182a021a0))).map Grid.toRows)
private def box17503_0_gram820_run8 : Option (Grid 11) := box17503_0_gram820_run8Rows.map Grid.ofRows
private theorem box17503_0_gram820_run8_eq : (box17503_0_gram820_run0.bind (run row17503Orientation.signs 8 0x9052903193a892a850a8928591a49543a98254a150a1a941923182a021a0)) = box17503_0_gram820_run8 := by decide +kernel

private def box17503_0_gram820_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram820_run8.bind (run row17503Orientation.signs 7 0x9052903193a892a850a8928591a4))).map Grid.toRows)
private def box17503_0_gram820_run16 : Option (Grid 11) := box17503_0_gram820_run16Rows.map Grid.ofRows
private theorem box17503_0_gram820_run16_eq : (box17503_0_gram820_run8.bind (run row17503Orientation.signs 7 0x9052903193a892a850a8928591a4)) = box17503_0_gram820_run16 := by decide +kernel

private theorem box17503_0_gram820_run : box17503_0_gram818_right.bind (run row17503Orientation.signs 23 0x9052903193a892a850a8928591a49543a98254a150a1a941923182a021a093a853a851a8a285918484a1a08182a0) = box17503_0_gram820_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9052903193a892a850a8928591a49543a98254a150a1a941923182a021a093a853a851a8a285918484a1a08182a0 box17503_0_gram820_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9052903193a892a850a8928591a49543a98254a150a1a941923182a021a0 box17503_0_gram820_run8_eq (box17503_0_gram820_run16_eq))

def box17503_0_gram820 : Tree 11 := .close 23 0x9052903193a892a850a8928591a49543a98254a150a1a941923182a021a093a853a851a8a285918484a1a08182a0
private theorem box17503_0_gram820_checked : box17503_0_gram820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram818_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram820_run (by decide +kernel)

def box17503_0_gram818 : Tree 11 := .split 24 0x93a8a94182a0a285918382a093a8a285a94182a0a285918382a050a193814381a25151a8918484a140a1a381a081a371 8 10 (-25564640403813) box17503_0_gram819 box17503_0_gram820
private theorem box17503_0_gram818_checked : box17503_0_gram818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram817_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram818_run box17503_0_gram818_left_eq box17503_0_gram818_right_eq box17503_0_gram819_checked box17503_0_gram820_checked

private def box17503_0_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram817_right.bind (run row17503Orientation.signs 7 0x9183918484a1a081a371a0419031))).map Grid.toRows)
private def box17503_0_gram821_run0 : Option (Grid 11) := box17503_0_gram821_run0Rows.map Grid.ofRows
private theorem box17503_0_gram821_run0_eq : (box17503_0_gram817_right.bind (run row17503Orientation.signs 7 0x9183918484a1a081a371a0419031)) = box17503_0_gram821_run0 := by decide +kernel

private theorem box17503_0_gram821_run : box17503_0_gram817_right.bind (run row17503Orientation.signs 7 0x9183918484a1a081a371a0419031) = box17503_0_gram821_run0 :=
  box17503_0_gram821_run0_eq

private def box17503_0_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram821_run0 0 0 8 10 (-25564640403813) false).map Grid.toRows)
private def box17503_0_gram821_left : Option (Grid 11) := box17503_0_gram821_leftRows.map Grid.ofRows
private theorem box17503_0_gram821_left_eq : splitChild? row17503Orientation.signs box17503_0_gram821_run0 0 0 8 10 (-25564640403813) false = box17503_0_gram821_left := by decide +kernel

private def box17503_0_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram821_run0 0 0 8 10 (-25564640403813) true).map Grid.toRows)
private def box17503_0_gram821_right : Option (Grid 11) := box17503_0_gram821_rightRows.map Grid.ofRows
private theorem box17503_0_gram821_right_eq : splitChild? row17503Orientation.signs box17503_0_gram821_run0 0 0 8 10 (-25564640403813) true = box17503_0_gram821_right := by decide +kernel

private def box17503_0_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram821_left.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94182a054a1a25153a851a8))).map Grid.toRows)
private def box17503_0_gram822_run0 : Option (Grid 11) := box17503_0_gram822_run0Rows.map Grid.ofRows
private theorem box17503_0_gram822_run0_eq : (box17503_0_gram821_left.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94182a054a1a25153a851a8)) = box17503_0_gram822_run0 := by decide +kernel

private def box17503_0_gram822_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram822_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_0_gram822_run8 : Option (Grid 11) := box17503_0_gram822_run8Rows.map Grid.ofRows
private theorem box17503_0_gram822_run8_eq : (box17503_0_gram822_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_0_gram822_run8 := by decide +kernel

private theorem box17503_0_gram822_run : box17503_0_gram821_left.bind (run row17503Orientation.signs 10 0xa28582a093a8a285a94182a054a1a25153a851a8) = box17503_0_gram822_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a093a8a285a94182a054a1a25153a851a8 box17503_0_gram822_run0_eq (box17503_0_gram822_run8_eq)

private def box17503_0_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram822_run8 0 0 1 8 (156938630867369) false).map Grid.toRows)
private def box17503_0_gram822_left : Option (Grid 11) := box17503_0_gram822_leftRows.map Grid.ofRows
private theorem box17503_0_gram822_left_eq : splitChild? row17503Orientation.signs box17503_0_gram822_run8 0 0 1 8 (156938630867369) false = box17503_0_gram822_left := by decide +kernel

private def box17503_0_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram822_run8 0 0 1 8 (156938630867369) true).map Grid.toRows)
private def box17503_0_gram822_right : Option (Grid 11) := box17503_0_gram822_rightRows.map Grid.ofRows
private theorem box17503_0_gram822_right_eq : splitChild? row17503Orientation.signs box17503_0_gram822_run8 0 0 1 8 (156938630867369) true = box17503_0_gram822_right := by decide +kernel

private def box17503_0_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram822_left.bind (run row17503Orientation.signs 8 0x905292a890a850a89285a9439543a3814381a0818031))).map Grid.toRows)
private def box17503_0_gram823_run0 : Option (Grid 11) := box17503_0_gram823_run0Rows.map Grid.ofRows
private theorem box17503_0_gram823_run0_eq : (box17503_0_gram822_left.bind (run row17503Orientation.signs 8 0x905292a890a850a89285a9439543a3814381a0818031)) = box17503_0_gram823_run0 := by decide +kernel

private def box17503_0_gram823_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram823_run0.bind (run row17503Orientation.signs 3 0x905292a890a8))).map Grid.toRows)
private def box17503_0_gram823_run8 : Option (Grid 11) := box17503_0_gram823_run8Rows.map Grid.ofRows
private theorem box17503_0_gram823_run8_eq : (box17503_0_gram823_run0.bind (run row17503Orientation.signs 3 0x905292a890a8)) = box17503_0_gram823_run8 := by decide +kernel

private theorem box17503_0_gram823_run : box17503_0_gram822_left.bind (run row17503Orientation.signs 11 0x905292a890a850a89285a9439543a3814381a0818031) = box17503_0_gram823_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x905292a890a850a89285a9439543a3814381a0818031 box17503_0_gram823_run0_eq (box17503_0_gram823_run8_eq)

def box17503_0_gram823 : Tree 11 := .close 11 0x905292a890a850a89285a9439543a3814381a0818031
private theorem box17503_0_gram823_checked : box17503_0_gram823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram822_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram823_run (by decide +kernel)

private def box17503_0_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram822_right.bind (run row17503Orientation.signs 8 0x905292a1a251213032a993a851a890a850a8a98591849183a943954384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_0_gram824_run0 : Option (Grid 11) := box17503_0_gram824_run0Rows.map Grid.ofRows
private theorem box17503_0_gram824_run0_eq : (box17503_0_gram822_right.bind (run row17503Orientation.signs 8 0x905292a1a251213032a993a851a890a850a8a98591849183a943954384a150a1a3814381a0818031)) = box17503_0_gram824_run0 := by decide +kernel

private def box17503_0_gram824_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram824_run0.bind (run row17503Orientation.signs 8 0x905292a1a251213032a993a851a890a850a8a98591849183))).map Grid.toRows)
private def box17503_0_gram824_run8 : Option (Grid 11) := box17503_0_gram824_run8Rows.map Grid.ofRows
private theorem box17503_0_gram824_run8_eq : (box17503_0_gram824_run0.bind (run row17503Orientation.signs 8 0x905292a1a251213032a993a851a890a850a8a98591849183)) = box17503_0_gram824_run8 := by decide +kernel

private def box17503_0_gram824_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram824_run8.bind (run row17503Orientation.signs 4 0x905292a1a2512130))).map Grid.toRows)
private def box17503_0_gram824_run16 : Option (Grid 11) := box17503_0_gram824_run16Rows.map Grid.ofRows
private theorem box17503_0_gram824_run16_eq : (box17503_0_gram824_run8.bind (run row17503Orientation.signs 4 0x905292a1a2512130)) = box17503_0_gram824_run16 := by decide +kernel

private theorem box17503_0_gram824_run : box17503_0_gram822_right.bind (run row17503Orientation.signs 20 0x905292a1a251213032a993a851a890a850a8a98591849183a943954384a150a1a3814381a0818031) = box17503_0_gram824_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x905292a1a251213032a993a851a890a850a8a98591849183a943954384a150a1a3814381a0818031 box17503_0_gram824_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x905292a1a251213032a993a851a890a850a8a98591849183 box17503_0_gram824_run8_eq (box17503_0_gram824_run16_eq))

def box17503_0_gram824 : Tree 11 := .close 20 0x905292a1a251213032a993a851a890a850a8a98591849183a943954384a150a1a3814381a0818031
private theorem box17503_0_gram824_checked : box17503_0_gram824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram822_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram824_run (by decide +kernel)

def box17503_0_gram822 : Tree 11 := .split 10 0xa28582a093a8a285a94182a054a1a25153a851a8 1 8 (156938630867369) box17503_0_gram823 box17503_0_gram824
private theorem box17503_0_gram822_checked : box17503_0_gram822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram821_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram822_run box17503_0_gram822_left_eq box17503_0_gram822_right_eq box17503_0_gram823_checked box17503_0_gram824_checked

private def box17503_0_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram821_right.bind (run row17503Orientation.signs 8 0x93a892a84298a94182a042a092a832a8a28592859183a94182a093a8a2859183a94182a093a89183954354a14381a251a94193a853a851a8918484a140a1a381a081a941))).map Grid.toRows)
private def box17503_0_gram825_run0 : Option (Grid 11) := box17503_0_gram825_run0Rows.map Grid.ofRows
private theorem box17503_0_gram825_run0_eq : (box17503_0_gram821_right.bind (run row17503Orientation.signs 8 0x93a892a84298a94182a042a092a832a8a28592859183a94182a093a8a2859183a94182a093a89183954354a14381a251a94193a853a851a8918484a140a1a381a081a941)) = box17503_0_gram825_run0 := by decide +kernel

private def box17503_0_gram825_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram825_run0.bind (run row17503Orientation.signs 8 0x93a892a84298a94182a042a092a832a8a28592859183a94182a093a8a2859183a94182a093a89183954354a14381a251a94193a8))).map Grid.toRows)
private def box17503_0_gram825_run8 : Option (Grid 11) := box17503_0_gram825_run8Rows.map Grid.ofRows
private theorem box17503_0_gram825_run8_eq : (box17503_0_gram825_run0.bind (run row17503Orientation.signs 8 0x93a892a84298a94182a042a092a832a8a28592859183a94182a093a8a2859183a94182a093a89183954354a14381a251a94193a8)) = box17503_0_gram825_run8 := by decide +kernel

private def box17503_0_gram825_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram825_run8.bind (run row17503Orientation.signs 8 0x93a892a84298a94182a042a092a832a8a28592859183a94182a093a8a2859183a94182a0))).map Grid.toRows)
private def box17503_0_gram825_run16 : Option (Grid 11) := box17503_0_gram825_run16Rows.map Grid.ofRows
private theorem box17503_0_gram825_run16_eq : (box17503_0_gram825_run8.bind (run row17503Orientation.signs 8 0x93a892a84298a94182a042a092a832a8a28592859183a94182a093a8a2859183a94182a0)) = box17503_0_gram825_run16 := by decide +kernel

private def box17503_0_gram825_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram825_run16.bind (run row17503Orientation.signs 8 0x93a892a84298a94182a042a092a832a8a2859285))).map Grid.toRows)
private def box17503_0_gram825_run24 : Option (Grid 11) := box17503_0_gram825_run24Rows.map Grid.ofRows
private theorem box17503_0_gram825_run24_eq : (box17503_0_gram825_run16.bind (run row17503Orientation.signs 8 0x93a892a84298a94182a042a092a832a8a2859285)) = box17503_0_gram825_run24 := by decide +kernel

private def box17503_0_gram825_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram825_run24.bind (run row17503Orientation.signs 2 0x93a892a8))).map Grid.toRows)
private def box17503_0_gram825_run32 : Option (Grid 11) := box17503_0_gram825_run32Rows.map Grid.ofRows
private theorem box17503_0_gram825_run32_eq : (box17503_0_gram825_run24.bind (run row17503Orientation.signs 2 0x93a892a8)) = box17503_0_gram825_run32 := by decide +kernel

private theorem box17503_0_gram825_run : box17503_0_gram821_right.bind (run row17503Orientation.signs 34 0x93a892a84298a94182a042a092a832a8a28592859183a94182a093a8a2859183a94182a093a89183954354a14381a251a94193a853a851a8918484a140a1a381a081a941) = box17503_0_gram825_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x93a892a84298a94182a042a092a832a8a28592859183a94182a093a8a2859183a94182a093a89183954354a14381a251a94193a853a851a8918484a140a1a381a081a941 box17503_0_gram825_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x93a892a84298a94182a042a092a832a8a28592859183a94182a093a8a2859183a94182a093a89183954354a14381a251a94193a8 box17503_0_gram825_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x93a892a84298a94182a042a092a832a8a28592859183a94182a093a8a2859183a94182a0 box17503_0_gram825_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x93a892a84298a94182a042a092a832a8a2859285 box17503_0_gram825_run24_eq (box17503_0_gram825_run32_eq))))

private def box17503_0_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram825_run32 0 0 1 8 (156938630867369) false).map Grid.toRows)
private def box17503_0_gram825_left : Option (Grid 11) := box17503_0_gram825_leftRows.map Grid.ofRows
private theorem box17503_0_gram825_left_eq : splitChild? row17503Orientation.signs box17503_0_gram825_run32 0 0 1 8 (156938630867369) false = box17503_0_gram825_left := by decide +kernel

private def box17503_0_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram825_run32 0 0 1 8 (156938630867369) true).map Grid.toRows)
private def box17503_0_gram825_right : Option (Grid 11) := box17503_0_gram825_rightRows.map Grid.ofRows
private theorem box17503_0_gram825_right_eq : splitChild? row17503Orientation.signs box17503_0_gram825_run32 0 0 1 8 (156938630867369) true = box17503_0_gram825_right := by decide +kernel

private def box17503_0_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram825_left.bind (run row17503Orientation.signs 8 0x321032a993a821544293a943a38143813240))).map Grid.toRows)
private def box17503_0_gram826_run0 : Option (Grid 11) := box17503_0_gram826_run0Rows.map Grid.ofRows
private theorem box17503_0_gram826_run0_eq : (box17503_0_gram825_left.bind (run row17503Orientation.signs 8 0x321032a993a821544293a943a38143813240)) = box17503_0_gram826_run0 := by decide +kernel

private def box17503_0_gram826_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram826_run0.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_0_gram826_run8 : Option (Grid 11) := box17503_0_gram826_run8Rows.map Grid.ofRows
private theorem box17503_0_gram826_run8_eq : (box17503_0_gram826_run0.bind (run row17503Orientation.signs 1 0x3210)) = box17503_0_gram826_run8 := by decide +kernel

private theorem box17503_0_gram826_run : box17503_0_gram825_left.bind (run row17503Orientation.signs 9 0x321032a993a821544293a943a38143813240) = box17503_0_gram826_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x321032a993a821544293a943a38143813240 box17503_0_gram826_run0_eq (box17503_0_gram826_run8_eq)

def box17503_0_gram826 : Tree 11 := .close 9 0x321032a993a821544293a943a38143813240
private theorem box17503_0_gram826_checked : box17503_0_gram826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram825_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram826_run (by decide +kernel)

private def box17503_0_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram825_right.bind (run row17503Orientation.signs 8 0x82a992a882a5a293a943a38143813240))).map Grid.toRows)
private def box17503_0_gram827_run0 : Option (Grid 11) := box17503_0_gram827_run0Rows.map Grid.ofRows
private theorem box17503_0_gram827_run0_eq : (box17503_0_gram825_right.bind (run row17503Orientation.signs 8 0x82a992a882a5a293a943a38143813240)) = box17503_0_gram827_run0 := by decide +kernel

private theorem box17503_0_gram827_run : box17503_0_gram825_right.bind (run row17503Orientation.signs 8 0x82a992a882a5a293a943a38143813240) = box17503_0_gram827_run0 :=
  box17503_0_gram827_run0_eq

def box17503_0_gram827 : Tree 11 := .close 8 0x82a992a882a5a293a943a38143813240
private theorem box17503_0_gram827_checked : box17503_0_gram827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram825_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram827_run (by decide +kernel)

def box17503_0_gram825 : Tree 11 := .split 34 0x93a892a84298a94182a042a092a832a8a28592859183a94182a093a8a2859183a94182a093a89183954354a14381a251a94193a853a851a8918484a140a1a381a081a941 1 8 (156938630867369) box17503_0_gram826 box17503_0_gram827
private theorem box17503_0_gram825_checked : box17503_0_gram825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram821_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram825_run box17503_0_gram825_left_eq box17503_0_gram825_right_eq box17503_0_gram826_checked box17503_0_gram827_checked

def box17503_0_gram821 : Tree 11 := .split 7 0x9183918484a1a081a371a0419031 8 10 (-25564640403813) box17503_0_gram822 box17503_0_gram825
private theorem box17503_0_gram821_checked : box17503_0_gram821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram817_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram821_run box17503_0_gram821_left_eq box17503_0_gram821_right_eq box17503_0_gram822_checked box17503_0_gram825_checked

def box17503_0_gram817 : Tree 11 := .split 5 0x938184a554a151a88031 1 10 (155628454705762) box17503_0_gram818 box17503_0_gram821
private theorem box17503_0_gram817_checked : box17503_0_gram817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram816_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram817_run box17503_0_gram817_left_eq box17503_0_gram817_right_eq box17503_0_gram818_checked box17503_0_gram821_checked

private def box17503_0_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram816_right.bind (run row17503Orientation.signs 4 0x9381918384318031))).map Grid.toRows)
private def box17503_0_gram828_run0 : Option (Grid 11) := box17503_0_gram828_run0Rows.map Grid.ofRows
private theorem box17503_0_gram828_run0_eq : (box17503_0_gram816_right.bind (run row17503Orientation.signs 4 0x9381918384318031)) = box17503_0_gram828_run0 := by decide +kernel

private theorem box17503_0_gram828_run : box17503_0_gram816_right.bind (run row17503Orientation.signs 4 0x9381918384318031) = box17503_0_gram828_run0 :=
  box17503_0_gram828_run0_eq

private def box17503_0_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram828_run0 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram828_left : Option (Grid 11) := box17503_0_gram828_leftRows.map Grid.ofRows
private theorem box17503_0_gram828_left_eq : splitChild? row17503Orientation.signs box17503_0_gram828_run0 0 0 1 10 (155628454705762) false = box17503_0_gram828_left := by decide +kernel

private def box17503_0_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram828_run0 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram828_right : Option (Grid 11) := box17503_0_gram828_rightRows.map Grid.ofRows
private theorem box17503_0_gram828_right_eq : splitChild? row17503Orientation.signs box17503_0_gram828_run0 0 0 1 10 (155628454705762) true = box17503_0_gram828_right := by decide +kernel

private def box17503_0_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram828_left.bind (run row17503Orientation.signs 8 0x51a4918393a84381a941918384a154a1a371))).map Grid.toRows)
private def box17503_0_gram829_run0 : Option (Grid 11) := box17503_0_gram829_run0Rows.map Grid.ofRows
private theorem box17503_0_gram829_run0_eq : (box17503_0_gram828_left.bind (run row17503Orientation.signs 8 0x51a4918393a84381a941918384a154a1a371)) = box17503_0_gram829_run0 := by decide +kernel

private def box17503_0_gram829_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram829_run0.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_0_gram829_run8 : Option (Grid 11) := box17503_0_gram829_run8Rows.map Grid.ofRows
private theorem box17503_0_gram829_run8_eq : (box17503_0_gram829_run0.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_0_gram829_run8 := by decide +kernel

private theorem box17503_0_gram829_run : box17503_0_gram828_left.bind (run row17503Orientation.signs 9 0x51a4918393a84381a941918384a154a1a371) = box17503_0_gram829_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51a4918393a84381a941918384a154a1a371 box17503_0_gram829_run0_eq (box17503_0_gram829_run8_eq)

private def box17503_0_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram829_run8 0 0 8 10 (-25564640403813) false).map Grid.toRows)
private def box17503_0_gram829_left : Option (Grid 11) := box17503_0_gram829_leftRows.map Grid.ofRows
private theorem box17503_0_gram829_left_eq : splitChild? row17503Orientation.signs box17503_0_gram829_run8 0 0 8 10 (-25564640403813) false = box17503_0_gram829_left := by decide +kernel

private def box17503_0_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram829_run8 0 0 8 10 (-25564640403813) true).map Grid.toRows)
private def box17503_0_gram829_right : Option (Grid 11) := box17503_0_gram829_rightRows.map Grid.ofRows
private theorem box17503_0_gram829_right_eq : splitChild? row17503Orientation.signs box17503_0_gram829_run8 0 0 8 10 (-25564640403813) true = box17503_0_gram829_right := by decide +kernel

private def box17503_0_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram829_left.bind (run row17503Orientation.signs 8 0x9310905292a8509882a58295905295a893a8a9859543504354a192a140a1a251a941903153a891a451a49183a391a94193a8a98591a4954354a1a941a98551a49183954354a193a853a851a891a4a381a941))).map Grid.toRows)
private def box17503_0_gram830_run0 : Option (Grid 11) := box17503_0_gram830_run0Rows.map Grid.ofRows
private theorem box17503_0_gram830_run0_eq : (box17503_0_gram829_left.bind (run row17503Orientation.signs 8 0x9310905292a8509882a58295905295a893a8a9859543504354a192a140a1a251a941903153a891a451a49183a391a94193a8a98591a4954354a1a941a98551a49183954354a193a853a851a891a4a381a941)) = box17503_0_gram830_run0 := by decide +kernel

private def box17503_0_gram830_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram830_run0.bind (run row17503Orientation.signs 8 0x9310905292a8509882a58295905295a893a8a9859543504354a192a140a1a251a941903153a891a451a49183a391a94193a8a98591a4954354a1a941a98551a49183))).map Grid.toRows)
private def box17503_0_gram830_run8 : Option (Grid 11) := box17503_0_gram830_run8Rows.map Grid.ofRows
private theorem box17503_0_gram830_run8_eq : (box17503_0_gram830_run0.bind (run row17503Orientation.signs 8 0x9310905292a8509882a58295905295a893a8a9859543504354a192a140a1a251a941903153a891a451a49183a391a94193a8a98591a4954354a1a941a98551a49183)) = box17503_0_gram830_run8 := by decide +kernel

private def box17503_0_gram830_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram830_run8.bind (run row17503Orientation.signs 8 0x9310905292a8509882a58295905295a893a8a9859543504354a192a140a1a251a941903153a891a451a49183a391a94193a8))).map Grid.toRows)
private def box17503_0_gram830_run16 : Option (Grid 11) := box17503_0_gram830_run16Rows.map Grid.ofRows
private theorem box17503_0_gram830_run16_eq : (box17503_0_gram830_run8.bind (run row17503Orientation.signs 8 0x9310905292a8509882a58295905295a893a8a9859543504354a192a140a1a251a941903153a891a451a49183a391a94193a8)) = box17503_0_gram830_run16 := by decide +kernel

private def box17503_0_gram830_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram830_run16.bind (run row17503Orientation.signs 8 0x9310905292a8509882a58295905295a893a8a9859543504354a192a140a1a251a941))).map Grid.toRows)
private def box17503_0_gram830_run24 : Option (Grid 11) := box17503_0_gram830_run24Rows.map Grid.ofRows
private theorem box17503_0_gram830_run24_eq : (box17503_0_gram830_run16.bind (run row17503Orientation.signs 8 0x9310905292a8509882a58295905295a893a8a9859543504354a192a140a1a251a941)) = box17503_0_gram830_run24 := by decide +kernel

private def box17503_0_gram830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram830_run24.bind (run row17503Orientation.signs 8 0x9310905292a8509882a58295905295a893a8))).map Grid.toRows)
private def box17503_0_gram830_run32 : Option (Grid 11) := box17503_0_gram830_run32Rows.map Grid.ofRows
private theorem box17503_0_gram830_run32_eq : (box17503_0_gram830_run24.bind (run row17503Orientation.signs 8 0x9310905292a8509882a58295905295a893a8)) = box17503_0_gram830_run32 := by decide +kernel

private def box17503_0_gram830_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram830_run32.bind (run row17503Orientation.signs 1 0x9310))).map Grid.toRows)
private def box17503_0_gram830_run40 : Option (Grid 11) := box17503_0_gram830_run40Rows.map Grid.ofRows
private theorem box17503_0_gram830_run40_eq : (box17503_0_gram830_run32.bind (run row17503Orientation.signs 1 0x9310)) = box17503_0_gram830_run40 := by decide +kernel

private theorem box17503_0_gram830_run : box17503_0_gram829_left.bind (run row17503Orientation.signs 41 0x9310905292a8509882a58295905295a893a8a9859543504354a192a140a1a251a941903153a891a451a49183a391a94193a8a98591a4954354a1a941a98551a49183954354a193a853a851a891a4a381a941) = box17503_0_gram830_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x9310905292a8509882a58295905295a893a8a9859543504354a192a140a1a251a941903153a891a451a49183a391a94193a8a98591a4954354a1a941a98551a49183954354a193a853a851a891a4a381a941 box17503_0_gram830_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x9310905292a8509882a58295905295a893a8a9859543504354a192a140a1a251a941903153a891a451a49183a391a94193a8a98591a4954354a1a941a98551a49183 box17503_0_gram830_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x9310905292a8509882a58295905295a893a8a9859543504354a192a140a1a251a941903153a891a451a49183a391a94193a8 box17503_0_gram830_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x9310905292a8509882a58295905295a893a8a9859543504354a192a140a1a251a941 box17503_0_gram830_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x9310905292a8509882a58295905295a893a8 box17503_0_gram830_run32_eq (box17503_0_gram830_run40_eq)))))

def box17503_0_gram830 : Tree 11 := .close 41 0x9310905292a8509882a58295905295a893a8a9859543504354a192a140a1a251a941903153a891a451a49183a391a94193a8a98591a4954354a1a941a98551a49183954354a193a853a851a891a4a381a941
private theorem box17503_0_gram830_checked : box17503_0_gram830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram829_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram830_run (by decide +kernel)

private def box17503_0_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram829_right.bind (run row17503Orientation.signs 8 0x93a8a251a94191a451a4918354a193a8a941918393a851a891a4a3819031))).map Grid.toRows)
private def box17503_0_gram831_run0 : Option (Grid 11) := box17503_0_gram831_run0Rows.map Grid.ofRows
private theorem box17503_0_gram831_run0_eq : (box17503_0_gram829_right.bind (run row17503Orientation.signs 8 0x93a8a251a94191a451a4918354a193a8a941918393a851a891a4a3819031)) = box17503_0_gram831_run0 := by decide +kernel

private def box17503_0_gram831_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram831_run0.bind (run row17503Orientation.signs 7 0x93a8a251a94191a451a4918354a1))).map Grid.toRows)
private def box17503_0_gram831_run8 : Option (Grid 11) := box17503_0_gram831_run8Rows.map Grid.ofRows
private theorem box17503_0_gram831_run8_eq : (box17503_0_gram831_run0.bind (run row17503Orientation.signs 7 0x93a8a251a94191a451a4918354a1)) = box17503_0_gram831_run8 := by decide +kernel

private theorem box17503_0_gram831_run : box17503_0_gram829_right.bind (run row17503Orientation.signs 15 0x93a8a251a94191a451a4918354a193a8a941918393a851a891a4a3819031) = box17503_0_gram831_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a8a251a94191a451a4918354a193a8a941918393a851a891a4a3819031 box17503_0_gram831_run0_eq (box17503_0_gram831_run8_eq)

private def box17503_0_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram831_run8 0 0 1 8 (182077942953354) false).map Grid.toRows)
private def box17503_0_gram831_left : Option (Grid 11) := box17503_0_gram831_leftRows.map Grid.ofRows
private theorem box17503_0_gram831_left_eq : splitChild? row17503Orientation.signs box17503_0_gram831_run8 0 0 1 8 (182077942953354) false = box17503_0_gram831_left := by decide +kernel

private def box17503_0_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram831_run8 0 0 1 8 (182077942953354) true).map Grid.toRows)
private def box17503_0_gram831_right : Option (Grid 11) := box17503_0_gram831_rightRows.map Grid.ofRows
private theorem box17503_0_gram831_right_eq : splitChild? row17503Orientation.signs box17503_0_gram831_run8 0 0 1 8 (182077942953354) true = box17503_0_gram831_right := by decide +kernel

private def box17503_0_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram831_left.bind (run row17503Orientation.signs 8 0x82a992a8a29882a772969276a2859285954354a17251a94182a0215097a875a853a851a850a8918487a38493918384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_0_gram832_run0 : Option (Grid 11) := box17503_0_gram832_run0Rows.map Grid.ofRows
private theorem box17503_0_gram832_run0_eq : (box17503_0_gram831_left.bind (run row17503Orientation.signs 8 0x82a992a8a29882a772969276a2859285954354a17251a94182a0215097a875a853a851a850a8918487a38493918384a1a3814381a08150818031)) = box17503_0_gram832_run0 := by decide +kernel

private def box17503_0_gram832_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram832_run0.bind (run row17503Orientation.signs 8 0x82a992a8a29882a772969276a2859285954354a17251a94182a0215097a875a853a851a850a8918487a3))).map Grid.toRows)
private def box17503_0_gram832_run8 : Option (Grid 11) := box17503_0_gram832_run8Rows.map Grid.ofRows
private theorem box17503_0_gram832_run8_eq : (box17503_0_gram832_run0.bind (run row17503Orientation.signs 8 0x82a992a8a29882a772969276a2859285954354a17251a94182a0215097a875a853a851a850a8918487a3)) = box17503_0_gram832_run8 := by decide +kernel

private def box17503_0_gram832_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram832_run8.bind (run row17503Orientation.signs 8 0x82a992a8a29882a772969276a2859285954354a17251a94182a0))).map Grid.toRows)
private def box17503_0_gram832_run16 : Option (Grid 11) := box17503_0_gram832_run16Rows.map Grid.ofRows
private theorem box17503_0_gram832_run16_eq : (box17503_0_gram832_run8.bind (run row17503Orientation.signs 8 0x82a992a8a29882a772969276a2859285954354a17251a94182a0)) = box17503_0_gram832_run16 := by decide +kernel

private def box17503_0_gram832_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram832_run16.bind (run row17503Orientation.signs 5 0x82a992a8a29882a77296))).map Grid.toRows)
private def box17503_0_gram832_run24 : Option (Grid 11) := box17503_0_gram832_run24Rows.map Grid.ofRows
private theorem box17503_0_gram832_run24_eq : (box17503_0_gram832_run16.bind (run row17503Orientation.signs 5 0x82a992a8a29882a77296)) = box17503_0_gram832_run24 := by decide +kernel

private theorem box17503_0_gram832_run : box17503_0_gram831_left.bind (run row17503Orientation.signs 29 0x82a992a8a29882a772969276a2859285954354a17251a94182a0215097a875a853a851a850a8918487a38493918384a1a3814381a08150818031) = box17503_0_gram832_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x82a992a8a29882a772969276a2859285954354a17251a94182a0215097a875a853a851a850a8918487a38493918384a1a3814381a08150818031 box17503_0_gram832_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x82a992a8a29882a772969276a2859285954354a17251a94182a0215097a875a853a851a850a8918487a3 box17503_0_gram832_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x82a992a8a29882a772969276a2859285954354a17251a94182a0 box17503_0_gram832_run16_eq (box17503_0_gram832_run24_eq)))

def box17503_0_gram832 : Tree 11 := .close 29 0x82a992a8a29882a772969276a2859285954354a17251a94182a0215097a875a853a851a850a8918487a38493918384a1a3814381a08150818031
private theorem box17503_0_gram832_checked : box17503_0_gram832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram831_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram832_run (by decide +kernel)

private def box17503_0_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram831_right.bind (run row17503Orientation.signs 8 0x905292a1a251213032a993a891a890a850a8a285a941954182a091848493918384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_0_gram833_run0 : Option (Grid 11) := box17503_0_gram833_run0Rows.map Grid.ofRows
private theorem box17503_0_gram833_run0_eq : (box17503_0_gram831_right.bind (run row17503Orientation.signs 8 0x905292a1a251213032a993a891a890a850a8a285a941954182a091848493918384a1a3814381a08150818031)) = box17503_0_gram833_run0 := by decide +kernel

private def box17503_0_gram833_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram833_run0.bind (run row17503Orientation.signs 8 0x905292a1a251213032a993a891a890a850a8a285a941954182a09184))).map Grid.toRows)
private def box17503_0_gram833_run8 : Option (Grid 11) := box17503_0_gram833_run8Rows.map Grid.ofRows
private theorem box17503_0_gram833_run8_eq : (box17503_0_gram833_run0.bind (run row17503Orientation.signs 8 0x905292a1a251213032a993a891a890a850a8a285a941954182a09184)) = box17503_0_gram833_run8 := by decide +kernel

private def box17503_0_gram833_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram833_run8.bind (run row17503Orientation.signs 6 0x905292a1a251213032a993a8))).map Grid.toRows)
private def box17503_0_gram833_run16 : Option (Grid 11) := box17503_0_gram833_run16Rows.map Grid.ofRows
private theorem box17503_0_gram833_run16_eq : (box17503_0_gram833_run8.bind (run row17503Orientation.signs 6 0x905292a1a251213032a993a8)) = box17503_0_gram833_run16 := by decide +kernel

private theorem box17503_0_gram833_run : box17503_0_gram831_right.bind (run row17503Orientation.signs 22 0x905292a1a251213032a993a891a890a850a8a285a941954182a091848493918384a1a3814381a08150818031) = box17503_0_gram833_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x905292a1a251213032a993a891a890a850a8a285a941954182a091848493918384a1a3814381a08150818031 box17503_0_gram833_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a1a251213032a993a891a890a850a8a285a941954182a09184 box17503_0_gram833_run8_eq (box17503_0_gram833_run16_eq))

def box17503_0_gram833 : Tree 11 := .close 22 0x905292a1a251213032a993a891a890a850a8a285a941954182a091848493918384a1a3814381a08150818031
private theorem box17503_0_gram833_checked : box17503_0_gram833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram831_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram833_run (by decide +kernel)

def box17503_0_gram831 : Tree 11 := .split 15 0x93a8a251a94191a451a4918354a193a8a941918393a851a891a4a3819031 1 8 (182077942953354) box17503_0_gram832 box17503_0_gram833
private theorem box17503_0_gram831_checked : box17503_0_gram831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram829_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram831_run box17503_0_gram831_left_eq box17503_0_gram831_right_eq box17503_0_gram832_checked box17503_0_gram833_checked

def box17503_0_gram829 : Tree 11 := .split 9 0x51a4918393a84381a941918384a154a1a371 8 10 (-25564640403813) box17503_0_gram830 box17503_0_gram831
private theorem box17503_0_gram829_checked : box17503_0_gram829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram828_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram829_run box17503_0_gram829_left_eq box17503_0_gram829_right_eq box17503_0_gram830_checked box17503_0_gram831_checked

private def box17503_0_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram828_right.bind (run row17503Orientation.signs 8 0x93a89183a94193a891a451a49183a94193a891a4918354a14381a94193a884a591a451a4918354a1a94193a851a891a451a49183a371a941))).map Grid.toRows)
private def box17503_0_gram834_run0 : Option (Grid 11) := box17503_0_gram834_run0Rows.map Grid.ofRows
private theorem box17503_0_gram834_run0_eq : (box17503_0_gram828_right.bind (run row17503Orientation.signs 8 0x93a89183a94193a891a451a49183a94193a891a4918354a14381a94193a884a591a451a4918354a1a94193a851a891a451a49183a371a941)) = box17503_0_gram834_run0 := by decide +kernel

private def box17503_0_gram834_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram834_run0.bind (run row17503Orientation.signs 8 0x93a89183a94193a891a451a49183a94193a891a4918354a14381a94193a884a591a451a4918354a1))).map Grid.toRows)
private def box17503_0_gram834_run8 : Option (Grid 11) := box17503_0_gram834_run8Rows.map Grid.ofRows
private theorem box17503_0_gram834_run8_eq : (box17503_0_gram834_run0.bind (run row17503Orientation.signs 8 0x93a89183a94193a891a451a49183a94193a891a4918354a14381a94193a884a591a451a4918354a1)) = box17503_0_gram834_run8 := by decide +kernel

private def box17503_0_gram834_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram834_run8.bind (run row17503Orientation.signs 8 0x93a89183a94193a891a451a49183a94193a891a4918354a1))).map Grid.toRows)
private def box17503_0_gram834_run16 : Option (Grid 11) := box17503_0_gram834_run16Rows.map Grid.ofRows
private theorem box17503_0_gram834_run16_eq : (box17503_0_gram834_run8.bind (run row17503Orientation.signs 8 0x93a89183a94193a891a451a49183a94193a891a4918354a1)) = box17503_0_gram834_run16 := by decide +kernel

private def box17503_0_gram834_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram834_run16.bind (run row17503Orientation.signs 4 0x93a89183a94193a8))).map Grid.toRows)
private def box17503_0_gram834_run24 : Option (Grid 11) := box17503_0_gram834_run24Rows.map Grid.ofRows
private theorem box17503_0_gram834_run24_eq : (box17503_0_gram834_run16.bind (run row17503Orientation.signs 4 0x93a89183a94193a8)) = box17503_0_gram834_run24 := by decide +kernel

private theorem box17503_0_gram834_run : box17503_0_gram828_right.bind (run row17503Orientation.signs 28 0x93a89183a94193a891a451a49183a94193a891a4918354a14381a94193a884a591a451a4918354a1a94193a851a891a451a49183a371a941) = box17503_0_gram834_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x93a89183a94193a891a451a49183a94193a891a4918354a14381a94193a884a591a451a4918354a1a94193a851a891a451a49183a371a941 box17503_0_gram834_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x93a89183a94193a891a451a49183a94193a891a4918354a14381a94193a884a591a451a4918354a1 box17503_0_gram834_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x93a89183a94193a891a451a49183a94193a891a4918354a1 box17503_0_gram834_run16_eq (box17503_0_gram834_run24_eq)))

private def box17503_0_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram834_run24 0 0 8 10 (-25564640403813) false).map Grid.toRows)
private def box17503_0_gram834_left : Option (Grid 11) := box17503_0_gram834_leftRows.map Grid.ofRows
private theorem box17503_0_gram834_left_eq : splitChild? row17503Orientation.signs box17503_0_gram834_run24 0 0 8 10 (-25564640403813) false = box17503_0_gram834_left := by decide +kernel

private def box17503_0_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram834_run24 0 0 8 10 (-25564640403813) true).map Grid.toRows)
private def box17503_0_gram834_right : Option (Grid 11) := box17503_0_gram834_rightRows.map Grid.ofRows
private theorem box17503_0_gram834_right_eq : splitChild? row17503Orientation.signs box17503_0_gram834_run24 0 0 8 10 (-25564640403813) true = box17503_0_gram834_right := by decide +kernel

private def box17503_0_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram834_left.bind (run row17503Orientation.signs 8 0xa932a391a251a941329021509130931093a892a850a8a0985098829591a451a4a293a0839052a391a941903195a893a892a882a58295928591a49183504354a1a251a94195a893a882a5a98591a451a49183954354a1a251a94193a853a851a891a4918340a1a081a941))).map Grid.toRows)
private def box17503_0_gram835_run0 : Option (Grid 11) := box17503_0_gram835_run0Rows.map Grid.ofRows
private theorem box17503_0_gram835_run0_eq : (box17503_0_gram834_left.bind (run row17503Orientation.signs 8 0xa932a391a251a941329021509130931093a892a850a8a0985098829591a451a4a293a0839052a391a941903195a893a892a882a58295928591a49183504354a1a251a94195a893a882a5a98591a451a49183954354a1a251a94193a853a851a891a4918340a1a081a941)) = box17503_0_gram835_run0 := by decide +kernel

private def box17503_0_gram835_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram835_run0.bind (run row17503Orientation.signs 8 0xa932a391a251a941329021509130931093a892a850a8a0985098829591a451a4a293a0839052a391a941903195a893a892a882a58295928591a49183504354a1a251a94195a893a882a5a98591a451a49183954354a1a251a941))).map Grid.toRows)
private def box17503_0_gram835_run8 : Option (Grid 11) := box17503_0_gram835_run8Rows.map Grid.ofRows
private theorem box17503_0_gram835_run8_eq : (box17503_0_gram835_run0.bind (run row17503Orientation.signs 8 0xa932a391a251a941329021509130931093a892a850a8a0985098829591a451a4a293a0839052a391a941903195a893a892a882a58295928591a49183504354a1a251a94195a893a882a5a98591a451a49183954354a1a251a941)) = box17503_0_gram835_run8 := by decide +kernel

private def box17503_0_gram835_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram835_run8.bind (run row17503Orientation.signs 8 0xa932a391a251a941329021509130931093a892a850a8a0985098829591a451a4a293a0839052a391a941903195a893a892a882a58295928591a49183504354a1a251a94195a893a882a5))).map Grid.toRows)
private def box17503_0_gram835_run16 : Option (Grid 11) := box17503_0_gram835_run16Rows.map Grid.ofRows
private theorem box17503_0_gram835_run16_eq : (box17503_0_gram835_run8.bind (run row17503Orientation.signs 8 0xa932a391a251a941329021509130931093a892a850a8a0985098829591a451a4a293a0839052a391a941903195a893a892a882a58295928591a49183504354a1a251a94195a893a882a5)) = box17503_0_gram835_run16 := by decide +kernel

private def box17503_0_gram835_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram835_run16.bind (run row17503Orientation.signs 8 0xa932a391a251a941329021509130931093a892a850a8a0985098829591a451a4a293a0839052a391a941903195a893a892a882a58295928591a4))).map Grid.toRows)
private def box17503_0_gram835_run24 : Option (Grid 11) := box17503_0_gram835_run24Rows.map Grid.ofRows
private theorem box17503_0_gram835_run24_eq : (box17503_0_gram835_run16.bind (run row17503Orientation.signs 8 0xa932a391a251a941329021509130931093a892a850a8a0985098829591a451a4a293a0839052a391a941903195a893a892a882a58295928591a4)) = box17503_0_gram835_run24 := by decide +kernel

private def box17503_0_gram835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram835_run24.bind (run row17503Orientation.signs 8 0xa932a391a251a941329021509130931093a892a850a8a0985098829591a451a4a293a0839052a391a941))).map Grid.toRows)
private def box17503_0_gram835_run32 : Option (Grid 11) := box17503_0_gram835_run32Rows.map Grid.ofRows
private theorem box17503_0_gram835_run32_eq : (box17503_0_gram835_run24.bind (run row17503Orientation.signs 8 0xa932a391a251a941329021509130931093a892a850a8a0985098829591a451a4a293a0839052a391a941)) = box17503_0_gram835_run32 := by decide +kernel

private def box17503_0_gram835_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram835_run32.bind (run row17503Orientation.signs 8 0xa932a391a251a941329021509130931093a892a850a8a0985098))).map Grid.toRows)
private def box17503_0_gram835_run40 : Option (Grid 11) := box17503_0_gram835_run40Rows.map Grid.ofRows
private theorem box17503_0_gram835_run40_eq : (box17503_0_gram835_run32.bind (run row17503Orientation.signs 8 0xa932a391a251a941329021509130931093a892a850a8a0985098)) = box17503_0_gram835_run40 := by decide +kernel

private def box17503_0_gram835_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram835_run40.bind (run row17503Orientation.signs 5 0xa932a391a251a9413290))).map Grid.toRows)
private def box17503_0_gram835_run48 : Option (Grid 11) := box17503_0_gram835_run48Rows.map Grid.ofRows
private theorem box17503_0_gram835_run48_eq : (box17503_0_gram835_run40.bind (run row17503Orientation.signs 5 0xa932a391a251a9413290)) = box17503_0_gram835_run48 := by decide +kernel

private theorem box17503_0_gram835_run : box17503_0_gram834_left.bind (run row17503Orientation.signs 53 0xa932a391a251a941329021509130931093a892a850a8a0985098829591a451a4a293a0839052a391a941903195a893a892a882a58295928591a49183504354a1a251a94195a893a882a5a98591a451a49183954354a1a251a94193a853a851a891a4918340a1a081a941) = box17503_0_gram835_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0xa932a391a251a941329021509130931093a892a850a8a0985098829591a451a4a293a0839052a391a941903195a893a892a882a58295928591a49183504354a1a251a94195a893a882a5a98591a451a49183954354a1a251a94193a853a851a891a4918340a1a081a941 box17503_0_gram835_run0_eq (run_from_eq row17503Orientation.signs 8 37 0xa932a391a251a941329021509130931093a892a850a8a0985098829591a451a4a293a0839052a391a941903195a893a892a882a58295928591a49183504354a1a251a94195a893a882a5a98591a451a49183954354a1a251a941 box17503_0_gram835_run8_eq (run_from_eq row17503Orientation.signs 8 29 0xa932a391a251a941329021509130931093a892a850a8a0985098829591a451a4a293a0839052a391a941903195a893a892a882a58295928591a49183504354a1a251a94195a893a882a5 box17503_0_gram835_run16_eq (run_from_eq row17503Orientation.signs 8 21 0xa932a391a251a941329021509130931093a892a850a8a0985098829591a451a4a293a0839052a391a941903195a893a892a882a58295928591a4 box17503_0_gram835_run24_eq (run_from_eq row17503Orientation.signs 8 13 0xa932a391a251a941329021509130931093a892a850a8a0985098829591a451a4a293a0839052a391a941 box17503_0_gram835_run32_eq (run_from_eq row17503Orientation.signs 8 5 0xa932a391a251a941329021509130931093a892a850a8a0985098 box17503_0_gram835_run40_eq (box17503_0_gram835_run48_eq))))))

def box17503_0_gram835 : Tree 11 := .close 53 0xa932a391a251a941329021509130931093a892a850a8a0985098829591a451a4a293a0839052a391a941903195a893a892a882a58295928591a49183504354a1a251a94195a893a882a5a98591a451a49183954354a1a251a94193a853a851a891a4918340a1a081a941
private theorem box17503_0_gram835_checked : box17503_0_gram835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram834_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram835_run (by decide +kernel)

private def box17503_0_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram834_right.bind (run row17503Orientation.signs 8 0xa25193a851a454a1a94153a851a891a4918384a1))).map Grid.toRows)
private def box17503_0_gram836_run0 : Option (Grid 11) := box17503_0_gram836_run0Rows.map Grid.ofRows
private theorem box17503_0_gram836_run0_eq : (box17503_0_gram834_right.bind (run row17503Orientation.signs 8 0xa25193a851a454a1a94153a851a891a4918384a1)) = box17503_0_gram836_run0 := by decide +kernel

private def box17503_0_gram836_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram836_run0.bind (run row17503Orientation.signs 2 0xa25193a8))).map Grid.toRows)
private def box17503_0_gram836_run8 : Option (Grid 11) := box17503_0_gram836_run8Rows.map Grid.ofRows
private theorem box17503_0_gram836_run8_eq : (box17503_0_gram836_run0.bind (run row17503Orientation.signs 2 0xa25193a8)) = box17503_0_gram836_run8 := by decide +kernel

private theorem box17503_0_gram836_run : box17503_0_gram834_right.bind (run row17503Orientation.signs 10 0xa25193a851a454a1a94153a851a891a4918384a1) = box17503_0_gram836_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa25193a851a454a1a94153a851a891a4918384a1 box17503_0_gram836_run0_eq (box17503_0_gram836_run8_eq)

private def box17503_0_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram836_run8 0 0 1 8 (182077942953354) false).map Grid.toRows)
private def box17503_0_gram836_left : Option (Grid 11) := box17503_0_gram836_leftRows.map Grid.ofRows
private theorem box17503_0_gram836_left_eq : splitChild? row17503Orientation.signs box17503_0_gram836_run8 0 0 1 8 (182077942953354) false = box17503_0_gram836_left := by decide +kernel

private def box17503_0_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram836_run8 0 0 1 8 (182077942953354) true).map Grid.toRows)
private def box17503_0_gram836_right : Option (Grid 11) := box17503_0_gram836_rightRows.map Grid.ofRows
private theorem box17503_0_gram836_right_eq : splitChild? row17503Orientation.signs box17503_0_gram836_run8 0 0 1 8 (182077942953354) true = box17503_0_gram836_right := by decide +kernel

private def box17503_0_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram836_left.bind (run row17503Orientation.signs 8 0x9321324021304320321032a993a891a821a8a298429882a542a5a2859285a293a943954354a1438182a093a853a88493a293a94384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_0_gram837_run0 : Option (Grid 11) := box17503_0_gram837_run0Rows.map Grid.ofRows
private theorem box17503_0_gram837_run0_eq : (box17503_0_gram836_left.bind (run row17503Orientation.signs 8 0x9321324021304320321032a993a891a821a8a298429882a542a5a2859285a293a943954354a1438182a093a853a88493a293a94384a140a1a3814381a0818031)) = box17503_0_gram837_run0 := by decide +kernel

private def box17503_0_gram837_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram837_run0.bind (run row17503Orientation.signs 8 0x9321324021304320321032a993a891a821a8a298429882a542a5a2859285a293a943954354a1438182a093a853a88493))).map Grid.toRows)
private def box17503_0_gram837_run8 : Option (Grid 11) := box17503_0_gram837_run8Rows.map Grid.ofRows
private theorem box17503_0_gram837_run8_eq : (box17503_0_gram837_run0.bind (run row17503Orientation.signs 8 0x9321324021304320321032a993a891a821a8a298429882a542a5a2859285a293a943954354a1438182a093a853a88493)) = box17503_0_gram837_run8 := by decide +kernel

private def box17503_0_gram837_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram837_run8.bind (run row17503Orientation.signs 8 0x9321324021304320321032a993a891a821a8a298429882a542a5a2859285a293))).map Grid.toRows)
private def box17503_0_gram837_run16 : Option (Grid 11) := box17503_0_gram837_run16Rows.map Grid.ofRows
private theorem box17503_0_gram837_run16_eq : (box17503_0_gram837_run8.bind (run row17503Orientation.signs 8 0x9321324021304320321032a993a891a821a8a298429882a542a5a2859285a293)) = box17503_0_gram837_run16 := by decide +kernel

private def box17503_0_gram837_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram837_run16.bind (run row17503Orientation.signs 8 0x9321324021304320321032a993a891a8))).map Grid.toRows)
private def box17503_0_gram837_run24 : Option (Grid 11) := box17503_0_gram837_run24Rows.map Grid.ofRows
private theorem box17503_0_gram837_run24_eq : (box17503_0_gram837_run16.bind (run row17503Orientation.signs 8 0x9321324021304320321032a993a891a8)) = box17503_0_gram837_run24 := by decide +kernel

private theorem box17503_0_gram837_run : box17503_0_gram836_left.bind (run row17503Orientation.signs 32 0x9321324021304320321032a993a891a821a8a298429882a542a5a2859285a293a943954354a1438182a093a853a88493a293a94384a140a1a3814381a0818031) = box17503_0_gram837_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9321324021304320321032a993a891a821a8a298429882a542a5a2859285a293a943954354a1438182a093a853a88493a293a94384a140a1a3814381a0818031 box17503_0_gram837_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9321324021304320321032a993a891a821a8a298429882a542a5a2859285a293a943954354a1438182a093a853a88493 box17503_0_gram837_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9321324021304320321032a993a891a821a8a298429882a542a5a2859285a293 box17503_0_gram837_run16_eq (box17503_0_gram837_run24_eq)))

def box17503_0_gram837 : Tree 11 := .close 32 0x9321324021304320321032a993a891a821a8a298429882a542a5a2859285a293a943954354a1438182a093a853a88493a293a94384a140a1a3814381a0818031
private theorem box17503_0_gram837_checked : box17503_0_gram837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram836_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram837_run (by decide +kernel)

private def box17503_0_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram836_right.bind (run row17503Orientation.signs 8 0x40988094849340939052438195a893a892a850a882a592a38493a293a943954384a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_0_gram838_run0 : Option (Grid 11) := box17503_0_gram838_run0Rows.map Grid.ofRows
private theorem box17503_0_gram838_run0_eq : (box17503_0_gram836_right.bind (run row17503Orientation.signs 8 0x40988094849340939052438195a893a892a850a882a592a38493a293a943954384a140a1a3814381a081508190318031)) = box17503_0_gram838_run0 := by decide +kernel

private def box17503_0_gram838_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram838_run0.bind (run row17503Orientation.signs 8 0x40988094849340939052438195a893a892a850a882a592a38493a293a9439543))).map Grid.toRows)
private def box17503_0_gram838_run8 : Option (Grid 11) := box17503_0_gram838_run8Rows.map Grid.ofRows
private theorem box17503_0_gram838_run8_eq : (box17503_0_gram838_run0.bind (run row17503Orientation.signs 8 0x40988094849340939052438195a893a892a850a882a592a38493a293a9439543)) = box17503_0_gram838_run8 := by decide +kernel

private def box17503_0_gram838_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram838_run8.bind (run row17503Orientation.signs 8 0x40988094849340939052438195a893a8))).map Grid.toRows)
private def box17503_0_gram838_run16 : Option (Grid 11) := box17503_0_gram838_run16Rows.map Grid.ofRows
private theorem box17503_0_gram838_run16_eq : (box17503_0_gram838_run8.bind (run row17503Orientation.signs 8 0x40988094849340939052438195a893a8)) = box17503_0_gram838_run16 := by decide +kernel

private theorem box17503_0_gram838_run : box17503_0_gram836_right.bind (run row17503Orientation.signs 24 0x40988094849340939052438195a893a892a850a882a592a38493a293a943954384a140a1a3814381a081508190318031) = box17503_0_gram838_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x40988094849340939052438195a893a892a850a882a592a38493a293a943954384a140a1a3814381a081508190318031 box17503_0_gram838_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x40988094849340939052438195a893a892a850a882a592a38493a293a9439543 box17503_0_gram838_run8_eq (box17503_0_gram838_run16_eq))

def box17503_0_gram838 : Tree 11 := .close 24 0x40988094849340939052438195a893a892a850a882a592a38493a293a943954384a140a1a3814381a081508190318031
private theorem box17503_0_gram838_checked : box17503_0_gram838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram836_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram838_run (by decide +kernel)

def box17503_0_gram836 : Tree 11 := .split 10 0xa25193a851a454a1a94153a851a891a4918384a1 1 8 (182077942953354) box17503_0_gram837 box17503_0_gram838
private theorem box17503_0_gram836_checked : box17503_0_gram836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram834_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram836_run box17503_0_gram836_left_eq box17503_0_gram836_right_eq box17503_0_gram837_checked box17503_0_gram838_checked

def box17503_0_gram834 : Tree 11 := .split 28 0x93a89183a94193a891a451a49183a94193a891a4918354a14381a94193a884a591a451a4918354a1a94193a851a891a451a49183a371a941 8 10 (-25564640403813) box17503_0_gram835 box17503_0_gram836
private theorem box17503_0_gram834_checked : box17503_0_gram834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram828_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram834_run box17503_0_gram834_left_eq box17503_0_gram834_right_eq box17503_0_gram835_checked box17503_0_gram836_checked

def box17503_0_gram828 : Tree 11 := .split 4 0x9381918384318031 1 10 (155628454705762) box17503_0_gram829 box17503_0_gram834
private theorem box17503_0_gram828_checked : box17503_0_gram828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram816_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram828_run box17503_0_gram828_left_eq box17503_0_gram828_right_eq box17503_0_gram829_checked box17503_0_gram834_checked

def box17503_0_gram816 : Tree 11 := .split 0 0x0 1 8 (169508286910362) box17503_0_gram817 box17503_0_gram828
theorem box17503_0_gram816_checked : box17503_0_gram816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram815_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram816_run box17503_0_gram816_left_eq box17503_0_gram816_right_eq box17503_0_gram817_checked box17503_0_gram828_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
