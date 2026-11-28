module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00.Bounds

/-! # Gram checks for row 27679 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_0_gram108_run : box27679_0_gram58_right.bind (run row27679Orientation.signs 0 0x0) = box27679_0_gram58_right :=
  run_from_zero row27679Orientation.signs 0 box27679_0_gram58_right

private def box27679_0_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram58_right 0 0 3 4 (163309421201130) false).map Grid.toRows)
private def box27679_0_gram108_left : Option (Grid 12) := box27679_0_gram108_leftRows.map Grid.ofRows
private theorem box27679_0_gram108_left_eq : splitChild? row27679Orientation.signs box27679_0_gram58_right 0 0 3 4 (163309421201130) false = box27679_0_gram108_left := by decide +kernel

private def box27679_0_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram58_right 0 0 3 4 (163309421201130) true).map Grid.toRows)
private def box27679_0_gram108_right : Option (Grid 12) := box27679_0_gram108_rightRows.map Grid.ofRows
private theorem box27679_0_gram108_right_eq : splitChild? row27679Orientation.signs box27679_0_gram58_right 0 0 3 4 (163309421201130) true = box27679_0_gram108_right := by decide +kernel

private def box27679_0_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram108_left.bind (run row27679Orientation.signs 7 0xa187a8b7b781b741b184b1939143))).map Grid.toRows)
private def box27679_0_gram109_run0 : Option (Grid 12) := box27679_0_gram109_run0Rows.map Grid.ofRows
private theorem box27679_0_gram109_run0_eq : (box27679_0_gram108_left.bind (run row27679Orientation.signs 7 0xa187a8b7b781b741b184b1939143)) = box27679_0_gram109_run0 := by decide +kernel

private theorem box27679_0_gram109_run : box27679_0_gram108_left.bind (run row27679Orientation.signs 7 0xa187a8b7b781b741b184b1939143) = box27679_0_gram109_run0 :=
  box27679_0_gram109_run0_eq

private def box27679_0_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram109_run0 0 0 1 7 (-35712838462706) false).map Grid.toRows)
private def box27679_0_gram109_left : Option (Grid 12) := box27679_0_gram109_leftRows.map Grid.ofRows
private theorem box27679_0_gram109_left_eq : splitChild? row27679Orientation.signs box27679_0_gram109_run0 0 0 1 7 (-35712838462706) false = box27679_0_gram109_left := by decide +kernel

private def box27679_0_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram109_run0 0 0 1 7 (-35712838462706) true).map Grid.toRows)
private def box27679_0_gram109_right : Option (Grid 12) := box27679_0_gram109_rightRows.map Grid.ofRows
private theorem box27679_0_gram109_right_eq : splitChild? row27679Orientation.signs box27679_0_gram109_run0 0 0 1 7 (-35712838462706) true = box27679_0_gram109_right := by decide +kernel

private theorem box27679_0_gram110_run : box27679_0_gram109_left.bind (run row27679Orientation.signs 0 0x0) = box27679_0_gram109_left :=
  run_from_zero row27679Orientation.signs 0 box27679_0_gram109_left

private def box27679_0_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram109_left 0 0 3 4 (142885472278972) false).map Grid.toRows)
private def box27679_0_gram110_left : Option (Grid 12) := box27679_0_gram110_leftRows.map Grid.ofRows
private theorem box27679_0_gram110_left_eq : splitChild? row27679Orientation.signs box27679_0_gram109_left 0 0 3 4 (142885472278972) false = box27679_0_gram110_left := by decide +kernel

private def box27679_0_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram109_left 0 0 3 4 (142885472278972) true).map Grid.toRows)
private def box27679_0_gram110_right : Option (Grid 12) := box27679_0_gram110_rightRows.map Grid.ofRows
private theorem box27679_0_gram110_right_eq : splitChild? row27679Orientation.signs box27679_0_gram109_left 0 0 3 4 (142885472278972) true = box27679_0_gram110_right := by decide +kernel

private def box27679_0_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram110_left.bind (run row27679Orientation.signs 1 0x9143))).map Grid.toRows)
private def box27679_0_gram111_run0 : Option (Grid 12) := box27679_0_gram111_run0Rows.map Grid.ofRows
private theorem box27679_0_gram111_run0_eq : (box27679_0_gram110_left.bind (run row27679Orientation.signs 1 0x9143)) = box27679_0_gram111_run0 := by decide +kernel

private theorem box27679_0_gram111_run : box27679_0_gram110_left.bind (run row27679Orientation.signs 1 0x9143) = box27679_0_gram111_run0 :=
  box27679_0_gram111_run0_eq

private def box27679_0_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram111_run0 0 0 1 7 (-46764318657104) false).map Grid.toRows)
private def box27679_0_gram111_left : Option (Grid 12) := box27679_0_gram111_leftRows.map Grid.ofRows
private theorem box27679_0_gram111_left_eq : splitChild? row27679Orientation.signs box27679_0_gram111_run0 0 0 1 7 (-46764318657104) false = box27679_0_gram111_left := by decide +kernel

private def box27679_0_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram111_run0 0 0 1 7 (-46764318657104) true).map Grid.toRows)
private def box27679_0_gram111_right : Option (Grid 12) := box27679_0_gram111_rightRows.map Grid.ofRows
private theorem box27679_0_gram111_right_eq : splitChild? row27679Orientation.signs box27679_0_gram111_run0 0 0 1 7 (-46764318657104) true = box27679_0_gram111_right := by decide +kernel

private def box27679_0_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram111_left.bind (run row27679Orientation.signs 3 0x703197417341))).map Grid.toRows)
private def box27679_0_gram112_run0 : Option (Grid 12) := box27679_0_gram112_run0Rows.map Grid.ofRows
private theorem box27679_0_gram112_run0_eq : (box27679_0_gram111_left.bind (run row27679Orientation.signs 3 0x703197417341)) = box27679_0_gram112_run0 := by decide +kernel

private theorem box27679_0_gram112_run : box27679_0_gram111_left.bind (run row27679Orientation.signs 3 0x703197417341) = box27679_0_gram112_run0 :=
  box27679_0_gram112_run0_eq

private def box27679_0_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram112_run0 0 0 3 4 (132673497817893) false).map Grid.toRows)
private def box27679_0_gram112_left : Option (Grid 12) := box27679_0_gram112_leftRows.map Grid.ofRows
private theorem box27679_0_gram112_left_eq : splitChild? row27679Orientation.signs box27679_0_gram112_run0 0 0 3 4 (132673497817893) false = box27679_0_gram112_left := by decide +kernel

private def box27679_0_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram112_run0 0 0 3 4 (132673497817893) true).map Grid.toRows)
private def box27679_0_gram112_right : Option (Grid 12) := box27679_0_gram112_rightRows.map Grid.ofRows
private theorem box27679_0_gram112_right_eq : splitChild? row27679Orientation.signs box27679_0_gram112_run0 0 0 3 4 (132673497817893) true = box27679_0_gram112_right := by decide +kernel

private def box27679_0_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram112_left.bind (run row27679Orientation.signs 32 0x7320321021a7a187a296a17575a392a37563a832a6327632a9719271827132702130a397a18732a68193a65397417031327098407620a397a38791439043804360437341704164314031))).map Grid.toRows)
private def box27679_0_gram113_run0 : Option (Grid 12) := box27679_0_gram113_run0Rows.map Grid.ofRows
private theorem box27679_0_gram113_run0_eq : (box27679_0_gram112_left.bind (run row27679Orientation.signs 32 0x7320321021a7a187a296a17575a392a37563a832a6327632a9719271827132702130a397a18732a68193a65397417031327098407620a397a38791439043804360437341704164314031)) = box27679_0_gram113_run0 := by decide +kernel

private def box27679_0_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram113_run0.bind (run row27679Orientation.signs 5 0x7320321021a7a187a296))).map Grid.toRows)
private def box27679_0_gram113_run32 : Option (Grid 12) := box27679_0_gram113_run32Rows.map Grid.ofRows
private theorem box27679_0_gram113_run32_eq : (box27679_0_gram113_run0.bind (run row27679Orientation.signs 5 0x7320321021a7a187a296)) = box27679_0_gram113_run32 := by decide +kernel

private theorem box27679_0_gram113_run : box27679_0_gram112_left.bind (run row27679Orientation.signs 37 0x7320321021a7a187a296a17575a392a37563a832a6327632a9719271827132702130a397a18732a68193a65397417031327098407620a397a38791439043804360437341704164314031) = box27679_0_gram113_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0x7320321021a7a187a296a17575a392a37563a832a6327632a9719271827132702130a397a18732a68193a65397417031327098407620a397a38791439043804360437341704164314031 box27679_0_gram113_run0_eq (box27679_0_gram113_run32_eq)

def box27679_0_gram113 : Tree 12 := .close 37 0x7320321021a7a187a296a17575a392a37563a832a6327632a9719271827132702130a397a18732a68193a65397417031327098407620a397a38791439043804360437341704164314031
private theorem box27679_0_gram113_checked : box27679_0_gram113.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram112_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram113_run (by decide +kernel)

private def box27679_0_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram112_right.bind (run row27679Orientation.signs 22 0x61a5a675a175617576a375a37563a653a36276323270a397a653974170417031a397a3877653914373414031))).map Grid.toRows)
private def box27679_0_gram114_run0 : Option (Grid 12) := box27679_0_gram114_run0Rows.map Grid.ofRows
private theorem box27679_0_gram114_run0_eq : (box27679_0_gram112_right.bind (run row27679Orientation.signs 22 0x61a5a675a175617576a375a37563a653a36276323270a397a653974170417031a397a3877653914373414031)) = box27679_0_gram114_run0 := by decide +kernel

private theorem box27679_0_gram114_run : box27679_0_gram112_right.bind (run row27679Orientation.signs 22 0x61a5a675a175617576a375a37563a653a36276323270a397a653974170417031a397a3877653914373414031) = box27679_0_gram114_run0 :=
  box27679_0_gram114_run0_eq

def box27679_0_gram114 : Tree 12 := .close 22 0x61a5a675a175617576a375a37563a653a36276323270a397a653974170417031a397a3877653914373414031
private theorem box27679_0_gram114_checked : box27679_0_gram114.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram112_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram114_run (by decide +kernel)

def box27679_0_gram112 : Tree 12 := .split 3 0x703197417341 3 4 (132673497817893) box27679_0_gram113 box27679_0_gram114
private theorem box27679_0_gram112_checked : box27679_0_gram112.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram111_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram112_run box27679_0_gram112_left_eq box27679_0_gram112_right_eq box27679_0_gram113_checked box27679_0_gram114_checked

private def box27679_0_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram111_right.bind (run row27679Orientation.signs 32 0x76537632758185713271213085ba32a6a6537653a871b571a371a3413270a387a17575a375a1b781a47153417031a8b7a397a387a187a175b174b781547197417341))).map Grid.toRows)
private def box27679_0_gram115_run0 : Option (Grid 12) := box27679_0_gram115_run0Rows.map Grid.ofRows
private theorem box27679_0_gram115_run0_eq : (box27679_0_gram111_right.bind (run row27679Orientation.signs 32 0x76537632758185713271213085ba32a6a6537653a871b571a371a3413270a387a17575a375a1b781a47153417031a8b7a397a387a187a175b174b781547197417341)) = box27679_0_gram115_run0 := by decide +kernel

private def box27679_0_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram115_run0.bind (run row27679Orientation.signs 1 0x7653))).map Grid.toRows)
private def box27679_0_gram115_run32 : Option (Grid 12) := box27679_0_gram115_run32Rows.map Grid.ofRows
private theorem box27679_0_gram115_run32_eq : (box27679_0_gram115_run0.bind (run row27679Orientation.signs 1 0x7653)) = box27679_0_gram115_run32 := by decide +kernel

private theorem box27679_0_gram115_run : box27679_0_gram111_right.bind (run row27679Orientation.signs 33 0x76537632758185713271213085ba32a6a6537653a871b571a371a3413270a387a17575a375a1b781a47153417031a8b7a397a387a187a175b174b781547197417341) = box27679_0_gram115_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x76537632758185713271213085ba32a6a6537653a871b571a371a3413270a387a17575a375a1b781a47153417031a8b7a397a387a187a175b174b781547197417341 box27679_0_gram115_run0_eq (box27679_0_gram115_run32_eq)

def box27679_0_gram115 : Tree 12 := .close 33 0x76537632758185713271213085ba32a6a6537653a871b571a371a3413270a387a17575a375a1b781a47153417031a8b7a397a387a187a175b174b781547197417341
private theorem box27679_0_gram115_checked : box27679_0_gram115.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram111_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram115_run (by decide +kernel)

def box27679_0_gram111 : Tree 12 := .split 1 0x9143 1 7 (-46764318657104) box27679_0_gram112 box27679_0_gram115
private theorem box27679_0_gram111_checked : box27679_0_gram111.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram110_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram111_run box27679_0_gram111_left_eq box27679_0_gram111_right_eq box27679_0_gram112_checked box27679_0_gram115_checked

private def box27679_0_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram110_right.bind (run row27679Orientation.signs 6 0x213032707031734170414031))).map Grid.toRows)
private def box27679_0_gram116_run0 : Option (Grid 12) := box27679_0_gram116_run0Rows.map Grid.ofRows
private theorem box27679_0_gram116_run0_eq : (box27679_0_gram110_right.bind (run row27679Orientation.signs 6 0x213032707031734170414031)) = box27679_0_gram116_run0 := by decide +kernel

private theorem box27679_0_gram116_run : box27679_0_gram110_right.bind (run row27679Orientation.signs 6 0x213032707031734170414031) = box27679_0_gram116_run0 :=
  box27679_0_gram116_run0_eq

private def box27679_0_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram116_run0 0 0 1 7 (-46764318657104) false).map Grid.toRows)
private def box27679_0_gram116_left : Option (Grid 12) := box27679_0_gram116_leftRows.map Grid.ofRows
private theorem box27679_0_gram116_left_eq : splitChild? row27679Orientation.signs box27679_0_gram116_run0 0 0 1 7 (-46764318657104) false = box27679_0_gram116_left := by decide +kernel

private def box27679_0_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram116_run0 0 0 1 7 (-46764318657104) true).map Grid.toRows)
private def box27679_0_gram116_right : Option (Grid 12) := box27679_0_gram116_rightRows.map Grid.ofRows
private theorem box27679_0_gram116_right_eq : splitChild? row27679Orientation.signs box27679_0_gram116_run0 0 0 1 7 (-46764318657104) true = box27679_0_gram116_right := by decide +kernel

private def box27679_0_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram116_left.bind (run row27679Orientation.signs 14 0x71a5a1757563534154717563763253413270a1877653547173417041))).map Grid.toRows)
private def box27679_0_gram117_run0 : Option (Grid 12) := box27679_0_gram117_run0Rows.map Grid.ofRows
private theorem box27679_0_gram117_run0_eq : (box27679_0_gram116_left.bind (run row27679Orientation.signs 14 0x71a5a1757563534154717563763253413270a1877653547173417041)) = box27679_0_gram117_run0 := by decide +kernel

private theorem box27679_0_gram117_run : box27679_0_gram116_left.bind (run row27679Orientation.signs 14 0x71a5a1757563534154717563763253413270a1877653547173417041) = box27679_0_gram117_run0 :=
  box27679_0_gram117_run0_eq

def box27679_0_gram117 : Tree 12 := .close 14 0x71a5a1757563534154717563763253413270a1877653547173417041
private theorem box27679_0_gram117_checked : box27679_0_gram117.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram116_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram117_run (by decide +kernel)

private def box27679_0_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram116_right.bind (run row27679Orientation.signs 27 0xa165a67361737632a371a3413210a187a17575a3217375a1a3415341327021303210a8b7a187a1742173b781a4715471734170417031))).map Grid.toRows)
private def box27679_0_gram118_run0 : Option (Grid 12) := box27679_0_gram118_run0Rows.map Grid.ofRows
private theorem box27679_0_gram118_run0_eq : (box27679_0_gram116_right.bind (run row27679Orientation.signs 27 0xa165a67361737632a371a3413210a187a17575a3217375a1a3415341327021303210a8b7a187a1742173b781a4715471734170417031)) = box27679_0_gram118_run0 := by decide +kernel

private theorem box27679_0_gram118_run : box27679_0_gram116_right.bind (run row27679Orientation.signs 27 0xa165a67361737632a371a3413210a187a17575a3217375a1a3415341327021303210a8b7a187a1742173b781a4715471734170417031) = box27679_0_gram118_run0 :=
  box27679_0_gram118_run0_eq

def box27679_0_gram118 : Tree 12 := .close 27 0xa165a67361737632a371a3413210a187a17575a3217375a1a3415341327021303210a8b7a187a1742173b781a4715471734170417031
private theorem box27679_0_gram118_checked : box27679_0_gram118.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram116_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram118_run (by decide +kernel)

def box27679_0_gram116 : Tree 12 := .split 6 0x213032707031734170414031 1 7 (-46764318657104) box27679_0_gram117 box27679_0_gram118
private theorem box27679_0_gram116_checked : box27679_0_gram116.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram110_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram116_run box27679_0_gram116_left_eq box27679_0_gram116_right_eq box27679_0_gram117_checked box27679_0_gram118_checked

def box27679_0_gram110 : Tree 12 := .split 0 0x0 3 4 (142885472278972) box27679_0_gram111 box27679_0_gram116
private theorem box27679_0_gram110_checked : box27679_0_gram110.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram109_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram110_run box27679_0_gram110_left_eq box27679_0_gram110_right_eq box27679_0_gram111_checked box27679_0_gram116_checked

private def box27679_0_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram109_right.bind (run row27679Orientation.signs 32 0x327132702130732032a67385a65375818571a341703185baa3b8a175b384b57375a1b781a871a47184715341a8b7a187a8b4b174a1748174b781a471847154717341))).map Grid.toRows)
private def box27679_0_gram119_run0 : Option (Grid 12) := box27679_0_gram119_run0Rows.map Grid.ofRows
private theorem box27679_0_gram119_run0_eq : (box27679_0_gram109_right.bind (run row27679Orientation.signs 32 0x327132702130732032a67385a65375818571a341703185baa3b8a175b384b57375a1b781a871a47184715341a8b7a187a8b4b174a1748174b781a471847154717341)) = box27679_0_gram119_run0 := by decide +kernel

private def box27679_0_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram119_run0.bind (run row27679Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27679_0_gram119_run32 : Option (Grid 12) := box27679_0_gram119_run32Rows.map Grid.ofRows
private theorem box27679_0_gram119_run32_eq : (box27679_0_gram119_run0.bind (run row27679Orientation.signs 1 0x3271)) = box27679_0_gram119_run32 := by decide +kernel

private theorem box27679_0_gram119_run : box27679_0_gram109_right.bind (run row27679Orientation.signs 33 0x327132702130732032a67385a65375818571a341703185baa3b8a175b384b57375a1b781a871a47184715341a8b7a187a8b4b174a1748174b781a471847154717341) = box27679_0_gram119_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x327132702130732032a67385a65375818571a341703185baa3b8a175b384b57375a1b781a871a47184715341a8b7a187a8b4b174a1748174b781a471847154717341 box27679_0_gram119_run0_eq (box27679_0_gram119_run32_eq)

def box27679_0_gram119 : Tree 12 := .close 33 0x327132702130732032a67385a65375818571a341703185baa3b8a175b384b57375a1b781a871a47184715341a8b7a187a8b4b174a1748174b781a471847154717341
private theorem box27679_0_gram119_checked : box27679_0_gram119.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram109_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram119_run (by decide +kernel)

def box27679_0_gram109 : Tree 12 := .split 7 0xa187a8b7b781b741b184b1939143 1 7 (-35712838462706) box27679_0_gram110 box27679_0_gram119
private theorem box27679_0_gram109_checked : box27679_0_gram109.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram108_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram109_run box27679_0_gram109_left_eq box27679_0_gram109_right_eq box27679_0_gram110_checked box27679_0_gram119_checked

private def box27679_0_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram108_right.bind (run row27679Orientation.signs 13 0x21303270a8b77094b781b74197417031b184b193914373414031))).map Grid.toRows)
private def box27679_0_gram120_run0 : Option (Grid 12) := box27679_0_gram120_run0Rows.map Grid.ofRows
private theorem box27679_0_gram120_run0_eq : (box27679_0_gram108_right.bind (run row27679Orientation.signs 13 0x21303270a8b77094b781b74197417031b184b193914373414031)) = box27679_0_gram120_run0 := by decide +kernel

private theorem box27679_0_gram120_run : box27679_0_gram108_right.bind (run row27679Orientation.signs 13 0x21303270a8b77094b781b74197417031b184b193914373414031) = box27679_0_gram120_run0 :=
  box27679_0_gram120_run0_eq

private def box27679_0_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram120_run0 0 0 1 7 (-35712838462706) false).map Grid.toRows)
private def box27679_0_gram120_left : Option (Grid 12) := box27679_0_gram120_leftRows.map Grid.ofRows
private theorem box27679_0_gram120_left_eq : splitChild? row27679Orientation.signs box27679_0_gram120_run0 0 0 1 7 (-35712838462706) false = box27679_0_gram120_left := by decide +kernel

private def box27679_0_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram120_run0 0 0 1 7 (-35712838462706) true).map Grid.toRows)
private def box27679_0_gram120_right : Option (Grid 12) := box27679_0_gram120_rightRows.map Grid.ofRows
private theorem box27679_0_gram120_right_eq : splitChild? row27679Orientation.signs box27679_0_gram120_run0 0 0 1 7 (-35712838462706) true = box27679_0_gram120_right := by decide +kernel

private def box27679_0_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram120_left.bind (run row27679Orientation.signs 13 0x71a57563763232102173327021303210a1872173703273417031))).map Grid.toRows)
private def box27679_0_gram121_run0 : Option (Grid 12) := box27679_0_gram121_run0Rows.map Grid.ofRows
private theorem box27679_0_gram121_run0_eq : (box27679_0_gram120_left.bind (run row27679Orientation.signs 13 0x71a57563763232102173327021303210a1872173703273417031)) = box27679_0_gram121_run0 := by decide +kernel

private theorem box27679_0_gram121_run : box27679_0_gram120_left.bind (run row27679Orientation.signs 13 0x71a57563763232102173327021303210a1872173703273417031) = box27679_0_gram121_run0 :=
  box27679_0_gram121_run0_eq

def box27679_0_gram121 : Tree 12 := .close 13 0x71a57563763232102173327021303210a1872173703273417031
private theorem box27679_0_gram121_checked : box27679_0_gram121.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram120_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram121_run (by decide +kernel)

private def box27679_0_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram120_right.bind (run row27679Orientation.signs 21 0xa763a653a3827632a3718271327173415341a32121303210a3b8a187b384a17471832173547143717341))).map Grid.toRows)
private def box27679_0_gram122_run0 : Option (Grid 12) := box27679_0_gram122_run0Rows.map Grid.ofRows
private theorem box27679_0_gram122_run0_eq : (box27679_0_gram120_right.bind (run row27679Orientation.signs 21 0xa763a653a3827632a3718271327173415341a32121303210a3b8a187b384a17471832173547143717341)) = box27679_0_gram122_run0 := by decide +kernel

private theorem box27679_0_gram122_run : box27679_0_gram120_right.bind (run row27679Orientation.signs 21 0xa763a653a3827632a3718271327173415341a32121303210a3b8a187b384a17471832173547143717341) = box27679_0_gram122_run0 :=
  box27679_0_gram122_run0_eq

def box27679_0_gram122 : Tree 12 := .close 21 0xa763a653a3827632a3718271327173415341a32121303210a3b8a187b384a17471832173547143717341
private theorem box27679_0_gram122_checked : box27679_0_gram122.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram120_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram122_run (by decide +kernel)

def box27679_0_gram120 : Tree 12 := .split 13 0x21303270a8b77094b781b74197417031b184b193914373414031 1 7 (-35712838462706) box27679_0_gram121 box27679_0_gram122
private theorem box27679_0_gram120_checked : box27679_0_gram120.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram108_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram120_run box27679_0_gram120_left_eq box27679_0_gram120_right_eq box27679_0_gram121_checked box27679_0_gram122_checked

def box27679_0_gram108 : Tree 12 := .split 0 0x0 3 4 (163309421201130) box27679_0_gram109 box27679_0_gram120
theorem box27679_0_gram108_checked : box27679_0_gram108.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram58_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram108_run box27679_0_gram108_left_eq box27679_0_gram108_right_eq box27679_0_gram109_checked box27679_0_gram120_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
