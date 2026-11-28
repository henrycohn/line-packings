module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds

/-! # Gram checks for row 21995 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram91_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_7_gram107_run0 : Option (Grid 12) := box21995_7_gram107_run0Rows.map Grid.ofRows
private theorem box21995_7_gram107_run0_eq : (box21995_7_gram91_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_7_gram107_run0 := by decide +kernel

private theorem box21995_7_gram107_run : box21995_7_gram91_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_7_gram107_run0 :=
  box21995_7_gram107_run0_eq

private def box21995_7_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram107_run0 0 0 0 5 (195988626297236) false).map Grid.toRows)
private def box21995_7_gram107_left : Option (Grid 12) := box21995_7_gram107_leftRows.map Grid.ofRows
private theorem box21995_7_gram107_left_eq : splitChild? row21995Orientation.signs box21995_7_gram107_run0 0 0 0 5 (195988626297236) false = box21995_7_gram107_left := by decide +kernel

private def box21995_7_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram107_run0 0 0 0 5 (195988626297236) true).map Grid.toRows)
private def box21995_7_gram107_right : Option (Grid 12) := box21995_7_gram107_rightRows.map Grid.ofRows
private theorem box21995_7_gram107_right_eq : splitChild? row21995Orientation.signs box21995_7_gram107_run0 0 0 0 5 (195988626297236) true = box21995_7_gram107_right := by decide +kernel

private def box21995_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram107_left.bind (run row21995Orientation.signs 1 0x5310))).map Grid.toRows)
private def box21995_7_gram108_run0 : Option (Grid 12) := box21995_7_gram108_run0Rows.map Grid.ofRows
private theorem box21995_7_gram108_run0_eq : (box21995_7_gram107_left.bind (run row21995Orientation.signs 1 0x5310)) = box21995_7_gram108_run0 := by decide +kernel

private theorem box21995_7_gram108_run : box21995_7_gram107_left.bind (run row21995Orientation.signs 1 0x5310) = box21995_7_gram108_run0 :=
  box21995_7_gram108_run0_eq

private def box21995_7_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram108_run0 0 0 1 11 (108145086904590) false).map Grid.toRows)
private def box21995_7_gram108_left : Option (Grid 12) := box21995_7_gram108_leftRows.map Grid.ofRows
private theorem box21995_7_gram108_left_eq : splitChild? row21995Orientation.signs box21995_7_gram108_run0 0 0 1 11 (108145086904590) false = box21995_7_gram108_left := by decide +kernel

private def box21995_7_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram108_run0 0 0 1 11 (108145086904590) true).map Grid.toRows)
private def box21995_7_gram108_right : Option (Grid 12) := box21995_7_gram108_rightRows.map Grid.ofRows
private theorem box21995_7_gram108_right_eq : splitChild? row21995Orientation.signs box21995_7_gram108_run0 0 0 1 11 (108145086904590) true = box21995_7_gram108_right := by decide +kernel

private def box21995_7_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram108_left.bind (run row21995Orientation.signs 4 0xb690738585b1b051))).map Grid.toRows)
private def box21995_7_gram109_run0 : Option (Grid 12) := box21995_7_gram109_run0Rows.map Grid.ofRows
private theorem box21995_7_gram109_run0_eq : (box21995_7_gram108_left.bind (run row21995Orientation.signs 4 0xb690738585b1b051)) = box21995_7_gram109_run0 := by decide +kernel

private theorem box21995_7_gram109_run : box21995_7_gram108_left.bind (run row21995Orientation.signs 4 0xb690738585b1b051) = box21995_7_gram109_run0 :=
  box21995_7_gram109_run0_eq

private def box21995_7_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram109_run0 0 0 0 5 (190611254248866) false).map Grid.toRows)
private def box21995_7_gram109_left : Option (Grid 12) := box21995_7_gram109_leftRows.map Grid.ofRows
private theorem box21995_7_gram109_left_eq : splitChild? row21995Orientation.signs box21995_7_gram109_run0 0 0 0 5 (190611254248866) false = box21995_7_gram109_left := by decide +kernel

private def box21995_7_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram109_run0 0 0 0 5 (190611254248866) true).map Grid.toRows)
private def box21995_7_gram109_right : Option (Grid 12) := box21995_7_gram109_rightRows.map Grid.ofRows
private theorem box21995_7_gram109_right_eq : splitChild? row21995Orientation.signs box21995_7_gram109_run0 0 0 0 5 (190611254248866) true = box21995_7_gram109_right := by decide +kernel

private def box21995_7_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram109_left.bind (run row21995Orientation.signs 32 0x74ba7453437242b1547174514351b7414231b46074ba738543757194b7327532713254b191b0b690b460946074ba97b873859083b7327532b690b460b7203210738598b39083805360b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram110_run0 : Option (Grid 12) := box21995_7_gram110_run0Rows.map Grid.ofRows
private theorem box21995_7_gram110_run0_eq : (box21995_7_gram109_left.bind (run row21995Orientation.signs 32 0x74ba7453437242b1547174514351b7414231b46074ba738543757194b7327532713254b191b0b690b460946074ba97b873859083b7327532b690b460b7203210738598b39083805360b27532b351b251b051325021505310)) = box21995_7_gram110_run0 := by decide +kernel

private def box21995_7_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram110_run0.bind (run row21995Orientation.signs 12 0x74ba7453437242b1547174514351b7414231b46074ba7385))).map Grid.toRows)
private def box21995_7_gram110_run32 : Option (Grid 12) := box21995_7_gram110_run32Rows.map Grid.ofRows
private theorem box21995_7_gram110_run32_eq : (box21995_7_gram110_run0.bind (run row21995Orientation.signs 12 0x74ba7453437242b1547174514351b7414231b46074ba7385)) = box21995_7_gram110_run32 := by decide +kernel

private theorem box21995_7_gram110_run : box21995_7_gram109_left.bind (run row21995Orientation.signs 44 0x74ba7453437242b1547174514351b7414231b46074ba738543757194b7327532713254b191b0b690b460946074ba97b873859083b7327532b690b460b7203210738598b39083805360b27532b351b251b051325021505310) = box21995_7_gram110_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0x74ba7453437242b1547174514351b7414231b46074ba738543757194b7327532713254b191b0b690b460946074ba97b873859083b7327532b690b460b7203210738598b39083805360b27532b351b251b051325021505310 box21995_7_gram110_run0_eq (box21995_7_gram110_run32_eq)

def box21995_7_gram110 : Tree 12 := .close 44 0x74ba7453437242b1547174514351b7414231b46074ba738543757194b7327532713254b191b0b690b460946074ba97b873859083b7327532b690b460b7203210738598b39083805360b27532b351b251b051325021505310
private theorem box21995_7_gram110_checked : box21995_7_gram110.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram109_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram110_run (by decide +kernel)

private def box21995_7_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram109_right.bind (run row21995Orientation.signs 32 0x74909470974074ba97b8975470547453437297b174b140b1b78154714351b741b460946074ba7194b732753254b142b140b1b4609460951074ba97b87385b7327532713240b191b0b690b4607385908360b27532b690b72071203210738598b39083805360b275327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram111_run0 : Option (Grid 12) := box21995_7_gram111_run0Rows.map Grid.ofRows
private theorem box21995_7_gram111_run0_eq : (box21995_7_gram109_right.bind (run row21995Orientation.signs 32 0x74909470974074ba97b8975470547453437297b174b140b1b78154714351b741b460946074ba7194b732753254b142b140b1b4609460951074ba97b87385b7327532713240b191b0b690b4607385908360b27532b690b72071203210738598b39083805360b275327032b351b251b051325021505310)) = box21995_7_gram111_run0 := by decide +kernel

private def box21995_7_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram111_run0.bind (run row21995Orientation.signs 27 0x74909470974074ba97b8975470547453437297b174b140b1b78154714351b741b460946074ba7194b732753254b142b140b1b4609460))).map Grid.toRows)
private def box21995_7_gram111_run32 : Option (Grid 12) := box21995_7_gram111_run32Rows.map Grid.ofRows
private theorem box21995_7_gram111_run32_eq : (box21995_7_gram111_run0.bind (run row21995Orientation.signs 27 0x74909470974074ba97b8975470547453437297b174b140b1b78154714351b741b460946074ba7194b732753254b142b140b1b4609460)) = box21995_7_gram111_run32 := by decide +kernel

private theorem box21995_7_gram111_run : box21995_7_gram109_right.bind (run row21995Orientation.signs 59 0x74909470974074ba97b8975470547453437297b174b140b1b78154714351b741b460946074ba7194b732753254b142b140b1b4609460951074ba97b87385b7327532713240b191b0b690b4607385908360b27532b690b72071203210738598b39083805360b275327032b351b251b051325021505310) = box21995_7_gram111_run32 :=
  run_from_eq row21995Orientation.signs 32 27 0x74909470974074ba97b8975470547453437297b174b140b1b78154714351b741b460946074ba7194b732753254b142b140b1b4609460951074ba97b87385b7327532713240b191b0b690b4607385908360b27532b690b72071203210738598b39083805360b275327032b351b251b051325021505310 box21995_7_gram111_run0_eq (box21995_7_gram111_run32_eq)

def box21995_7_gram111 : Tree 12 := .close 59 0x74909470974074ba97b8975470547453437297b174b140b1b78154714351b741b460946074ba7194b732753254b142b140b1b4609460951074ba97b87385b7327532713240b191b0b690b4607385908360b27532b690b72071203210738598b39083805360b275327032b351b251b051325021505310
private theorem box21995_7_gram111_checked : box21995_7_gram111.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram109_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram111_run (by decide +kernel)

def box21995_7_gram109 : Tree 12 := .split 4 0xb690738585b1b051 0 5 (190611254248866) box21995_7_gram110 box21995_7_gram111
private theorem box21995_7_gram109_checked : box21995_7_gram109.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram108_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram109_run box21995_7_gram109_left_eq box21995_7_gram109_right_eq box21995_7_gram110_checked box21995_7_gram111_checked

private def box21995_7_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram108_right.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_7_gram112_run0 : Option (Grid 12) := box21995_7_gram112_run0Rows.map Grid.ofRows
private theorem box21995_7_gram112_run0_eq : (box21995_7_gram108_right.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_7_gram112_run0 := by decide +kernel

private theorem box21995_7_gram112_run : box21995_7_gram108_right.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_7_gram112_run0 :=
  box21995_7_gram112_run0_eq

private def box21995_7_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram112_run0 0 0 0 5 (190611254248866) false).map Grid.toRows)
private def box21995_7_gram112_left : Option (Grid 12) := box21995_7_gram112_leftRows.map Grid.ofRows
private theorem box21995_7_gram112_left_eq : splitChild? row21995Orientation.signs box21995_7_gram112_run0 0 0 0 5 (190611254248866) false = box21995_7_gram112_left := by decide +kernel

private def box21995_7_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram112_run0 0 0 0 5 (190611254248866) true).map Grid.toRows)
private def box21995_7_gram112_right : Option (Grid 12) := box21995_7_gram112_rightRows.map Grid.ofRows
private theorem box21995_7_gram112_right_eq : splitChild? row21995Orientation.signs box21995_7_gram112_run0 0 0 0 5 (190611254248866) true = box21995_7_gram112_right := by decide +kernel

private def box21995_7_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram112_left.bind (run row21995Orientation.signs 30 0x974174ba97b87194b741b460946074ba60b2b732749191b0b690b460b7207120321097b8738598b360b2b73271327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram113_run0 : Option (Grid 12) := box21995_7_gram113_run0Rows.map Grid.ofRows
private theorem box21995_7_gram113_run0_eq : (box21995_7_gram112_left.bind (run row21995Orientation.signs 30 0x974174ba97b87194b741b460946074ba60b2b732749191b0b690b460b7207120321097b8738598b360b2b73271327032b351b251b051325021505310)) = box21995_7_gram113_run0 := by decide +kernel

private theorem box21995_7_gram113_run : box21995_7_gram112_left.bind (run row21995Orientation.signs 30 0x974174ba97b87194b741b460946074ba60b2b732749191b0b690b460b7207120321097b8738598b360b2b73271327032b351b251b051325021505310) = box21995_7_gram113_run0 :=
  box21995_7_gram113_run0_eq

def box21995_7_gram113 : Tree 12 := .close 30 0x974174ba97b87194b741b460946074ba60b2b732749191b0b690b460b7207120321097b8738598b360b2b73271327032b351b251b051325021505310
private theorem box21995_7_gram113_checked : box21995_7_gram113.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram112_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram113_run (by decide +kernel)

private def box21995_7_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram112_right.bind (run row21995Orientation.signs 32 0x74b1b781b4717451b74174ba719454b1b741b460946074ba97b860b2b7327132749191b0b690b4609460b7207120321097b8738598b385b39083805360b2b7327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram114_run0 : Option (Grid 12) := box21995_7_gram114_run0Rows.map Grid.ofRows
private theorem box21995_7_gram114_run0_eq : (box21995_7_gram112_right.bind (run row21995Orientation.signs 32 0x74b1b781b4717451b74174ba719454b1b741b460946074ba97b860b2b7327132749191b0b690b4609460b7207120321097b8738598b385b39083805360b2b7327032b351b251b051325021505310)) = box21995_7_gram114_run0 := by decide +kernel

private def box21995_7_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram114_run0.bind (run row21995Orientation.signs 7 0x74b1b781b4717451b74174ba7194))).map Grid.toRows)
private def box21995_7_gram114_run32 : Option (Grid 12) := box21995_7_gram114_run32Rows.map Grid.ofRows
private theorem box21995_7_gram114_run32_eq : (box21995_7_gram114_run0.bind (run row21995Orientation.signs 7 0x74b1b781b4717451b74174ba7194)) = box21995_7_gram114_run32 := by decide +kernel

private theorem box21995_7_gram114_run : box21995_7_gram112_right.bind (run row21995Orientation.signs 39 0x74b1b781b4717451b74174ba719454b1b741b460946074ba97b860b2b7327132749191b0b690b4609460b7207120321097b8738598b385b39083805360b2b7327032b351b251b051325021505310) = box21995_7_gram114_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0x74b1b781b4717451b74174ba719454b1b741b460946074ba97b860b2b7327132749191b0b690b4609460b7207120321097b8738598b385b39083805360b2b7327032b351b251b051325021505310 box21995_7_gram114_run0_eq (box21995_7_gram114_run32_eq)

def box21995_7_gram114 : Tree 12 := .close 39 0x74b1b781b4717451b74174ba719454b1b741b460946074ba97b860b2b7327132749191b0b690b4609460b7207120321097b8738598b385b39083805360b2b7327032b351b251b051325021505310
private theorem box21995_7_gram114_checked : box21995_7_gram114.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram112_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram114_run (by decide +kernel)

def box21995_7_gram112 : Tree 12 := .split 2 0xb690b051 0 5 (190611254248866) box21995_7_gram113 box21995_7_gram114
private theorem box21995_7_gram112_checked : box21995_7_gram112.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram108_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram112_run box21995_7_gram112_left_eq box21995_7_gram112_right_eq box21995_7_gram113_checked box21995_7_gram114_checked

def box21995_7_gram108 : Tree 12 := .split 1 0x5310 1 11 (108145086904590) box21995_7_gram109 box21995_7_gram112
private theorem box21995_7_gram108_checked : box21995_7_gram108.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram107_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram108_run box21995_7_gram108_left_eq box21995_7_gram108_right_eq box21995_7_gram109_checked box21995_7_gram112_checked

private def box21995_7_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram107_right.bind (run row21995Orientation.signs 3 0x908380535310))).map Grid.toRows)
private def box21995_7_gram115_run0 : Option (Grid 12) := box21995_7_gram115_run0Rows.map Grid.ofRows
private theorem box21995_7_gram115_run0_eq : (box21995_7_gram107_right.bind (run row21995Orientation.signs 3 0x908380535310)) = box21995_7_gram115_run0 := by decide +kernel

private theorem box21995_7_gram115_run : box21995_7_gram107_right.bind (run row21995Orientation.signs 3 0x908380535310) = box21995_7_gram115_run0 :=
  box21995_7_gram115_run0_eq

private def box21995_7_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram115_run0 0 0 1 11 (108145086904590) false).map Grid.toRows)
private def box21995_7_gram115_left : Option (Grid 12) := box21995_7_gram115_leftRows.map Grid.ofRows
private theorem box21995_7_gram115_left_eq : splitChild? row21995Orientation.signs box21995_7_gram115_run0 0 0 1 11 (108145086904590) false = box21995_7_gram115_left := by decide +kernel

private def box21995_7_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram115_run0 0 0 1 11 (108145086904590) true).map Grid.toRows)
private def box21995_7_gram115_right : Option (Grid 12) := box21995_7_gram115_rightRows.map Grid.ofRows
private theorem box21995_7_gram115_right_eq : splitChild? row21995Orientation.signs box21995_7_gram115_run0 0 0 1 11 (108145086904590) true = box21995_7_gram115_right := by decide +kernel

private def box21995_7_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram115_left.bind (run row21995Orientation.signs 4 0xb690825385b1b051))).map Grid.toRows)
private def box21995_7_gram116_run0 : Option (Grid 12) := box21995_7_gram116_run0Rows.map Grid.ofRows
private theorem box21995_7_gram116_run0_eq : (box21995_7_gram115_left.bind (run row21995Orientation.signs 4 0xb690825385b1b051)) = box21995_7_gram116_run0 := by decide +kernel

private theorem box21995_7_gram116_run : box21995_7_gram115_left.bind (run row21995Orientation.signs 4 0xb690825385b1b051) = box21995_7_gram116_run0 :=
  box21995_7_gram116_run0_eq

private def box21995_7_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram116_run0 0 0 0 5 (201365998345606) false).map Grid.toRows)
private def box21995_7_gram116_left : Option (Grid 12) := box21995_7_gram116_leftRows.map Grid.ofRows
private theorem box21995_7_gram116_left_eq : splitChild? row21995Orientation.signs box21995_7_gram116_run0 0 0 0 5 (201365998345606) false = box21995_7_gram116_left := by decide +kernel

private def box21995_7_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram116_run0 0 0 0 5 (201365998345606) true).map Grid.toRows)
private def box21995_7_gram116_right : Option (Grid 12) := box21995_7_gram116_rightRows.map Grid.ofRows
private theorem box21995_7_gram116_right_eq : splitChild? row21995Orientation.signs box21995_7_gram116_run0 0 0 0 5 (201365998345606) true = box21995_7_gram116_right := by decide +kernel

private def box21995_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram116_left.bind (run row21995Orientation.signs 32 0x817571a4a16485b361b2b382a172813275b174b1a2b1b7a1b281a2718271a69074ba71baa187a1947194a094a164a2b3a0b3b732a091b7819781a690b460946074baa3b873857194a1647532713240b1a891a091a690b460946074ba97b8a1b5a164a5b3a0b361b297627652409192b091b0b690a690b4609460a3b8a0b392839083a8b265b2b7327491978191b0b6909460b7207120321097b8a3b8738598b3908382538053a8b2a0b260b2b7327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram117_run0 : Option (Grid 12) := box21995_7_gram117_run0Rows.map Grid.ofRows
private theorem box21995_7_gram117_run0_eq : (box21995_7_gram116_left.bind (run row21995Orientation.signs 32 0x817571a4a16485b361b2b382a172813275b174b1a2b1b7a1b281a2718271a69074ba71baa187a1947194a094a164a2b3a0b3b732a091b7819781a690b460946074baa3b873857194a1647532713240b1a891a091a690b460946074ba97b8a1b5a164a5b3a0b361b297627652409192b091b0b690a690b4609460a3b8a0b392839083a8b265b2b7327491978191b0b6909460b7207120321097b8a3b8738598b3908382538053a8b2a0b260b2b7327032b351b251b051325021505310)) = box21995_7_gram117_run0 := by decide +kernel

private def box21995_7_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram117_run0.bind (run row21995Orientation.signs 32 0x817571a4a16485b361b2b382a172813275b174b1a2b1b7a1b281a2718271a69074ba71baa187a1947194a094a164a2b3a0b3b732a091b7819781a690b460946074baa3b873857194a1647532713240b1a891a091a690b460946074ba97b8a1b5a164a5b3a0b361b297627652409192b091b0b690a690b4609460a3b8))).map Grid.toRows)
private def box21995_7_gram117_run32 : Option (Grid 12) := box21995_7_gram117_run32Rows.map Grid.ofRows
private theorem box21995_7_gram117_run32_eq : (box21995_7_gram117_run0.bind (run row21995Orientation.signs 32 0x817571a4a16485b361b2b382a172813275b174b1a2b1b7a1b281a2718271a69074ba71baa187a1947194a094a164a2b3a0b3b732a091b7819781a690b460946074baa3b873857194a1647532713240b1a891a091a690b460946074ba97b8a1b5a164a5b3a0b361b297627652409192b091b0b690a690b4609460a3b8)) = box21995_7_gram117_run32 := by decide +kernel

private def box21995_7_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram117_run32.bind (run row21995Orientation.signs 30 0x817571a4a16485b361b2b382a172813275b174b1a2b1b7a1b281a2718271a69074ba71baa187a1947194a094a164a2b3a0b3b732a091b7819781a690))).map Grid.toRows)
private def box21995_7_gram117_run64 : Option (Grid 12) := box21995_7_gram117_run64Rows.map Grid.ofRows
private theorem box21995_7_gram117_run64_eq : (box21995_7_gram117_run32.bind (run row21995Orientation.signs 30 0x817571a4a16485b361b2b382a172813275b174b1a2b1b7a1b281a2718271a69074ba71baa187a1947194a094a164a2b3a0b3b732a091b7819781a690)) = box21995_7_gram117_run64 := by decide +kernel

private theorem box21995_7_gram117_run : box21995_7_gram116_left.bind (run row21995Orientation.signs 94 0x817571a4a16485b361b2b382a172813275b174b1a2b1b7a1b281a2718271a69074ba71baa187a1947194a094a164a2b3a0b3b732a091b7819781a690b460946074baa3b873857194a1647532713240b1a891a091a690b460946074ba97b8a1b5a164a5b3a0b361b297627652409192b091b0b690a690b4609460a3b8a0b392839083a8b265b2b7327491978191b0b6909460b7207120321097b8a3b8738598b3908382538053a8b2a0b260b2b7327032b351b251b051325021505310) = box21995_7_gram117_run64 :=
  run_from_eq row21995Orientation.signs 32 62 0x817571a4a16485b361b2b382a172813275b174b1a2b1b7a1b281a2718271a69074ba71baa187a1947194a094a164a2b3a0b3b732a091b7819781a690b460946074baa3b873857194a1647532713240b1a891a091a690b460946074ba97b8a1b5a164a5b3a0b361b297627652409192b091b0b690a690b4609460a3b8a0b392839083a8b265b2b7327491978191b0b6909460b7207120321097b8a3b8738598b3908382538053a8b2a0b260b2b7327032b351b251b051325021505310 box21995_7_gram117_run0_eq (run_from_eq row21995Orientation.signs 32 30 0x817571a4a16485b361b2b382a172813275b174b1a2b1b7a1b281a2718271a69074ba71baa187a1947194a094a164a2b3a0b3b732a091b7819781a690b460946074baa3b873857194a1647532713240b1a891a091a690b460946074ba97b8a1b5a164a5b3a0b361b297627652409192b091b0b690a690b4609460a3b8 box21995_7_gram117_run32_eq (box21995_7_gram117_run64_eq))

def box21995_7_gram117 : Tree 12 := .close 94 0x817571a4a16485b361b2b382a172813275b174b1a2b1b7a1b281a2718271a69074ba71baa187a1947194a094a164a2b3a0b3b732a091b7819781a690b460946074baa3b873857194a1647532713240b1a891a091a690b460946074ba97b8a1b5a164a5b3a0b361b297627652409192b091b0b690a690b4609460a3b8a0b392839083a8b265b2b7327491978191b0b6909460b7207120321097b8a3b8738598b3908382538053a8b2a0b260b2b7327032b351b251b051325021505310
private theorem box21995_7_gram117_checked : box21995_7_gram117.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram116_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram117_run (by decide +kernel)

private def box21995_7_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram116_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a194a164a89191b0a6909460b720a1b5a164a5b3a2b3908361b260b2b7327132409191b0b690a6909460a0b9a3b8738598b39083b25381538053a8b2a0b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram118_run0 : Option (Grid 12) := box21995_7_gram118_run0Rows.map Grid.ofRows
private theorem box21995_7_gram118_run0_eq : (box21995_7_gram116_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a194a164a89191b0a6909460b720a1b5a164a5b3a2b3908361b260b2b7327132409191b0b690a6909460a0b9a3b8738598b39083b25381538053a8b2a0b2b351b251b051325021505310)) = box21995_7_gram118_run0 := by decide +kernel

private def box21995_7_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram118_run0.bind (run row21995Orientation.signs 9 0xa271a23171baa3b8a194a164a89191b0a690))).map Grid.toRows)
private def box21995_7_gram118_run32 : Option (Grid 12) := box21995_7_gram118_run32Rows.map Grid.ofRows
private theorem box21995_7_gram118_run32_eq : (box21995_7_gram118_run0.bind (run row21995Orientation.signs 9 0xa271a23171baa3b8a194a164a89191b0a690)) = box21995_7_gram118_run32 := by decide +kernel

private theorem box21995_7_gram118_run : box21995_7_gram116_right.bind (run row21995Orientation.signs 41 0xa271a23171baa3b8a194a164a89191b0a6909460b720a1b5a164a5b3a2b3908361b260b2b7327132409191b0b690a6909460a0b9a3b8738598b39083b25381538053a8b2a0b2b351b251b051325021505310) = box21995_7_gram118_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xa271a23171baa3b8a194a164a89191b0a6909460b720a1b5a164a5b3a2b3908361b260b2b7327132409191b0b690a6909460a0b9a3b8738598b39083b25381538053a8b2a0b2b351b251b051325021505310 box21995_7_gram118_run0_eq (box21995_7_gram118_run32_eq)

def box21995_7_gram118 : Tree 12 := .close 41 0xa271a23171baa3b8a194a164a89191b0a6909460b720a1b5a164a5b3a2b3908361b260b2b7327132409191b0b690a6909460a0b9a3b8738598b39083b25381538053a8b2a0b2b351b251b051325021505310
private theorem box21995_7_gram118_checked : box21995_7_gram118.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram116_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram118_run (by decide +kernel)

def box21995_7_gram116 : Tree 12 := .split 4 0xb690825385b1b051 0 5 (201365998345606) box21995_7_gram117 box21995_7_gram118
private theorem box21995_7_gram116_checked : box21995_7_gram116.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram115_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram116_run box21995_7_gram116_left_eq box21995_7_gram116_right_eq box21995_7_gram117_checked box21995_7_gram118_checked

private def box21995_7_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram115_right.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_7_gram119_run0 : Option (Grid 12) := box21995_7_gram119_run0Rows.map Grid.ofRows
private theorem box21995_7_gram119_run0_eq : (box21995_7_gram115_right.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_7_gram119_run0 := by decide +kernel

private theorem box21995_7_gram119_run : box21995_7_gram115_right.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_7_gram119_run0 :=
  box21995_7_gram119_run0_eq

private def box21995_7_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram119_run0 0 0 0 5 (201365998345606) false).map Grid.toRows)
private def box21995_7_gram119_left : Option (Grid 12) := box21995_7_gram119_leftRows.map Grid.ofRows
private theorem box21995_7_gram119_left_eq : splitChild? row21995Orientation.signs box21995_7_gram119_run0 0 0 0 5 (201365998345606) false = box21995_7_gram119_left := by decide +kernel

private def box21995_7_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram119_run0 0 0 0 5 (201365998345606) true).map Grid.toRows)
private def box21995_7_gram119_right : Option (Grid 12) := box21995_7_gram119_rightRows.map Grid.ofRows
private theorem box21995_7_gram119_right_eq : splitChild? row21995Orientation.signs box21995_7_gram119_run0 0 0 0 5 (201365998345606) true = box21995_7_gram119_right := by decide +kernel

private def box21995_7_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram119_left.bind (run row21995Orientation.signs 32 0x974074ba97b8b7a47094975497b3745354714351b741b460946074ba7194b73254b140b17491b690b46074ba97b8738560b2b732753291b0b690b4909460b720712095103210738598b385b390838053705360b27032b351b251b05121505310))).map Grid.toRows)
private def box21995_7_gram120_run0 : Option (Grid 12) := box21995_7_gram120_run0Rows.map Grid.ofRows
private theorem box21995_7_gram120_run0_eq : (box21995_7_gram119_left.bind (run row21995Orientation.signs 32 0x974074ba97b8b7a47094975497b3745354714351b741b460946074ba7194b73254b140b17491b690b46074ba97b8738560b2b732753291b0b690b4909460b720712095103210738598b385b390838053705360b27032b351b251b05121505310)) = box21995_7_gram120_run0 := by decide +kernel

private def box21995_7_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram120_run0.bind (run row21995Orientation.signs 16 0x974074ba97b8b7a47094975497b3745354714351b741b460946074ba7194b732))).map Grid.toRows)
private def box21995_7_gram120_run32 : Option (Grid 12) := box21995_7_gram120_run32Rows.map Grid.ofRows
private theorem box21995_7_gram120_run32_eq : (box21995_7_gram120_run0.bind (run row21995Orientation.signs 16 0x974074ba97b8b7a47094975497b3745354714351b741b460946074ba7194b732)) = box21995_7_gram120_run32 := by decide +kernel

private theorem box21995_7_gram120_run : box21995_7_gram119_left.bind (run row21995Orientation.signs 48 0x974074ba97b8b7a47094975497b3745354714351b741b460946074ba7194b73254b140b17491b690b46074ba97b8738560b2b732753291b0b690b4909460b720712095103210738598b385b390838053705360b27032b351b251b05121505310) = box21995_7_gram120_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0x974074ba97b8b7a47094975497b3745354714351b741b460946074ba7194b73254b140b17491b690b46074ba97b8738560b2b732753291b0b690b4909460b720712095103210738598b385b390838053705360b27032b351b251b05121505310 box21995_7_gram120_run0_eq (box21995_7_gram120_run32_eq)

def box21995_7_gram120 : Tree 12 := .close 48 0x974074ba97b8b7a47094975497b3745354714351b741b460946074ba7194b73254b140b17491b690b46074ba97b8738560b2b732753291b0b690b4909460b720712095103210738598b385b390838053705360b27032b351b251b05121505310
private theorem box21995_7_gram120_checked : box21995_7_gram120.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram119_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram120_run (by decide +kernel)

private def box21995_7_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram119_right.bind (run row21995Orientation.signs 32 0xa187a1947194a854a5b154b1849197815471845191b0b460946084ba74ba71ba97b8a164849390838153a8b261b260b2b732713254b1409143b091b0b690a690b490b4609460b720a0b9738598b385b39083b2538053a0b260b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram121_run0 : Option (Grid 12) := box21995_7_gram121_run0Rows.map Grid.ofRows
private theorem box21995_7_gram121_run0_eq : (box21995_7_gram119_right.bind (run row21995Orientation.signs 32 0xa187a1947194a854a5b154b1849197815471845191b0b460946084ba74ba71ba97b8a164849390838153a8b261b260b2b732713254b1409143b091b0b690a690b490b4609460b720a0b9738598b385b39083b2538053a0b260b2b351b251b051325021505310)) = box21995_7_gram121_run0 := by decide +kernel

private def box21995_7_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram121_run0.bind (run row21995Orientation.signs 19 0xa187a1947194a854a5b154b1849197815471845191b0b460946084ba74ba71ba97b8a1648493))).map Grid.toRows)
private def box21995_7_gram121_run32 : Option (Grid 12) := box21995_7_gram121_run32Rows.map Grid.ofRows
private theorem box21995_7_gram121_run32_eq : (box21995_7_gram121_run0.bind (run row21995Orientation.signs 19 0xa187a1947194a854a5b154b1849197815471845191b0b460946084ba74ba71ba97b8a1648493)) = box21995_7_gram121_run32 := by decide +kernel

private theorem box21995_7_gram121_run : box21995_7_gram119_right.bind (run row21995Orientation.signs 51 0xa187a1947194a854a5b154b1849197815471845191b0b460946084ba74ba71ba97b8a164849390838153a8b261b260b2b732713254b1409143b091b0b690a690b490b4609460b720a0b9738598b385b39083b2538053a0b260b2b351b251b051325021505310) = box21995_7_gram121_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0xa187a1947194a854a5b154b1849197815471845191b0b460946084ba74ba71ba97b8a164849390838153a8b261b260b2b732713254b1409143b091b0b690a690b490b4609460b720a0b9738598b385b39083b2538053a0b260b2b351b251b051325021505310 box21995_7_gram121_run0_eq (box21995_7_gram121_run32_eq)

def box21995_7_gram121 : Tree 12 := .close 51 0xa187a1947194a854a5b154b1849197815471845191b0b460946084ba74ba71ba97b8a164849390838153a8b261b260b2b732713254b1409143b091b0b690a690b490b4609460b720a0b9738598b385b39083b2538053a0b260b2b351b251b051325021505310
private theorem box21995_7_gram121_checked : box21995_7_gram121.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram119_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram121_run (by decide +kernel)

def box21995_7_gram119 : Tree 12 := .split 2 0xb690b051 0 5 (201365998345606) box21995_7_gram120 box21995_7_gram121
private theorem box21995_7_gram119_checked : box21995_7_gram119.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram115_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram119_run box21995_7_gram119_left_eq box21995_7_gram119_right_eq box21995_7_gram120_checked box21995_7_gram121_checked

def box21995_7_gram115 : Tree 12 := .split 3 0x908380535310 1 11 (108145086904590) box21995_7_gram116 box21995_7_gram119
private theorem box21995_7_gram115_checked : box21995_7_gram115.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram107_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram115_run box21995_7_gram115_left_eq box21995_7_gram115_right_eq box21995_7_gram116_checked box21995_7_gram119_checked

def box21995_7_gram107 : Tree 12 := .split 1 0x98b1 0 5 (195988626297236) box21995_7_gram108 box21995_7_gram115
theorem box21995_7_gram107_checked : box21995_7_gram107.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram91_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram107_run box21995_7_gram107_left_eq box21995_7_gram107_right_eq box21995_7_gram108_checked box21995_7_gram115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
