module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box05.Bounds

/-! # Gram checks for row 11663 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_5_gram55_run : box11663_5_gram54_left.bind (run row11663Orientation.signs 0 0x0) = box11663_5_gram54_left :=
  run_from_zero row11663Orientation.signs 0 box11663_5_gram54_left

private def box11663_5_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram54_left 0 0 8 11 (-65738790323292) false).map Grid.toRows)
private def box11663_5_gram55_left : Option (Grid 12) := box11663_5_gram55_leftRows.map Grid.ofRows
private theorem box11663_5_gram55_left_eq : splitChild? row11663Orientation.signs box11663_5_gram54_left 0 0 8 11 (-65738790323292) false = box11663_5_gram55_left := by decide +kernel

private def box11663_5_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram54_left 0 0 8 11 (-65738790323292) true).map Grid.toRows)
private def box11663_5_gram55_right : Option (Grid 12) := box11663_5_gram55_rightRows.map Grid.ofRows
private theorem box11663_5_gram55_right_eq : splitChild? row11663Orientation.signs box11663_5_gram54_left 0 0 8 11 (-65738790323292) true = box11663_5_gram55_right := by decide +kernel

private def box11663_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram55_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_5_gram56_run0 : Option (Grid 12) := box11663_5_gram56_run0Rows.map Grid.ofRows
private theorem box11663_5_gram56_run0_eq : (box11663_5_gram55_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_5_gram56_run0 := by decide +kernel

private theorem box11663_5_gram56_run : box11663_5_gram55_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_5_gram56_run0 :=
  box11663_5_gram56_run0_eq

private def box11663_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram56_run0 0 0 0 11 (93160502090557) false).map Grid.toRows)
private def box11663_5_gram56_left : Option (Grid 12) := box11663_5_gram56_leftRows.map Grid.ofRows
private theorem box11663_5_gram56_left_eq : splitChild? row11663Orientation.signs box11663_5_gram56_run0 0 0 0 11 (93160502090557) false = box11663_5_gram56_left := by decide +kernel

private def box11663_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram56_run0 0 0 0 11 (93160502090557) true).map Grid.toRows)
private def box11663_5_gram56_right : Option (Grid 12) := box11663_5_gram56_rightRows.map Grid.ofRows
private theorem box11663_5_gram56_right_eq : splitChild? row11663Orientation.signs box11663_5_gram56_run0 0 0 0 11 (93160502090557) true = box11663_5_gram56_right := by decide +kernel

private def box11663_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram56_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_5_gram57_run0 : Option (Grid 12) := box11663_5_gram57_run0Rows.map Grid.ofRows
private theorem box11663_5_gram57_run0_eq : (box11663_5_gram56_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_5_gram57_run0 := by decide +kernel

private theorem box11663_5_gram57_run : box11663_5_gram56_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_5_gram57_run0 :=
  box11663_5_gram57_run0_eq

private def box11663_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram57_run0 0 0 3 11 (42361172280489) false).map Grid.toRows)
private def box11663_5_gram57_left : Option (Grid 12) := box11663_5_gram57_leftRows.map Grid.ofRows
private theorem box11663_5_gram57_left_eq : splitChild? row11663Orientation.signs box11663_5_gram57_run0 0 0 3 11 (42361172280489) false = box11663_5_gram57_left := by decide +kernel

private def box11663_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram57_run0 0 0 3 11 (42361172280489) true).map Grid.toRows)
private def box11663_5_gram57_right : Option (Grid 12) := box11663_5_gram57_rightRows.map Grid.ofRows
private theorem box11663_5_gram57_right_eq : splitChild? row11663Orientation.signs box11663_5_gram57_run0 0 0 3 11 (42361172280489) true = box11663_5_gram57_right := by decide +kernel

private def box11663_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram57_left.bind (run row11663Orientation.signs 17 0x918381b3b132213032b0b263603232b0b26332b093b682b660b3b26332b0b230b130))).map Grid.toRows)
private def box11663_5_gram58_run0 : Option (Grid 12) := box11663_5_gram58_run0Rows.map Grid.ofRows
private theorem box11663_5_gram58_run0_eq : (box11663_5_gram57_left.bind (run row11663Orientation.signs 17 0x918381b3b132213032b0b263603232b0b26332b093b682b660b3b26332b0b230b130)) = box11663_5_gram58_run0 := by decide +kernel

private theorem box11663_5_gram58_run : box11663_5_gram57_left.bind (run row11663Orientation.signs 17 0x918381b3b132213032b0b263603232b0b26332b093b682b660b3b26332b0b230b130) = box11663_5_gram58_run0 :=
  box11663_5_gram58_run0_eq

private def box11663_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram58_run0 0 0 8 11 (-89116408366095) false).map Grid.toRows)
private def box11663_5_gram58_left : Option (Grid 12) := box11663_5_gram58_leftRows.map Grid.ofRows
private theorem box11663_5_gram58_left_eq : splitChild? row11663Orientation.signs box11663_5_gram58_run0 0 0 8 11 (-89116408366095) false = box11663_5_gram58_left := by decide +kernel

private def box11663_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram58_run0 0 0 8 11 (-89116408366095) true).map Grid.toRows)
private def box11663_5_gram58_right : Option (Grid 12) := box11663_5_gram58_rightRows.map Grid.ofRows
private theorem box11663_5_gram58_right_eq : splitChild? row11663Orientation.signs box11663_5_gram58_run0 0 0 8 11 (-89116408366095) true = box11663_5_gram58_right := by decide +kernel

private def box11663_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram58_left.bind (run row11663Orientation.signs 7 0xb19881939183813093b880b681b3))).map Grid.toRows)
private def box11663_5_gram59_run0 : Option (Grid 12) := box11663_5_gram59_run0Rows.map Grid.ofRows
private theorem box11663_5_gram59_run0_eq : (box11663_5_gram58_left.bind (run row11663Orientation.signs 7 0xb19881939183813093b880b681b3)) = box11663_5_gram59_run0 := by decide +kernel

private theorem box11663_5_gram59_run : box11663_5_gram58_left.bind (run row11663Orientation.signs 7 0xb19881939183813093b880b681b3) = box11663_5_gram59_run0 :=
  box11663_5_gram59_run0_eq

def box11663_5_gram59 : Tree 12 := .close 7 0xb19881939183813093b880b681b3
private theorem box11663_5_gram59_checked : box11663_5_gram59.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram58_left = true :=
  Tree.checkToFrom_close_eq box11663_5_gram59_run (by decide +kernel)

private def box11663_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram58_right.bind (run row11663Orientation.signs 9 0xb192b1329132923193b892b8b286928682b3))).map Grid.toRows)
private def box11663_5_gram60_run0 : Option (Grid 12) := box11663_5_gram60_run0Rows.map Grid.ofRows
private theorem box11663_5_gram60_run0_eq : (box11663_5_gram58_right.bind (run row11663Orientation.signs 9 0xb192b1329132923193b892b8b286928682b3)) = box11663_5_gram60_run0 := by decide +kernel

private theorem box11663_5_gram60_run : box11663_5_gram58_right.bind (run row11663Orientation.signs 9 0xb192b1329132923193b892b8b286928682b3) = box11663_5_gram60_run0 :=
  box11663_5_gram60_run0_eq

def box11663_5_gram60 : Tree 12 := .close 9 0xb192b1329132923193b892b8b286928682b3
private theorem box11663_5_gram60_checked : box11663_5_gram60.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram58_right = true :=
  Tree.checkToFrom_close_eq box11663_5_gram60_run (by decide +kernel)

def box11663_5_gram58 : Tree 12 := .split 17 0x918381b3b132213032b0b263603232b0b26332b093b682b660b3b26332b0b230b130 8 11 (-89116408366095) box11663_5_gram59 box11663_5_gram60
private theorem box11663_5_gram58_checked : box11663_5_gram58.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram57_left = true :=
  Tree.checkToFrom_split_eq box11663_5_gram58_run box11663_5_gram58_left_eq box11663_5_gram58_right_eq box11663_5_gram59_checked box11663_5_gram60_checked

private def box11663_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram57_right.bind (run row11663Orientation.signs 11 0x603232b0b26332b0b26332b081b360b3b26332b0b130))).map Grid.toRows)
private def box11663_5_gram61_run0 : Option (Grid 12) := box11663_5_gram61_run0Rows.map Grid.ofRows
private theorem box11663_5_gram61_run0_eq : (box11663_5_gram57_right.bind (run row11663Orientation.signs 11 0x603232b0b26332b0b26332b081b360b3b26332b0b130)) = box11663_5_gram61_run0 := by decide +kernel

private theorem box11663_5_gram61_run : box11663_5_gram57_right.bind (run row11663Orientation.signs 11 0x603232b0b26332b0b26332b081b360b3b26332b0b130) = box11663_5_gram61_run0 :=
  box11663_5_gram61_run0_eq

private def box11663_5_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram61_run0 0 0 8 11 (-89116408366095) false).map Grid.toRows)
private def box11663_5_gram61_left : Option (Grid 12) := box11663_5_gram61_leftRows.map Grid.ofRows
private theorem box11663_5_gram61_left_eq : splitChild? row11663Orientation.signs box11663_5_gram61_run0 0 0 8 11 (-89116408366095) false = box11663_5_gram61_left := by decide +kernel

private def box11663_5_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram61_run0 0 0 8 11 (-89116408366095) true).map Grid.toRows)
private def box11663_5_gram61_right : Option (Grid 12) := box11663_5_gram61_rightRows.map Grid.ofRows
private theorem box11663_5_gram61_right_eq : splitChild? row11663Orientation.signs box11663_5_gram61_run0 0 0 8 11 (-89116408366095) true = box11663_5_gram61_right := by decide +kernel

private def box11663_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram61_left.bind (run row11663Orientation.signs 16 0x923193219130213093b893b69286918382b09380813096b863b890b882b680b6))).map Grid.toRows)
private def box11663_5_gram62_run0 : Option (Grid 12) := box11663_5_gram62_run0Rows.map Grid.ofRows
private theorem box11663_5_gram62_run0_eq : (box11663_5_gram61_left.bind (run row11663Orientation.signs 16 0x923193219130213093b893b69286918382b09380813096b863b890b882b680b6)) = box11663_5_gram62_run0 := by decide +kernel

private theorem box11663_5_gram62_run : box11663_5_gram61_left.bind (run row11663Orientation.signs 16 0x923193219130213093b893b69286918382b09380813096b863b890b882b680b6) = box11663_5_gram62_run0 :=
  box11663_5_gram62_run0_eq

def box11663_5_gram62 : Tree 12 := .close 16 0x923193219130213093b893b69286918382b09380813096b863b890b882b680b6
private theorem box11663_5_gram62_checked : box11663_5_gram62.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram61_left = true :=
  Tree.checkToFrom_close_eq box11663_5_gram62_run (by decide +kernel)

private def box11663_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram61_right.bind (run row11663Orientation.signs 29 0x61b9b19891b681938163936261329231632132b0213061b96198928682b39183b263613232b06130213093b893b6b26332b096b863b8b28682b3))).map Grid.toRows)
private def box11663_5_gram63_run0 : Option (Grid 12) := box11663_5_gram63_run0Rows.map Grid.ofRows
private theorem box11663_5_gram63_run0_eq : (box11663_5_gram61_right.bind (run row11663Orientation.signs 29 0x61b9b19891b681938163936261329231632132b0213061b96198928682b39183b263613232b06130213093b893b6b26332b096b863b8b28682b3)) = box11663_5_gram63_run0 := by decide +kernel

private theorem box11663_5_gram63_run : box11663_5_gram61_right.bind (run row11663Orientation.signs 29 0x61b9b19891b681938163936261329231632132b0213061b96198928682b39183b263613232b06130213093b893b6b26332b096b863b8b28682b3) = box11663_5_gram63_run0 :=
  box11663_5_gram63_run0_eq

def box11663_5_gram63 : Tree 12 := .close 29 0x61b9b19891b681938163936261329231632132b0213061b96198928682b39183b263613232b06130213093b893b6b26332b096b863b8b28682b3
private theorem box11663_5_gram63_checked : box11663_5_gram63.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram61_right = true :=
  Tree.checkToFrom_close_eq box11663_5_gram63_run (by decide +kernel)

def box11663_5_gram61 : Tree 12 := .split 11 0x603232b0b26332b0b26332b081b360b3b26332b0b130 8 11 (-89116408366095) box11663_5_gram62 box11663_5_gram63
private theorem box11663_5_gram61_checked : box11663_5_gram61.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram57_right = true :=
  Tree.checkToFrom_split_eq box11663_5_gram61_run box11663_5_gram61_left_eq box11663_5_gram61_right_eq box11663_5_gram62_checked box11663_5_gram63_checked

def box11663_5_gram57 : Tree 12 := .split 1 0x90b6 3 11 (42361172280489) box11663_5_gram58 box11663_5_gram61
private theorem box11663_5_gram57_checked : box11663_5_gram57.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram56_left = true :=
  Tree.checkToFrom_split_eq box11663_5_gram57_run box11663_5_gram57_left_eq box11663_5_gram57_right_eq box11663_5_gram58_checked box11663_5_gram61_checked

private def box11663_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram56_right.bind (run row11663Orientation.signs 21 0x32b0b320b26332b0b230b320b26332b0b230b320b26332b0b320b26332b0b230b26332b0b26332b0b230))).map Grid.toRows)
private def box11663_5_gram64_run0 : Option (Grid 12) := box11663_5_gram64_run0Rows.map Grid.ofRows
private theorem box11663_5_gram64_run0_eq : (box11663_5_gram56_right.bind (run row11663Orientation.signs 21 0x32b0b320b26332b0b230b320b26332b0b230b320b26332b0b320b26332b0b230b26332b0b26332b0b230)) = box11663_5_gram64_run0 := by decide +kernel

private theorem box11663_5_gram64_run : box11663_5_gram56_right.bind (run row11663Orientation.signs 21 0x32b0b320b26332b0b230b320b26332b0b230b320b26332b0b320b26332b0b230b26332b0b26332b0b230) = box11663_5_gram64_run0 :=
  box11663_5_gram64_run0_eq

private def box11663_5_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram64_run0 0 0 8 11 (-89116408366095) false).map Grid.toRows)
private def box11663_5_gram64_left : Option (Grid 12) := box11663_5_gram64_leftRows.map Grid.ofRows
private theorem box11663_5_gram64_left_eq : splitChild? row11663Orientation.signs box11663_5_gram64_run0 0 0 8 11 (-89116408366095) false = box11663_5_gram64_left := by decide +kernel

private def box11663_5_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram64_run0 0 0 8 11 (-89116408366095) true).map Grid.toRows)
private def box11663_5_gram64_right : Option (Grid 12) := box11663_5_gram64_rightRows.map Grid.ofRows
private theorem box11663_5_gram64_right_eq : splitChild? row11663Orientation.signs box11663_5_gram64_run0 0 0 8 11 (-89116408366095) true = box11663_5_gram64_right := by decide +kernel

private def box11663_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram64_left.bind (run row11663Orientation.signs 6 0xb32032b882b6b28682b0b230))).map Grid.toRows)
private def box11663_5_gram65_run0 : Option (Grid 12) := box11663_5_gram65_run0Rows.map Grid.ofRows
private theorem box11663_5_gram65_run0_eq : (box11663_5_gram64_left.bind (run row11663Orientation.signs 6 0xb32032b882b6b28682b0b230)) = box11663_5_gram65_run0 := by decide +kernel

private theorem box11663_5_gram65_run : box11663_5_gram64_left.bind (run row11663Orientation.signs 6 0xb32032b882b6b28682b0b230) = box11663_5_gram65_run0 :=
  box11663_5_gram65_run0_eq

def box11663_5_gram65 : Tree 12 := .close 6 0xb32032b882b6b28682b0b230
private theorem box11663_5_gram65_checked : box11663_5_gram65.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram64_left = true :=
  Tree.checkToFrom_close_eq box11663_5_gram65_run (by decide +kernel)

private def box11663_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram64_right.bind (run row11663Orientation.signs 9 0x826363b232b0b230b32032b882b6b28682b3))).map Grid.toRows)
private def box11663_5_gram66_run0 : Option (Grid 12) := box11663_5_gram66_run0Rows.map Grid.ofRows
private theorem box11663_5_gram66_run0_eq : (box11663_5_gram64_right.bind (run row11663Orientation.signs 9 0x826363b232b0b230b32032b882b6b28682b3)) = box11663_5_gram66_run0 := by decide +kernel

private theorem box11663_5_gram66_run : box11663_5_gram64_right.bind (run row11663Orientation.signs 9 0x826363b232b0b230b32032b882b6b28682b3) = box11663_5_gram66_run0 :=
  box11663_5_gram66_run0_eq

def box11663_5_gram66 : Tree 12 := .close 9 0x826363b232b0b230b32032b882b6b28682b3
private theorem box11663_5_gram66_checked : box11663_5_gram66.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram64_right = true :=
  Tree.checkToFrom_close_eq box11663_5_gram66_run (by decide +kernel)

def box11663_5_gram64 : Tree 12 := .split 21 0x32b0b320b26332b0b230b320b26332b0b230b320b26332b0b320b26332b0b230b26332b0b26332b0b230 8 11 (-89116408366095) box11663_5_gram65 box11663_5_gram66
private theorem box11663_5_gram64_checked : box11663_5_gram64.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram56_right = true :=
  Tree.checkToFrom_split_eq box11663_5_gram64_run box11663_5_gram64_left_eq box11663_5_gram64_right_eq box11663_5_gram65_checked box11663_5_gram66_checked

def box11663_5_gram56 : Tree 12 := .split 1 0x96b8 0 11 (93160502090557) box11663_5_gram57 box11663_5_gram64
private theorem box11663_5_gram56_checked : box11663_5_gram56.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram55_left = true :=
  Tree.checkToFrom_split_eq box11663_5_gram56_run box11663_5_gram56_left_eq box11663_5_gram56_right_eq box11663_5_gram57_checked box11663_5_gram64_checked

private def box11663_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram55_right.bind (run row11663Orientation.signs 32 0x9321213032b8b2968296928682b3b26382632163913292312130321096b891632163613221303210639861989286819382638163216332b06130213093b860b86398619882b6b89681939183b2638163603232b0613096b893b860b86398b896b263603232b096b893b86398b896b263326096b893b860b86398b89696b893b893b6b89696b8))).map Grid.toRows)
private def box11663_5_gram67_run0 : Option (Grid 12) := box11663_5_gram67_run0Rows.map Grid.ofRows
private theorem box11663_5_gram67_run0_eq : (box11663_5_gram55_right.bind (run row11663Orientation.signs 32 0x9321213032b8b2968296928682b3b26382632163913292312130321096b891632163613221303210639861989286819382638163216332b06130213093b860b86398619882b6b89681939183b2638163603232b0613096b893b860b86398b896b263603232b096b893b86398b896b263326096b893b860b86398b89696b893b893b6b89696b8)) = box11663_5_gram67_run0 := by decide +kernel

private def box11663_5_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram67_run0.bind (run row11663Orientation.signs 32 0x9321213032b8b2968296928682b3b26382632163913292312130321096b891632163613221303210639861989286819382638163216332b06130213093b860b86398619882b6))).map Grid.toRows)
private def box11663_5_gram67_run32 : Option (Grid 12) := box11663_5_gram67_run32Rows.map Grid.ofRows
private theorem box11663_5_gram67_run32_eq : (box11663_5_gram67_run0.bind (run row11663Orientation.signs 32 0x9321213032b8b2968296928682b3b26382632163913292312130321096b891632163613221303210639861989286819382638163216332b06130213093b860b86398619882b6)) = box11663_5_gram67_run32 := by decide +kernel

private def box11663_5_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_gram67_run32.bind (run row11663Orientation.signs 3 0x9321213032b8))).map Grid.toRows)
private def box11663_5_gram67_run64 : Option (Grid 12) := box11663_5_gram67_run64Rows.map Grid.ofRows
private theorem box11663_5_gram67_run64_eq : (box11663_5_gram67_run32.bind (run row11663Orientation.signs 3 0x9321213032b8)) = box11663_5_gram67_run64 := by decide +kernel

private theorem box11663_5_gram67_run : box11663_5_gram55_right.bind (run row11663Orientation.signs 67 0x9321213032b8b2968296928682b3b26382632163913292312130321096b891632163613221303210639861989286819382638163216332b06130213093b860b86398619882b6b89681939183b2638163603232b0613096b893b860b86398b896b263603232b096b893b86398b896b263326096b893b860b86398b89696b893b893b6b89696b8) = box11663_5_gram67_run64 :=
  run_from_eq row11663Orientation.signs 32 35 0x9321213032b8b2968296928682b3b26382632163913292312130321096b891632163613221303210639861989286819382638163216332b06130213093b860b86398619882b6b89681939183b2638163603232b0613096b893b860b86398b896b263603232b096b893b86398b896b263326096b893b860b86398b89696b893b893b6b89696b8 box11663_5_gram67_run0_eq (run_from_eq row11663Orientation.signs 32 3 0x9321213032b8b2968296928682b3b26382632163913292312130321096b891632163613221303210639861989286819382638163216332b06130213093b860b86398619882b6 box11663_5_gram67_run32_eq (box11663_5_gram67_run64_eq))

def box11663_5_gram67 : Tree 12 := .close 67 0x9321213032b8b2968296928682b3b26382632163913292312130321096b891632163613221303210639861989286819382638163216332b06130213093b860b86398619882b6b89681939183b2638163603232b0613096b893b860b86398b896b263603232b096b893b86398b896b263326096b893b860b86398b89696b893b893b6b89696b8
private theorem box11663_5_gram67_checked : box11663_5_gram67.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram55_right = true :=
  Tree.checkToFrom_close_eq box11663_5_gram67_run (by decide +kernel)

def box11663_5_gram55 : Tree 12 := .split 0 0x0 8 11 (-65738790323292) box11663_5_gram56 box11663_5_gram67
theorem box11663_5_gram55_checked : box11663_5_gram55.checkToFrom row11663Orientation.signs (fun _ => false) box11663_5_gram54_left = true :=
  Tree.checkToFrom_split_eq box11663_5_gram55_run box11663_5_gram55_left_eq box11663_5_gram55_right_eq box11663_5_gram56_checked box11663_5_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
