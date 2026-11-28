module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_26_gram808_run : box12112_26_gram807_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram807_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram807_left

private def box12112_26_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram807_left 0 0 3 6 (90857651920362) false).map Grid.toRows)
private def box12112_26_gram808_left : Option (Grid 12) := box12112_26_gram808_leftRows.map Grid.ofRows
private theorem box12112_26_gram808_left_eq : splitChild? row12112Orientation.signs box12112_26_gram807_left 0 0 3 6 (90857651920362) false = box12112_26_gram808_left := by decide +kernel

private def box12112_26_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram807_left 0 0 3 6 (90857651920362) true).map Grid.toRows)
private def box12112_26_gram808_right : Option (Grid 12) := box12112_26_gram808_rightRows.map Grid.ofRows
private theorem box12112_26_gram808_right_eq : splitChild? row12112Orientation.signs box12112_26_gram807_left 0 0 3 6 (90857651920362) true = box12112_26_gram808_right := by decide +kernel

private theorem box12112_26_gram809_run : box12112_26_gram808_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram808_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram808_left

private def box12112_26_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram808_left 0 0 2 8 (-186138645909634) false).map Grid.toRows)
private def box12112_26_gram809_left : Option (Grid 12) := box12112_26_gram809_leftRows.map Grid.ofRows
private theorem box12112_26_gram809_left_eq : splitChild? row12112Orientation.signs box12112_26_gram808_left 0 0 2 8 (-186138645909634) false = box12112_26_gram809_left := by decide +kernel

private def box12112_26_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram808_left 0 0 2 8 (-186138645909634) true).map Grid.toRows)
private def box12112_26_gram809_right : Option (Grid 12) := box12112_26_gram809_rightRows.map Grid.ofRows
private theorem box12112_26_gram809_right_eq : splitChild? row12112Orientation.signs box12112_26_gram808_left 0 0 2 8 (-186138645909634) true = box12112_26_gram809_right := by decide +kernel

private def box12112_26_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram809_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_26_gram810_run0 : Option (Grid 12) := box12112_26_gram810_run0Rows.map Grid.ofRows
private theorem box12112_26_gram810_run0_eq : (box12112_26_gram809_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_26_gram810_run0 := by decide +kernel

private theorem box12112_26_gram810_run : box12112_26_gram809_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_26_gram810_run0 :=
  box12112_26_gram810_run0_eq

def box12112_26_gram810 : Tree 12 := .close 1 0x8120
private theorem box12112_26_gram810_checked : box12112_26_gram810.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram809_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram810_run (by decide +kernel)

private theorem box12112_26_gram811_run : box12112_26_gram809_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram809_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram809_right

private def box12112_26_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram809_right 0 0 2 3 (47408990665168) false).map Grid.toRows)
private def box12112_26_gram811_left : Option (Grid 12) := box12112_26_gram811_leftRows.map Grid.ofRows
private theorem box12112_26_gram811_left_eq : splitChild? row12112Orientation.signs box12112_26_gram809_right 0 0 2 3 (47408990665168) false = box12112_26_gram811_left := by decide +kernel

private def box12112_26_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram809_right 0 0 2 3 (47408990665168) true).map Grid.toRows)
private def box12112_26_gram811_right : Option (Grid 12) := box12112_26_gram811_rightRows.map Grid.ofRows
private theorem box12112_26_gram811_right_eq : splitChild? row12112Orientation.signs box12112_26_gram809_right 0 0 2 3 (47408990665168) true = box12112_26_gram811_right := by decide +kernel

private def box12112_26_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram811_left.bind (run row12112Orientation.signs 7 0xb173a7b272835162653261322130))).map Grid.toRows)
private def box12112_26_gram812_run0 : Option (Grid 12) := box12112_26_gram812_run0Rows.map Grid.ofRows
private theorem box12112_26_gram812_run0_eq : (box12112_26_gram811_left.bind (run row12112Orientation.signs 7 0xb173a7b272835162653261322130)) = box12112_26_gram812_run0 := by decide +kernel

private theorem box12112_26_gram812_run : box12112_26_gram811_left.bind (run row12112Orientation.signs 7 0xb173a7b272835162653261322130) = box12112_26_gram812_run0 :=
  box12112_26_gram812_run0_eq

private def box12112_26_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram812_run0 0 0 3 6 (79065890324188) false).map Grid.toRows)
private def box12112_26_gram812_left : Option (Grid 12) := box12112_26_gram812_leftRows.map Grid.ofRows
private theorem box12112_26_gram812_left_eq : splitChild? row12112Orientation.signs box12112_26_gram812_run0 0 0 3 6 (79065890324188) false = box12112_26_gram812_left := by decide +kernel

private def box12112_26_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram812_run0 0 0 3 6 (79065890324188) true).map Grid.toRows)
private def box12112_26_gram812_right : Option (Grid 12) := box12112_26_gram812_rightRows.map Grid.ofRows
private theorem box12112_26_gram812_right_eq : splitChild? row12112Orientation.signs box12112_26_gram812_run0 0 0 3 6 (79065890324188) true = box12112_26_gram812_right := by decide +kernel

private theorem box12112_26_gram813_run : box12112_26_gram812_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram812_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram812_left

private def box12112_26_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram812_left 0 0 2 8 (-174820334923398) false).map Grid.toRows)
private def box12112_26_gram813_left : Option (Grid 12) := box12112_26_gram813_leftRows.map Grid.ofRows
private theorem box12112_26_gram813_left_eq : splitChild? row12112Orientation.signs box12112_26_gram812_left 0 0 2 8 (-174820334923398) false = box12112_26_gram813_left := by decide +kernel

private def box12112_26_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram812_left 0 0 2 8 (-174820334923398) true).map Grid.toRows)
private def box12112_26_gram813_right : Option (Grid 12) := box12112_26_gram813_rightRows.map Grid.ofRows
private theorem box12112_26_gram813_right_eq : splitChild? row12112Orientation.signs box12112_26_gram812_left 0 0 2 8 (-174820334923398) true = box12112_26_gram813_right := by decide +kernel

private def box12112_26_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram813_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_26_gram814_run0 : Option (Grid 12) := box12112_26_gram814_run0Rows.map Grid.ofRows
private theorem box12112_26_gram814_run0_eq : (box12112_26_gram813_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_26_gram814_run0 := by decide +kernel

private theorem box12112_26_gram814_run : box12112_26_gram813_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_26_gram814_run0 :=
  box12112_26_gram814_run0_eq

def box12112_26_gram814 : Tree 12 := .close 1 0x8120
private theorem box12112_26_gram814_checked : box12112_26_gram814.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram813_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram814_run (by decide +kernel)

private def box12112_26_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram813_right.bind (run row12112Orientation.signs 32 0xa3b772857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b263b372b3627632653272857563b263516353827632))).map Grid.toRows)
private def box12112_26_gram815_run0 : Option (Grid 12) := box12112_26_gram815_run0Rows.map Grid.ofRows
private theorem box12112_26_gram815_run0_eq : (box12112_26_gram813_right.bind (run row12112Orientation.signs 32 0xa3b772857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b263b372b3627632653272857563b263516353827632)) = box12112_26_gram815_run0 := by decide +kernel

private theorem box12112_26_gram815_run : box12112_26_gram813_right.bind (run row12112Orientation.signs 32 0xa3b772857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b263b372b3627632653272857563b263516353827632) = box12112_26_gram815_run0 :=
  box12112_26_gram815_run0_eq

private def box12112_26_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram815_run0 0 0 2 3 (37545641383748) false).map Grid.toRows)
private def box12112_26_gram815_left : Option (Grid 12) := box12112_26_gram815_leftRows.map Grid.ofRows
private theorem box12112_26_gram815_left_eq : splitChild? row12112Orientation.signs box12112_26_gram815_run0 0 0 2 3 (37545641383748) false = box12112_26_gram815_left := by decide +kernel

private def box12112_26_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram815_run0 0 0 2 3 (37545641383748) true).map Grid.toRows)
private def box12112_26_gram815_right : Option (Grid 12) := box12112_26_gram815_rightRows.map Grid.ofRows
private theorem box12112_26_gram815_right_eq : splitChild? row12112Orientation.signs box12112_26_gram815_run0 0 0 2 3 (37545641383748) true = box12112_26_gram815_right := by decide +kernel

private def box12112_26_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram815_left.bind (run row12112Orientation.signs 26 0x325151bab583b873b372b362b532b132a132a3b8a2b8a8b5a3b5a2857285b873b5637563b26376b25382b372b362653251322130))).map Grid.toRows)
private def box12112_26_gram816_run0 : Option (Grid 12) := box12112_26_gram816_run0Rows.map Grid.ofRows
private theorem box12112_26_gram816_run0_eq : (box12112_26_gram815_left.bind (run row12112Orientation.signs 26 0x325151bab583b873b372b362b532b132a132a3b8a2b8a8b5a3b5a2857285b873b5637563b26376b25382b372b362653251322130)) = box12112_26_gram816_run0 := by decide +kernel

private theorem box12112_26_gram816_run : box12112_26_gram815_left.bind (run row12112Orientation.signs 26 0x325151bab583b873b372b362b532b132a132a3b8a2b8a8b5a3b5a2857285b873b5637563b26376b25382b372b362653251322130) = box12112_26_gram816_run0 :=
  box12112_26_gram816_run0_eq

def box12112_26_gram816 : Tree 12 := .close 26 0x325151bab583b873b372b362b532b132a132a3b8a2b8a8b5a3b5a2857285b873b5637563b26376b25382b372b362653251322130
private theorem box12112_26_gram816_checked : box12112_26_gram816.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram815_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram816_run (by decide +kernel)

private def box12112_26_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram815_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram817_run0 : Option (Grid 12) := box12112_26_gram817_run0Rows.map Grid.ofRows
private theorem box12112_26_gram817_run0_eq : (box12112_26_gram815_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram817_run0 := by decide +kernel

private theorem box12112_26_gram817_run : box12112_26_gram815_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram817_run0 :=
  box12112_26_gram817_run0_eq

def box12112_26_gram817 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram817_checked : box12112_26_gram817.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram815_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram817_run (by decide +kernel)

def box12112_26_gram815 : Tree 12 := .split 32 0xa3b772857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b263b372b3627632653272857563b263516353827632 2 3 (37545641383748) box12112_26_gram816 box12112_26_gram817
private theorem box12112_26_gram815_checked : box12112_26_gram815.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram813_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram815_run box12112_26_gram815_left_eq box12112_26_gram815_right_eq box12112_26_gram816_checked box12112_26_gram817_checked

def box12112_26_gram813 : Tree 12 := .split 0 0x0 2 8 (-174820334923398) box12112_26_gram814 box12112_26_gram815
private theorem box12112_26_gram813_checked : box12112_26_gram813.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram812_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram813_run box12112_26_gram813_left_eq box12112_26_gram813_right_eq box12112_26_gram814_checked box12112_26_gram815_checked

private def box12112_26_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram812_right.bind (run row12112Orientation.signs 25 0x72857563b26376b2b372b362a3b772857563b26376b2b37272857563b26376b2b372b362b263b37272857563b26376326532))).map Grid.toRows)
private def box12112_26_gram818_run0 : Option (Grid 12) := box12112_26_gram818_run0Rows.map Grid.ofRows
private theorem box12112_26_gram818_run0_eq : (box12112_26_gram812_right.bind (run row12112Orientation.signs 25 0x72857563b26376b2b372b362a3b772857563b26376b2b37272857563b26376b2b372b362b263b37272857563b26376326532)) = box12112_26_gram818_run0 := by decide +kernel

private theorem box12112_26_gram818_run : box12112_26_gram812_right.bind (run row12112Orientation.signs 25 0x72857563b26376b2b372b362a3b772857563b26376b2b37272857563b26376b2b372b362b263b37272857563b26376326532) = box12112_26_gram818_run0 :=
  box12112_26_gram818_run0_eq

private def box12112_26_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram818_run0 0 0 2 8 (-174820334923398) false).map Grid.toRows)
private def box12112_26_gram818_left : Option (Grid 12) := box12112_26_gram818_leftRows.map Grid.ofRows
private theorem box12112_26_gram818_left_eq : splitChild? row12112Orientation.signs box12112_26_gram818_run0 0 0 2 8 (-174820334923398) false = box12112_26_gram818_left := by decide +kernel

private def box12112_26_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram818_run0 0 0 2 8 (-174820334923398) true).map Grid.toRows)
private def box12112_26_gram818_right : Option (Grid 12) := box12112_26_gram818_rightRows.map Grid.ofRows
private theorem box12112_26_gram818_right_eq : splitChild? row12112Orientation.signs box12112_26_gram818_run0 0 0 2 8 (-174820334923398) true = box12112_26_gram818_right := by decide +kernel

private def box12112_26_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram818_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_26_gram819_run0 : Option (Grid 12) := box12112_26_gram819_run0Rows.map Grid.ofRows
private theorem box12112_26_gram819_run0_eq : (box12112_26_gram818_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_26_gram819_run0 := by decide +kernel

private theorem box12112_26_gram819_run : box12112_26_gram818_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_26_gram819_run0 :=
  box12112_26_gram819_run0_eq

def box12112_26_gram819 : Tree 12 := .close 1 0x8120
private theorem box12112_26_gram819_checked : box12112_26_gram819.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram818_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram819_run (by decide +kernel)

private def box12112_26_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram818_right.bind (run row12112Orientation.signs 32 0xb1a4a154b4a354a3b432b13254a1a321432121304310429832b642a5a365a165a2536153b37251324051213054ba51baa6b8a3b8a2b832b67285a865a165b583b8738673b5637563b2635163b372b3626532b132a13261325132a6b853b89286a8b5a285728576b3b583b8738673b5637563b2635163b372b362a63276326532a3b853b8a2b8a8b5728576b3b873b5637563b26376b2b372b362653272857563b26376b253825082b372b362))).map Grid.toRows)
private def box12112_26_gram820_run0 : Option (Grid 12) := box12112_26_gram820_run0Rows.map Grid.ofRows
private theorem box12112_26_gram820_run0_eq : (box12112_26_gram818_right.bind (run row12112Orientation.signs 32 0xb1a4a154b4a354a3b432b13254a1a321432121304310429832b642a5a365a165a2536153b37251324051213054ba51baa6b8a3b8a2b832b67285a865a165b583b8738673b5637563b2635163b372b3626532b132a13261325132a6b853b89286a8b5a285728576b3b583b8738673b5637563b2635163b372b362a63276326532a3b853b8a2b8a8b5728576b3b873b5637563b26376b2b372b362653272857563b26376b253825082b372b362)) = box12112_26_gram820_run0 := by decide +kernel

private def box12112_26_gram820_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram820_run0.bind (run row12112Orientation.signs 32 0xb1a4a154b4a354a3b432b13254a1a321432121304310429832b642a5a365a165a2536153b37251324051213054ba51baa6b8a3b8a2b832b67285a865a165b583b8738673b5637563b2635163b372b3626532b132a13261325132a6b853b89286a8b5a285728576b3b583b873))).map Grid.toRows)
private def box12112_26_gram820_run32 : Option (Grid 12) := box12112_26_gram820_run32Rows.map Grid.ofRows
private theorem box12112_26_gram820_run32_eq : (box12112_26_gram820_run0.bind (run row12112Orientation.signs 32 0xb1a4a154b4a354a3b432b13254a1a321432121304310429832b642a5a365a165a2536153b37251324051213054ba51baa6b8a3b8a2b832b67285a865a165b583b8738673b5637563b2635163b372b3626532b132a13261325132a6b853b89286a8b5a285728576b3b583b873)) = box12112_26_gram820_run32 := by decide +kernel

private def box12112_26_gram820_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram820_run32.bind (run row12112Orientation.signs 22 0xb1a4a154b4a354a3b432b13254a1a321432121304310429832b642a5a365a165a2536153b372513240512130))).map Grid.toRows)
private def box12112_26_gram820_run64 : Option (Grid 12) := box12112_26_gram820_run64Rows.map Grid.ofRows
private theorem box12112_26_gram820_run64_eq : (box12112_26_gram820_run32.bind (run row12112Orientation.signs 22 0xb1a4a154b4a354a3b432b13254a1a321432121304310429832b642a5a365a165a2536153b372513240512130)) = box12112_26_gram820_run64 := by decide +kernel

private theorem box12112_26_gram820_run : box12112_26_gram818_right.bind (run row12112Orientation.signs 86 0xb1a4a154b4a354a3b432b13254a1a321432121304310429832b642a5a365a165a2536153b37251324051213054ba51baa6b8a3b8a2b832b67285a865a165b583b8738673b5637563b2635163b372b3626532b132a13261325132a6b853b89286a8b5a285728576b3b583b8738673b5637563b2635163b372b362a63276326532a3b853b8a2b8a8b5728576b3b873b5637563b26376b2b372b362653272857563b26376b253825082b372b362) = box12112_26_gram820_run64 :=
  run_from_eq row12112Orientation.signs 32 54 0xb1a4a154b4a354a3b432b13254a1a321432121304310429832b642a5a365a165a2536153b37251324051213054ba51baa6b8a3b8a2b832b67285a865a165b583b8738673b5637563b2635163b372b3626532b132a13261325132a6b853b89286a8b5a285728576b3b583b8738673b5637563b2635163b372b362a63276326532a3b853b8a2b8a8b5728576b3b873b5637563b26376b2b372b362653272857563b26376b253825082b372b362 box12112_26_gram820_run0_eq (run_from_eq row12112Orientation.signs 32 22 0xb1a4a154b4a354a3b432b13254a1a321432121304310429832b642a5a365a165a2536153b37251324051213054ba51baa6b8a3b8a2b832b67285a865a165b583b8738673b5637563b2635163b372b3626532b132a13261325132a6b853b89286a8b5a285728576b3b583b873 box12112_26_gram820_run32_eq (box12112_26_gram820_run64_eq))

def box12112_26_gram820 : Tree 12 := .close 86 0xb1a4a154b4a354a3b432b13254a1a321432121304310429832b642a5a365a165a2536153b37251324051213054ba51baa6b8a3b8a2b832b67285a865a165b583b8738673b5637563b2635163b372b3626532b132a13261325132a6b853b89286a8b5a285728576b3b583b8738673b5637563b2635163b372b362a63276326532a3b853b8a2b8a8b5728576b3b873b5637563b26376b2b372b362653272857563b26376b253825082b372b362
private theorem box12112_26_gram820_checked : box12112_26_gram820.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram818_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram820_run (by decide +kernel)

def box12112_26_gram818 : Tree 12 := .split 25 0x72857563b26376b2b372b362a3b772857563b26376b2b37272857563b26376b2b372b362b263b37272857563b26376326532 2 8 (-174820334923398) box12112_26_gram819 box12112_26_gram820
private theorem box12112_26_gram818_checked : box12112_26_gram818.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram812_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram818_run box12112_26_gram818_left_eq box12112_26_gram818_right_eq box12112_26_gram819_checked box12112_26_gram820_checked

def box12112_26_gram812 : Tree 12 := .split 7 0xb173a7b272835162653261322130 3 6 (79065890324188) box12112_26_gram813 box12112_26_gram818
private theorem box12112_26_gram812_checked : box12112_26_gram812.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram811_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram812_run box12112_26_gram812_left_eq box12112_26_gram812_right_eq box12112_26_gram813_checked box12112_26_gram818_checked

private def box12112_26_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram811_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram821_run0 : Option (Grid 12) := box12112_26_gram821_run0Rows.map Grid.ofRows
private theorem box12112_26_gram821_run0_eq : (box12112_26_gram811_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram821_run0 := by decide +kernel

private theorem box12112_26_gram821_run : box12112_26_gram811_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram821_run0 :=
  box12112_26_gram821_run0_eq

def box12112_26_gram821 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram821_checked : box12112_26_gram821.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram811_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram821_run (by decide +kernel)

def box12112_26_gram811 : Tree 12 := .split 0 0x0 2 3 (47408990665168) box12112_26_gram812 box12112_26_gram821
private theorem box12112_26_gram811_checked : box12112_26_gram811.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram809_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram811_run box12112_26_gram811_left_eq box12112_26_gram811_right_eq box12112_26_gram812_checked box12112_26_gram821_checked

def box12112_26_gram809 : Tree 12 := .split 0 0x0 2 8 (-186138645909634) box12112_26_gram810 box12112_26_gram811
private theorem box12112_26_gram809_checked : box12112_26_gram809.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram808_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram809_run box12112_26_gram809_left_eq box12112_26_gram809_right_eq box12112_26_gram810_checked box12112_26_gram811_checked

private theorem box12112_26_gram822_run : box12112_26_gram808_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram808_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram808_right

private def box12112_26_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram808_right 0 0 2 8 (-186138645909634) false).map Grid.toRows)
private def box12112_26_gram822_left : Option (Grid 12) := box12112_26_gram822_leftRows.map Grid.ofRows
private theorem box12112_26_gram822_left_eq : splitChild? row12112Orientation.signs box12112_26_gram808_right 0 0 2 8 (-186138645909634) false = box12112_26_gram822_left := by decide +kernel

private def box12112_26_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram808_right 0 0 2 8 (-186138645909634) true).map Grid.toRows)
private def box12112_26_gram822_right : Option (Grid 12) := box12112_26_gram822_rightRows.map Grid.ofRows
private theorem box12112_26_gram822_right_eq : splitChild? row12112Orientation.signs box12112_26_gram808_right 0 0 2 8 (-186138645909634) true = box12112_26_gram822_right := by decide +kernel

private def box12112_26_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram822_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_26_gram823_run0 : Option (Grid 12) := box12112_26_gram823_run0Rows.map Grid.ofRows
private theorem box12112_26_gram823_run0_eq : (box12112_26_gram822_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_26_gram823_run0 := by decide +kernel

private theorem box12112_26_gram823_run : box12112_26_gram822_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_26_gram823_run0 :=
  box12112_26_gram823_run0_eq

def box12112_26_gram823 : Tree 12 := .close 1 0x8120
private theorem box12112_26_gram823_checked : box12112_26_gram823.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram822_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram823_run (by decide +kernel)

private theorem box12112_26_gram824_run : box12112_26_gram822_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram822_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram822_right

private def box12112_26_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram822_right 0 0 2 3 (47408990665168) false).map Grid.toRows)
private def box12112_26_gram824_left : Option (Grid 12) := box12112_26_gram824_leftRows.map Grid.ofRows
private theorem box12112_26_gram824_left_eq : splitChild? row12112Orientation.signs box12112_26_gram822_right 0 0 2 3 (47408990665168) false = box12112_26_gram824_left := by decide +kernel

private def box12112_26_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram822_right 0 0 2 3 (47408990665168) true).map Grid.toRows)
private def box12112_26_gram824_right : Option (Grid 12) := box12112_26_gram824_rightRows.map Grid.ofRows
private theorem box12112_26_gram824_right_eq : splitChild? row12112Orientation.signs box12112_26_gram822_right 0 0 2 3 (47408990665168) true = box12112_26_gram824_right := by decide +kernel

private def box12112_26_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram824_left.bind (run row12112Orientation.signs 15 0xb387b873b263b362b387b873b263b387b873b362b263b387b873b362b263))).map Grid.toRows)
private def box12112_26_gram825_run0 : Option (Grid 12) := box12112_26_gram825_run0Rows.map Grid.ofRows
private theorem box12112_26_gram825_run0_eq : (box12112_26_gram824_left.bind (run row12112Orientation.signs 15 0xb387b873b263b362b387b873b263b387b873b362b263b387b873b362b263)) = box12112_26_gram825_run0 := by decide +kernel

private theorem box12112_26_gram825_run : box12112_26_gram824_left.bind (run row12112Orientation.signs 15 0xb387b873b263b362b387b873b263b387b873b362b263b387b873b362b263) = box12112_26_gram825_run0 :=
  box12112_26_gram825_run0_eq

private def box12112_26_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram825_run0 0 0 3 6 (102649413516536) false).map Grid.toRows)
private def box12112_26_gram825_left : Option (Grid 12) := box12112_26_gram825_leftRows.map Grid.ofRows
private theorem box12112_26_gram825_left_eq : splitChild? row12112Orientation.signs box12112_26_gram825_run0 0 0 3 6 (102649413516536) false = box12112_26_gram825_left := by decide +kernel

private def box12112_26_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram825_run0 0 0 3 6 (102649413516536) true).map Grid.toRows)
private def box12112_26_gram825_right : Option (Grid 12) := box12112_26_gram825_rightRows.map Grid.ofRows
private theorem box12112_26_gram825_right_eq : splitChild? row12112Orientation.signs box12112_26_gram825_run0 0 0 3 6 (102649413516536) true = box12112_26_gram825_right := by decide +kernel

private def box12112_26_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram825_left.bind (run row12112Orientation.signs 24 0x803232b6b37272857563b263b372653253b8728576b3b873b5637563b263b36253b8b38776b3b873b563b263b3626532))).map Grid.toRows)
private def box12112_26_gram826_run0 : Option (Grid 12) := box12112_26_gram826_run0Rows.map Grid.ofRows
private theorem box12112_26_gram826_run0_eq : (box12112_26_gram825_left.bind (run row12112Orientation.signs 24 0x803232b6b37272857563b263b372653253b8728576b3b873b5637563b263b36253b8b38776b3b873b563b263b3626532)) = box12112_26_gram826_run0 := by decide +kernel

private theorem box12112_26_gram826_run : box12112_26_gram825_left.bind (run row12112Orientation.signs 24 0x803232b6b37272857563b263b372653253b8728576b3b873b5637563b263b36253b8b38776b3b873b563b263b3626532) = box12112_26_gram826_run0 :=
  box12112_26_gram826_run0_eq

def box12112_26_gram826 : Tree 12 := .close 24 0x803232b6b37272857563b263b372653253b8728576b3b873b5637563b263b36253b8b38776b3b873b563b263b3626532
private theorem box12112_26_gram826_checked : box12112_26_gram826.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram825_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram826_run (by decide +kernel)

private def box12112_26_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram825_right.bind (run row12112Orientation.signs 2 0x803232b6))).map Grid.toRows)
private def box12112_26_gram827_run0 : Option (Grid 12) := box12112_26_gram827_run0Rows.map Grid.ofRows
private theorem box12112_26_gram827_run0_eq : (box12112_26_gram825_right.bind (run row12112Orientation.signs 2 0x803232b6)) = box12112_26_gram827_run0 := by decide +kernel

private theorem box12112_26_gram827_run : box12112_26_gram825_right.bind (run row12112Orientation.signs 2 0x803232b6) = box12112_26_gram827_run0 :=
  box12112_26_gram827_run0_eq

def box12112_26_gram827 : Tree 12 := .close 2 0x803232b6
private theorem box12112_26_gram827_checked : box12112_26_gram827.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram825_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram827_run (by decide +kernel)

def box12112_26_gram825 : Tree 12 := .split 15 0xb387b873b263b362b387b873b263b387b873b362b263b387b873b362b263 3 6 (102649413516536) box12112_26_gram826 box12112_26_gram827
private theorem box12112_26_gram825_checked : box12112_26_gram825.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram824_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram825_run box12112_26_gram825_left_eq box12112_26_gram825_right_eq box12112_26_gram826_checked box12112_26_gram827_checked

private def box12112_26_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram824_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram828_run0 : Option (Grid 12) := box12112_26_gram828_run0Rows.map Grid.ofRows
private theorem box12112_26_gram828_run0_eq : (box12112_26_gram824_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram828_run0 := by decide +kernel

private theorem box12112_26_gram828_run : box12112_26_gram824_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram828_run0 :=
  box12112_26_gram828_run0_eq

def box12112_26_gram828 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram828_checked : box12112_26_gram828.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram824_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram828_run (by decide +kernel)

def box12112_26_gram824 : Tree 12 := .split 0 0x0 2 3 (47408990665168) box12112_26_gram825 box12112_26_gram828
private theorem box12112_26_gram824_checked : box12112_26_gram824.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram822_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram824_run box12112_26_gram824_left_eq box12112_26_gram824_right_eq box12112_26_gram825_checked box12112_26_gram828_checked

def box12112_26_gram822 : Tree 12 := .split 0 0x0 2 8 (-186138645909634) box12112_26_gram823 box12112_26_gram824
private theorem box12112_26_gram822_checked : box12112_26_gram822.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram808_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram822_run box12112_26_gram822_left_eq box12112_26_gram822_right_eq box12112_26_gram823_checked box12112_26_gram824_checked

def box12112_26_gram808 : Tree 12 := .split 0 0x0 3 6 (90857651920362) box12112_26_gram809 box12112_26_gram822
theorem box12112_26_gram808_checked : box12112_26_gram808.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram807_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram808_run box12112_26_gram808_left_eq box12112_26_gram808_right_eq box12112_26_gram809_checked box12112_26_gram822_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
