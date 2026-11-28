module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00.Bounds

/-! # Gram checks for row 19941 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_0_gram99_run : box19941_0_gram1_right.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram1_right :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram1_right

private def box19941_0_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram1_right 0 0 4 11 (108791239582945) false).map Grid.toRows)
private def box19941_0_gram99_left : Option (Grid 12) := box19941_0_gram99_leftRows.map Grid.ofRows
private theorem box19941_0_gram99_left_eq : splitChild? row19941Orientation.signs box19941_0_gram1_right 0 0 4 11 (108791239582945) false = box19941_0_gram99_left := by decide +kernel

private def box19941_0_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram1_right 0 0 4 11 (108791239582945) true).map Grid.toRows)
private def box19941_0_gram99_right : Option (Grid 12) := box19941_0_gram99_rightRows.map Grid.ofRows
private theorem box19941_0_gram99_right_eq : splitChild? row19941Orientation.signs box19941_0_gram1_right 0 0 4 11 (108791239582945) true = box19941_0_gram99_right := by decide +kernel

private theorem box19941_0_gram100_run : box19941_0_gram99_left.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram99_left :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram99_left

private def box19941_0_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram99_left 0 0 1 11 (61200558828427) false).map Grid.toRows)
private def box19941_0_gram100_left : Option (Grid 12) := box19941_0_gram100_leftRows.map Grid.ofRows
private theorem box19941_0_gram100_left_eq : splitChild? row19941Orientation.signs box19941_0_gram99_left 0 0 1 11 (61200558828427) false = box19941_0_gram100_left := by decide +kernel

private def box19941_0_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram99_left 0 0 1 11 (61200558828427) true).map Grid.toRows)
private def box19941_0_gram100_right : Option (Grid 12) := box19941_0_gram100_rightRows.map Grid.ofRows
private theorem box19941_0_gram100_right_eq : splitChild? row19941Orientation.signs box19941_0_gram99_left 0 0 1 11 (61200558828427) true = box19941_0_gram100_right := by decide +kernel

private def box19941_0_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram100_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_0_gram101_run0 : Option (Grid 12) := box19941_0_gram101_run0Rows.map Grid.ofRows
private theorem box19941_0_gram101_run0_eq : (box19941_0_gram100_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_0_gram101_run0 := by decide +kernel

private theorem box19941_0_gram101_run : box19941_0_gram100_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_0_gram101_run0 :=
  box19941_0_gram101_run0_eq

def box19941_0_gram101 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_0_gram101_checked : box19941_0_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram100_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram101_run (by decide +kernel)

private def box19941_0_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram100_right.bind (run row19941Orientation.signs 15 0xb25372536052b32150212130321021b5b253b3212130321021b5b253b251))).map Grid.toRows)
private def box19941_0_gram102_run0 : Option (Grid 12) := box19941_0_gram102_run0Rows.map Grid.ofRows
private theorem box19941_0_gram102_run0_eq : (box19941_0_gram100_right.bind (run row19941Orientation.signs 15 0xb25372536052b32150212130321021b5b253b3212130321021b5b253b251)) = box19941_0_gram102_run0 := by decide +kernel

private theorem box19941_0_gram102_run : box19941_0_gram100_right.bind (run row19941Orientation.signs 15 0xb25372536052b32150212130321021b5b253b3212130321021b5b253b251) = box19941_0_gram102_run0 :=
  box19941_0_gram102_run0_eq

private def box19941_0_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram102_run0 0 0 4 11 (61200558828427) false).map Grid.toRows)
private def box19941_0_gram102_left : Option (Grid 12) := box19941_0_gram102_leftRows.map Grid.ofRows
private theorem box19941_0_gram102_left_eq : splitChild? row19941Orientation.signs box19941_0_gram102_run0 0 0 4 11 (61200558828427) false = box19941_0_gram102_left := by decide +kernel

private def box19941_0_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram102_run0 0 0 4 11 (61200558828427) true).map Grid.toRows)
private def box19941_0_gram102_right : Option (Grid 12) := box19941_0_gram102_rightRows.map Grid.ofRows
private theorem box19941_0_gram102_right_eq : splitChild? row19941Orientation.signs box19941_0_gram102_run0 0 0 4 11 (61200558828427) true = box19941_0_gram102_right := by decide +kernel

private theorem box19941_0_gram103_run : box19941_0_gram102_left.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram102_left :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram102_left

private def box19941_0_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram102_left 0 0 3 11 (-79777192789178) false).map Grid.toRows)
private def box19941_0_gram103_left : Option (Grid 12) := box19941_0_gram103_leftRows.map Grid.ofRows
private theorem box19941_0_gram103_left_eq : splitChild? row19941Orientation.signs box19941_0_gram102_left 0 0 3 11 (-79777192789178) false = box19941_0_gram103_left := by decide +kernel

private def box19941_0_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram102_left 0 0 3 11 (-79777192789178) true).map Grid.toRows)
private def box19941_0_gram103_right : Option (Grid 12) := box19941_0_gram103_rightRows.map Grid.ofRows
private theorem box19941_0_gram103_right_eq : splitChild? row19941Orientation.signs box19941_0_gram102_left 0 0 3 11 (-79777192789178) true = box19941_0_gram103_right := by decide +kernel

private def box19941_0_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram103_left.bind (run row19941Orientation.signs 15 0x753265326320321072b37253605250212130321021b5b2532130321021b5))).map Grid.toRows)
private def box19941_0_gram104_run0 : Option (Grid 12) := box19941_0_gram104_run0Rows.map Grid.ofRows
private theorem box19941_0_gram104_run0_eq : (box19941_0_gram103_left.bind (run row19941Orientation.signs 15 0x753265326320321072b37253605250212130321021b5b2532130321021b5)) = box19941_0_gram104_run0 := by decide +kernel

private theorem box19941_0_gram104_run : box19941_0_gram103_left.bind (run row19941Orientation.signs 15 0x753265326320321072b37253605250212130321021b5b2532130321021b5) = box19941_0_gram104_run0 :=
  box19941_0_gram104_run0_eq

private def box19941_0_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram104_run0 0 0 1 11 (84995899205686) false).map Grid.toRows)
private def box19941_0_gram104_left : Option (Grid 12) := box19941_0_gram104_leftRows.map Grid.ofRows
private theorem box19941_0_gram104_left_eq : splitChild? row19941Orientation.signs box19941_0_gram104_run0 0 0 1 11 (84995899205686) false = box19941_0_gram104_left := by decide +kernel

private def box19941_0_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram104_run0 0 0 1 11 (84995899205686) true).map Grid.toRows)
private def box19941_0_gram104_right : Option (Grid 12) := box19941_0_gram104_rightRows.map Grid.ofRows
private theorem box19941_0_gram104_right_eq : splitChild? row19941Orientation.signs box19941_0_gram104_run0 0 0 1 11 (84995899205686) true = box19941_0_gram104_right := by decide +kernel

private def box19941_0_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram104_left.bind (run row19941Orientation.signs 13 0xb3212130b210321021b3b073b253703253b172b1b251b051b721))).map Grid.toRows)
private def box19941_0_gram105_run0 : Option (Grid 12) := box19941_0_gram105_run0Rows.map Grid.ofRows
private theorem box19941_0_gram105_run0_eq : (box19941_0_gram104_left.bind (run row19941Orientation.signs 13 0xb3212130b210321021b3b073b253703253b172b1b251b051b721)) = box19941_0_gram105_run0 := by decide +kernel

private theorem box19941_0_gram105_run : box19941_0_gram104_left.bind (run row19941Orientation.signs 13 0xb3212130b210321021b3b073b253703253b172b1b251b051b721) = box19941_0_gram105_run0 :=
  box19941_0_gram105_run0_eq

def box19941_0_gram105 : Tree 12 := .close 13 0xb3212130b210321021b3b073b253703253b172b1b251b051b721
private theorem box19941_0_gram105_checked : box19941_0_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram104_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram105_run (by decide +kernel)

private def box19941_0_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram104_right.bind (run row19941Orientation.signs 26 0x32a5a375a5b3536275ba65a7a27675b4b754a65375ba74a5a5b3a532a3417430a2b34351a34143b0a2b5a5b4a1b454b1b051b721))).map Grid.toRows)
private def box19941_0_gram106_run0 : Option (Grid 12) := box19941_0_gram106_run0Rows.map Grid.ofRows
private theorem box19941_0_gram106_run0_eq : (box19941_0_gram104_right.bind (run row19941Orientation.signs 26 0x32a5a375a5b3536275ba65a7a27675b4b754a65375ba74a5a5b3a532a3417430a2b34351a34143b0a2b5a5b4a1b454b1b051b721)) = box19941_0_gram106_run0 := by decide +kernel

private theorem box19941_0_gram106_run : box19941_0_gram104_right.bind (run row19941Orientation.signs 26 0x32a5a375a5b3536275ba65a7a27675b4b754a65375ba74a5a5b3a532a3417430a2b34351a34143b0a2b5a5b4a1b454b1b051b721) = box19941_0_gram106_run0 :=
  box19941_0_gram106_run0_eq

def box19941_0_gram106 : Tree 12 := .close 26 0x32a5a375a5b3536275ba65a7a27675b4b754a65375ba74a5a5b3a532a3417430a2b34351a34143b0a2b5a5b4a1b454b1b051b721
private theorem box19941_0_gram106_checked : box19941_0_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram104_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram106_run (by decide +kernel)

def box19941_0_gram104 : Tree 12 := .split 15 0x753265326320321072b37253605250212130321021b5b2532130321021b5 1 11 (84995899205686) box19941_0_gram105 box19941_0_gram106
private theorem box19941_0_gram104_checked : box19941_0_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram103_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram104_run box19941_0_gram104_left_eq box19941_0_gram104_right_eq box19941_0_gram105_checked box19941_0_gram106_checked

private def box19941_0_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram103_right.bind (run row19941Orientation.signs 4 0x312021b3b253b132))).map Grid.toRows)
private def box19941_0_gram107_run0 : Option (Grid 12) := box19941_0_gram107_run0Rows.map Grid.ofRows
private theorem box19941_0_gram107_run0_eq : (box19941_0_gram103_right.bind (run row19941Orientation.signs 4 0x312021b3b253b132)) = box19941_0_gram107_run0 := by decide +kernel

private theorem box19941_0_gram107_run : box19941_0_gram103_right.bind (run row19941Orientation.signs 4 0x312021b3b253b132) = box19941_0_gram107_run0 :=
  box19941_0_gram107_run0_eq

def box19941_0_gram107 : Tree 12 := .close 4 0x312021b3b253b132
private theorem box19941_0_gram107_checked : box19941_0_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram103_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram107_run (by decide +kernel)

def box19941_0_gram103 : Tree 12 := .split 0 0x0 3 11 (-79777192789178) box19941_0_gram104 box19941_0_gram107
private theorem box19941_0_gram103_checked : box19941_0_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram102_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram103_run box19941_0_gram103_left_eq box19941_0_gram103_right_eq box19941_0_gram104_checked box19941_0_gram107_checked

private def box19941_0_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram102_right.bind (run row19941Orientation.signs 32 0x32a663b5a675a375637575b4a5b3a2b3b632a632a5326532b471547174baa3b7b6a7a276637575b4a67464b1b671b4715471b74174bab6a775b4a2b3a653b471b74174baa3b7b74174bab74174bab74174baa2b5a5b461536152653254b172b1b72163203210))).map Grid.toRows)
private def box19941_0_gram108_run0 : Option (Grid 12) := box19941_0_gram108_run0Rows.map Grid.ofRows
private theorem box19941_0_gram108_run0_eq : (box19941_0_gram102_right.bind (run row19941Orientation.signs 32 0x32a663b5a675a375637575b4a5b3a2b3b632a632a5326532b471547174baa3b7b6a7a276637575b4a67464b1b671b4715471b74174bab6a775b4a2b3a653b471b74174baa3b7b74174bab74174bab74174baa2b5a5b461536152653254b172b1b72163203210)) = box19941_0_gram108_run0 := by decide +kernel

private def box19941_0_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram108_run0.bind (run row19941Orientation.signs 19 0x32a663b5a675a375637575b4a5b3a2b3b632a632a5326532b471547174baa3b7b6a7a2766375))).map Grid.toRows)
private def box19941_0_gram108_run32 : Option (Grid 12) := box19941_0_gram108_run32Rows.map Grid.ofRows
private theorem box19941_0_gram108_run32_eq : (box19941_0_gram108_run0.bind (run row19941Orientation.signs 19 0x32a663b5a675a375637575b4a5b3a2b3b632a632a5326532b471547174baa3b7b6a7a2766375)) = box19941_0_gram108_run32 := by decide +kernel

private theorem box19941_0_gram108_run : box19941_0_gram102_right.bind (run row19941Orientation.signs 51 0x32a663b5a675a375637575b4a5b3a2b3b632a632a5326532b471547174baa3b7b6a7a276637575b4a67464b1b671b4715471b74174bab6a775b4a2b3a653b471b74174baa3b7b74174bab74174bab74174baa2b5a5b461536152653254b172b1b72163203210) = box19941_0_gram108_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x32a663b5a675a375637575b4a5b3a2b3b632a632a5326532b471547174baa3b7b6a7a276637575b4a67464b1b671b4715471b74174bab6a775b4a2b3a653b471b74174baa3b7b74174bab74174bab74174baa2b5a5b461536152653254b172b1b72163203210 box19941_0_gram108_run0_eq (box19941_0_gram108_run32_eq)

def box19941_0_gram108 : Tree 12 := .close 51 0x32a663b5a675a375637575b4a5b3a2b3b632a632a5326532b471547174baa3b7b6a7a276637575b4a67464b1b671b4715471b74174bab6a775b4a2b3a653b471b74174baa3b7b74174bab74174bab74174baa2b5a5b461536152653254b172b1b72163203210
private theorem box19941_0_gram108_checked : box19941_0_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram102_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram108_run (by decide +kernel)

def box19941_0_gram102 : Tree 12 := .split 15 0xb25372536052b32150212130321021b5b253b3212130321021b5b253b251 4 11 (61200558828427) box19941_0_gram103 box19941_0_gram108
private theorem box19941_0_gram102_checked : box19941_0_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram100_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram102_run box19941_0_gram102_left_eq box19941_0_gram102_right_eq box19941_0_gram103_checked box19941_0_gram108_checked

def box19941_0_gram100 : Tree 12 := .split 0 0x0 1 11 (61200558828427) box19941_0_gram101 box19941_0_gram102
private theorem box19941_0_gram100_checked : box19941_0_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram99_left = true :=
  Tree.checkToFrom_split_eq box19941_0_gram100_run box19941_0_gram100_left_eq box19941_0_gram100_right_eq box19941_0_gram101_checked box19941_0_gram102_checked

private theorem box19941_0_gram109_run : box19941_0_gram99_right.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram99_right :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram99_right

private def box19941_0_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram99_right 0 0 1 11 (61200558828427) false).map Grid.toRows)
private def box19941_0_gram109_left : Option (Grid 12) := box19941_0_gram109_leftRows.map Grid.ofRows
private theorem box19941_0_gram109_left_eq : splitChild? row19941Orientation.signs box19941_0_gram99_right 0 0 1 11 (61200558828427) false = box19941_0_gram109_left := by decide +kernel

private def box19941_0_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram99_right 0 0 1 11 (61200558828427) true).map Grid.toRows)
private def box19941_0_gram109_right : Option (Grid 12) := box19941_0_gram109_rightRows.map Grid.ofRows
private theorem box19941_0_gram109_right_eq : splitChild? row19941Orientation.signs box19941_0_gram99_right 0 0 1 11 (61200558828427) true = box19941_0_gram109_right := by decide +kernel

private def box19941_0_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram109_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_0_gram110_run0 : Option (Grid 12) := box19941_0_gram110_run0Rows.map Grid.ofRows
private theorem box19941_0_gram110_run0_eq : (box19941_0_gram109_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_0_gram110_run0 := by decide +kernel

private theorem box19941_0_gram110_run : box19941_0_gram109_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_0_gram110_run0 :=
  box19941_0_gram110_run0_eq

def box19941_0_gram110 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_0_gram110_checked : box19941_0_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram109_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram110_run (by decide +kernel)

private def box19941_0_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram109_right.bind (run row19941Orientation.signs 6 0x74bab74174bab721b253b251))).map Grid.toRows)
private def box19941_0_gram111_run0 : Option (Grid 12) := box19941_0_gram111_run0Rows.map Grid.ofRows
private theorem box19941_0_gram111_run0_eq : (box19941_0_gram109_right.bind (run row19941Orientation.signs 6 0x74bab74174bab721b253b251)) = box19941_0_gram111_run0 := by decide +kernel

private theorem box19941_0_gram111_run : box19941_0_gram109_right.bind (run row19941Orientation.signs 6 0x74bab74174bab721b253b251) = box19941_0_gram111_run0 :=
  box19941_0_gram111_run0_eq

private def box19941_0_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram111_run0 0 0 4 11 (159494274862414) false).map Grid.toRows)
private def box19941_0_gram111_left : Option (Grid 12) := box19941_0_gram111_leftRows.map Grid.ofRows
private theorem box19941_0_gram111_left_eq : splitChild? row19941Orientation.signs box19941_0_gram111_run0 0 0 4 11 (159494274862414) false = box19941_0_gram111_left := by decide +kernel

private def box19941_0_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram111_run0 0 0 4 11 (159494274862414) true).map Grid.toRows)
private def box19941_0_gram111_right : Option (Grid 12) := box19941_0_gram111_rightRows.map Grid.ofRows
private theorem box19941_0_gram111_right_eq : splitChild? row19941Orientation.signs box19941_0_gram111_run0 0 0 4 11 (159494274862414) true = box19941_0_gram111_right := by decide +kernel

private def box19941_0_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram111_left.bind (run row19941Orientation.signs 8 0x71baa1b7b1a7a1b471b4b174b471b741))).map Grid.toRows)
private def box19941_0_gram112_run0 : Option (Grid 12) := box19941_0_gram112_run0Rows.map Grid.ofRows
private theorem box19941_0_gram112_run0_eq : (box19941_0_gram111_left.bind (run row19941Orientation.signs 8 0x71baa1b7b1a7a1b471b4b174b471b741)) = box19941_0_gram112_run0 := by decide +kernel

private theorem box19941_0_gram112_run : box19941_0_gram111_left.bind (run row19941Orientation.signs 8 0x71baa1b7b1a7a1b471b4b174b471b741) = box19941_0_gram112_run0 :=
  box19941_0_gram112_run0_eq

def box19941_0_gram112 : Tree 12 := .close 8 0x71baa1b7b1a7a1b471b4b174b471b741
private theorem box19941_0_gram112_checked : box19941_0_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram111_left = true :=
  Tree.checkToFrom_close_eq box19941_0_gram112_run (by decide +kernel)

private def box19941_0_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram111_right.bind (run row19941Orientation.signs 3 0x71baa1b4b7a4))).map Grid.toRows)
private def box19941_0_gram113_run0 : Option (Grid 12) := box19941_0_gram113_run0Rows.map Grid.ofRows
private theorem box19941_0_gram113_run0_eq : (box19941_0_gram111_right.bind (run row19941Orientation.signs 3 0x71baa1b4b7a4)) = box19941_0_gram113_run0 := by decide +kernel

private theorem box19941_0_gram113_run : box19941_0_gram111_right.bind (run row19941Orientation.signs 3 0x71baa1b4b7a4) = box19941_0_gram113_run0 :=
  box19941_0_gram113_run0_eq

def box19941_0_gram113 : Tree 12 := .close 3 0x71baa1b4b7a4
private theorem box19941_0_gram113_checked : box19941_0_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram111_right = true :=
  Tree.checkToFrom_close_eq box19941_0_gram113_run (by decide +kernel)

def box19941_0_gram111 : Tree 12 := .split 6 0x74bab74174bab721b253b251 4 11 (159494274862414) box19941_0_gram112 box19941_0_gram113
private theorem box19941_0_gram111_checked : box19941_0_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram109_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram111_run box19941_0_gram111_left_eq box19941_0_gram111_right_eq box19941_0_gram112_checked box19941_0_gram113_checked

def box19941_0_gram109 : Tree 12 := .split 0 0x0 1 11 (61200558828427) box19941_0_gram110 box19941_0_gram111
private theorem box19941_0_gram109_checked : box19941_0_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram99_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram109_run box19941_0_gram109_left_eq box19941_0_gram109_right_eq box19941_0_gram110_checked box19941_0_gram111_checked

def box19941_0_gram99 : Tree 12 := .split 0 0x0 4 11 (108791239582945) box19941_0_gram100 box19941_0_gram109
theorem box19941_0_gram99_checked : box19941_0_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_0_gram99_run box19941_0_gram99_left_eq box19941_0_gram99_right_eq box19941_0_gram100_checked box19941_0_gram109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
