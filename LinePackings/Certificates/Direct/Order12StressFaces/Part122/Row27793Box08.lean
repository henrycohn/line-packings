module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27793 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27793_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27793Pattern row27793Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27793_8_start : Option (Grid 12) := box27793_8_startRows.map Grid.ofRows
private theorem box27793_8_start_eq : (some (angleStart row27793Pattern row27793Cuts (206743370393976, 207112806300908))) = box27793_8_start := by decide +kernel

private def box27793_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_8_start.bind (run row27793Orientation.signs 18 0x71b4a653b781437163a971b4a653b78163a9b69571b4a78495a3a093a65384b1b7819140))).map Grid.toRows)
private def box27793_8_gram0_run0 : Option (Grid 12) := box27793_8_gram0_run0Rows.map Grid.ofRows
private theorem box27793_8_gram0_run0_eq : (box27793_8_start.bind (run row27793Orientation.signs 18 0x71b4a653b781437163a971b4a653b78163a9b69571b4a78495a3a093a65384b1b7819140)) = box27793_8_gram0_run0 := by decide +kernel

private theorem box27793_8_gram0_run : box27793_8_start.bind (run row27793Orientation.signs 18 0x71b4a653b781437163a971b4a653b78163a9b69571b4a78495a3a093a65384b1b7819140) = box27793_8_gram0_run0 :=
  box27793_8_gram0_run0_eq

private def box27793_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_8_gram0_run0 0 0 1 9 (123212350994767) false).map Grid.toRows)
private def box27793_8_gram0_left : Option (Grid 12) := box27793_8_gram0_leftRows.map Grid.ofRows
private theorem box27793_8_gram0_left_eq : splitChild? row27793Orientation.signs box27793_8_gram0_run0 0 0 1 9 (123212350994767) false = box27793_8_gram0_left := by decide +kernel

private def box27793_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_8_gram0_run0 0 0 1 9 (123212350994767) true).map Grid.toRows)
private def box27793_8_gram0_right : Option (Grid 12) := box27793_8_gram0_rightRows.map Grid.ofRows
private theorem box27793_8_gram0_right_eq : splitChild? row27793Orientation.signs box27793_8_gram0_run0 0 0 1 9 (123212350994767) true = box27793_8_gram0_right := by decide +kernel

private def box27793_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_8_gram0_left.bind (run row27793Orientation.signs 32 0xa0b880a6b096ba65b0a490a360a3a063a653607286b176b170b1ba41b041a031403163a9b0a9a3b8b7a8a6b586b5b3a5b1a561a5ba6585b4a1b471a4a974a65397a1a0914371ba419731914085bab3a963a9a1b8a6b5b1a5ba65a1b471a461a4a97497a1ba71ba4197314031a18771a4a194a1934391))).map Grid.toRows)
private def box27793_8_gram1_run0 : Option (Grid 12) := box27793_8_gram1_run0Rows.map Grid.ofRows
private theorem box27793_8_gram1_run0_eq : (box27793_8_gram0_left.bind (run row27793Orientation.signs 32 0xa0b880a6b096ba65b0a490a360a3a063a653607286b176b170b1ba41b041a031403163a9b0a9a3b8b7a8a6b586b5b3a5b1a561a5ba6585b4a1b471a4a974a65397a1a0914371ba419731914085bab3a963a9a1b8a6b5b1a5ba65a1b471a461a4a97497a1ba71ba4197314031a18771a4a194a1934391)) = box27793_8_gram1_run0 := by decide +kernel

private def box27793_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_8_gram1_run0.bind (run row27793Orientation.signs 27 0xa0b880a6b096ba65b0a490a360a3a063a653607286b176b170b1ba41b041a031403163a9b0a9a3b8b7a8a6b586b5b3a5b1a561a5ba65))).map Grid.toRows)
private def box27793_8_gram1_run32 : Option (Grid 12) := box27793_8_gram1_run32Rows.map Grid.ofRows
private theorem box27793_8_gram1_run32_eq : (box27793_8_gram1_run0.bind (run row27793Orientation.signs 27 0xa0b880a6b096ba65b0a490a360a3a063a653607286b176b170b1ba41b041a031403163a9b0a9a3b8b7a8a6b586b5b3a5b1a561a5ba65)) = box27793_8_gram1_run32 := by decide +kernel

private theorem box27793_8_gram1_run : box27793_8_gram0_left.bind (run row27793Orientation.signs 59 0xa0b880a6b096ba65b0a490a360a3a063a653607286b176b170b1ba41b041a031403163a9b0a9a3b8b7a8a6b586b5b3a5b1a561a5ba6585b4a1b471a4a974a65397a1a0914371ba419731914085bab3a963a9a1b8a6b5b1a5ba65a1b471a461a4a97497a1ba71ba4197314031a18771a4a194a1934391) = box27793_8_gram1_run32 :=
  run_from_eq row27793Orientation.signs 32 27 0xa0b880a6b096ba65b0a490a360a3a063a653607286b176b170b1ba41b041a031403163a9b0a9a3b8b7a8a6b586b5b3a5b1a561a5ba6585b4a1b471a4a974a65397a1a0914371ba419731914085bab3a963a9a1b8a6b5b1a5ba65a1b471a461a4a97497a1ba71ba4197314031a18771a4a194a1934391 box27793_8_gram1_run0_eq (box27793_8_gram1_run32_eq)

def box27793_8_gram1 : Tree 12 := .close 59 0xa0b880a6b096ba65b0a490a360a3a063a653607286b176b170b1ba41b041a031403163a9b0a9a3b8b7a8a6b586b5b3a5b1a561a5ba6585b4a1b471a4a974a65397a1a0914371ba419731914085bab3a963a9a1b8a6b5b1a5ba65a1b471a461a4a97497a1ba71ba4197314031a18771a4a194a1934391
private theorem box27793_8_gram1_checked : box27793_8_gram1.checkToFrom row27793Orientation.signs (fun _ => false) box27793_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box27793_8_gram1_run (by decide +kernel)

private def box27793_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_8_gram0_right.bind (run row27793Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box27793_8_gram2_run0 : Option (Grid 12) := box27793_8_gram2_run0Rows.map Grid.ofRows
private theorem box27793_8_gram2_run0_eq : (box27793_8_gram0_right.bind (run row27793Orientation.signs 1 0x98b1)) = box27793_8_gram2_run0 := by decide +kernel

private theorem box27793_8_gram2_run : box27793_8_gram0_right.bind (run row27793Orientation.signs 1 0x98b1) = box27793_8_gram2_run0 :=
  box27793_8_gram2_run0_eq

private def box27793_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_8_gram2_run0 0 0 1 9 (158522456376954) false).map Grid.toRows)
private def box27793_8_gram2_left : Option (Grid 12) := box27793_8_gram2_leftRows.map Grid.ofRows
private theorem box27793_8_gram2_left_eq : splitChild? row27793Orientation.signs box27793_8_gram2_run0 0 0 1 9 (158522456376954) false = box27793_8_gram2_left := by decide +kernel

private def box27793_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_8_gram2_run0 0 0 1 9 (158522456376954) true).map Grid.toRows)
private def box27793_8_gram2_right : Option (Grid 12) := box27793_8_gram2_rightRows.map Grid.ofRows
private theorem box27793_8_gram2_right_eq : splitChild? row27793Orientation.signs box27793_8_gram2_run0 0 0 1 9 (158522456376954) true = box27793_8_gram2_right := by decide +kernel

private def box27793_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_8_gram2_left.bind (run row27793Orientation.signs 26 0x1063607276b170b16031b1a561a5a1b471a4a1936193a963b03163b9b3a9a1b8b1a5ba65ba71b341a187a19381934391b0919031))).map Grid.toRows)
private def box27793_8_gram3_run0 : Option (Grid 12) := box27793_8_gram3_run0Rows.map Grid.ofRows
private theorem box27793_8_gram3_run0_eq : (box27793_8_gram2_left.bind (run row27793Orientation.signs 26 0x1063607276b170b16031b1a561a5a1b471a4a1936193a963b03163b9b3a9a1b8b1a5ba65ba71b341a187a19381934391b0919031)) = box27793_8_gram3_run0 := by decide +kernel

private theorem box27793_8_gram3_run : box27793_8_gram2_left.bind (run row27793Orientation.signs 26 0x1063607276b170b16031b1a561a5a1b471a4a1936193a963b03163b9b3a9a1b8b1a5ba65ba71b341a187a19381934391b0919031) = box27793_8_gram3_run0 :=
  box27793_8_gram3_run0_eq

def box27793_8_gram3 : Tree 12 := .close 26 0x1063607276b170b16031b1a561a5a1b471a4a1936193a963b03163b9b3a9a1b8b1a5ba65ba71b341a187a19381934391b0919031
private theorem box27793_8_gram3_checked : box27793_8_gram3.checkToFrom row27793Orientation.signs (fun _ => false) box27793_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27793_8_gram3_run (by decide +kernel)

private def box27793_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_8_gram2_right.bind (run row27793Orientation.signs 1 0xb691))).map Grid.toRows)
private def box27793_8_gram4_run0 : Option (Grid 12) := box27793_8_gram4_run0Rows.map Grid.ofRows
private theorem box27793_8_gram4_run0_eq : (box27793_8_gram2_right.bind (run row27793Orientation.signs 1 0xb691)) = box27793_8_gram4_run0 := by decide +kernel

private theorem box27793_8_gram4_run : box27793_8_gram2_right.bind (run row27793Orientation.signs 1 0xb691) = box27793_8_gram4_run0 :=
  box27793_8_gram4_run0_eq

def box27793_8_gram4 : Tree 12 := .close 1 0xb691
private theorem box27793_8_gram4_checked : box27793_8_gram4.checkToFrom row27793Orientation.signs (fun _ => false) box27793_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box27793_8_gram4_run (by decide +kernel)

def box27793_8_gram2 : Tree 12 := .split 1 0x98b1 1 9 (158522456376954) box27793_8_gram3 box27793_8_gram4
private theorem box27793_8_gram2_checked : box27793_8_gram2.checkToFrom row27793Orientation.signs (fun _ => false) box27793_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27793_8_gram2_run box27793_8_gram2_left_eq box27793_8_gram2_right_eq box27793_8_gram3_checked box27793_8_gram4_checked

def box27793_8_gram0 : Tree 12 := .split 18 0x71b4a653b781437163a971b4a653b78163a9b69571b4a78495a3a093a65384b1b7819140 1 9 (123212350994767) box27793_8_gram1 box27793_8_gram2
private theorem box27793_8_gram0_checked : box27793_8_gram0.checkToFrom row27793Orientation.signs (fun _ => false) box27793_8_start = true :=
  Tree.checkToFrom_split_eq box27793_8_gram0_run box27793_8_gram0_left_eq box27793_8_gram0_right_eq box27793_8_gram1_checked box27793_8_gram2_checked

def box27793_8 : CoherenceTree 12 := .box box27793_8_gram0

theorem box27793_8_checked : box27793_8.withAngles row27793Pattern row27793Orientation.signs row27793Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27793Pattern) (s := row27793Orientation.signs) (cuts := row27793Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27793_8_gram0)
    box27793_8_start_eq box27793_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
