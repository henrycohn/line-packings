module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.Bounds

/-! # Gram checks for row 11663 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_10_gram55_run : box11663_10_gram54_left.bind (run row11663Orientation.signs 0 0x0) = box11663_10_gram54_left :=
  run_from_zero row11663Orientation.signs 0 box11663_10_gram54_left

private def box11663_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram54_left 0 0 8 11 (-69685450903132) false).map Grid.toRows)
private def box11663_10_gram55_left : Option (Grid 12) := box11663_10_gram55_leftRows.map Grid.ofRows
private theorem box11663_10_gram55_left_eq : splitChild? row11663Orientation.signs box11663_10_gram54_left 0 0 8 11 (-69685450903132) false = box11663_10_gram55_left := by decide +kernel

private def box11663_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram54_left 0 0 8 11 (-69685450903132) true).map Grid.toRows)
private def box11663_10_gram55_right : Option (Grid 12) := box11663_10_gram55_rightRows.map Grid.ofRows
private theorem box11663_10_gram55_right_eq : splitChild? row11663Orientation.signs box11663_10_gram54_left 0 0 8 11 (-69685450903132) true = box11663_10_gram55_right := by decide +kernel

private def box11663_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram55_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_10_gram56_run0 : Option (Grid 12) := box11663_10_gram56_run0Rows.map Grid.ofRows
private theorem box11663_10_gram56_run0_eq : (box11663_10_gram55_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_10_gram56_run0 := by decide +kernel

private theorem box11663_10_gram56_run : box11663_10_gram55_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_10_gram56_run0 :=
  box11663_10_gram56_run0_eq

private def box11663_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram56_run0 0 0 0 11 (100718128811784) false).map Grid.toRows)
private def box11663_10_gram56_left : Option (Grid 12) := box11663_10_gram56_leftRows.map Grid.ofRows
private theorem box11663_10_gram56_left_eq : splitChild? row11663Orientation.signs box11663_10_gram56_run0 0 0 0 11 (100718128811784) false = box11663_10_gram56_left := by decide +kernel

private def box11663_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram56_run0 0 0 0 11 (100718128811784) true).map Grid.toRows)
private def box11663_10_gram56_right : Option (Grid 12) := box11663_10_gram56_rightRows.map Grid.ofRows
private theorem box11663_10_gram56_right_eq : splitChild? row11663Orientation.signs box11663_10_gram56_run0 0 0 0 11 (100718128811784) true = box11663_10_gram56_right := by decide +kernel

private def box11663_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram56_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_10_gram57_run0 : Option (Grid 12) := box11663_10_gram57_run0Rows.map Grid.ofRows
private theorem box11663_10_gram57_run0_eq : (box11663_10_gram56_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_10_gram57_run0 := by decide +kernel

private theorem box11663_10_gram57_run : box11663_10_gram56_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_10_gram57_run0 :=
  box11663_10_gram57_run0_eq

private def box11663_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram57_run0 0 0 3 11 (47336463770565) false).map Grid.toRows)
private def box11663_10_gram57_left : Option (Grid 12) := box11663_10_gram57_leftRows.map Grid.ofRows
private theorem box11663_10_gram57_left_eq : splitChild? row11663Orientation.signs box11663_10_gram57_run0 0 0 3 11 (47336463770565) false = box11663_10_gram57_left := by decide +kernel

private def box11663_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram57_run0 0 0 3 11 (47336463770565) true).map Grid.toRows)
private def box11663_10_gram57_right : Option (Grid 12) := box11663_10_gram57_rightRows.map Grid.ofRows
private theorem box11663_10_gram57_right_eq : splitChild? row11663Orientation.signs box11663_10_gram57_run0 0 0 3 11 (47336463770565) true = box11663_10_gram57_right := by decide +kernel

private def box11663_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram57_left.bind (run row11663Orientation.signs 11 0x603232b0b26332b093b682b660b3b26332b0b230b130))).map Grid.toRows)
private def box11663_10_gram58_run0 : Option (Grid 12) := box11663_10_gram58_run0Rows.map Grid.ofRows
private theorem box11663_10_gram58_run0_eq : (box11663_10_gram57_left.bind (run row11663Orientation.signs 11 0x603232b0b26332b093b682b660b3b26332b0b230b130)) = box11663_10_gram58_run0 := by decide +kernel

private theorem box11663_10_gram58_run : box11663_10_gram57_left.bind (run row11663Orientation.signs 11 0x603232b0b26332b093b682b660b3b26332b0b230b130) = box11663_10_gram58_run0 :=
  box11663_10_gram58_run0_eq

private def box11663_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram58_run0 0 0 8 11 (-92325316922573) false).map Grid.toRows)
private def box11663_10_gram58_left : Option (Grid 12) := box11663_10_gram58_leftRows.map Grid.ofRows
private theorem box11663_10_gram58_left_eq : splitChild? row11663Orientation.signs box11663_10_gram58_run0 0 0 8 11 (-92325316922573) false = box11663_10_gram58_left := by decide +kernel

private def box11663_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram58_run0 0 0 8 11 (-92325316922573) true).map Grid.toRows)
private def box11663_10_gram58_right : Option (Grid 12) := box11663_10_gram58_rightRows.map Grid.ofRows
private theorem box11663_10_gram58_right_eq : splitChild? row11663Orientation.signs box11663_10_gram58_run0 0 0 8 11 (-92325316922573) true = box11663_10_gram58_right := by decide +kernel

private def box11663_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram58_left.bind (run row11663Orientation.signs 6 0x81b99183813093b880b681b3))).map Grid.toRows)
private def box11663_10_gram59_run0 : Option (Grid 12) := box11663_10_gram59_run0Rows.map Grid.ofRows
private theorem box11663_10_gram59_run0_eq : (box11663_10_gram58_left.bind (run row11663Orientation.signs 6 0x81b99183813093b880b681b3)) = box11663_10_gram59_run0 := by decide +kernel

private theorem box11663_10_gram59_run : box11663_10_gram58_left.bind (run row11663Orientation.signs 6 0x81b99183813093b880b681b3) = box11663_10_gram59_run0 :=
  box11663_10_gram59_run0_eq

def box11663_10_gram59 : Tree 12 := .close 6 0x81b99183813093b880b681b3
private theorem box11663_10_gram59_checked : box11663_10_gram59.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram58_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram59_run (by decide +kernel)

private def box11663_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram58_right.bind (run row11663Orientation.signs 26 0x312021b9928682b3b263b19291329231932132b021306398928682b321939183b26332b093b893b6928682b3b26396b863b881b3))).map Grid.toRows)
private def box11663_10_gram60_run0 : Option (Grid 12) := box11663_10_gram60_run0Rows.map Grid.ofRows
private theorem box11663_10_gram60_run0_eq : (box11663_10_gram58_right.bind (run row11663Orientation.signs 26 0x312021b9928682b3b263b19291329231932132b021306398928682b321939183b26332b093b893b6928682b3b26396b863b881b3)) = box11663_10_gram60_run0 := by decide +kernel

private theorem box11663_10_gram60_run : box11663_10_gram58_right.bind (run row11663Orientation.signs 26 0x312021b9928682b3b263b19291329231932132b021306398928682b321939183b26332b093b893b6928682b3b26396b863b881b3) = box11663_10_gram60_run0 :=
  box11663_10_gram60_run0_eq

def box11663_10_gram60 : Tree 12 := .close 26 0x312021b9928682b3b263b19291329231932132b021306398928682b321939183b26332b093b893b6928682b3b26396b863b881b3
private theorem box11663_10_gram60_checked : box11663_10_gram60.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram60_run (by decide +kernel)

def box11663_10_gram58 : Tree 12 := .split 11 0x603232b0b26332b093b682b660b3b26332b0b230b130 8 11 (-92325316922573) box11663_10_gram59 box11663_10_gram60
private theorem box11663_10_gram58_checked : box11663_10_gram58.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram57_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram58_run box11663_10_gram58_left_eq box11663_10_gram58_right_eq box11663_10_gram59_checked box11663_10_gram60_checked

private def box11663_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram57_right.bind (run row11663Orientation.signs 10 0xb26332b0b26332b082b681b361b3b26332b0b130))).map Grid.toRows)
private def box11663_10_gram61_run0 : Option (Grid 12) := box11663_10_gram61_run0Rows.map Grid.ofRows
private theorem box11663_10_gram61_run0_eq : (box11663_10_gram57_right.bind (run row11663Orientation.signs 10 0xb26332b0b26332b082b681b361b3b26332b0b130)) = box11663_10_gram61_run0 := by decide +kernel

private theorem box11663_10_gram61_run : box11663_10_gram57_right.bind (run row11663Orientation.signs 10 0xb26332b0b26332b082b681b361b3b26332b0b130) = box11663_10_gram61_run0 :=
  box11663_10_gram61_run0_eq

private def box11663_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram61_run0 0 0 8 11 (-92325316922573) false).map Grid.toRows)
private def box11663_10_gram61_left : Option (Grid 12) := box11663_10_gram61_leftRows.map Grid.ofRows
private theorem box11663_10_gram61_left_eq : splitChild? row11663Orientation.signs box11663_10_gram61_run0 0 0 8 11 (-92325316922573) false = box11663_10_gram61_left := by decide +kernel

private def box11663_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram61_run0 0 0 8 11 (-92325316922573) true).map Grid.toRows)
private def box11663_10_gram61_right : Option (Grid 12) := box11663_10_gram61_rightRows.map Grid.ofRows
private theorem box11663_10_gram61_right_eq : splitChild? row11663Orientation.signs box11663_10_gram61_run0 0 0 8 11 (-92325316922573) true = box11663_10_gram61_right := by decide +kernel

private def box11663_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram61_left.bind (run row11663Orientation.signs 20 0x61b991b8b19861986132213081b991b6613232b0213061989183b26332b0938096b863b890b881b3))).map Grid.toRows)
private def box11663_10_gram62_run0 : Option (Grid 12) := box11663_10_gram62_run0Rows.map Grid.ofRows
private theorem box11663_10_gram62_run0_eq : (box11663_10_gram61_left.bind (run row11663Orientation.signs 20 0x61b991b8b19861986132213081b991b6613232b0213061989183b26332b0938096b863b890b881b3)) = box11663_10_gram62_run0 := by decide +kernel

private theorem box11663_10_gram62_run : box11663_10_gram61_left.bind (run row11663Orientation.signs 20 0x61b991b8b19861986132213081b991b6613232b0213061989183b26332b0938096b863b890b881b3) = box11663_10_gram62_run0 :=
  box11663_10_gram62_run0_eq

def box11663_10_gram62 : Tree 12 := .close 20 0x61b991b8b19861986132213081b991b6613232b0213061989183b26332b0938096b863b890b881b3
private theorem box11663_10_gram62_checked : box11663_10_gram62.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram61_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram62_run (by decide +kernel)

private def box11663_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram61_right.bind (run row11663Orientation.signs 32 0x932121309310321021b991b690b69286603182b961b96198b2639132613260329231903132b021306398928682b39183b26332b093b893b6b26332b096b863b8b26332b0))).map Grid.toRows)
private def box11663_10_gram63_run0 : Option (Grid 12) := box11663_10_gram63_run0Rows.map Grid.ofRows
private theorem box11663_10_gram63_run0_eq : (box11663_10_gram61_right.bind (run row11663Orientation.signs 32 0x932121309310321021b991b690b69286603182b961b96198b2639132613260329231903132b021306398928682b39183b26332b093b893b6b26332b096b863b8b26332b0)) = box11663_10_gram63_run0 := by decide +kernel

private def box11663_10_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram63_run0.bind (run row11663Orientation.signs 2 0x93212130))).map Grid.toRows)
private def box11663_10_gram63_run32 : Option (Grid 12) := box11663_10_gram63_run32Rows.map Grid.ofRows
private theorem box11663_10_gram63_run32_eq : (box11663_10_gram63_run0.bind (run row11663Orientation.signs 2 0x93212130)) = box11663_10_gram63_run32 := by decide +kernel

private theorem box11663_10_gram63_run : box11663_10_gram61_right.bind (run row11663Orientation.signs 34 0x932121309310321021b991b690b69286603182b961b96198b2639132613260329231903132b021306398928682b39183b26332b093b893b6b26332b096b863b8b26332b0) = box11663_10_gram63_run32 :=
  run_from_eq row11663Orientation.signs 32 2 0x932121309310321021b991b690b69286603182b961b96198b2639132613260329231903132b021306398928682b39183b26332b093b893b6b26332b096b863b8b26332b0 box11663_10_gram63_run0_eq (box11663_10_gram63_run32_eq)

def box11663_10_gram63 : Tree 12 := .close 34 0x932121309310321021b991b690b69286603182b961b96198b2639132613260329231903132b021306398928682b39183b26332b093b893b6b26332b096b863b8b26332b0
private theorem box11663_10_gram63_checked : box11663_10_gram63.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram61_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram63_run (by decide +kernel)

def box11663_10_gram61 : Tree 12 := .split 10 0xb26332b0b26332b082b681b361b3b26332b0b130 8 11 (-92325316922573) box11663_10_gram62 box11663_10_gram63
private theorem box11663_10_gram61_checked : box11663_10_gram61.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram57_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram61_run box11663_10_gram61_left_eq box11663_10_gram61_right_eq box11663_10_gram62_checked box11663_10_gram63_checked

def box11663_10_gram57 : Tree 12 := .split 1 0x90b6 3 11 (47336463770565) box11663_10_gram58 box11663_10_gram61
private theorem box11663_10_gram57_checked : box11663_10_gram57.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram56_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram57_run box11663_10_gram57_left_eq box11663_10_gram57_right_eq box11663_10_gram58_checked box11663_10_gram61_checked

private def box11663_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram56_right.bind (run row11663Orientation.signs 5 0xb26332b0b26332b0b230))).map Grid.toRows)
private def box11663_10_gram64_run0 : Option (Grid 12) := box11663_10_gram64_run0Rows.map Grid.ofRows
private theorem box11663_10_gram64_run0_eq : (box11663_10_gram56_right.bind (run row11663Orientation.signs 5 0xb26332b0b26332b0b230)) = box11663_10_gram64_run0 := by decide +kernel

private theorem box11663_10_gram64_run : box11663_10_gram56_right.bind (run row11663Orientation.signs 5 0xb26332b0b26332b0b230) = box11663_10_gram64_run0 :=
  box11663_10_gram64_run0_eq

private def box11663_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram64_run0 0 0 3 11 (47336463770565) false).map Grid.toRows)
private def box11663_10_gram64_left : Option (Grid 12) := box11663_10_gram64_leftRows.map Grid.ofRows
private theorem box11663_10_gram64_left_eq : splitChild? row11663Orientation.signs box11663_10_gram64_run0 0 0 3 11 (47336463770565) false = box11663_10_gram64_left := by decide +kernel

private def box11663_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram64_run0 0 0 3 11 (47336463770565) true).map Grid.toRows)
private def box11663_10_gram64_right : Option (Grid 12) := box11663_10_gram64_rightRows.map Grid.ofRows
private theorem box11663_10_gram64_right_eq : splitChild? row11663Orientation.signs box11663_10_gram64_run0 0 0 3 11 (47336463770565) true = box11663_10_gram64_right := by decide +kernel

private def box11663_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram64_left.bind (run row11663Orientation.signs 4 0xb32032b6b263b230))).map Grid.toRows)
private def box11663_10_gram65_run0 : Option (Grid 12) := box11663_10_gram65_run0Rows.map Grid.ofRows
private theorem box11663_10_gram65_run0_eq : (box11663_10_gram64_left.bind (run row11663Orientation.signs 4 0xb32032b6b263b230)) = box11663_10_gram65_run0 := by decide +kernel

private theorem box11663_10_gram65_run : box11663_10_gram64_left.bind (run row11663Orientation.signs 4 0xb32032b6b263b230) = box11663_10_gram65_run0 :=
  box11663_10_gram65_run0_eq

def box11663_10_gram65 : Tree 12 := .close 4 0xb32032b6b263b230
private theorem box11663_10_gram65_checked : box11663_10_gram65.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram64_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram65_run (by decide +kernel)

private def box11663_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram64_right.bind (run row11663Orientation.signs 12 0x32b0b230213082b672b3b26372b032b070b3b26332b0b130))).map Grid.toRows)
private def box11663_10_gram66_run0 : Option (Grid 12) := box11663_10_gram66_run0Rows.map Grid.ofRows
private theorem box11663_10_gram66_run0_eq : (box11663_10_gram64_right.bind (run row11663Orientation.signs 12 0x32b0b230213082b672b3b26372b032b070b3b26332b0b130)) = box11663_10_gram66_run0 := by decide +kernel

private theorem box11663_10_gram66_run : box11663_10_gram64_right.bind (run row11663Orientation.signs 12 0x32b0b230213082b672b3b26372b032b070b3b26332b0b130) = box11663_10_gram66_run0 :=
  box11663_10_gram66_run0_eq

private def box11663_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram66_run0 0 0 8 11 (-92325316922573) false).map Grid.toRows)
private def box11663_10_gram66_left : Option (Grid 12) := box11663_10_gram66_leftRows.map Grid.ofRows
private theorem box11663_10_gram66_left_eq : splitChild? row11663Orientation.signs box11663_10_gram66_run0 0 0 8 11 (-92325316922573) false = box11663_10_gram66_left := by decide +kernel

private def box11663_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram66_run0 0 0 8 11 (-92325316922573) true).map Grid.toRows)
private def box11663_10_gram66_right : Option (Grid 12) := box11663_10_gram66_rightRows.map Grid.ofRows
private theorem box11663_10_gram66_right_eq : splitChild? row11663Orientation.signs box11663_10_gram66_run0 0 0 8 11 (-92325316922573) true = box11663_10_gram66_right := by decide +kernel

private def box11663_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram66_left.bind (run row11663Orientation.signs 19 0x81b991b8b198b1329132813221303210928682b391832183813232b0b28096b893b882b681b3))).map Grid.toRows)
private def box11663_10_gram67_run0 : Option (Grid 12) := box11663_10_gram67_run0Rows.map Grid.ofRows
private theorem box11663_10_gram67_run0_eq : (box11663_10_gram66_left.bind (run row11663Orientation.signs 19 0x81b991b8b198b1329132813221303210928682b391832183813232b0b28096b893b882b681b3)) = box11663_10_gram67_run0 := by decide +kernel

private theorem box11663_10_gram67_run : box11663_10_gram66_left.bind (run row11663Orientation.signs 19 0x81b991b8b198b1329132813221303210928682b391832183813232b0b28096b893b882b681b3) = box11663_10_gram67_run0 :=
  box11663_10_gram67_run0_eq

def box11663_10_gram67 : Tree 12 := .close 19 0x81b991b8b198b1329132813221303210928682b391832183813232b0b28096b893b882b681b3
private theorem box11663_10_gram67_checked : box11663_10_gram67.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram66_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram67_run (by decide +kernel)

private def box11663_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram66_right.bind (run row11663Orientation.signs 25 0x9231932132b02130928682b32193b263913232b0213093b893b6928682b3b2639172973232b096b863b892b8b286928682b3))).map Grid.toRows)
private def box11663_10_gram68_run0 : Option (Grid 12) := box11663_10_gram68_run0Rows.map Grid.ofRows
private theorem box11663_10_gram68_run0_eq : (box11663_10_gram66_right.bind (run row11663Orientation.signs 25 0x9231932132b02130928682b32193b263913232b0213093b893b6928682b3b2639172973232b096b863b892b8b286928682b3)) = box11663_10_gram68_run0 := by decide +kernel

private theorem box11663_10_gram68_run : box11663_10_gram66_right.bind (run row11663Orientation.signs 25 0x9231932132b02130928682b32193b263913232b0213093b893b6928682b3b2639172973232b096b863b892b8b286928682b3) = box11663_10_gram68_run0 :=
  box11663_10_gram68_run0_eq

def box11663_10_gram68 : Tree 12 := .close 25 0x9231932132b02130928682b32193b263913232b0213093b893b6928682b3b2639172973232b096b863b892b8b286928682b3
private theorem box11663_10_gram68_checked : box11663_10_gram68.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram66_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram68_run (by decide +kernel)

def box11663_10_gram66 : Tree 12 := .split 12 0x32b0b230213082b672b3b26372b032b070b3b26332b0b130 8 11 (-92325316922573) box11663_10_gram67 box11663_10_gram68
private theorem box11663_10_gram66_checked : box11663_10_gram66.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram64_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram66_run box11663_10_gram66_left_eq box11663_10_gram66_right_eq box11663_10_gram67_checked box11663_10_gram68_checked

def box11663_10_gram64 : Tree 12 := .split 5 0xb26332b0b26332b0b230 3 11 (47336463770565) box11663_10_gram65 box11663_10_gram66
private theorem box11663_10_gram64_checked : box11663_10_gram64.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram56_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram64_run box11663_10_gram64_left_eq box11663_10_gram64_right_eq box11663_10_gram65_checked box11663_10_gram66_checked

def box11663_10_gram56 : Tree 12 := .split 1 0x96b8 0 11 (100718128811784) box11663_10_gram57 box11663_10_gram64
private theorem box11663_10_gram56_checked : box11663_10_gram56.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram55_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram56_run box11663_10_gram56_left_eq box11663_10_gram56_right_eq box11663_10_gram57_checked box11663_10_gram64_checked

private def box11663_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram55_right.bind (run row11663Orientation.signs 10 0xb69898b6b896b98686b996b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_10_gram69_run0 : Option (Grid 12) := box11663_10_gram69_run0Rows.map Grid.ofRows
private theorem box11663_10_gram69_run0_eq : (box11663_10_gram55_right.bind (run row11663Orientation.signs 10 0xb69898b6b896b98686b996b8b89696b8b89696b8)) = box11663_10_gram69_run0 := by decide +kernel

private theorem box11663_10_gram69_run : box11663_10_gram55_right.bind (run row11663Orientation.signs 10 0xb69898b6b896b98686b996b8b89696b8b89696b8) = box11663_10_gram69_run0 :=
  box11663_10_gram69_run0_eq

def box11663_10_gram69 : Tree 12 := .close 10 0xb69898b6b896b98686b996b8b89696b8b89696b8
private theorem box11663_10_gram69_checked : box11663_10_gram69.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram69_run (by decide +kernel)

def box11663_10_gram55 : Tree 12 := .split 0 0x0 8 11 (-69685450903132) box11663_10_gram56 box11663_10_gram69
theorem box11663_10_gram55_checked : box11663_10_gram55.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram55_run box11663_10_gram55_left_eq box11663_10_gram55_right_eq box11663_10_gram56_checked box11663_10_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
