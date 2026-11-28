module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10678 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10678_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10678Pattern row10678Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box10678_4_start : Option (Grid 12) := box10678_4_startRows.map Grid.ofRows
private theorem box10678_4_start_eq : (some (angleStart row10678Pattern row10678Cuts (205635062673177, 206004498580110))) = box10678_4_start := by decide +kernel

private def box10678_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_4_start.bind (run row10678Orientation.signs 8 0x90312130321074ba4391904197314031))).map Grid.toRows)
private def box10678_4_gram0_run0 : Option (Grid 12) := box10678_4_gram0_run0Rows.map Grid.ofRows
private theorem box10678_4_gram0_run0_eq : (box10678_4_start.bind (run row10678Orientation.signs 8 0x90312130321074ba4391904197314031)) = box10678_4_gram0_run0 := by decide +kernel

private theorem box10678_4_gram0_run : box10678_4_start.bind (run row10678Orientation.signs 8 0x90312130321074ba4391904197314031) = box10678_4_gram0_run0 :=
  box10678_4_gram0_run0_eq

private def box10678_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_4_gram0_run0 0 0 4 7 (-96776882242099) false).map Grid.toRows)
private def box10678_4_gram0_left : Option (Grid 12) := box10678_4_gram0_leftRows.map Grid.ofRows
private theorem box10678_4_gram0_left_eq : splitChild? row10678Orientation.signs box10678_4_gram0_run0 0 0 4 7 (-96776882242099) false = box10678_4_gram0_left := by decide +kernel

private def box10678_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_4_gram0_run0 0 0 4 7 (-96776882242099) true).map Grid.toRows)
private def box10678_4_gram0_right : Option (Grid 12) := box10678_4_gram0_rightRows.map Grid.ofRows
private theorem box10678_4_gram0_right_eq : splitChild? row10678Orientation.signs box10678_4_gram0_run0 0 0 4 7 (-96776882242099) true = box10678_4_gram0_right := by decide +kernel

private def box10678_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_4_gram0_left.bind (run row10678Orientation.signs 32 0x9052504242b192312130321021b942b5b985b87575b450b4b9a4a9749574b174b074b25470834251b041403174ba43b7b4a742b575b451b4b1a487949784b174a174a19374bab4a7a97474bab4a7))).map Grid.toRows)
private def box10678_4_gram1_run0 : Option (Grid 12) := box10678_4_gram1_run0Rows.map Grid.ofRows
private theorem box10678_4_gram1_run0_eq : (box10678_4_gram0_left.bind (run row10678Orientation.signs 32 0x9052504242b192312130321021b942b5b985b87575b450b4b9a4a9749574b174b074b25470834251b041403174ba43b7b4a742b575b451b4b1a487949784b174a174a19374bab4a7a97474bab4a7)) = box10678_4_gram1_run0 := by decide +kernel

private def box10678_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_4_gram1_run0.bind (run row10678Orientation.signs 7 0x9052504242b192312130321021b9))).map Grid.toRows)
private def box10678_4_gram1_run32 : Option (Grid 12) := box10678_4_gram1_run32Rows.map Grid.ofRows
private theorem box10678_4_gram1_run32_eq : (box10678_4_gram1_run0.bind (run row10678Orientation.signs 7 0x9052504242b192312130321021b9)) = box10678_4_gram1_run32 := by decide +kernel

private theorem box10678_4_gram1_run : box10678_4_gram0_left.bind (run row10678Orientation.signs 39 0x9052504242b192312130321021b942b5b985b87575b450b4b9a4a9749574b174b074b25470834251b041403174ba43b7b4a742b575b451b4b1a487949784b174a174a19374bab4a7a97474bab4a7) = box10678_4_gram1_run32 :=
  run_from_eq row10678Orientation.signs 32 7 0x9052504242b192312130321021b942b5b985b87575b450b4b9a4a9749574b174b074b25470834251b041403174ba43b7b4a742b575b451b4b1a487949784b174a174a19374bab4a7a97474bab4a7 box10678_4_gram1_run0_eq (box10678_4_gram1_run32_eq)

def box10678_4_gram1 : Tree 12 := .close 39 0x9052504242b192312130321021b942b5b985b87575b450b4b9a4a9749574b174b074b25470834251b041403174ba43b7b4a742b575b451b4b1a487949784b174a174a19374bab4a7a97474bab4a7
private theorem box10678_4_gram1_checked : box10678_4_gram1.checkToFrom row10678Orientation.signs (fun _ => false) box10678_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box10678_4_gram1_run (by decide +kernel)

private def box10678_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_4_gram0_right.bind (run row10678Orientation.signs 3 0x431040314310))).map Grid.toRows)
private def box10678_4_gram2_run0 : Option (Grid 12) := box10678_4_gram2_run0Rows.map Grid.ofRows
private theorem box10678_4_gram2_run0_eq : (box10678_4_gram0_right.bind (run row10678Orientation.signs 3 0x431040314310)) = box10678_4_gram2_run0 := by decide +kernel

private theorem box10678_4_gram2_run : box10678_4_gram0_right.bind (run row10678Orientation.signs 3 0x431040314310) = box10678_4_gram2_run0 :=
  box10678_4_gram2_run0_eq

private def box10678_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_4_gram2_run0 0 0 3 4 (91006814955193) false).map Grid.toRows)
private def box10678_4_gram2_left : Option (Grid 12) := box10678_4_gram2_leftRows.map Grid.ofRows
private theorem box10678_4_gram2_left_eq : splitChild? row10678Orientation.signs box10678_4_gram2_run0 0 0 3 4 (91006814955193) false = box10678_4_gram2_left := by decide +kernel

private def box10678_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_4_gram2_run0 0 0 3 4 (91006814955193) true).map Grid.toRows)
private def box10678_4_gram2_right : Option (Grid 12) := box10678_4_gram2_rightRows.map Grid.ofRows
private theorem box10678_4_gram2_right_eq : splitChild? row10678Orientation.signs box10678_4_gram2_run0 0 0 3 4 (91006814955193) true = box10678_4_gram2_right := by decide +kernel

private def box10678_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_4_gram2_left.bind (run row10678Orientation.signs 32 0x705450737043403143b7b4a7b35453417430b4a7b37551747054743075baa5b7705475baa598a5b79571403175baa5b797a475baa5985183a9439384954350434391538491848143))).map Grid.toRows)
private def box10678_4_gram3_run0 : Option (Grid 12) := box10678_4_gram3_run0Rows.map Grid.ofRows
private theorem box10678_4_gram3_run0_eq : (box10678_4_gram2_left.bind (run row10678Orientation.signs 32 0x705450737043403143b7b4a7b35453417430b4a7b37551747054743075baa5b7705475baa598a5b79571403175baa5b797a475baa5985183a9439384954350434391538491848143)) = box10678_4_gram3_run0 := by decide +kernel

private def box10678_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_4_gram3_run0.bind (run row10678Orientation.signs 4 0x7054507370434031))).map Grid.toRows)
private def box10678_4_gram3_run32 : Option (Grid 12) := box10678_4_gram3_run32Rows.map Grid.ofRows
private theorem box10678_4_gram3_run32_eq : (box10678_4_gram3_run0.bind (run row10678Orientation.signs 4 0x7054507370434031)) = box10678_4_gram3_run32 := by decide +kernel

private theorem box10678_4_gram3_run : box10678_4_gram2_left.bind (run row10678Orientation.signs 36 0x705450737043403143b7b4a7b35453417430b4a7b37551747054743075baa5b7705475baa598a5b79571403175baa5b797a475baa5985183a9439384954350434391538491848143) = box10678_4_gram3_run32 :=
  run_from_eq row10678Orientation.signs 32 4 0x705450737043403143b7b4a7b35453417430b4a7b37551747054743075baa5b7705475baa598a5b79571403175baa5b797a475baa5985183a9439384954350434391538491848143 box10678_4_gram3_run0_eq (box10678_4_gram3_run32_eq)

def box10678_4_gram3 : Tree 12 := .close 36 0x705450737043403143b7b4a7b35453417430b4a7b37551747054743075baa5b7705475baa598a5b79571403175baa5b797a475baa5985183a9439384954350434391538491848143
private theorem box10678_4_gram3_checked : box10678_4_gram3.checkToFrom row10678Orientation.signs (fun _ => false) box10678_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box10678_4_gram3_run (by decide +kernel)

private def box10678_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_4_gram2_right.bind (run row10678Orientation.signs 32 0x907660b4b0747054975175ba5198a5b7b4a797a4b0a49184908450845174814380434031a540431075baa5b75084a04380434031a540431075baa5985084a9439543a0438043a0414031534051404310a183814340314310938450844031))).map Grid.toRows)
private def box10678_4_gram4_run0 : Option (Grid 12) := box10678_4_gram4_run0Rows.map Grid.ofRows
private theorem box10678_4_gram4_run0_eq : (box10678_4_gram2_right.bind (run row10678Orientation.signs 32 0x907660b4b0747054975175ba5198a5b7b4a797a4b0a49184908450845174814380434031a540431075baa5b75084a04380434031a540431075baa5985084a9439543a0438043a0414031534051404310a183814340314310938450844031)) = box10678_4_gram4_run0 := by decide +kernel

private def box10678_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_4_gram4_run0.bind (run row10678Orientation.signs 15 0x907660b4b0747054975175ba5198a5b7b4a797a4b0a49184908450845174))).map Grid.toRows)
private def box10678_4_gram4_run32 : Option (Grid 12) := box10678_4_gram4_run32Rows.map Grid.ofRows
private theorem box10678_4_gram4_run32_eq : (box10678_4_gram4_run0.bind (run row10678Orientation.signs 15 0x907660b4b0747054975175ba5198a5b7b4a797a4b0a49184908450845174)) = box10678_4_gram4_run32 := by decide +kernel

private theorem box10678_4_gram4_run : box10678_4_gram2_right.bind (run row10678Orientation.signs 47 0x907660b4b0747054975175ba5198a5b7b4a797a4b0a49184908450845174814380434031a540431075baa5b75084a04380434031a540431075baa5985084a9439543a0438043a0414031534051404310a183814340314310938450844031) = box10678_4_gram4_run32 :=
  run_from_eq row10678Orientation.signs 32 15 0x907660b4b0747054975175ba5198a5b7b4a797a4b0a49184908450845174814380434031a540431075baa5b75084a04380434031a540431075baa5985084a9439543a0438043a0414031534051404310a183814340314310938450844031 box10678_4_gram4_run0_eq (box10678_4_gram4_run32_eq)

def box10678_4_gram4 : Tree 12 := .close 47 0x907660b4b0747054975175ba5198a5b7b4a797a4b0a49184908450845174814380434031a540431075baa5b75084a04380434031a540431075baa5985084a9439543a0438043a0414031534051404310a183814340314310938450844031
private theorem box10678_4_gram4_checked : box10678_4_gram4.checkToFrom row10678Orientation.signs (fun _ => false) box10678_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box10678_4_gram4_run (by decide +kernel)

def box10678_4_gram2 : Tree 12 := .split 3 0x431040314310 3 4 (91006814955193) box10678_4_gram3 box10678_4_gram4
private theorem box10678_4_gram2_checked : box10678_4_gram2.checkToFrom row10678Orientation.signs (fun _ => false) box10678_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box10678_4_gram2_run box10678_4_gram2_left_eq box10678_4_gram2_right_eq box10678_4_gram3_checked box10678_4_gram4_checked

def box10678_4_gram0 : Tree 12 := .split 8 0x90312130321074ba4391904197314031 4 7 (-96776882242099) box10678_4_gram1 box10678_4_gram2
private theorem box10678_4_gram0_checked : box10678_4_gram0.checkToFrom row10678Orientation.signs (fun _ => false) box10678_4_start = true :=
  Tree.checkToFrom_split_eq box10678_4_gram0_run box10678_4_gram0_left_eq box10678_4_gram0_right_eq box10678_4_gram1_checked box10678_4_gram2_checked

def box10678_4 : CoherenceTree 12 := .box box10678_4_gram0

theorem box10678_4_checked : box10678_4.withAngles row10678Pattern row10678Orientation.signs row10678Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10678Pattern) (s := row10678Orientation.signs) (cuts := row10678Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box10678_4_gram0)
    box10678_4_start_eq box10678_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
