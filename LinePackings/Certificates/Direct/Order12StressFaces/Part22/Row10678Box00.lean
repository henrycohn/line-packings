module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10678 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10678_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10678Pattern row10678Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box10678_0_start : Option (Grid 12) := box10678_0_startRows.map Grid.ofRows
private theorem box10678_0_start_eq : (some (angleStart row10678Pattern row10678Cuts (203787883138514, 204526754952379))) = box10678_0_start := by decide +kernel

private def box10678_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_0_start.bind (run row10678Orientation.signs 13 0x2130321090312130321074bab052439190419731403121303210))).map Grid.toRows)
private def box10678_0_gram0_run0 : Option (Grid 12) := box10678_0_gram0_run0Rows.map Grid.ofRows
private theorem box10678_0_gram0_run0_eq : (box10678_0_start.bind (run row10678Orientation.signs 13 0x2130321090312130321074bab052439190419731403121303210)) = box10678_0_gram0_run0 := by decide +kernel

private theorem box10678_0_gram0_run : box10678_0_start.bind (run row10678Orientation.signs 13 0x2130321090312130321074bab052439190419731403121303210) = box10678_0_gram0_run0 :=
  box10678_0_gram0_run0_eq

private def box10678_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_0_gram0_run0 0 0 4 7 (-93332432650323) false).map Grid.toRows)
private def box10678_0_gram0_left : Option (Grid 12) := box10678_0_gram0_leftRows.map Grid.ofRows
private theorem box10678_0_gram0_left_eq : splitChild? row10678Orientation.signs box10678_0_gram0_run0 0 0 4 7 (-93332432650323) false = box10678_0_gram0_left := by decide +kernel

private def box10678_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_0_gram0_run0 0 0 4 7 (-93332432650323) true).map Grid.toRows)
private def box10678_0_gram0_right : Option (Grid 12) := box10678_0_gram0_rightRows.map Grid.ofRows
private theorem box10678_0_gram0_right_eq : splitChild? row10678Orientation.signs box10678_0_gram0_run0 0 0 4 7 (-93332432650323) true = box10678_0_gram0_right := by decide +kernel

private def box10678_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_0_gram0_left.bind (run row10678Orientation.signs 32 0x10b7b09670969076b98560b49784b8749574b0748754705450626052b04150414031431074bab4a7b87575b465b451b460b4b9a4b1a4b174a174b074a19370834031431074bab4a78794a9744031431074bab4a74031))).map Grid.toRows)
private def box10678_0_gram1_run0 : Option (Grid 12) := box10678_0_gram1_run0Rows.map Grid.ofRows
private theorem box10678_0_gram1_run0_eq : (box10678_0_gram0_left.bind (run row10678Orientation.signs 32 0x10b7b09670969076b98560b49784b8749574b0748754705450626052b04150414031431074bab4a7b87575b465b451b460b4b9a4b1a4b174a174b074a19370834031431074bab4a78794a9744031431074bab4a74031)) = box10678_0_gram1_run0 := by decide +kernel

private def box10678_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_0_gram1_run0.bind (run row10678Orientation.signs 11 0x10b7b09670969076b98560b49784b8749574b0748754))).map Grid.toRows)
private def box10678_0_gram1_run32 : Option (Grid 12) := box10678_0_gram1_run32Rows.map Grid.ofRows
private theorem box10678_0_gram1_run32_eq : (box10678_0_gram1_run0.bind (run row10678Orientation.signs 11 0x10b7b09670969076b98560b49784b8749574b0748754)) = box10678_0_gram1_run32 := by decide +kernel

private theorem box10678_0_gram1_run : box10678_0_gram0_left.bind (run row10678Orientation.signs 43 0x10b7b09670969076b98560b49784b8749574b0748754705450626052b04150414031431074bab4a7b87575b465b451b460b4b9a4b1a4b174a174b074a19370834031431074bab4a78794a9744031431074bab4a74031) = box10678_0_gram1_run32 :=
  run_from_eq row10678Orientation.signs 32 11 0x10b7b09670969076b98560b49784b8749574b0748754705450626052b04150414031431074bab4a7b87575b465b451b460b4b9a4b1a4b174a174b074a19370834031431074bab4a78794a9744031431074bab4a74031 box10678_0_gram1_run0_eq (box10678_0_gram1_run32_eq)

def box10678_0_gram1 : Tree 12 := .close 43 0x10b7b09670969076b98560b49784b8749574b0748754705450626052b04150414031431074bab4a7b87575b465b451b460b4b9a4b1a4b174a174b074a19370834031431074bab4a78794a9744031431074bab4a74031
private theorem box10678_0_gram1_checked : box10678_0_gram1.checkToFrom row10678Orientation.signs (fun _ => false) box10678_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box10678_0_gram1_run (by decide +kernel)

private def box10678_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_0_gram0_right.bind (run row10678Orientation.signs 4 0x4310403143104031))).map Grid.toRows)
private def box10678_0_gram2_run0 : Option (Grid 12) := box10678_0_gram2_run0Rows.map Grid.ofRows
private theorem box10678_0_gram2_run0_eq : (box10678_0_gram0_right.bind (run row10678Orientation.signs 4 0x4310403143104031)) = box10678_0_gram2_run0 := by decide +kernel

private theorem box10678_0_gram2_run : box10678_0_gram0_right.bind (run row10678Orientation.signs 4 0x4310403143104031) = box10678_0_gram2_run0 :=
  box10678_0_gram2_run0_eq

private def box10678_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_0_gram2_run0 0 0 3 4 (89190353292515) false).map Grid.toRows)
private def box10678_0_gram2_left : Option (Grid 12) := box10678_0_gram2_leftRows.map Grid.ofRows
private theorem box10678_0_gram2_left_eq : splitChild? row10678Orientation.signs box10678_0_gram2_run0 0 0 3 4 (89190353292515) false = box10678_0_gram2_left := by decide +kernel

private def box10678_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_0_gram2_run0 0 0 3 4 (89190353292515) true).map Grid.toRows)
private def box10678_0_gram2_right : Option (Grid 12) := box10678_0_gram2_rightRows.map Grid.ofRows
private theorem box10678_0_gram2_right_eq : splitChild? row10678Orientation.signs box10678_0_gram2_run0 0 0 3 4 (89190353292515) true = box10678_0_gram2_right := by decide +kernel

private def box10678_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_0_gram2_left.bind (run row10678Orientation.signs 32 0x21977296927697a4715451839743754354719271975174517251534175baa598a5b7537451745183a9438143957175baa598a5b753744391957175baa59897a451a4538491845184a193a94395438143))).map Grid.toRows)
private def box10678_0_gram3_run0 : Option (Grid 12) := box10678_0_gram3_run0Rows.map Grid.ofRows
private theorem box10678_0_gram3_run0_eq : (box10678_0_gram2_left.bind (run row10678Orientation.signs 32 0x21977296927697a4715451839743754354719271975174517251534175baa598a5b7537451745183a9438143957175baa598a5b753744391957175baa59897a451a4538491845184a193a94395438143)) = box10678_0_gram3_run0 := by decide +kernel

private def box10678_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_0_gram3_run0.bind (run row10678Orientation.signs 8 0x21977296927697a47154518397437543))).map Grid.toRows)
private def box10678_0_gram3_run32 : Option (Grid 12) := box10678_0_gram3_run32Rows.map Grid.ofRows
private theorem box10678_0_gram3_run32_eq : (box10678_0_gram3_run0.bind (run row10678Orientation.signs 8 0x21977296927697a47154518397437543)) = box10678_0_gram3_run32 := by decide +kernel

private theorem box10678_0_gram3_run : box10678_0_gram2_left.bind (run row10678Orientation.signs 40 0x21977296927697a4715451839743754354719271975174517251534175baa598a5b7537451745183a9438143957175baa598a5b753744391957175baa59897a451a4538491845184a193a94395438143) = box10678_0_gram3_run32 :=
  run_from_eq row10678Orientation.signs 32 8 0x21977296927697a4715451839743754354719271975174517251534175baa598a5b7537451745183a9438143957175baa598a5b753744391957175baa59897a451a4538491845184a193a94395438143 box10678_0_gram3_run0_eq (box10678_0_gram3_run32_eq)

def box10678_0_gram3 : Tree 12 := .close 40 0x21977296927697a4715451839743754354719271975174517251534175baa598a5b7537451745183a9438143957175baa598a5b753744391957175baa59897a451a4538491845184a193a94395438143
private theorem box10678_0_gram3_checked : box10678_0_gram3.checkToFrom row10678Orientation.signs (fun _ => false) box10678_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box10678_0_gram3_run (by decide +kernel)

private def box10678_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_0_gram2_right.bind (run row10678Orientation.signs 32 0x90529571973075ba5198a5b791849084507481438043704392314031a540431075baa5985084a9439543a0438043a0414031534051404310a1838143403143104031))).map Grid.toRows)
private def box10678_0_gram4_run0 : Option (Grid 12) := box10678_0_gram4_run0Rows.map Grid.ofRows
private theorem box10678_0_gram4_run0_eq : (box10678_0_gram2_right.bind (run row10678Orientation.signs 32 0x90529571973075ba5198a5b791849084507481438043704392314031a540431075baa5985084a9439543a0438043a0414031534051404310a1838143403143104031)) = box10678_0_gram4_run0 := by decide +kernel

private def box10678_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_0_gram4_run0.bind (run row10678Orientation.signs 1 0x9052))).map Grid.toRows)
private def box10678_0_gram4_run32 : Option (Grid 12) := box10678_0_gram4_run32Rows.map Grid.ofRows
private theorem box10678_0_gram4_run32_eq : (box10678_0_gram4_run0.bind (run row10678Orientation.signs 1 0x9052)) = box10678_0_gram4_run32 := by decide +kernel

private theorem box10678_0_gram4_run : box10678_0_gram2_right.bind (run row10678Orientation.signs 33 0x90529571973075ba5198a5b791849084507481438043704392314031a540431075baa5985084a9439543a0438043a0414031534051404310a1838143403143104031) = box10678_0_gram4_run32 :=
  run_from_eq row10678Orientation.signs 32 1 0x90529571973075ba5198a5b791849084507481438043704392314031a540431075baa5985084a9439543a0438043a0414031534051404310a1838143403143104031 box10678_0_gram4_run0_eq (box10678_0_gram4_run32_eq)

def box10678_0_gram4 : Tree 12 := .close 33 0x90529571973075ba5198a5b791849084507481438043704392314031a540431075baa5985084a9439543a0438043a0414031534051404310a1838143403143104031
private theorem box10678_0_gram4_checked : box10678_0_gram4.checkToFrom row10678Orientation.signs (fun _ => false) box10678_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box10678_0_gram4_run (by decide +kernel)

def box10678_0_gram2 : Tree 12 := .split 4 0x4310403143104031 3 4 (89190353292515) box10678_0_gram3 box10678_0_gram4
private theorem box10678_0_gram2_checked : box10678_0_gram2.checkToFrom row10678Orientation.signs (fun _ => false) box10678_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box10678_0_gram2_run box10678_0_gram2_left_eq box10678_0_gram2_right_eq box10678_0_gram3_checked box10678_0_gram4_checked

def box10678_0_gram0 : Tree 12 := .split 13 0x2130321090312130321074bab052439190419731403121303210 4 7 (-93332432650323) box10678_0_gram1 box10678_0_gram2
private theorem box10678_0_gram0_checked : box10678_0_gram0.checkToFrom row10678Orientation.signs (fun _ => false) box10678_0_start = true :=
  Tree.checkToFrom_split_eq box10678_0_gram0_run box10678_0_gram0_left_eq box10678_0_gram0_right_eq box10678_0_gram1_checked box10678_0_gram2_checked

def box10678_0 : CoherenceTree 12 := .box box10678_0_gram0

theorem box10678_0_checked : box10678_0.withAngles row10678Pattern row10678Orientation.signs row10678Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10678Pattern) (s := row10678Orientation.signs) (cuts := row10678Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box10678_0_gram0)
    box10678_0_start_eq box10678_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
