module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27762 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27762_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27762Pattern row27762Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27762_3_start : Option (Grid 12) := box27762_3_startRows.map Grid.ofRows
private theorem box27762_3_start_eq : (some (angleStart row27762Pattern row27762Cuts (206373934487043, 206743370393976))) = box27762_3_start := by decide +kernel

private def box27762_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_3_start.bind (run row27762Orientation.signs 32 0xb2539642321092b7709452b3b253974252a192402130321052b392532130321092b6b093b25352a19640213032102187b39592645263604287a175a176812130))).map Grid.toRows)
private def box27762_3_gram0_run0 : Option (Grid 12) := box27762_3_gram0_run0Rows.map Grid.ofRows
private theorem box27762_3_gram0_run0_eq : (box27762_3_start.bind (run row27762Orientation.signs 32 0xb2539642321092b7709452b3b253974252a192402130321052b392532130321092b6b093b25352a19640213032102187b39592645263604287a175a176812130)) = box27762_3_gram0_run0 := by decide +kernel

private theorem box27762_3_gram0_run : box27762_3_start.bind (run row27762Orientation.signs 32 0xb2539642321092b7709452b3b253974252a192402130321052b392532130321092b6b093b25352a19640213032102187b39592645263604287a175a176812130) = box27762_3_gram0_run0 :=
  box27762_3_gram0_run0_eq

private def box27762_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_3_gram0_run0 0 0 6 7 (98893614848973) false).map Grid.toRows)
private def box27762_3_gram0_left : Option (Grid 12) := box27762_3_gram0_leftRows.map Grid.ofRows
private theorem box27762_3_gram0_left_eq : splitChild? row27762Orientation.signs box27762_3_gram0_run0 0 0 6 7 (98893614848973) false = box27762_3_gram0_left := by decide +kernel

private def box27762_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_3_gram0_run0 0 0 6 7 (98893614848973) true).map Grid.toRows)
private def box27762_3_gram0_right : Option (Grid 12) := box27762_3_gram0_rightRows.map Grid.ofRows
private theorem box27762_3_gram0_right_eq : splitChild? row27762Orientation.signs box27762_3_gram0_run0 0 0 6 7 (98893614848973) true = box27762_3_gram0_right := by decide +kernel

private def box27762_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_3_gram0_left.bind (run row27762Orientation.signs 4 0xb09452b3b462b276))).map Grid.toRows)
private def box27762_3_gram1_run0 : Option (Grid 12) := box27762_3_gram1_run0Rows.map Grid.ofRows
private theorem box27762_3_gram1_run0_eq : (box27762_3_gram0_left.bind (run row27762Orientation.signs 4 0xb09452b3b462b276)) = box27762_3_gram1_run0 := by decide +kernel

private theorem box27762_3_gram1_run : box27762_3_gram0_left.bind (run row27762Orientation.signs 4 0xb09452b3b462b276) = box27762_3_gram1_run0 :=
  box27762_3_gram1_run0_eq

private def box27762_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_3_gram1_run0 0 0 5 7 (-114029799856744) false).map Grid.toRows)
private def box27762_3_gram1_left : Option (Grid 12) := box27762_3_gram1_leftRows.map Grid.ofRows
private theorem box27762_3_gram1_left_eq : splitChild? row27762Orientation.signs box27762_3_gram1_run0 0 0 5 7 (-114029799856744) false = box27762_3_gram1_left := by decide +kernel

private def box27762_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_3_gram1_run0 0 0 5 7 (-114029799856744) true).map Grid.toRows)
private def box27762_3_gram1_right : Option (Grid 12) := box27762_3_gram1_rightRows.map Grid.ofRows
private theorem box27762_3_gram1_right_eq : splitChild? row27762Orientation.signs box27762_3_gram1_run0 0 0 5 7 (-114029799856744) true = box27762_3_gram1_right := by decide +kernel

private def box27762_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_3_gram1_left.bind (run row27762Orientation.signs 1 0x7052))).map Grid.toRows)
private def box27762_3_gram2_run0 : Option (Grid 12) := box27762_3_gram2_run0Rows.map Grid.ofRows
private theorem box27762_3_gram2_run0_eq : (box27762_3_gram1_left.bind (run row27762Orientation.signs 1 0x7052)) = box27762_3_gram2_run0 := by decide +kernel

private theorem box27762_3_gram2_run : box27762_3_gram1_left.bind (run row27762Orientation.signs 1 0x7052) = box27762_3_gram2_run0 :=
  box27762_3_gram2_run0_eq

def box27762_3_gram2 : Tree 12 := .close 1 0x7052
private theorem box27762_3_gram2_checked : box27762_3_gram2.checkToFrom row27762Orientation.signs (fun _ => false) box27762_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27762_3_gram2_run (by decide +kernel)

private def box27762_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_3_gram1_right.bind (run row27762Orientation.signs 12 0xb59050b990b5b095b072705150b9b09550b3b07270949754))).map Grid.toRows)
private def box27762_3_gram3_run0 : Option (Grid 12) := box27762_3_gram3_run0Rows.map Grid.ofRows
private theorem box27762_3_gram3_run0_eq : (box27762_3_gram1_right.bind (run row27762Orientation.signs 12 0xb59050b990b5b095b072705150b9b09550b3b07270949754)) = box27762_3_gram3_run0 := by decide +kernel

private theorem box27762_3_gram3_run : box27762_3_gram1_right.bind (run row27762Orientation.signs 12 0xb59050b990b5b095b072705150b9b09550b3b07270949754) = box27762_3_gram3_run0 :=
  box27762_3_gram3_run0_eq

def box27762_3_gram3 : Tree 12 := .close 12 0xb59050b990b5b095b072705150b9b09550b3b07270949754
private theorem box27762_3_gram3_checked : box27762_3_gram3.checkToFrom row27762Orientation.signs (fun _ => false) box27762_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27762_3_gram3_run (by decide +kernel)

def box27762_3_gram1 : Tree 12 := .split 4 0xb09452b3b462b276 5 7 (-114029799856744) box27762_3_gram2 box27762_3_gram3
private theorem box27762_3_gram1_checked : box27762_3_gram1.checkToFrom row27762Orientation.signs (fun _ => false) box27762_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27762_3_gram1_run box27762_3_gram1_left_eq box27762_3_gram1_right_eq box27762_3_gram2_checked box27762_3_gram3_checked

private def box27762_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_3_gram0_right.bind (run row27762Orientation.signs 31 0x90b7b09797b690b57065b094709450b39672b07260729762706290427681605150b996b792b797b6b4a561a5a4757094a674976450b39672b07275627062))).map Grid.toRows)
private def box27762_3_gram4_run0 : Option (Grid 12) := box27762_3_gram4_run0Rows.map Grid.ofRows
private theorem box27762_3_gram4_run0_eq : (box27762_3_gram0_right.bind (run row27762Orientation.signs 31 0x90b7b09797b690b57065b094709450b39672b07260729762706290427681605150b996b792b797b6b4a561a5a4757094a674976450b39672b07275627062)) = box27762_3_gram4_run0 := by decide +kernel

private theorem box27762_3_gram4_run : box27762_3_gram0_right.bind (run row27762Orientation.signs 31 0x90b7b09797b690b57065b094709450b39672b07260729762706290427681605150b996b792b797b6b4a561a5a4757094a674976450b39672b07275627062) = box27762_3_gram4_run0 :=
  box27762_3_gram4_run0_eq

def box27762_3_gram4 : Tree 12 := .close 31 0x90b7b09797b690b57065b094709450b39672b07260729762706290427681605150b996b792b797b6b4a561a5a4757094a674976450b39672b07275627062
private theorem box27762_3_gram4_checked : box27762_3_gram4.checkToFrom row27762Orientation.signs (fun _ => false) box27762_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box27762_3_gram4_run (by decide +kernel)

def box27762_3_gram0 : Tree 12 := .split 32 0xb2539642321092b7709452b3b253974252a192402130321052b392532130321092b6b093b25352a19640213032102187b39592645263604287a175a176812130 6 7 (98893614848973) box27762_3_gram1 box27762_3_gram4
private theorem box27762_3_gram0_checked : box27762_3_gram0.checkToFrom row27762Orientation.signs (fun _ => false) box27762_3_start = true :=
  Tree.checkToFrom_split_eq box27762_3_gram0_run box27762_3_gram0_left_eq box27762_3_gram0_right_eq box27762_3_gram1_checked box27762_3_gram4_checked

def box27762_3 : CoherenceTree 12 := .box box27762_3_gram0

theorem box27762_3_checked : box27762_3.withAngles row27762Pattern row27762Orientation.signs row27762Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27762Pattern) (s := row27762Orientation.signs) (cuts := row27762Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27762_3_gram0)
    box27762_3_start_eq box27762_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
