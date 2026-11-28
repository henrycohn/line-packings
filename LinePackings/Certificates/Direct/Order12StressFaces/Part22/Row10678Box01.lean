module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10678 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10678_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10678Pattern row10678Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box10678_1_start : Option (Grid 12) := box10678_1_startRows.map Grid.ofRows
private theorem box10678_1_start_eq : (some (angleStart row10678Pattern row10678Cuts (204526754952379, 204896190859312))) = box10678_1_start := by decide +kernel

private def box10678_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_1_start.bind (run row10678Orientation.signs 7 0x213032109031213074ba90834391))).map Grid.toRows)
private def box10678_1_gram0_run0 : Option (Grid 12) := box10678_1_gram0_run0Rows.map Grid.ofRows
private theorem box10678_1_gram0_run0_eq : (box10678_1_start.bind (run row10678Orientation.signs 7 0x213032109031213074ba90834391)) = box10678_1_gram0_run0 := by decide +kernel

private theorem box10678_1_gram0_run : box10678_1_start.bind (run row10678Orientation.signs 7 0x213032109031213074ba90834391) = box10678_1_gram0_run0 :=
  box10678_1_gram0_run0_eq

private def box10678_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_1_gram0_run0 0 0 4 7 (-94421953301956) false).map Grid.toRows)
private def box10678_1_gram0_left : Option (Grid 12) := box10678_1_gram0_leftRows.map Grid.ofRows
private theorem box10678_1_gram0_left_eq : splitChild? row10678Orientation.signs box10678_1_gram0_run0 0 0 4 7 (-94421953301956) false = box10678_1_gram0_left := by decide +kernel

private def box10678_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_1_gram0_run0 0 0 4 7 (-94421953301956) true).map Grid.toRows)
private def box10678_1_gram0_right : Option (Grid 12) := box10678_1_gram0_rightRows.map Grid.ofRows
private theorem box10678_1_gram0_right_eq : splitChild? row10678Orientation.signs box10678_1_gram0_run0 0 0 4 7 (-94421953301956) true = box10678_1_gram0_right := by decide +kernel

private def box10678_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_1_gram0_left.bind (run row10678Orientation.signs 32 0x907660b497848754b054705460525042425150414031431074bab4a742b575b465b451b4b1a4b174a174b074a19370834031431074bab4a78794a974403174bab4a7))).map Grid.toRows)
private def box10678_1_gram1_run0 : Option (Grid 12) := box10678_1_gram1_run0Rows.map Grid.ofRows
private theorem box10678_1_gram1_run0_eq : (box10678_1_gram0_left.bind (run row10678Orientation.signs 32 0x907660b497848754b054705460525042425150414031431074bab4a742b575b465b451b4b1a4b174a174b074a19370834031431074bab4a78794a974403174bab4a7)) = box10678_1_gram1_run0 := by decide +kernel

private def box10678_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_1_gram1_run0.bind (run row10678Orientation.signs 1 0x9076))).map Grid.toRows)
private def box10678_1_gram1_run32 : Option (Grid 12) := box10678_1_gram1_run32Rows.map Grid.ofRows
private theorem box10678_1_gram1_run32_eq : (box10678_1_gram1_run0.bind (run row10678Orientation.signs 1 0x9076)) = box10678_1_gram1_run32 := by decide +kernel

private theorem box10678_1_gram1_run : box10678_1_gram0_left.bind (run row10678Orientation.signs 33 0x907660b497848754b054705460525042425150414031431074bab4a742b575b465b451b4b1a4b174a174b074a19370834031431074bab4a78794a974403174bab4a7) = box10678_1_gram1_run32 :=
  run_from_eq row10678Orientation.signs 32 1 0x907660b497848754b054705460525042425150414031431074bab4a742b575b465b451b4b1a4b174a174b074a19370834031431074bab4a78794a974403174bab4a7 box10678_1_gram1_run0_eq (box10678_1_gram1_run32_eq)

def box10678_1_gram1 : Tree 12 := .close 33 0x907660b497848754b054705460525042425150414031431074bab4a742b575b465b451b4b1a4b174a174b074a19370834031431074bab4a78794a974403174bab4a7
private theorem box10678_1_gram1_checked : box10678_1_gram1.checkToFrom row10678Orientation.signs (fun _ => false) box10678_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box10678_1_gram1_run (by decide +kernel)

private def box10678_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_1_gram0_right.bind (run row10678Orientation.signs 2 0x43104031))).map Grid.toRows)
private def box10678_1_gram2_run0 : Option (Grid 12) := box10678_1_gram2_run0Rows.map Grid.ofRows
private theorem box10678_1_gram2_run0_eq : (box10678_1_gram0_right.bind (run row10678Orientation.signs 2 0x43104031)) = box10678_1_gram2_run0 := by decide +kernel

private theorem box10678_1_gram2_run : box10678_1_gram0_right.bind (run row10678Orientation.signs 2 0x43104031) = box10678_1_gram2_run0 :=
  box10678_1_gram2_run0_eq

private def box10678_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_1_gram2_run0 0 0 3 4 (88573003670083) false).map Grid.toRows)
private def box10678_1_gram2_left : Option (Grid 12) := box10678_1_gram2_leftRows.map Grid.ofRows
private theorem box10678_1_gram2_left_eq : splitChild? row10678Orientation.signs box10678_1_gram2_run0 0 0 3 4 (88573003670083) false = box10678_1_gram2_left := by decide +kernel

private def box10678_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_1_gram2_run0 0 0 3 4 (88573003670083) true).map Grid.toRows)
private def box10678_1_gram2_right : Option (Grid 12) := box10678_1_gram2_rightRows.map Grid.ofRows
private theorem box10678_1_gram2_right_eq : splitChild? row10678Orientation.signs box10678_1_gram2_run0 0 0 3 4 (88573003670083) true = box10678_1_gram2_right := by decide +kernel

private def box10678_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_1_gram2_left.bind (run row10678Orientation.signs 32 0x90529571927197517251504175baa5985498a5b7908451745183804350439571403175baa598a5b753745183a9434391957175baa59897a451a4538491845184a193a94395438143))).map Grid.toRows)
private def box10678_1_gram3_run0 : Option (Grid 12) := box10678_1_gram3_run0Rows.map Grid.ofRows
private theorem box10678_1_gram3_run0_eq : (box10678_1_gram2_left.bind (run row10678Orientation.signs 32 0x90529571927197517251504175baa5985498a5b7908451745183804350439571403175baa598a5b753745183a9434391957175baa59897a451a4538491845184a193a94395438143)) = box10678_1_gram3_run0 := by decide +kernel

private def box10678_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_1_gram3_run0.bind (run row10678Orientation.signs 4 0x9052957192719751))).map Grid.toRows)
private def box10678_1_gram3_run32 : Option (Grid 12) := box10678_1_gram3_run32Rows.map Grid.ofRows
private theorem box10678_1_gram3_run32_eq : (box10678_1_gram3_run0.bind (run row10678Orientation.signs 4 0x9052957192719751)) = box10678_1_gram3_run32 := by decide +kernel

private theorem box10678_1_gram3_run : box10678_1_gram2_left.bind (run row10678Orientation.signs 36 0x90529571927197517251504175baa5985498a5b7908451745183804350439571403175baa598a5b753745183a9434391957175baa59897a451a4538491845184a193a94395438143) = box10678_1_gram3_run32 :=
  run_from_eq row10678Orientation.signs 32 4 0x90529571927197517251504175baa5985498a5b7908451745183804350439571403175baa598a5b753745183a9434391957175baa59897a451a4538491845184a193a94395438143 box10678_1_gram3_run0_eq (box10678_1_gram3_run32_eq)

def box10678_1_gram3 : Tree 12 := .close 36 0x90529571927197517251504175baa5985498a5b7908451745183804350439571403175baa598a5b753745183a9434391957175baa59897a451a4538491845184a193a94395438143
private theorem box10678_1_gram3_checked : box10678_1_gram3.checkToFrom row10678Orientation.signs (fun _ => false) box10678_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box10678_1_gram3_run (by decide +kernel)

private def box10678_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_1_gram2_right.bind (run row10678Orientation.signs 20 0x905292319580938490845084507480437043431075baa598a9439543403153404310403143104031))).map Grid.toRows)
private def box10678_1_gram4_run0 : Option (Grid 12) := box10678_1_gram4_run0Rows.map Grid.ofRows
private theorem box10678_1_gram4_run0_eq : (box10678_1_gram2_right.bind (run row10678Orientation.signs 20 0x905292319580938490845084507480437043431075baa598a9439543403153404310403143104031)) = box10678_1_gram4_run0 := by decide +kernel

private theorem box10678_1_gram4_run : box10678_1_gram2_right.bind (run row10678Orientation.signs 20 0x905292319580938490845084507480437043431075baa598a9439543403153404310403143104031) = box10678_1_gram4_run0 :=
  box10678_1_gram4_run0_eq

def box10678_1_gram4 : Tree 12 := .close 20 0x905292319580938490845084507480437043431075baa598a9439543403153404310403143104031
private theorem box10678_1_gram4_checked : box10678_1_gram4.checkToFrom row10678Orientation.signs (fun _ => false) box10678_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box10678_1_gram4_run (by decide +kernel)

def box10678_1_gram2 : Tree 12 := .split 2 0x43104031 3 4 (88573003670083) box10678_1_gram3 box10678_1_gram4
private theorem box10678_1_gram2_checked : box10678_1_gram2.checkToFrom row10678Orientation.signs (fun _ => false) box10678_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box10678_1_gram2_run box10678_1_gram2_left_eq box10678_1_gram2_right_eq box10678_1_gram3_checked box10678_1_gram4_checked

def box10678_1_gram0 : Tree 12 := .split 7 0x213032109031213074ba90834391 4 7 (-94421953301956) box10678_1_gram1 box10678_1_gram2
private theorem box10678_1_gram0_checked : box10678_1_gram0.checkToFrom row10678Orientation.signs (fun _ => false) box10678_1_start = true :=
  Tree.checkToFrom_split_eq box10678_1_gram0_run box10678_1_gram0_left_eq box10678_1_gram0_right_eq box10678_1_gram1_checked box10678_1_gram2_checked

def box10678_1 : CoherenceTree 12 := .box box10678_1_gram0

theorem box10678_1_checked : box10678_1.withAngles row10678Pattern row10678Orientation.signs row10678Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10678Pattern) (s := row10678Orientation.signs) (cuts := row10678Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box10678_1_gram0)
    box10678_1_start_eq box10678_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
