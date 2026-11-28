module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.Bounds

/-! # Gram checks for row 27970 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram1_right.bind (run row27970Orientation.signs 32 0x63b943b863b498b391b3968343b1b451b341b153b341534163b943b843b1b451b341b153b341534143b843b1b451b34198b3b153b341534143b863b443b1b451b153534143b1b451b34143b8b153b451b34143b8b15343b1b451b341b154b451))).map Grid.toRows)
private def box27970_11_gram49_run0 : Option (Grid 12) := box27970_11_gram49_run0Rows.map Grid.ofRows
private theorem box27970_11_gram49_run0_eq : (box27970_11_gram1_right.bind (run row27970Orientation.signs 32 0x63b943b863b498b391b3968343b1b451b341b153b341534163b943b843b1b451b341b153b341534143b843b1b451b34198b3b153b341534143b863b443b1b451b153534143b1b451b34143b8b153b451b34143b8b15343b1b451b341b154b451)) = box27970_11_gram49_run0 := by decide +kernel

private def box27970_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram49_run0.bind (run row27970Orientation.signs 16 0x63b943b863b498b391b3968343b1b451b341b153b341534163b943b843b1b451))).map Grid.toRows)
private def box27970_11_gram49_run32 : Option (Grid 12) := box27970_11_gram49_run32Rows.map Grid.ofRows
private theorem box27970_11_gram49_run32_eq : (box27970_11_gram49_run0.bind (run row27970Orientation.signs 16 0x63b943b863b498b391b3968343b1b451b341b153b341534163b943b843b1b451)) = box27970_11_gram49_run32 := by decide +kernel

private theorem box27970_11_gram49_run : box27970_11_gram1_right.bind (run row27970Orientation.signs 48 0x63b943b863b498b391b3968343b1b451b341b153b341534163b943b843b1b451b341b153b341534143b843b1b451b34198b3b153b341534143b863b443b1b451b153534143b1b451b34143b8b153b451b34143b8b15343b1b451b341b154b451) = box27970_11_gram49_run32 :=
  run_from_eq row27970Orientation.signs 32 16 0x63b943b863b498b391b3968343b1b451b341b153b341534163b943b843b1b451b341b153b341534143b843b1b451b34198b3b153b341534143b863b443b1b451b153534143b1b451b34143b8b153b451b34143b8b15343b1b451b341b154b451 box27970_11_gram49_run0_eq (box27970_11_gram49_run32_eq)

private def box27970_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram49_run32 0 0 1 11 (101624011627098) false).map Grid.toRows)
private def box27970_11_gram49_left : Option (Grid 12) := box27970_11_gram49_leftRows.map Grid.ofRows
private theorem box27970_11_gram49_left_eq : splitChild? row27970Orientation.signs box27970_11_gram49_run32 0 0 1 11 (101624011627098) false = box27970_11_gram49_left := by decide +kernel

private def box27970_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram49_run32 0 0 1 11 (101624011627098) true).map Grid.toRows)
private def box27970_11_gram49_right : Option (Grid 12) := box27970_11_gram49_rightRows.map Grid.ofRows
private theorem box27970_11_gram49_right_eq : splitChild? row27970Orientation.signs box27970_11_gram49_run32 0 0 1 11 (101624011627098) true = box27970_11_gram49_right := by decide +kernel

private def box27970_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram49_left.bind (run row27970Orientation.signs 32 0x90a49083a062403194b060b943b880b498b396b390838463a25360b2b3415341b0414031325063b943b852b6a39580b4b27498b395b365b396835273846364b150b1b7817541b3415341b041403142b063b973b843b875b463b471b461b39683b08343b18091b781b451b341b031))).map Grid.toRows)
private def box27970_11_gram50_run0 : Option (Grid 12) := box27970_11_gram50_run0Rows.map Grid.ofRows
private theorem box27970_11_gram50_run0_eq : (box27970_11_gram49_left.bind (run row27970Orientation.signs 32 0x90a49083a062403194b060b943b880b498b396b390838463a25360b2b3415341b0414031325063b943b852b6a39580b4b27498b395b365b396835273846364b150b1b7817541b3415341b041403142b063b973b843b875b463b471b461b39683b08343b18091b781b451b341b031)) = box27970_11_gram50_run0 := by decide +kernel

private def box27970_11_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram50_run0.bind (run row27970Orientation.signs 23 0x90a49083a062403194b060b943b880b498b396b390838463a25360b2b3415341b0414031325063b943b852b6a395))).map Grid.toRows)
private def box27970_11_gram50_run32 : Option (Grid 12) := box27970_11_gram50_run32Rows.map Grid.ofRows
private theorem box27970_11_gram50_run32_eq : (box27970_11_gram50_run0.bind (run row27970Orientation.signs 23 0x90a49083a062403194b060b943b880b498b396b390838463a25360b2b3415341b0414031325063b943b852b6a395)) = box27970_11_gram50_run32 := by decide +kernel

private theorem box27970_11_gram50_run : box27970_11_gram49_left.bind (run row27970Orientation.signs 55 0x90a49083a062403194b060b943b880b498b396b390838463a25360b2b3415341b0414031325063b943b852b6a39580b4b27498b395b365b396835273846364b150b1b7817541b3415341b041403142b063b973b843b875b463b471b461b39683b08343b18091b781b451b341b031) = box27970_11_gram50_run32 :=
  run_from_eq row27970Orientation.signs 32 23 0x90a49083a062403194b060b943b880b498b396b390838463a25360b2b3415341b0414031325063b943b852b6a39580b4b27498b395b365b396835273846364b150b1b7817541b3415341b041403142b063b973b843b875b463b471b461b39683b08343b18091b781b451b341b031 box27970_11_gram50_run0_eq (box27970_11_gram50_run32_eq)

def box27970_11_gram50 : Tree 12 := .close 55 0x90a49083a062403194b060b943b880b498b396b390838463a25360b2b3415341b0414031325063b943b852b6a39580b4b27498b395b365b396835273846364b150b1b7817541b3415341b041403142b063b973b843b875b463b471b461b39683b08343b18091b781b451b341b031
private theorem box27970_11_gram50_checked : box27970_11_gram50.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram50_run (by decide +kernel)

private def box27970_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram49_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_11_gram51_run0 : Option (Grid 12) := box27970_11_gram51_run0Rows.map Grid.ofRows
private theorem box27970_11_gram51_run0_eq : (box27970_11_gram49_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_11_gram51_run0 := by decide +kernel

private theorem box27970_11_gram51_run : box27970_11_gram49_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_11_gram51_run0 :=
  box27970_11_gram51_run0_eq

def box27970_11_gram51 : Tree 12 := .close 1 0xb031
private theorem box27970_11_gram51_checked : box27970_11_gram51.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram51_run (by decide +kernel)

def box27970_11_gram49 : Tree 12 := .split 48 0x63b943b863b498b391b3968343b1b451b341b153b341534163b943b843b1b451b341b153b341534143b843b1b451b34198b3b153b341534143b863b443b1b451b153534143b1b451b34143b8b153b451b34143b8b15343b1b451b341b154b451 1 11 (101624011627098) box27970_11_gram50 box27970_11_gram51
theorem box27970_11_gram49_checked : box27970_11_gram49.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram49_run box27970_11_gram49_left_eq box27970_11_gram49_right_eq box27970_11_gram50_checked box27970_11_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
