module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.Bounds

/-! # Gram checks for row 27970 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram1_right.bind (run row27970Orientation.signs 27 0x63b9819396839183b08363b498b3a893a19343b18091b451b34163b943b898b391b3b153b451b341534143b8b15484b143b1b381b451))).map Grid.toRows)
private def box27970_12_gram47_run0 : Option (Grid 12) := box27970_12_gram47_run0Rows.map Grid.ofRows
private theorem box27970_12_gram47_run0_eq : (box27970_12_gram1_right.bind (run row27970Orientation.signs 27 0x63b9819396839183b08363b498b3a893a19343b18091b451b34163b943b898b391b3b153b451b341534143b8b15484b143b1b381b451)) = box27970_12_gram47_run0 := by decide +kernel

private theorem box27970_12_gram47_run : box27970_12_gram1_right.bind (run row27970Orientation.signs 27 0x63b9819396839183b08363b498b3a893a19343b18091b451b34163b943b898b391b3b153b451b341534143b8b15484b143b1b381b451) = box27970_12_gram47_run0 :=
  box27970_12_gram47_run0_eq

private def box27970_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram47_run0 0 0 1 11 (98764952792148) false).map Grid.toRows)
private def box27970_12_gram47_left : Option (Grid 12) := box27970_12_gram47_leftRows.map Grid.ofRows
private theorem box27970_12_gram47_left_eq : splitChild? row27970Orientation.signs box27970_12_gram47_run0 0 0 1 11 (98764952792148) false = box27970_12_gram47_left := by decide +kernel

private def box27970_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram47_run0 0 0 1 11 (98764952792148) true).map Grid.toRows)
private def box27970_12_gram47_right : Option (Grid 12) := box27970_12_gram47_rightRows.map Grid.ofRows
private theorem box27970_12_gram47_right_eq : splitChild? row27970Orientation.signs box27970_12_gram47_run0 0 0 1 11 (98764952792148) true = box27970_12_gram47_right := by decide +kernel

private def box27970_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram47_left.bind (run row27970Orientation.signs 32 0x90a49083a062a281827121b021909250923060b952b692a6a895a18498b396b395b385b365b391b380b38593819391839083a8638463a25360b2b3415341b0415041403194b0325063b943b8528752b6a895a39575b463b481b471b480b498b365b364b391b38593b0839083846343b150b18091b7818271b451b3415341b0314031))).map Grid.toRows)
private def box27970_12_gram48_run0 : Option (Grid 12) := box27970_12_gram48_run0Rows.map Grid.ofRows
private theorem box27970_12_gram48_run0_eq : (box27970_12_gram47_left.bind (run row27970Orientation.signs 32 0x90a49083a062a281827121b021909250923060b952b692a6a895a18498b396b395b385b365b391b380b38593819391839083a8638463a25360b2b3415341b0415041403194b0325063b943b8528752b6a895a39575b463b481b471b480b498b365b364b391b38593b0839083846343b150b18091b7818271b451b3415341b0314031)) = box27970_12_gram48_run0 := by decide +kernel

private def box27970_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram48_run0.bind (run row27970Orientation.signs 32 0x90a49083a062a281827121b021909250923060b952b692a6a895a18498b396b395b385b365b391b380b38593819391839083a8638463a25360b2b3415341b0415041))).map Grid.toRows)
private def box27970_12_gram48_run32 : Option (Grid 12) := box27970_12_gram48_run32Rows.map Grid.ofRows
private theorem box27970_12_gram48_run32_eq : (box27970_12_gram48_run0.bind (run row27970Orientation.signs 32 0x90a49083a062a281827121b021909250923060b952b692a6a895a18498b396b395b385b365b391b380b38593819391839083a8638463a25360b2b3415341b0415041)) = box27970_12_gram48_run32 := by decide +kernel

private def box27970_12_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram48_run32.bind (run row27970Orientation.signs 1 0x90a4))).map Grid.toRows)
private def box27970_12_gram48_run64 : Option (Grid 12) := box27970_12_gram48_run64Rows.map Grid.ofRows
private theorem box27970_12_gram48_run64_eq : (box27970_12_gram48_run32.bind (run row27970Orientation.signs 1 0x90a4)) = box27970_12_gram48_run64 := by decide +kernel

private theorem box27970_12_gram48_run : box27970_12_gram47_left.bind (run row27970Orientation.signs 65 0x90a49083a062a281827121b021909250923060b952b692a6a895a18498b396b395b385b365b391b380b38593819391839083a8638463a25360b2b3415341b0415041403194b0325063b943b8528752b6a895a39575b463b481b471b480b498b365b364b391b38593b0839083846343b150b18091b7818271b451b3415341b0314031) = box27970_12_gram48_run64 :=
  run_from_eq row27970Orientation.signs 32 33 0x90a49083a062a281827121b021909250923060b952b692a6a895a18498b396b395b385b365b391b380b38593819391839083a8638463a25360b2b3415341b0415041403194b0325063b943b8528752b6a895a39575b463b481b471b480b498b365b364b391b38593b0839083846343b150b18091b7818271b451b3415341b0314031 box27970_12_gram48_run0_eq (run_from_eq row27970Orientation.signs 32 1 0x90a49083a062a281827121b021909250923060b952b692a6a895a18498b396b395b385b365b391b380b38593819391839083a8638463a25360b2b3415341b0415041 box27970_12_gram48_run32_eq (box27970_12_gram48_run64_eq))

def box27970_12_gram48 : Tree 12 := .close 65 0x90a49083a062a281827121b021909250923060b952b692a6a895a18498b396b395b385b365b391b380b38593819391839083a8638463a25360b2b3415341b0415041403194b0325063b943b8528752b6a895a39575b463b481b471b480b498b365b364b391b38593b0839083846343b150b18091b7818271b451b3415341b0314031
private theorem box27970_12_gram48_checked : box27970_12_gram48.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram48_run (by decide +kernel)

private def box27970_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram47_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_12_gram49_run0 : Option (Grid 12) := box27970_12_gram49_run0Rows.map Grid.ofRows
private theorem box27970_12_gram49_run0_eq : (box27970_12_gram47_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_12_gram49_run0 := by decide +kernel

private theorem box27970_12_gram49_run : box27970_12_gram47_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_12_gram49_run0 :=
  box27970_12_gram49_run0_eq

def box27970_12_gram49 : Tree 12 := .close 1 0xb031
private theorem box27970_12_gram49_checked : box27970_12_gram49.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram49_run (by decide +kernel)

def box27970_12_gram47 : Tree 12 := .split 27 0x63b9819396839183b08363b498b3a893a19343b18091b451b34163b943b898b391b3b153b451b341534143b8b15484b143b1b381b451 1 11 (98764952792148) box27970_12_gram48 box27970_12_gram49
theorem box27970_12_gram47_checked : box27970_12_gram47.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram47_run box27970_12_gram47_left_eq box27970_12_gram47_right_eq box27970_12_gram48_checked box27970_12_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
