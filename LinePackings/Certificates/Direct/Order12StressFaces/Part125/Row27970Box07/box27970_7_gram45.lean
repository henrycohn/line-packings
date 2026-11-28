module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.Bounds

/-! # Gram checks for row 27970 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_7_gram45_run : box27970_7_gram1_right.bind (run row27970Orientation.signs 0 0x0) = box27970_7_gram1_right :=
  run_from_zero row27970Orientation.signs 0 box27970_7_gram1_right

private def box27970_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram1_right 0 0 1 11 (101333417141496) false).map Grid.toRows)
private def box27970_7_gram45_left : Option (Grid 12) := box27970_7_gram45_leftRows.map Grid.ofRows
private theorem box27970_7_gram45_left_eq : splitChild? row27970Orientation.signs box27970_7_gram1_right 0 0 1 11 (101333417141496) false = box27970_7_gram45_left := by decide +kernel

private def box27970_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram1_right 0 0 1 11 (101333417141496) true).map Grid.toRows)
private def box27970_7_gram45_right : Option (Grid 12) := box27970_7_gram45_rightRows.map Grid.ofRows
private theorem box27970_7_gram45_right_eq : splitChild? row27970Orientation.signs box27970_7_gram1_right 0 0 1 11 (101333417141496) true = box27970_7_gram45_right := by decide +kernel

private def box27970_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram45_left.bind (run row27970Orientation.signs 32 0xba90a062a253605352b665b465b3527360b264b1754194b063b973b871b461b396839183908363b9b27498b3ba939683b083a05350b1b781b3415341403142b063b943b8a39571b480b498b3b083b3415341403143b8b781b741b34175b463b471b480b4a89384b143b1b781b451b031))).map Grid.toRows)
private def box27970_7_gram46_run0 : Option (Grid 12) := box27970_7_gram46_run0Rows.map Grid.ofRows
private theorem box27970_7_gram46_run0_eq : (box27970_7_gram45_left.bind (run row27970Orientation.signs 32 0xba90a062a253605352b665b465b3527360b264b1754194b063b973b871b461b396839183908363b9b27498b3ba939683b083a05350b1b781b3415341403142b063b943b8a39571b480b498b3b083b3415341403143b8b781b741b34175b463b471b480b4a89384b143b1b781b451b031)) = box27970_7_gram46_run0 := by decide +kernel

private def box27970_7_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram46_run0.bind (run row27970Orientation.signs 24 0xba90a062a253605352b665b465b3527360b264b1754194b063b973b871b461b396839183908363b9b27498b3ba939683))).map Grid.toRows)
private def box27970_7_gram46_run32 : Option (Grid 12) := box27970_7_gram46_run32Rows.map Grid.ofRows
private theorem box27970_7_gram46_run32_eq : (box27970_7_gram46_run0.bind (run row27970Orientation.signs 24 0xba90a062a253605352b665b465b3527360b264b1754194b063b973b871b461b396839183908363b9b27498b3ba939683)) = box27970_7_gram46_run32 := by decide +kernel

private theorem box27970_7_gram46_run : box27970_7_gram45_left.bind (run row27970Orientation.signs 56 0xba90a062a253605352b665b465b3527360b264b1754194b063b973b871b461b396839183908363b9b27498b3ba939683b083a05350b1b781b3415341403142b063b943b8a39571b480b498b3b083b3415341403143b8b781b741b34175b463b471b480b4a89384b143b1b781b451b031) = box27970_7_gram46_run32 :=
  run_from_eq row27970Orientation.signs 32 24 0xba90a062a253605352b665b465b3527360b264b1754194b063b973b871b461b396839183908363b9b27498b3ba939683b083a05350b1b781b3415341403142b063b943b8a39571b480b498b3b083b3415341403143b8b781b741b34175b463b471b480b4a89384b143b1b781b451b031 box27970_7_gram46_run0_eq (box27970_7_gram46_run32_eq)

private def box27970_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram46_run32 0 0 3 11 (-124769919047630) false).map Grid.toRows)
private def box27970_7_gram46_left : Option (Grid 12) := box27970_7_gram46_leftRows.map Grid.ofRows
private theorem box27970_7_gram46_left_eq : splitChild? row27970Orientation.signs box27970_7_gram46_run32 0 0 3 11 (-124769919047630) false = box27970_7_gram46_left := by decide +kernel

private def box27970_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram46_run32 0 0 3 11 (-124769919047630) true).map Grid.toRows)
private def box27970_7_gram46_right : Option (Grid 12) := box27970_7_gram46_rightRows.map Grid.ofRows
private theorem box27970_7_gram46_right_eq : splitChild? row27970Orientation.signs box27970_7_gram46_run32 0 0 3 11 (-124769919047630) true = box27970_7_gram46_right := by decide +kernel

private def box27970_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram46_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_7_gram47_run0 : Option (Grid 12) := box27970_7_gram47_run0Rows.map Grid.ofRows
private theorem box27970_7_gram47_run0_eq : (box27970_7_gram46_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_7_gram47_run0 := by decide +kernel

private theorem box27970_7_gram47_run : box27970_7_gram46_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_7_gram47_run0 :=
  box27970_7_gram47_run0_eq

def box27970_7_gram47 : Tree 12 := .close 1 0xb031
private theorem box27970_7_gram47_checked : box27970_7_gram47.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram46_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram47_run (by decide +kernel)

private def box27970_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram46_right.bind (run row27970Orientation.signs 32 0x90a4a062a281a871827194b094a02190923060a992a6a09596b395b3819396839083a253a062a891a7915341403163b960b997b843b8a395a1b4a19498b391b380b3b083ba53))).map Grid.toRows)
private def box27970_7_gram48_run0 : Option (Grid 12) := box27970_7_gram48_run0Rows.map Grid.ofRows
private theorem box27970_7_gram48_run0_eq : (box27970_7_gram46_right.bind (run row27970Orientation.signs 32 0x90a4a062a281a871827194b094a02190923060a992a6a09596b395b3819396839083a253a062a891a7915341403163b960b997b843b8a395a1b4a19498b391b380b3b083ba53)) = box27970_7_gram48_run0 := by decide +kernel

private def box27970_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram48_run0.bind (run row27970Orientation.signs 3 0x90a4a062a281))).map Grid.toRows)
private def box27970_7_gram48_run32 : Option (Grid 12) := box27970_7_gram48_run32Rows.map Grid.ofRows
private theorem box27970_7_gram48_run32_eq : (box27970_7_gram48_run0.bind (run row27970Orientation.signs 3 0x90a4a062a281)) = box27970_7_gram48_run32 := by decide +kernel

private theorem box27970_7_gram48_run : box27970_7_gram46_right.bind (run row27970Orientation.signs 35 0x90a4a062a281a871827194b094a02190923060a992a6a09596b395b3819396839083a253a062a891a7915341403163b960b997b843b8a395a1b4a19498b391b380b3b083ba53) = box27970_7_gram48_run32 :=
  run_from_eq row27970Orientation.signs 32 3 0x90a4a062a281a871827194b094a02190923060a992a6a09596b395b3819396839083a253a062a891a7915341403163b960b997b843b8a395a1b4a19498b391b380b3b083ba53 box27970_7_gram48_run0_eq (box27970_7_gram48_run32_eq)

def box27970_7_gram48 : Tree 12 := .close 35 0x90a4a062a281a871827194b094a02190923060a992a6a09596b395b3819396839083a253a062a891a7915341403163b960b997b843b8a395a1b4a19498b391b380b3b083ba53
private theorem box27970_7_gram48_checked : box27970_7_gram48.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram48_run (by decide +kernel)

def box27970_7_gram46 : Tree 12 := .split 56 0xba90a062a253605352b665b465b3527360b264b1754194b063b973b871b461b396839183908363b9b27498b3ba939683b083a05350b1b781b3415341403142b063b943b8a39571b480b498b3b083b3415341403143b8b781b741b34175b463b471b480b4a89384b143b1b781b451b031 3 11 (-124769919047630) box27970_7_gram47 box27970_7_gram48
private theorem box27970_7_gram46_checked : box27970_7_gram46.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram45_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram46_run box27970_7_gram46_left_eq box27970_7_gram46_right_eq box27970_7_gram47_checked box27970_7_gram48_checked

private def box27970_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram45_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_7_gram49_run0 : Option (Grid 12) := box27970_7_gram49_run0Rows.map Grid.ofRows
private theorem box27970_7_gram49_run0_eq : (box27970_7_gram45_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_7_gram49_run0 := by decide +kernel

private theorem box27970_7_gram49_run : box27970_7_gram45_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_7_gram49_run0 :=
  box27970_7_gram49_run0_eq

def box27970_7_gram49 : Tree 12 := .close 1 0xb031
private theorem box27970_7_gram49_checked : box27970_7_gram49.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram45_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram49_run (by decide +kernel)

def box27970_7_gram45 : Tree 12 := .split 0 0x0 1 11 (101333417141496) box27970_7_gram46 box27970_7_gram49
theorem box27970_7_gram45_checked : box27970_7_gram45.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram45_run box27970_7_gram45_left_eq box27970_7_gram45_right_eq box27970_7_gram46_checked box27970_7_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
