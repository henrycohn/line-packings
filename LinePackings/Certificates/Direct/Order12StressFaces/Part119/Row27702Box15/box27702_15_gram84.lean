module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.Bounds

/-! # Gram checks for row 27702 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram83_left.bind (run row27702Orientation.signs 6 0xb031b386618464b3849343b1))).map Grid.toRows)
private def box27702_15_gram84_run0 : Option (Grid 12) := box27702_15_gram84_run0Rows.map Grid.ofRows
private theorem box27702_15_gram84_run0_eq : (box27702_15_gram83_left.bind (run row27702Orientation.signs 6 0xb031b386618464b3849343b1)) = box27702_15_gram84_run0 := by decide +kernel

private theorem box27702_15_gram84_run : box27702_15_gram83_left.bind (run row27702Orientation.signs 6 0xb031b386618464b3849343b1) = box27702_15_gram84_run0 :=
  box27702_15_gram84_run0_eq

private def box27702_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram84_run0 0 0 1 11 (49196646574257) false).map Grid.toRows)
private def box27702_15_gram84_left : Option (Grid 12) := box27702_15_gram84_leftRows.map Grid.ofRows
private theorem box27702_15_gram84_left_eq : splitChild? row27702Orientation.signs box27702_15_gram84_run0 0 0 1 11 (49196646574257) false = box27702_15_gram84_left := by decide +kernel

private def box27702_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram84_run0 0 0 1 11 (49196646574257) true).map Grid.toRows)
private def box27702_15_gram84_right : Option (Grid 12) := box27702_15_gram84_rightRows.map Grid.ofRows
private theorem box27702_15_gram84_right_eq : splitChild? row27702Orientation.signs box27702_15_gram84_run0 0 0 1 11 (49196646574257) true = box27702_15_gram84_right := by decide +kernel

private def box27702_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram84_left.bind (run row27702Orientation.signs 27 0xb162613232b1b261b2312130321032b1b2612130321032b6b2962130b210321063b992b6619464b3914343b132b1b341b03121b0b210))).map Grid.toRows)
private def box27702_15_gram85_run0 : Option (Grid 12) := box27702_15_gram85_run0Rows.map Grid.ofRows
private theorem box27702_15_gram85_run0_eq : (box27702_15_gram84_left.bind (run row27702Orientation.signs 27 0xb162613232b1b261b2312130321032b1b2612130321032b6b2962130b210321063b992b6619464b3914343b132b1b341b03121b0b210)) = box27702_15_gram85_run0 := by decide +kernel

private theorem box27702_15_gram85_run : box27702_15_gram84_left.bind (run row27702Orientation.signs 27 0xb162613232b1b261b2312130321032b1b2612130321032b6b2962130b210321063b992b6619464b3914343b132b1b341b03121b0b210) = box27702_15_gram85_run0 :=
  box27702_15_gram85_run0_eq

def box27702_15_gram85 : Tree 12 := .close 27 0xb162613232b1b261b2312130321032b1b2612130321032b6b2962130b210321063b992b6619464b3914343b132b1b341b03121b0b210
private theorem box27702_15_gram85_checked : box27702_15_gram85.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram85_run (by decide +kernel)

private def box27702_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram84_right.bind (run row27702Orientation.signs 32 0x61b832b121303210b26332b12130321063b9b386b26386b132b12130321063b9b386b263816386b132b12130321063b961b8b38661b3b263816332b12130321063b9b38632b12130321063b986b132b121303210b296b38661b332b12130321063b992b6b29632b121b092b6b29692b661b565b365b1b21061b8b031))).map Grid.toRows)
private def box27702_15_gram86_run0 : Option (Grid 12) := box27702_15_gram86_run0Rows.map Grid.ofRows
private theorem box27702_15_gram86_run0_eq : (box27702_15_gram84_right.bind (run row27702Orientation.signs 32 0x61b832b121303210b26332b12130321063b9b386b26386b132b12130321063b9b386b263816386b132b12130321063b961b8b38661b3b263816332b12130321063b9b38632b12130321063b986b132b121303210b296b38661b332b12130321063b992b6b29632b121b092b6b29692b661b565b365b1b21061b8b031)) = box27702_15_gram86_run0 := by decide +kernel

private def box27702_15_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram86_run0.bind (run row27702Orientation.signs 30 0x61b832b121303210b26332b12130321063b9b386b26386b132b12130321063b9b386b263816386b132b12130321063b961b8b38661b3b263816332b1))).map Grid.toRows)
private def box27702_15_gram86_run32 : Option (Grid 12) := box27702_15_gram86_run32Rows.map Grid.ofRows
private theorem box27702_15_gram86_run32_eq : (box27702_15_gram86_run0.bind (run row27702Orientation.signs 30 0x61b832b121303210b26332b12130321063b9b386b26386b132b12130321063b9b386b263816386b132b12130321063b961b8b38661b3b263816332b1)) = box27702_15_gram86_run32 := by decide +kernel

private theorem box27702_15_gram86_run : box27702_15_gram84_right.bind (run row27702Orientation.signs 62 0x61b832b121303210b26332b12130321063b9b386b26386b132b12130321063b9b386b263816386b132b12130321063b961b8b38661b3b263816332b12130321063b9b38632b12130321063b986b132b121303210b296b38661b332b12130321063b992b6b29632b121b092b6b29692b661b565b365b1b21061b8b031) = box27702_15_gram86_run32 :=
  run_from_eq row27702Orientation.signs 32 30 0x61b832b121303210b26332b12130321063b9b386b26386b132b12130321063b9b386b263816386b132b12130321063b961b8b38661b3b263816332b12130321063b9b38632b12130321063b986b132b121303210b296b38661b332b12130321063b992b6b29632b121b092b6b29692b661b565b365b1b21061b8b031 box27702_15_gram86_run0_eq (box27702_15_gram86_run32_eq)

private def box27702_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram86_run32 0 0 3 11 (-74303404760549) false).map Grid.toRows)
private def box27702_15_gram86_left : Option (Grid 12) := box27702_15_gram86_leftRows.map Grid.ofRows
private theorem box27702_15_gram86_left_eq : splitChild? row27702Orientation.signs box27702_15_gram86_run32 0 0 3 11 (-74303404760549) false = box27702_15_gram86_left := by decide +kernel

private def box27702_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram86_run32 0 0 3 11 (-74303404760549) true).map Grid.toRows)
private def box27702_15_gram86_right : Option (Grid 12) := box27702_15_gram86_rightRows.map Grid.ofRows
private theorem box27702_15_gram86_right_eq : splitChild? row27702Orientation.signs box27702_15_gram86_run32 0 0 3 11 (-74303404760549) true = box27702_15_gram86_right := by decide +kernel

private def box27702_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram86_left.bind (run row27702Orientation.signs 25 0xb261b23121303210b1632163613232b1b261b2312130321032b992b6b2632163613232612130321063b961b332b121303210))).map Grid.toRows)
private def box27702_15_gram87_run0 : Option (Grid 12) := box27702_15_gram87_run0Rows.map Grid.ofRows
private theorem box27702_15_gram87_run0_eq : (box27702_15_gram86_left.bind (run row27702Orientation.signs 25 0xb261b23121303210b1632163613232b1b261b2312130321032b992b6b2632163613232612130321063b961b332b121303210)) = box27702_15_gram87_run0 := by decide +kernel

private theorem box27702_15_gram87_run : box27702_15_gram86_left.bind (run row27702Orientation.signs 25 0xb261b23121303210b1632163613232b1b261b2312130321032b992b6b2632163613232612130321063b961b332b121303210) = box27702_15_gram87_run0 :=
  box27702_15_gram87_run0_eq

def box27702_15_gram87 : Tree 12 := .close 25 0xb261b23121303210b1632163613232b1b261b2312130321032b992b6b2632163613232612130321063b961b332b121303210
private theorem box27702_15_gram87_checked : box27702_15_gram87.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram86_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram87_run (by decide +kernel)

private def box27702_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram86_right.bind (run row27702Orientation.signs 9 0x312032b9b39892b698b3b26332b1b2313210))).map Grid.toRows)
private def box27702_15_gram88_run0 : Option (Grid 12) := box27702_15_gram88_run0Rows.map Grid.ofRows
private theorem box27702_15_gram88_run0_eq : (box27702_15_gram86_right.bind (run row27702Orientation.signs 9 0x312032b9b39892b698b3b26332b1b2313210)) = box27702_15_gram88_run0 := by decide +kernel

private theorem box27702_15_gram88_run : box27702_15_gram86_right.bind (run row27702Orientation.signs 9 0x312032b9b39892b698b3b26332b1b2313210) = box27702_15_gram88_run0 :=
  box27702_15_gram88_run0_eq

def box27702_15_gram88 : Tree 12 := .close 9 0x312032b9b39892b698b3b26332b1b2313210
private theorem box27702_15_gram88_checked : box27702_15_gram88.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram86_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram88_run (by decide +kernel)

def box27702_15_gram86 : Tree 12 := .split 62 0x61b832b121303210b26332b12130321063b9b386b26386b132b12130321063b9b386b263816386b132b12130321063b961b8b38661b3b263816332b12130321063b9b38632b12130321063b986b132b121303210b296b38661b332b12130321063b992b6b29632b121b092b6b29692b661b565b365b1b21061b8b031 3 11 (-74303404760549) box27702_15_gram87 box27702_15_gram88
private theorem box27702_15_gram86_checked : box27702_15_gram86.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram84_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram86_run box27702_15_gram86_left_eq box27702_15_gram86_right_eq box27702_15_gram87_checked box27702_15_gram88_checked

def box27702_15_gram84 : Tree 12 := .split 6 0xb031b386618464b3849343b1 1 11 (49196646574257) box27702_15_gram85 box27702_15_gram86
theorem box27702_15_gram84_checked : box27702_15_gram84.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram83_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram84_run box27702_15_gram84_left_eq box27702_15_gram84_right_eq box27702_15_gram85_checked box27702_15_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
