module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds

/-! # Gram checks for row 27658 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27658_7_gram39_run : box27658_7_gram1_right.bind (run row27658Orientation.signs 0 0x0) = box27658_7_gram1_right :=
  run_from_zero row27658Orientation.signs 0 box27658_7_gram1_right

private def box27658_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram1_right 0 0 0 7 (97625903389322) false).map Grid.toRows)
private def box27658_7_gram39_left : Option (Grid 12) := box27658_7_gram39_leftRows.map Grid.ofRows
private theorem box27658_7_gram39_left_eq : splitChild? row27658Orientation.signs box27658_7_gram1_right 0 0 0 7 (97625903389322) false = box27658_7_gram39_left := by decide +kernel

private def box27658_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram1_right 0 0 0 7 (97625903389322) true).map Grid.toRows)
private def box27658_7_gram39_right : Option (Grid 12) := box27658_7_gram39_rightRows.map Grid.ofRows
private theorem box27658_7_gram39_right_eq : splitChild? row27658Orientation.signs box27658_7_gram1_right 0 0 0 7 (97625903389322) true = box27658_7_gram39_right := by decide +kernel

private def box27658_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram39_left.bind (run row27658Orientation.signs 13 0x9073974040314350405150414031435054714371507171307310))).map Grid.toRows)
private def box27658_7_gram40_run0 : Option (Grid 12) := box27658_7_gram40_run0Rows.map Grid.ofRows
private theorem box27658_7_gram40_run0_eq : (box27658_7_gram39_left.bind (run row27658Orientation.signs 13 0x9073974040314350405150414031435054714371507171307310)) = box27658_7_gram40_run0 := by decide +kernel

private theorem box27658_7_gram40_run : box27658_7_gram39_left.bind (run row27658Orientation.signs 13 0x9073974040314350405150414031435054714371507171307310) = box27658_7_gram40_run0 :=
  box27658_7_gram40_run0_eq

private def box27658_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram40_run0 0 0 0 7 (89528061754582) false).map Grid.toRows)
private def box27658_7_gram40_left : Option (Grid 12) := box27658_7_gram40_leftRows.map Grid.ofRows
private theorem box27658_7_gram40_left_eq : splitChild? row27658Orientation.signs box27658_7_gram40_run0 0 0 0 7 (89528061754582) false = box27658_7_gram40_left := by decide +kernel

private def box27658_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram40_run0 0 0 0 7 (89528061754582) true).map Grid.toRows)
private def box27658_7_gram40_right : Option (Grid 12) := box27658_7_gram40_rightRows.map Grid.ofRows
private theorem box27658_7_gram40_right_eq : splitChild? row27658Orientation.signs box27658_7_gram40_run0 0 0 0 7 (89528061754582) true = box27658_7_gram40_right := by decide +kernel

private def box27658_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram40_left.bind (run row27658Orientation.signs 32 0x21b8b1a7b287a796b7a5b2a5a975a175b593b1939573a763a263a753a3527632a2615341a321b79097409540a3b96397a9b6b6a54375a165b593b083957365735273917376326132a351405153414031974095406397a265a165b384657382735273617321739073807350737632547143715071405153415041403143703270974071307310))).map Grid.toRows)
private def box27658_7_gram41_run0 : Option (Grid 12) := box27658_7_gram41_run0Rows.map Grid.ofRows
private theorem box27658_7_gram41_run0_eq : (box27658_7_gram40_left.bind (run row27658Orientation.signs 32 0x21b8b1a7b287a796b7a5b2a5a975a175b593b1939573a763a263a753a3527632a2615341a321b79097409540a3b96397a9b6b6a54375a165b593b083957365735273917376326132a351405153414031974095406397a265a165b384657382735273617321739073807350737632547143715071405153415041403143703270974071307310)) = box27658_7_gram41_run0 := by decide +kernel

private def box27658_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram41_run0.bind (run row27658Orientation.signs 32 0x21b8b1a7b287a796b7a5b2a5a975a175b593b1939573a763a263a753a3527632a2615341a321b79097409540a3b96397a9b6b6a54375a165b593b08395736573527391737632))).map Grid.toRows)
private def box27658_7_gram41_run32 : Option (Grid 12) := box27658_7_gram41_run32Rows.map Grid.ofRows
private theorem box27658_7_gram41_run32_eq : (box27658_7_gram41_run0.bind (run row27658Orientation.signs 32 0x21b8b1a7b287a796b7a5b2a5a975a175b593b1939573a763a263a753a3527632a2615341a321b79097409540a3b96397a9b6b6a54375a165b593b08395736573527391737632)) = box27658_7_gram41_run32 := by decide +kernel

private def box27658_7_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram41_run32.bind (run row27658Orientation.signs 3 0x21b8b1a7b287))).map Grid.toRows)
private def box27658_7_gram41_run64 : Option (Grid 12) := box27658_7_gram41_run64Rows.map Grid.ofRows
private theorem box27658_7_gram41_run64_eq : (box27658_7_gram41_run32.bind (run row27658Orientation.signs 3 0x21b8b1a7b287)) = box27658_7_gram41_run64 := by decide +kernel

private theorem box27658_7_gram41_run : box27658_7_gram40_left.bind (run row27658Orientation.signs 67 0x21b8b1a7b287a796b7a5b2a5a975a175b593b1939573a763a263a753a3527632a2615341a321b79097409540a3b96397a9b6b6a54375a165b593b083957365735273917376326132a351405153414031974095406397a265a165b384657382735273617321739073807350737632547143715071405153415041403143703270974071307310) = box27658_7_gram41_run64 :=
  run_from_eq row27658Orientation.signs 32 35 0x21b8b1a7b287a796b7a5b2a5a975a175b593b1939573a763a263a753a3527632a2615341a321b79097409540a3b96397a9b6b6a54375a165b593b083957365735273917376326132a351405153414031974095406397a265a165b384657382735273617321739073807350737632547143715071405153415041403143703270974071307310 box27658_7_gram41_run0_eq (run_from_eq row27658Orientation.signs 32 3 0x21b8b1a7b287a796b7a5b2a5a975a175b593b1939573a763a263a753a3527632a2615341a321b79097409540a3b96397a9b6b6a54375a165b593b08395736573527391737632 box27658_7_gram41_run32_eq (box27658_7_gram41_run64_eq))

def box27658_7_gram41 : Tree 12 := .close 67 0x21b8b1a7b287a796b7a5b2a5a975a175b593b1939573a763a263a753a3527632a2615341a321b79097409540a3b96397a9b6b6a54375a165b593b083957365735273917376326132a351405153414031974095406397a265a165b384657382735273617321739073807350737632547143715071405153415041403143703270974071307310
private theorem box27658_7_gram41_checked : box27658_7_gram41.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram41_run (by decide +kernel)

private def box27658_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram40_right.bind (run row27658Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27658_7_gram42_run0 : Option (Grid 12) := box27658_7_gram42_run0Rows.map Grid.ofRows
private theorem box27658_7_gram42_run0_eq : (box27658_7_gram40_right.bind (run row27658Orientation.signs 1 0x7310)) = box27658_7_gram42_run0 := by decide +kernel

private theorem box27658_7_gram42_run : box27658_7_gram40_right.bind (run row27658Orientation.signs 1 0x7310) = box27658_7_gram42_run0 :=
  box27658_7_gram42_run0_eq

def box27658_7_gram42 : Tree 12 := .close 1 0x7310
private theorem box27658_7_gram42_checked : box27658_7_gram42.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram42_run (by decide +kernel)

def box27658_7_gram40 : Tree 12 := .split 13 0x9073974040314350405150414031435054714371507171307310 0 7 (89528061754582) box27658_7_gram41 box27658_7_gram42
private theorem box27658_7_gram40_checked : box27658_7_gram40.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram40_run box27658_7_gram40_left_eq box27658_7_gram40_right_eq box27658_7_gram41_checked box27658_7_gram42_checked

private def box27658_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram39_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_7_gram43_run0 : Option (Grid 12) := box27658_7_gram43_run0Rows.map Grid.ofRows
private theorem box27658_7_gram43_run0_eq : (box27658_7_gram39_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_7_gram43_run0 := by decide +kernel

private theorem box27658_7_gram43_run : box27658_7_gram39_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_7_gram43_run0 :=
  box27658_7_gram43_run0_eq

def box27658_7_gram43 : Tree 12 := .close 1 0x7210
private theorem box27658_7_gram43_checked : box27658_7_gram43.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram39_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram43_run (by decide +kernel)

def box27658_7_gram39 : Tree 12 := .split 0 0x0 0 7 (97625903389322) box27658_7_gram40 box27658_7_gram43
theorem box27658_7_gram39_checked : box27658_7_gram39.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram39_run box27658_7_gram39_left_eq box27658_7_gram39_right_eq box27658_7_gram40_checked box27658_7_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
