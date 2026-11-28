module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21931Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21931Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21931 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21931_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21931Pattern row21931Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box21931_1_start : Option (Grid 12) := box21931_1_startRows.map Grid.ofRows
private theorem box21931_1_start_eq : (some (angleStart row21931Pattern row21931Cuts (205265626766245, 206743370393976))) = box21931_1_start := by decide +kernel

private def box21931_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_1_start.bind (run row21931Orientation.signs 11 0x21533210b4a72153b275b093b7537351946021303210))).map Grid.toRows)
private def box21931_1_gram0_run0 : Option (Grid 12) := box21931_1_gram0_run0Rows.map Grid.ofRows
private theorem box21931_1_gram0_run0_eq : (box21931_1_start.bind (run row21931Orientation.signs 11 0x21533210b4a72153b275b093b7537351946021303210)) = box21931_1_gram0_run0 := by decide +kernel

private theorem box21931_1_gram0_run : box21931_1_start.bind (run row21931Orientation.signs 11 0x21533210b4a72153b275b093b7537351946021303210) = box21931_1_gram0_run0 :=
  box21931_1_gram0_run0_eq

private def box21931_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_1_gram0_run0 0 0 2 4 (-124930100096451) false).map Grid.toRows)
private def box21931_1_gram0_left : Option (Grid 12) := box21931_1_gram0_leftRows.map Grid.ofRows
private theorem box21931_1_gram0_left_eq : splitChild? row21931Orientation.signs box21931_1_gram0_run0 0 0 2 4 (-124930100096451) false = box21931_1_gram0_left := by decide +kernel

private def box21931_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_1_gram0_run0 0 0 2 4 (-124930100096451) true).map Grid.toRows)
private def box21931_1_gram0_right : Option (Grid 12) := box21931_1_gram0_rightRows.map Grid.ofRows
private theorem box21931_1_gram0_right_eq : splitChild? row21931Orientation.signs box21931_1_gram0_run0 0 0 2 4 (-124930100096451) true = box21931_1_gram0_right := by decide +kernel

private def box21931_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_1_gram0_left.bind (run row21931Orientation.signs 8 0xb4a7b7a4b052b2533210b4a7b7a42130))).map Grid.toRows)
private def box21931_1_gram1_run0 : Option (Grid 12) := box21931_1_gram1_run0Rows.map Grid.ofRows
private theorem box21931_1_gram1_run0_eq : (box21931_1_gram0_left.bind (run row21931Orientation.signs 8 0xb4a7b7a4b052b2533210b4a7b7a42130)) = box21931_1_gram1_run0 := by decide +kernel

private theorem box21931_1_gram1_run : box21931_1_gram0_left.bind (run row21931Orientation.signs 8 0xb4a7b7a4b052b2533210b4a7b7a42130) = box21931_1_gram1_run0 :=
  box21931_1_gram1_run0_eq

private def box21931_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_1_gram1_run0 0 0 1 2 (82201491560452) false).map Grid.toRows)
private def box21931_1_gram1_left : Option (Grid 12) := box21931_1_gram1_leftRows.map Grid.ofRows
private theorem box21931_1_gram1_left_eq : splitChild? row21931Orientation.signs box21931_1_gram1_run0 0 0 1 2 (82201491560452) false = box21931_1_gram1_left := by decide +kernel

private def box21931_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_1_gram1_run0 0 0 1 2 (82201491560452) true).map Grid.toRows)
private def box21931_1_gram1_right : Option (Grid 12) := box21931_1_gram1_rightRows.map Grid.ofRows
private theorem box21931_1_gram1_right_eq : splitChild? row21931Orientation.signs box21931_1_gram1_run0 0 0 1 2 (82201491560452) true = box21931_1_gram1_right := by decide +kernel

private def box21931_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_1_gram1_left.bind (run row21931Orientation.signs 32 0x40b9b4a7b0a6a096b7a4b05454b3a9b2b7327341403192a0b690b640b4a792a643b5b7a4b05454b3a9b24031a9b0b4a743b5b7a49264b05454b2b3a294b0b4a7b7a4b054b2a3b4a7b7a4b73254a17351a051b4a7b7a471a4a5b3b253b3a2a932b732a532a1327351a321b4a7b7a471a4a132a3b2a341b4a743b5a1b4b7a4b4a7b7a4b1324231542153215021b4a743b5b7a4b732b4a7b7a4b753b2532153325154215321))).map Grid.toRows)
private def box21931_1_gram2_run0 : Option (Grid 12) := box21931_1_gram2_run0Rows.map Grid.ofRows
private theorem box21931_1_gram2_run0_eq : (box21931_1_gram1_left.bind (run row21931Orientation.signs 32 0x40b9b4a7b0a6a096b7a4b05454b3a9b2b7327341403192a0b690b640b4a792a643b5b7a4b05454b3a9b24031a9b0b4a743b5b7a49264b05454b2b3a294b0b4a7b7a4b054b2a3b4a7b7a4b73254a17351a051b4a7b7a471a4a5b3b253b3a2a932b732a532a1327351a321b4a7b7a471a4a132a3b2a341b4a743b5a1b4b7a4b4a7b7a4b1324231542153215021b4a743b5b7a4b732b4a7b7a4b753b2532153325154215321)) = box21931_1_gram2_run0 := by decide +kernel

private def box21931_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_1_gram2_run0.bind (run row21931Orientation.signs 32 0x40b9b4a7b0a6a096b7a4b05454b3a9b2b7327341403192a0b690b640b4a792a643b5b7a4b05454b3a9b24031a9b0b4a743b5b7a49264b05454b2b3a294b0b4a7b7a4b054b2a3b4a7b7a4b73254a17351a051b4a7b7a471a4a5b3b253b3a2a932b732a532))).map Grid.toRows)
private def box21931_1_gram2_run32 : Option (Grid 12) := box21931_1_gram2_run32Rows.map Grid.ofRows
private theorem box21931_1_gram2_run32_eq : (box21931_1_gram2_run0.bind (run row21931Orientation.signs 32 0x40b9b4a7b0a6a096b7a4b05454b3a9b2b7327341403192a0b690b640b4a792a643b5b7a4b05454b3a9b24031a9b0b4a743b5b7a49264b05454b2b3a294b0b4a7b7a4b054b2a3b4a7b7a4b73254a17351a051b4a7b7a471a4a5b3b253b3a2a932b732a532)) = box21931_1_gram2_run32 := by decide +kernel

private def box21931_1_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_1_gram2_run32.bind (run row21931Orientation.signs 18 0x40b9b4a7b0a6a096b7a4b05454b3a9b2b7327341403192a0b690b640b4a792a643b5b7a4))).map Grid.toRows)
private def box21931_1_gram2_run64 : Option (Grid 12) := box21931_1_gram2_run64Rows.map Grid.ofRows
private theorem box21931_1_gram2_run64_eq : (box21931_1_gram2_run32.bind (run row21931Orientation.signs 18 0x40b9b4a7b0a6a096b7a4b05454b3a9b2b7327341403192a0b690b640b4a792a643b5b7a4)) = box21931_1_gram2_run64 := by decide +kernel

private theorem box21931_1_gram2_run : box21931_1_gram1_left.bind (run row21931Orientation.signs 82 0x40b9b4a7b0a6a096b7a4b05454b3a9b2b7327341403192a0b690b640b4a792a643b5b7a4b05454b3a9b24031a9b0b4a743b5b7a49264b05454b2b3a294b0b4a7b7a4b054b2a3b4a7b7a4b73254a17351a051b4a7b7a471a4a5b3b253b3a2a932b732a532a1327351a321b4a7b7a471a4a132a3b2a341b4a743b5a1b4b7a4b4a7b7a4b1324231542153215021b4a743b5b7a4b732b4a7b7a4b753b2532153325154215321) = box21931_1_gram2_run64 :=
  run_from_eq row21931Orientation.signs 32 50 0x40b9b4a7b0a6a096b7a4b05454b3a9b2b7327341403192a0b690b640b4a792a643b5b7a4b05454b3a9b24031a9b0b4a743b5b7a49264b05454b2b3a294b0b4a7b7a4b054b2a3b4a7b7a4b73254a17351a051b4a7b7a471a4a5b3b253b3a2a932b732a532a1327351a321b4a7b7a471a4a132a3b2a341b4a743b5a1b4b7a4b4a7b7a4b1324231542153215021b4a743b5b7a4b732b4a7b7a4b753b2532153325154215321 box21931_1_gram2_run0_eq (run_from_eq row21931Orientation.signs 32 18 0x40b9b4a7b0a6a096b7a4b05454b3a9b2b7327341403192a0b690b640b4a792a643b5b7a4b05454b3a9b24031a9b0b4a743b5b7a49264b05454b2b3a294b0b4a7b7a4b054b2a3b4a7b7a4b73254a17351a051b4a7b7a471a4a5b3b253b3a2a932b732a532 box21931_1_gram2_run32_eq (box21931_1_gram2_run64_eq))

def box21931_1_gram2 : Tree 12 := .close 82 0x40b9b4a7b0a6a096b7a4b05454b3a9b2b7327341403192a0b690b640b4a792a643b5b7a4b05454b3a9b24031a9b0b4a743b5b7a49264b05454b2b3a294b0b4a7b7a4b054b2a3b4a7b7a4b73254a17351a051b4a7b7a471a4a5b3b253b3a2a932b732a532a1327351a321b4a7b7a471a4a132a3b2a341b4a743b5a1b4b7a4b4a7b7a4b1324231542153215021b4a743b5b7a4b732b4a7b7a4b753b2532153325154215321
private theorem box21931_1_gram2_checked : box21931_1_gram2.checkToFrom row21931Orientation.signs (fun _ => false) box21931_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box21931_1_gram2_run (by decide +kernel)

private def box21931_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_1_gram1_right.bind (run row21931Orientation.signs 1 0x4021))).map Grid.toRows)
private def box21931_1_gram3_run0 : Option (Grid 12) := box21931_1_gram3_run0Rows.map Grid.ofRows
private theorem box21931_1_gram3_run0_eq : (box21931_1_gram1_right.bind (run row21931Orientation.signs 1 0x4021)) = box21931_1_gram3_run0 := by decide +kernel

private theorem box21931_1_gram3_run : box21931_1_gram1_right.bind (run row21931Orientation.signs 1 0x4021) = box21931_1_gram3_run0 :=
  box21931_1_gram3_run0_eq

def box21931_1_gram3 : Tree 12 := .close 1 0x4021
private theorem box21931_1_gram3_checked : box21931_1_gram3.checkToFrom row21931Orientation.signs (fun _ => false) box21931_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box21931_1_gram3_run (by decide +kernel)

def box21931_1_gram1 : Tree 12 := .split 8 0xb4a7b7a4b052b2533210b4a7b7a42130 1 2 (82201491560452) box21931_1_gram2 box21931_1_gram3
private theorem box21931_1_gram1_checked : box21931_1_gram1.checkToFrom row21931Orientation.signs (fun _ => false) box21931_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box21931_1_gram1_run box21931_1_gram1_left_eq box21931_1_gram1_right_eq box21931_1_gram2_checked box21931_1_gram3_checked

private def box21931_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_1_gram0_right.bind (run row21931Orientation.signs 32 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a421303210b4a7b7a421533210b4a7b7a4b25321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210))).map Grid.toRows)
private def box21931_1_gram4_run0 : Option (Grid 12) := box21931_1_gram4_run0Rows.map Grid.ofRows
private theorem box21931_1_gram4_run0_eq : (box21931_1_gram0_right.bind (run row21931Orientation.signs 32 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a421303210b4a7b7a421533210b4a7b7a4b25321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210)) = box21931_1_gram4_run0 := by decide +kernel

private def box21931_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_1_gram4_run0.bind (run row21931Orientation.signs 17 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a421303210b4a7b7a421533210b4a7b7a4b253))).map Grid.toRows)
private def box21931_1_gram4_run32 : Option (Grid 12) := box21931_1_gram4_run32Rows.map Grid.ofRows
private theorem box21931_1_gram4_run32_eq : (box21931_1_gram4_run0.bind (run row21931Orientation.signs 17 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a421303210b4a7b7a421533210b4a7b7a4b253)) = box21931_1_gram4_run32 := by decide +kernel

private theorem box21931_1_gram4_run : box21931_1_gram0_right.bind (run row21931Orientation.signs 49 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a421303210b4a7b7a421533210b4a7b7a4b25321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210) = box21931_1_gram4_run32 :=
  run_from_eq row21931Orientation.signs 32 17 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a421303210b4a7b7a421533210b4a7b7a4b25321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210 box21931_1_gram4_run0_eq (box21931_1_gram4_run32_eq)

private def box21931_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_1_gram4_run32 0 0 1 2 (82201491560452) false).map Grid.toRows)
private def box21931_1_gram4_left : Option (Grid 12) := box21931_1_gram4_leftRows.map Grid.ofRows
private theorem box21931_1_gram4_left_eq : splitChild? row21931Orientation.signs box21931_1_gram4_run32 0 0 1 2 (82201491560452) false = box21931_1_gram4_left := by decide +kernel

private def box21931_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21931Orientation.signs box21931_1_gram4_run32 0 0 1 2 (82201491560452) true).map Grid.toRows)
private def box21931_1_gram4_right : Option (Grid 12) := box21931_1_gram4_rightRows.map Grid.ofRows
private theorem box21931_1_gram4_right_eq : splitChild? row21931Orientation.signs box21931_1_gram4_run32 0 0 1 2 (82201491560452) true = box21931_1_gram4_right := by decide +kernel

private def box21931_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_1_gram4_left.bind (run row21931Orientation.signs 14 0x42a7a2b3b253a3215321a274a3414231a187215343b2a84282713251))).map Grid.toRows)
private def box21931_1_gram5_run0 : Option (Grid 12) := box21931_1_gram5_run0Rows.map Grid.ofRows
private theorem box21931_1_gram5_run0_eq : (box21931_1_gram4_left.bind (run row21931Orientation.signs 14 0x42a7a2b3b253a3215321a274a3414231a187215343b2a84282713251)) = box21931_1_gram5_run0 := by decide +kernel

private theorem box21931_1_gram5_run : box21931_1_gram4_left.bind (run row21931Orientation.signs 14 0x42a7a2b3b253a3215321a274a3414231a187215343b2a84282713251) = box21931_1_gram5_run0 :=
  box21931_1_gram5_run0_eq

def box21931_1_gram5 : Tree 12 := .close 14 0x42a7a2b3b253a3215321a274a3414231a187215343b2a84282713251
private theorem box21931_1_gram5_checked : box21931_1_gram5.checkToFrom row21931Orientation.signs (fun _ => false) box21931_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box21931_1_gram5_run (by decide +kernel)

private def box21931_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_1_gram4_right.bind (run row21931Orientation.signs 32 0x40b9b4a7b7a4b05454b343b2b3a24372b732a341423140312130321054b7a1b7b4a7a1b571b4b7a473a4b174b253a3b243b24372b732a532b132a34142317321502121303210b4a7a187b7a4b25343b2a842b73282718231732121303210))).map Grid.toRows)
private def box21931_1_gram6_run0 : Option (Grid 12) := box21931_1_gram6_run0Rows.map Grid.ofRows
private theorem box21931_1_gram6_run0_eq : (box21931_1_gram4_right.bind (run row21931Orientation.signs 32 0x40b9b4a7b7a4b05454b343b2b3a24372b732a341423140312130321054b7a1b7b4a7a1b571b4b7a473a4b174b253a3b243b24372b732a532b132a34142317321502121303210b4a7a187b7a4b25343b2a842b73282718231732121303210)) = box21931_1_gram6_run0 := by decide +kernel

private def box21931_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21931_1_gram6_run0.bind (run row21931Orientation.signs 15 0x40b9b4a7b7a4b05454b343b2b3a24372b732a341423140312130321054b7))).map Grid.toRows)
private def box21931_1_gram6_run32 : Option (Grid 12) := box21931_1_gram6_run32Rows.map Grid.ofRows
private theorem box21931_1_gram6_run32_eq : (box21931_1_gram6_run0.bind (run row21931Orientation.signs 15 0x40b9b4a7b7a4b05454b343b2b3a24372b732a341423140312130321054b7)) = box21931_1_gram6_run32 := by decide +kernel

private theorem box21931_1_gram6_run : box21931_1_gram4_right.bind (run row21931Orientation.signs 47 0x40b9b4a7b7a4b05454b343b2b3a24372b732a341423140312130321054b7a1b7b4a7a1b571b4b7a473a4b174b253a3b243b24372b732a532b132a34142317321502121303210b4a7a187b7a4b25343b2a842b73282718231732121303210) = box21931_1_gram6_run32 :=
  run_from_eq row21931Orientation.signs 32 15 0x40b9b4a7b7a4b05454b343b2b3a24372b732a341423140312130321054b7a1b7b4a7a1b571b4b7a473a4b174b253a3b243b24372b732a532b132a34142317321502121303210b4a7a187b7a4b25343b2a842b73282718231732121303210 box21931_1_gram6_run0_eq (box21931_1_gram6_run32_eq)

def box21931_1_gram6 : Tree 12 := .close 47 0x40b9b4a7b7a4b05454b343b2b3a24372b732a341423140312130321054b7a1b7b4a7a1b571b4b7a473a4b174b253a3b243b24372b732a532b132a34142317321502121303210b4a7a187b7a4b25343b2a842b73282718231732121303210
private theorem box21931_1_gram6_checked : box21931_1_gram6.checkToFrom row21931Orientation.signs (fun _ => false) box21931_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box21931_1_gram6_run (by decide +kernel)

def box21931_1_gram4 : Tree 12 := .split 49 0xb4a7b7a4b4a7b7a4b4a7b7a4b4a7b7a421303210b4a7b7a421533210b4a7b7a4b25321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210b4a7b7a4215321303210 1 2 (82201491560452) box21931_1_gram5 box21931_1_gram6
private theorem box21931_1_gram4_checked : box21931_1_gram4.checkToFrom row21931Orientation.signs (fun _ => false) box21931_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box21931_1_gram4_run box21931_1_gram4_left_eq box21931_1_gram4_right_eq box21931_1_gram5_checked box21931_1_gram6_checked

def box21931_1_gram0 : Tree 12 := .split 11 0x21533210b4a72153b275b093b7537351946021303210 2 4 (-124930100096451) box21931_1_gram1 box21931_1_gram4
private theorem box21931_1_gram0_checked : box21931_1_gram0.checkToFrom row21931Orientation.signs (fun _ => false) box21931_1_start = true :=
  Tree.checkToFrom_split_eq box21931_1_gram0_run box21931_1_gram0_left_eq box21931_1_gram0_right_eq box21931_1_gram1_checked box21931_1_gram4_checked

def box21931_1 : CoherenceTree 12 := .box box21931_1_gram0

theorem box21931_1_checked : box21931_1.withAngles row21931Pattern row21931Orientation.signs row21931Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21931Pattern) (s := row21931Orientation.signs) (cuts := row21931Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box21931_1_gram0)
    box21931_1_start_eq box21931_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
