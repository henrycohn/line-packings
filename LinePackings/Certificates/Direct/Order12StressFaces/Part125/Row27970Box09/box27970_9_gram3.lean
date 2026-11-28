module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box09.Bounds

/-! # Gram checks for row 27970 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram2_left.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_9_gram3_run0 : Option (Grid 12) := box27970_9_gram3_run0Rows.map Grid.ofRows
private theorem box27970_9_gram3_run0_eq : (box27970_9_gram2_left.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_9_gram3_run0 := by decide +kernel

private theorem box27970_9_gram3_run : box27970_9_gram2_left.bind (run row27970Orientation.signs 1 0x98b3) = box27970_9_gram3_run0 :=
  box27970_9_gram3_run0_eq

private def box27970_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram3_run0 0 0 1 11 (47052741117340) false).map Grid.toRows)
private def box27970_9_gram3_left : Option (Grid 12) := box27970_9_gram3_leftRows.map Grid.ofRows
private theorem box27970_9_gram3_left_eq : splitChild? row27970Orientation.signs box27970_9_gram3_run0 0 0 1 11 (47052741117340) false = box27970_9_gram3_left := by decide +kernel

private def box27970_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram3_run0 0 0 1 11 (47052741117340) true).map Grid.toRows)
private def box27970_9_gram3_right : Option (Grid 12) := box27970_9_gram3_rightRows.map Grid.ofRows
private theorem box27970_9_gram3_right_eq : splitChild? row27970Orientation.signs box27970_9_gram3_run0 0 0 1 11 (47052741117340) true = box27970_9_gram3_right := by decide +kernel

private def box27970_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram3_left.bind (run row27970Orientation.signs 5 0x97b8a39553b1b781b031))).map Grid.toRows)
private def box27970_9_gram4_run0 : Option (Grid 12) := box27970_9_gram4_run0Rows.map Grid.ofRows
private theorem box27970_9_gram4_run0_eq : (box27970_9_gram3_left.bind (run row27970Orientation.signs 5 0x97b8a39553b1b781b031)) = box27970_9_gram4_run0 := by decide +kernel

private theorem box27970_9_gram4_run : box27970_9_gram3_left.bind (run row27970Orientation.signs 5 0x97b8a39553b1b781b031) = box27970_9_gram4_run0 :=
  box27970_9_gram4_run0_eq

private def box27970_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram4_run0 0 0 3 11 (-184461637789601) false).map Grid.toRows)
private def box27970_9_gram4_left : Option (Grid 12) := box27970_9_gram4_leftRows.map Grid.ofRows
private theorem box27970_9_gram4_left_eq : splitChild? row27970Orientation.signs box27970_9_gram4_run0 0 0 3 11 (-184461637789601) false = box27970_9_gram4_left := by decide +kernel

private def box27970_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram4_run0 0 0 3 11 (-184461637789601) true).map Grid.toRows)
private def box27970_9_gram4_right : Option (Grid 12) := box27970_9_gram4_rightRows.map Grid.ofRows
private theorem box27970_9_gram4_right_eq : splitChild? row27970Orientation.signs box27970_9_gram4_run0 0 0 3 11 (-184461637789601) true = box27970_9_gram4_right := by decide +kernel

private def box27970_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram4_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_9_gram5_run0 : Option (Grid 12) := box27970_9_gram5_run0Rows.map Grid.ofRows
private theorem box27970_9_gram5_run0_eq : (box27970_9_gram4_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_9_gram5_run0 := by decide +kernel

private theorem box27970_9_gram5_run : box27970_9_gram4_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_9_gram5_run0 :=
  box27970_9_gram5_run0_eq

def box27970_9_gram5 : Tree 12 := .close 1 0xb031
private theorem box27970_9_gram5_checked : box27970_9_gram5.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram5_run (by decide +kernel)

private def box27970_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram4_right.bind (run row27970Orientation.signs 13 0x73b8b08380b1b7819781a89381939183b083809198b352b391b3))).map Grid.toRows)
private def box27970_9_gram6_run0 : Option (Grid 12) := box27970_9_gram6_run0Rows.map Grid.ofRows
private theorem box27970_9_gram6_run0_eq : (box27970_9_gram4_right.bind (run row27970Orientation.signs 13 0x73b8b08380b1b7819781a89381939183b083809198b352b391b3)) = box27970_9_gram6_run0 := by decide +kernel

private theorem box27970_9_gram6_run : box27970_9_gram4_right.bind (run row27970Orientation.signs 13 0x73b8b08380b1b7819781a89381939183b083809198b352b391b3) = box27970_9_gram6_run0 :=
  box27970_9_gram6_run0_eq

private def box27970_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram6_run0 0 0 1 11 (35185073989627) false).map Grid.toRows)
private def box27970_9_gram6_left : Option (Grid 12) := box27970_9_gram6_leftRows.map Grid.ofRows
private theorem box27970_9_gram6_left_eq : splitChild? row27970Orientation.signs box27970_9_gram6_run0 0 0 1 11 (35185073989627) false = box27970_9_gram6_left := by decide +kernel

private def box27970_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram6_run0 0 0 1 11 (35185073989627) true).map Grid.toRows)
private def box27970_9_gram6_right : Option (Grid 12) := box27970_9_gram6_rightRows.map Grid.ofRows
private theorem box27970_9_gram6_right_eq : splitChild? row27970Orientation.signs box27970_9_gram6_run0 0 0 1 11 (35185073989627) true = box27970_9_gram6_right := by decide +kernel

private def box27970_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram6_left.bind (run row27970Orientation.signs 22 0x71b461b4ba7464b1b78196baa3b961b3ba53a3b963b971b4ba74ba53a75375b1b78171b453b1b781b451b031))).map Grid.toRows)
private def box27970_9_gram7_run0 : Option (Grid 12) := box27970_9_gram7_run0Rows.map Grid.ofRows
private theorem box27970_9_gram7_run0_eq : (box27970_9_gram6_left.bind (run row27970Orientation.signs 22 0x71b461b4ba7464b1b78196baa3b961b3ba53a3b963b971b4ba74ba53a75375b1b78171b453b1b781b451b031)) = box27970_9_gram7_run0 := by decide +kernel

private theorem box27970_9_gram7_run : box27970_9_gram6_left.bind (run row27970Orientation.signs 22 0x71b461b4ba7464b1b78196baa3b961b3ba53a3b963b971b4ba74ba53a75375b1b78171b453b1b781b451b031) = box27970_9_gram7_run0 :=
  box27970_9_gram7_run0_eq

private def box27970_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram7_run0 0 0 3 11 (-172951335580481) false).map Grid.toRows)
private def box27970_9_gram7_left : Option (Grid 12) := box27970_9_gram7_leftRows.map Grid.ofRows
private theorem box27970_9_gram7_left_eq : splitChild? row27970Orientation.signs box27970_9_gram7_run0 0 0 3 11 (-172951335580481) false = box27970_9_gram7_left := by decide +kernel

private def box27970_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram7_run0 0 0 3 11 (-172951335580481) true).map Grid.toRows)
private def box27970_9_gram7_right : Option (Grid 12) := box27970_9_gram7_rightRows.map Grid.ofRows
private theorem box27970_9_gram7_right_eq : splitChild? row27970Orientation.signs box27970_9_gram7_run0 0 0 3 11 (-172951335580481) true = box27970_9_gram7_right := by decide +kernel

private def box27970_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram7_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_9_gram8_run0 : Option (Grid 12) := box27970_9_gram8_run0Rows.map Grid.ofRows
private theorem box27970_9_gram8_run0_eq : (box27970_9_gram7_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_9_gram8_run0 := by decide +kernel

private theorem box27970_9_gram8_run : box27970_9_gram7_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_9_gram8_run0 :=
  box27970_9_gram8_run0_eq

def box27970_9_gram8 : Tree 12 := .close 1 0xb031
private theorem box27970_9_gram8_checked : box27970_9_gram8.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram8_run (by decide +kernel)

private def box27970_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram7_right.bind (run row27970Orientation.signs 32 0x3120219792a632a697a4978192818261a2b021b096a094a0ba906310a3b963b9ba746072a06276b1a2b170b1b781b26194b021b0a18671b461b461b390836083ba53a053607296b186b176b164b180b170b1b781b2616310a3b963b992b7a89561b461b38593819391836083ba536072706286b176b164b170b150b140b196ba85b9a3b963b960b9619863b498b391b3b083ba5343b1))).map Grid.toRows)
private def box27970_9_gram9_run0 : Option (Grid 12) := box27970_9_gram9_run0Rows.map Grid.ofRows
private theorem box27970_9_gram9_run0_eq : (box27970_9_gram7_right.bind (run row27970Orientation.signs 32 0x3120219792a632a697a4978192818261a2b021b096a094a0ba906310a3b963b9ba746072a06276b1a2b170b1b781b26194b021b0a18671b461b461b390836083ba53a053607296b186b176b164b180b170b1b781b2616310a3b963b992b7a89561b461b38593819391836083ba536072706286b176b164b170b150b140b196ba85b9a3b963b960b9619863b498b391b3b083ba5343b1)) = box27970_9_gram9_run0 := by decide +kernel

private def box27970_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram9_run0.bind (run row27970Orientation.signs 32 0x3120219792a632a697a4978192818261a2b021b096a094a0ba906310a3b963b9ba746072a06276b1a2b170b1b781b26194b021b0a18671b461b461b390836083ba53a053607296b186b176b164b180b170b1b781b261))).map Grid.toRows)
private def box27970_9_gram9_run32 : Option (Grid 12) := box27970_9_gram9_run32Rows.map Grid.ofRows
private theorem box27970_9_gram9_run32_eq : (box27970_9_gram9_run0.bind (run row27970Orientation.signs 32 0x3120219792a632a697a4978192818261a2b021b096a094a0ba906310a3b963b9ba746072a06276b1a2b170b1b781b26194b021b0a18671b461b461b390836083ba53a053607296b186b176b164b180b170b1b781b261)) = box27970_9_gram9_run32 := by decide +kernel

private def box27970_9_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram9_run32.bind (run row27970Orientation.signs 11 0x3120219792a632a697a4978192818261a2b021b096a0))).map Grid.toRows)
private def box27970_9_gram9_run64 : Option (Grid 12) := box27970_9_gram9_run64Rows.map Grid.ofRows
private theorem box27970_9_gram9_run64_eq : (box27970_9_gram9_run32.bind (run row27970Orientation.signs 11 0x3120219792a632a697a4978192818261a2b021b096a0)) = box27970_9_gram9_run64 := by decide +kernel

private theorem box27970_9_gram9_run : box27970_9_gram7_right.bind (run row27970Orientation.signs 75 0x3120219792a632a697a4978192818261a2b021b096a094a0ba906310a3b963b9ba746072a06276b1a2b170b1b781b26194b021b0a18671b461b461b390836083ba53a053607296b186b176b164b180b170b1b781b2616310a3b963b992b7a89561b461b38593819391836083ba536072706286b176b164b170b150b140b196ba85b9a3b963b960b9619863b498b391b3b083ba5343b1) = box27970_9_gram9_run64 :=
  run_from_eq row27970Orientation.signs 32 43 0x3120219792a632a697a4978192818261a2b021b096a094a0ba906310a3b963b9ba746072a06276b1a2b170b1b781b26194b021b0a18671b461b461b390836083ba53a053607296b186b176b164b180b170b1b781b2616310a3b963b992b7a89561b461b38593819391836083ba536072706286b176b164b170b150b140b196ba85b9a3b963b960b9619863b498b391b3b083ba5343b1 box27970_9_gram9_run0_eq (run_from_eq row27970Orientation.signs 32 11 0x3120219792a632a697a4978192818261a2b021b096a094a0ba906310a3b963b9ba746072a06276b1a2b170b1b781b26194b021b0a18671b461b461b390836083ba53a053607296b186b176b164b180b170b1b781b261 box27970_9_gram9_run32_eq (box27970_9_gram9_run64_eq))

def box27970_9_gram9 : Tree 12 := .close 75 0x3120219792a632a697a4978192818261a2b021b096a094a0ba906310a3b963b9ba746072a06276b1a2b170b1b781b26194b021b0a18671b461b461b390836083ba53a053607296b186b176b164b180b170b1b781b2616310a3b963b992b7a89561b461b38593819391836083ba536072706286b176b164b170b150b140b196ba85b9a3b963b960b9619863b498b391b3b083ba5343b1
private theorem box27970_9_gram9_checked : box27970_9_gram9.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram9_run (by decide +kernel)

def box27970_9_gram7 : Tree 12 := .split 22 0x71b461b4ba7464b1b78196baa3b961b3ba53a3b963b971b4ba74ba53a75375b1b78171b453b1b781b451b031 3 11 (-172951335580481) box27970_9_gram8 box27970_9_gram9
private theorem box27970_9_gram7_checked : box27970_9_gram7.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram7_run box27970_9_gram7_left_eq box27970_9_gram7_right_eq box27970_9_gram8_checked box27970_9_gram9_checked

private def box27970_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram6_right.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a671b497a4ba74a753a253925397b196b175b1b781968192818271b34194b0325052402130a3b9619892b771b461b4ba7491b361b3ba53a75353b143b132b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_9_gram10_run0 : Option (Grid 12) := box27970_9_gram10_run0Rows.map Grid.ofRows
private theorem box27970_9_gram10_run0_eq : (box27970_9_gram6_right.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a671b497a4ba74a753a253925397b196b175b1b781968192818271b34194b0325052402130a3b9619892b771b461b4ba7491b361b3ba53a75353b143b132b150b140b1b781b451b031)) = box27970_9_gram10_run0 := by decide +kernel

private def box27970_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram10_run0.bind (run row27970Orientation.signs 9 0x321032b92197b2a692a671b497a4ba74a753))).map Grid.toRows)
private def box27970_9_gram10_run32 : Option (Grid 12) := box27970_9_gram10_run32Rows.map Grid.ofRows
private theorem box27970_9_gram10_run32_eq : (box27970_9_gram10_run0.bind (run row27970Orientation.signs 9 0x321032b92197b2a692a671b497a4ba74a753)) = box27970_9_gram10_run32 := by decide +kernel

private theorem box27970_9_gram10_run : box27970_9_gram6_right.bind (run row27970Orientation.signs 41 0x321032b92197b2a692a671b497a4ba74a753a253925397b196b175b1b781968192818271b34194b0325052402130a3b9619892b771b461b4ba7491b361b3ba53a75353b143b132b150b140b1b781b451b031) = box27970_9_gram10_run32 :=
  run_from_eq row27970Orientation.signs 32 9 0x321032b92197b2a692a671b497a4ba74a753a253925397b196b175b1b781968192818271b34194b0325052402130a3b9619892b771b461b4ba7491b361b3ba53a75353b143b132b150b140b1b781b451b031 box27970_9_gram10_run0_eq (box27970_9_gram10_run32_eq)

def box27970_9_gram10 : Tree 12 := .close 41 0x321032b92197b2a692a671b497a4ba74a753a253925397b196b175b1b781968192818271b34194b0325052402130a3b9619892b771b461b4ba7491b361b3ba53a75353b143b132b150b140b1b781b451b031
private theorem box27970_9_gram10_checked : box27970_9_gram10.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram10_run (by decide +kernel)

def box27970_9_gram6 : Tree 12 := .split 13 0x73b8b08380b1b7819781a89381939183b083809198b352b391b3 1 11 (35185073989627) box27970_9_gram7 box27970_9_gram10
private theorem box27970_9_gram6_checked : box27970_9_gram6.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram6_run box27970_9_gram6_left_eq box27970_9_gram6_right_eq box27970_9_gram7_checked box27970_9_gram10_checked

def box27970_9_gram4 : Tree 12 := .split 5 0x97b8a39553b1b781b031 3 11 (-184461637789601) box27970_9_gram5 box27970_9_gram6
private theorem box27970_9_gram4_checked : box27970_9_gram4.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram4_run box27970_9_gram4_left_eq box27970_9_gram4_right_eq box27970_9_gram5_checked box27970_9_gram6_checked

private def box27970_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram3_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_9_gram11_run0 : Option (Grid 12) := box27970_9_gram11_run0Rows.map Grid.ofRows
private theorem box27970_9_gram11_run0_eq : (box27970_9_gram3_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_9_gram11_run0 := by decide +kernel

private theorem box27970_9_gram11_run : box27970_9_gram3_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_9_gram11_run0 :=
  box27970_9_gram11_run0_eq

def box27970_9_gram11 : Tree 12 := .close 1 0xb031
private theorem box27970_9_gram11_checked : box27970_9_gram11.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram11_run (by decide +kernel)

def box27970_9_gram3 : Tree 12 := .split 1 0x98b3 1 11 (47052741117340) box27970_9_gram4 box27970_9_gram11
theorem box27970_9_gram3_checked : box27970_9_gram3.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram3_run box27970_9_gram3_left_eq box27970_9_gram3_right_eq box27970_9_gram4_checked box27970_9_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
