module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box13.Bounds

/-! # Gram checks for row 22008 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22008_13_gram28_run : box22008_13_gram27_left.bind (run row22008Orientation.signs 0 0x0) = box22008_13_gram27_left :=
  run_from_zero row22008Orientation.signs 0 box22008_13_gram27_left

private def box22008_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram27_left 0 0 3 11 (-101566476930783) false).map Grid.toRows)
private def box22008_13_gram28_left : Option (Grid 12) := box22008_13_gram28_leftRows.map Grid.ofRows
private theorem box22008_13_gram28_left_eq : splitChild? row22008Orientation.signs box22008_13_gram27_left 0 0 3 11 (-101566476930783) false = box22008_13_gram28_left := by decide +kernel

private def box22008_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram27_left 0 0 3 11 (-101566476930783) true).map Grid.toRows)
private def box22008_13_gram28_right : Option (Grid 12) := box22008_13_gram28_rightRows.map Grid.ofRows
private theorem box22008_13_gram28_right_eq : splitChild? row22008Orientation.signs box22008_13_gram27_left 0 0 3 11 (-101566476930783) true = box22008_13_gram28_right := by decide +kernel

private theorem box22008_13_gram29_run : box22008_13_gram28_left.bind (run row22008Orientation.signs 0 0x0) = box22008_13_gram28_left :=
  run_from_zero row22008Orientation.signs 0 box22008_13_gram28_left

private def box22008_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram28_left 0 0 1 11 (50312305433159) false).map Grid.toRows)
private def box22008_13_gram29_left : Option (Grid 12) := box22008_13_gram29_leftRows.map Grid.ofRows
private theorem box22008_13_gram29_left_eq : splitChild? row22008Orientation.signs box22008_13_gram28_left 0 0 1 11 (50312305433159) false = box22008_13_gram29_left := by decide +kernel

private def box22008_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram28_left 0 0 1 11 (50312305433159) true).map Grid.toRows)
private def box22008_13_gram29_right : Option (Grid 12) := box22008_13_gram29_rightRows.map Grid.ofRows
private theorem box22008_13_gram29_right_eq : splitChild? row22008Orientation.signs box22008_13_gram28_left 0 0 1 11 (50312305433159) true = box22008_13_gram29_right := by decide +kernel

private def box22008_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram29_left.bind (run row22008Orientation.signs 9 0x71207051a2b5a1b571b56542a5b154b1b251))).map Grid.toRows)
private def box22008_13_gram30_run0 : Option (Grid 12) := box22008_13_gram30_run0Rows.map Grid.ofRows
private theorem box22008_13_gram30_run0_eq : (box22008_13_gram29_left.bind (run row22008Orientation.signs 9 0x71207051a2b5a1b571b56542a5b154b1b251)) = box22008_13_gram30_run0 := by decide +kernel

private theorem box22008_13_gram30_run : box22008_13_gram29_left.bind (run row22008Orientation.signs 9 0x71207051a2b5a1b571b56542a5b154b1b251) = box22008_13_gram30_run0 :=
  box22008_13_gram30_run0_eq

private def box22008_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram30_run0 0 0 3 11 (-117705448095290) false).map Grid.toRows)
private def box22008_13_gram30_left : Option (Grid 12) := box22008_13_gram30_leftRows.map Grid.ofRows
private theorem box22008_13_gram30_left_eq : splitChild? row22008Orientation.signs box22008_13_gram30_run0 0 0 3 11 (-117705448095290) false = box22008_13_gram30_left := by decide +kernel

private def box22008_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram30_run0 0 0 3 11 (-117705448095290) true).map Grid.toRows)
private def box22008_13_gram30_right : Option (Grid 12) := box22008_13_gram30_rightRows.map Grid.ofRows
private theorem box22008_13_gram30_right_eq : splitChild? row22008Orientation.signs box22008_13_gram30_run0 0 0 3 11 (-117705448095290) true = box22008_13_gram30_right := by decide +kernel

private def box22008_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram30_left.bind (run row22008Orientation.signs 29 0x439194603210a1b4a253b4a14051213032102185a1b4b083908385b1b4a154a15081a0518051a5418031a193819391b3a9b8a3b891b898b381b3))).map Grid.toRows)
private def box22008_13_gram31_run0 : Option (Grid 12) := box22008_13_gram31_run0Rows.map Grid.ofRows
private theorem box22008_13_gram31_run0_eq : (box22008_13_gram30_left.bind (run row22008Orientation.signs 29 0x439194603210a1b4a253b4a14051213032102185a1b4b083908385b1b4a154a15081a0518051a5418031a193819391b3a9b8a3b891b898b381b3)) = box22008_13_gram31_run0 := by decide +kernel

private theorem box22008_13_gram31_run : box22008_13_gram30_left.bind (run row22008Orientation.signs 29 0x439194603210a1b4a253b4a14051213032102185a1b4b083908385b1b4a154a15081a0518051a5418031a193819391b3a9b8a3b891b898b381b3) = box22008_13_gram31_run0 :=
  box22008_13_gram31_run0_eq

private def box22008_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram31_run0 0 0 1 11 (40094338693380) false).map Grid.toRows)
private def box22008_13_gram31_left : Option (Grid 12) := box22008_13_gram31_leftRows.map Grid.ofRows
private theorem box22008_13_gram31_left_eq : splitChild? row22008Orientation.signs box22008_13_gram31_run0 0 0 1 11 (40094338693380) false = box22008_13_gram31_left := by decide +kernel

private def box22008_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram31_run0 0 0 1 11 (40094338693380) true).map Grid.toRows)
private def box22008_13_gram31_right : Option (Grid 12) := box22008_13_gram31_rightRows.map Grid.ofRows
private theorem box22008_13_gram31_right_eq : splitChild? row22008Orientation.signs box22008_13_gram31_run0 0 0 1 11 (40094338693380) true = box22008_13_gram31_right := by decide +kernel

private def box22008_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram31_left.bind (run row22008Orientation.signs 2 0xb83181b5))).map Grid.toRows)
private def box22008_13_gram32_run0 : Option (Grid 12) := box22008_13_gram32_run0Rows.map Grid.ofRows
private theorem box22008_13_gram32_run0_eq : (box22008_13_gram31_left.bind (run row22008Orientation.signs 2 0xb83181b5)) = box22008_13_gram32_run0 := by decide +kernel

private theorem box22008_13_gram32_run : box22008_13_gram31_left.bind (run row22008Orientation.signs 2 0xb83181b5) = box22008_13_gram32_run0 :=
  box22008_13_gram32_run0_eq

def box22008_13_gram32 : Tree 12 := .close 2 0xb83181b5
private theorem box22008_13_gram32_checked : box22008_13_gram32.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram32_run (by decide +kernel)

private def box22008_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram31_right.bind (run row22008Orientation.signs 32 0x90a4a094a06494a390a3a063a04240b14351a69094604360a940a64063b963a9b4a354a390a3a253a043a04243b140b14351534194a0b6909460a64032102185b4a354a3a243a04343a285b143b1a0b140b1b4a1b051b031))).map Grid.toRows)
private def box22008_13_gram33_run0 : Option (Grid 12) := box22008_13_gram33_run0Rows.map Grid.ofRows
private theorem box22008_13_gram33_run0_eq : (box22008_13_gram31_right.bind (run row22008Orientation.signs 32 0x90a4a094a06494a390a3a063a04240b14351a69094604360a940a64063b963a9b4a354a390a3a253a043a04243b140b14351534194a0b6909460a64032102185b4a354a3a243a04343a285b143b1a0b140b1b4a1b051b031)) = box22008_13_gram33_run0 := by decide +kernel

private def box22008_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram33_run0.bind (run row22008Orientation.signs 12 0x90a4a094a06494a390a3a063a04240b14351a69094604360))).map Grid.toRows)
private def box22008_13_gram33_run32 : Option (Grid 12) := box22008_13_gram33_run32Rows.map Grid.ofRows
private theorem box22008_13_gram33_run32_eq : (box22008_13_gram33_run0.bind (run row22008Orientation.signs 12 0x90a4a094a06494a390a3a063a04240b14351a69094604360)) = box22008_13_gram33_run32 := by decide +kernel

private theorem box22008_13_gram33_run : box22008_13_gram31_right.bind (run row22008Orientation.signs 44 0x90a4a094a06494a390a3a063a04240b14351a69094604360a940a64063b963a9b4a354a390a3a253a043a04243b140b14351534194a0b6909460a64032102185b4a354a3a243a04343a285b143b1a0b140b1b4a1b051b031) = box22008_13_gram33_run32 :=
  run_from_eq row22008Orientation.signs 32 12 0x90a4a094a06494a390a3a063a04240b14351a69094604360a940a64063b963a9b4a354a390a3a253a043a04243b140b14351534194a0b6909460a64032102185b4a354a3a243a04343a285b143b1a0b140b1b4a1b051b031 box22008_13_gram33_run0_eq (box22008_13_gram33_run32_eq)

def box22008_13_gram33 : Tree 12 := .close 44 0x90a4a094a06494a390a3a063a04240b14351a69094604360a940a64063b963a9b4a354a390a3a253a043a04243b140b14351534194a0b6909460a64032102185b4a354a3a243a04343a285b143b1a0b140b1b4a1b051b031
private theorem box22008_13_gram33_checked : box22008_13_gram33.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram33_run (by decide +kernel)

def box22008_13_gram31 : Tree 12 := .split 29 0x439194603210a1b4a253b4a14051213032102185a1b4b083908385b1b4a154a15081a0518051a5418031a193819391b3a9b8a3b891b898b381b3 1 11 (40094338693380) box22008_13_gram32 box22008_13_gram33
private theorem box22008_13_gram31_checked : box22008_13_gram31.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram31_run box22008_13_gram31_left_eq box22008_13_gram31_right_eq box22008_13_gram32_checked box22008_13_gram33_checked

private def box22008_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram30_right.bind (run row22008Orientation.signs 32 0x543143b554b3b4a354a343b143515341b4a354a343a2a5b143b1b4a143919460321053baa1b8547691b381939083a2532153a5b1537174518051a3b873b8a1b891b898b391b381b371b373b1))).map Grid.toRows)
private def box22008_13_gram34_run0 : Option (Grid 12) := box22008_13_gram34_run0Rows.map Grid.ofRows
private theorem box22008_13_gram34_run0_eq : (box22008_13_gram30_right.bind (run row22008Orientation.signs 32 0x543143b554b3b4a354a343b143515341b4a354a343a2a5b143b1b4a143919460321053baa1b8547691b381939083a2532153a5b1537174518051a3b873b8a1b891b898b391b381b371b373b1)) = box22008_13_gram34_run0 := by decide +kernel

private def box22008_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram34_run0.bind (run row22008Orientation.signs 6 0x543143b554b3b4a354a343b1))).map Grid.toRows)
private def box22008_13_gram34_run32 : Option (Grid 12) := box22008_13_gram34_run32Rows.map Grid.ofRows
private theorem box22008_13_gram34_run32_eq : (box22008_13_gram34_run0.bind (run row22008Orientation.signs 6 0x543143b554b3b4a354a343b1)) = box22008_13_gram34_run32 := by decide +kernel

private theorem box22008_13_gram34_run : box22008_13_gram30_right.bind (run row22008Orientation.signs 38 0x543143b554b3b4a354a343b143515341b4a354a343a2a5b143b1b4a143919460321053baa1b8547691b381939083a2532153a5b1537174518051a3b873b8a1b891b898b391b381b371b373b1) = box22008_13_gram34_run32 :=
  run_from_eq row22008Orientation.signs 32 6 0x543143b554b3b4a354a343b143515341b4a354a343a2a5b143b1b4a143919460321053baa1b8547691b381939083a2532153a5b1537174518051a3b873b8a1b891b898b391b381b371b373b1 box22008_13_gram34_run0_eq (box22008_13_gram34_run32_eq)

def box22008_13_gram34 : Tree 12 := .close 38 0x543143b554b3b4a354a343b143515341b4a354a343a2a5b143b1b4a143919460321053baa1b8547691b381939083a2532153a5b1537174518051a3b873b8a1b891b898b391b381b371b373b1
private theorem box22008_13_gram34_checked : box22008_13_gram34.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram34_run (by decide +kernel)

def box22008_13_gram30 : Tree 12 := .split 9 0x71207051a2b5a1b571b56542a5b154b1b251 3 11 (-117705448095290) box22008_13_gram31 box22008_13_gram34
private theorem box22008_13_gram30_checked : box22008_13_gram30.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram30_run box22008_13_gram30_left_eq box22008_13_gram30_right_eq box22008_13_gram31_checked box22008_13_gram34_checked

private def box22008_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram29_right.bind (run row22008Orientation.signs 1 0xb051))).map Grid.toRows)
private def box22008_13_gram35_run0 : Option (Grid 12) := box22008_13_gram35_run0Rows.map Grid.ofRows
private theorem box22008_13_gram35_run0_eq : (box22008_13_gram29_right.bind (run row22008Orientation.signs 1 0xb051)) = box22008_13_gram35_run0 := by decide +kernel

private theorem box22008_13_gram35_run : box22008_13_gram29_right.bind (run row22008Orientation.signs 1 0xb051) = box22008_13_gram35_run0 :=
  box22008_13_gram35_run0_eq

private def box22008_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram35_run0 0 0 3 11 (-117705448095290) false).map Grid.toRows)
private def box22008_13_gram35_left : Option (Grid 12) := box22008_13_gram35_leftRows.map Grid.ofRows
private theorem box22008_13_gram35_left_eq : splitChild? row22008Orientation.signs box22008_13_gram35_run0 0 0 3 11 (-117705448095290) false = box22008_13_gram35_left := by decide +kernel

private def box22008_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram35_run0 0 0 3 11 (-117705448095290) true).map Grid.toRows)
private def box22008_13_gram35_right : Option (Grid 12) := box22008_13_gram35_rightRows.map Grid.ofRows
private theorem box22008_13_gram35_right_eq : splitChild? row22008Orientation.signs box22008_13_gram35_run0 0 0 3 11 (-117705448095290) true = box22008_13_gram35_right := by decide +kernel

private def box22008_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram35_left.bind (run row22008Orientation.signs 3 0xa3b898b3b083))).map Grid.toRows)
private def box22008_13_gram36_run0 : Option (Grid 12) := box22008_13_gram36_run0Rows.map Grid.ofRows
private theorem box22008_13_gram36_run0_eq : (box22008_13_gram35_left.bind (run row22008Orientation.signs 3 0xa3b898b3b083)) = box22008_13_gram36_run0 := by decide +kernel

private theorem box22008_13_gram36_run : box22008_13_gram35_left.bind (run row22008Orientation.signs 3 0xa3b898b3b083) = box22008_13_gram36_run0 :=
  box22008_13_gram36_run0_eq

private def box22008_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram36_run0 0 0 1 11 (60530272172937) false).map Grid.toRows)
private def box22008_13_gram36_left : Option (Grid 12) := box22008_13_gram36_leftRows.map Grid.ofRows
private theorem box22008_13_gram36_left_eq : splitChild? row22008Orientation.signs box22008_13_gram36_run0 0 0 1 11 (60530272172937) false = box22008_13_gram36_left := by decide +kernel

private def box22008_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram36_run0 0 0 1 11 (60530272172937) true).map Grid.toRows)
private def box22008_13_gram36_right : Option (Grid 12) := box22008_13_gram36_rightRows.map Grid.ofRows
private theorem box22008_13_gram36_right_eq : splitChild? row22008Orientation.signs box22008_13_gram36_run0 0 0 1 11 (60530272172937) true = box22008_13_gram36_right := by decide +kernel

private def box22008_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram36_left.bind (run row22008Orientation.signs 16 0x91b0a0b3a0b140b1b4a1a051b031a1b3b083a5b180b1a1b881b3b08380b1b051))).map Grid.toRows)
private def box22008_13_gram37_run0 : Option (Grid 12) := box22008_13_gram37_run0Rows.map Grid.ofRows
private theorem box22008_13_gram37_run0_eq : (box22008_13_gram36_left.bind (run row22008Orientation.signs 16 0x91b0a0b3a0b140b1b4a1a051b031a1b3b083a5b180b1a1b881b3b08380b1b051)) = box22008_13_gram37_run0 := by decide +kernel

private theorem box22008_13_gram37_run : box22008_13_gram36_left.bind (run row22008Orientation.signs 16 0x91b0a0b3a0b140b1b4a1a051b031a1b3b083a5b180b1a1b881b3b08380b1b051) = box22008_13_gram37_run0 :=
  box22008_13_gram37_run0_eq

private def box22008_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram37_run0 0 0 3 11 (-125774933677544) false).map Grid.toRows)
private def box22008_13_gram37_left : Option (Grid 12) := box22008_13_gram37_leftRows.map Grid.ofRows
private theorem box22008_13_gram37_left_eq : splitChild? row22008Orientation.signs box22008_13_gram37_run0 0 0 3 11 (-125774933677544) false = box22008_13_gram37_left := by decide +kernel

private def box22008_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram37_run0 0 0 3 11 (-125774933677544) true).map Grid.toRows)
private def box22008_13_gram37_right : Option (Grid 12) := box22008_13_gram37_rightRows.map Grid.ofRows
private theorem box22008_13_gram37_right_eq : splitChild? row22008Orientation.signs box22008_13_gram37_run0 0 0 3 11 (-125774933677544) true = box22008_13_gram37_right := by decide +kernel

private def box22008_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram37_left.bind (run row22008Orientation.signs 25 0xa094a04343b140b14391b4a0946091b3a0b39083a0b140b191b0b4a094a0a9b8a3b898b3a0b380b3908380b140b1b031b4a0))).map Grid.toRows)
private def box22008_13_gram38_run0 : Option (Grid 12) := box22008_13_gram38_run0Rows.map Grid.ofRows
private theorem box22008_13_gram38_run0_eq : (box22008_13_gram37_left.bind (run row22008Orientation.signs 25 0xa094a04343b140b14391b4a0946091b3a0b39083a0b140b191b0b4a094a0a9b8a3b898b3a0b380b3908380b140b1b031b4a0)) = box22008_13_gram38_run0 := by decide +kernel

private theorem box22008_13_gram38_run : box22008_13_gram37_left.bind (run row22008Orientation.signs 25 0xa094a04343b140b14391b4a0946091b3a0b39083a0b140b191b0b4a094a0a9b8a3b898b3a0b380b3908380b140b1b031b4a0) = box22008_13_gram38_run0 :=
  box22008_13_gram38_run0_eq

def box22008_13_gram38 : Tree 12 := .close 25 0xa094a04343b140b14391b4a0946091b3a0b39083a0b140b191b0b4a094a0a9b8a3b898b3a0b380b3908380b140b1b031b4a0
private theorem box22008_13_gram38_checked : box22008_13_gram38.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram38_run (by decide +kernel)

private def box22008_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram37_right.bind (run row22008Orientation.signs 20 0xa094a064a04343b140b14391b4a094a0a6909460a9b8a3b898b391b3a0b3908380b140b1b031b4a0))).map Grid.toRows)
private def box22008_13_gram39_run0 : Option (Grid 12) := box22008_13_gram39_run0Rows.map Grid.ofRows
private theorem box22008_13_gram39_run0_eq : (box22008_13_gram37_right.bind (run row22008Orientation.signs 20 0xa094a064a04343b140b14391b4a094a0a6909460a9b8a3b898b391b3a0b3908380b140b1b031b4a0)) = box22008_13_gram39_run0 := by decide +kernel

private theorem box22008_13_gram39_run : box22008_13_gram37_right.bind (run row22008Orientation.signs 20 0xa094a064a04343b140b14391b4a094a0a6909460a9b8a3b898b391b3a0b3908380b140b1b031b4a0) = box22008_13_gram39_run0 :=
  box22008_13_gram39_run0_eq

def box22008_13_gram39 : Tree 12 := .close 20 0xa094a064a04343b140b14391b4a094a0a6909460a9b8a3b898b391b3a0b3908380b140b1b031b4a0
private theorem box22008_13_gram39_checked : box22008_13_gram39.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram39_run (by decide +kernel)

def box22008_13_gram37 : Tree 12 := .split 16 0x91b0a0b3a0b140b1b4a1a051b031a1b3b083a5b180b1a1b881b3b08380b1b051 3 11 (-125774933677544) box22008_13_gram38 box22008_13_gram39
private theorem box22008_13_gram37_checked : box22008_13_gram37.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram37_run box22008_13_gram37_left_eq box22008_13_gram37_right_eq box22008_13_gram38_checked box22008_13_gram39_checked

private def box22008_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram36_right.bind (run row22008Orientation.signs 4 0xb083809191b3b051))).map Grid.toRows)
private def box22008_13_gram40_run0 : Option (Grid 12) := box22008_13_gram40_run0Rows.map Grid.ofRows
private theorem box22008_13_gram40_run0_eq : (box22008_13_gram36_right.bind (run row22008Orientation.signs 4 0xb083809191b3b051)) = box22008_13_gram40_run0 := by decide +kernel

private theorem box22008_13_gram40_run : box22008_13_gram36_right.bind (run row22008Orientation.signs 4 0xb083809191b3b051) = box22008_13_gram40_run0 :=
  box22008_13_gram40_run0_eq

private def box22008_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram40_run0 0 0 3 11 (-125774933677544) false).map Grid.toRows)
private def box22008_13_gram40_left : Option (Grid 12) := box22008_13_gram40_leftRows.map Grid.ofRows
private theorem box22008_13_gram40_left_eq : splitChild? row22008Orientation.signs box22008_13_gram40_run0 0 0 3 11 (-125774933677544) false = box22008_13_gram40_left := by decide +kernel

private def box22008_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram40_run0 0 0 3 11 (-125774933677544) true).map Grid.toRows)
private def box22008_13_gram40_right : Option (Grid 12) := box22008_13_gram40_rightRows.map Grid.ofRows
private theorem box22008_13_gram40_right_eq : splitChild? row22008Orientation.signs box22008_13_gram40_run0 0 0 3 11 (-125774933677544) true = box22008_13_gram40_right := by decide +kernel

private def box22008_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram40_left.bind (run row22008Orientation.signs 14 0x94609183b083a0839083a273a9b8a3b898b3a7b380b3b08380b1b031))).map Grid.toRows)
private def box22008_13_gram41_run0 : Option (Grid 12) := box22008_13_gram41_run0Rows.map Grid.ofRows
private theorem box22008_13_gram41_run0_eq : (box22008_13_gram40_left.bind (run row22008Orientation.signs 14 0x94609183b083a0839083a273a9b8a3b898b3a7b380b3b08380b1b031)) = box22008_13_gram41_run0 := by decide +kernel

private theorem box22008_13_gram41_run : box22008_13_gram40_left.bind (run row22008Orientation.signs 14 0x94609183b083a0839083a273a9b8a3b898b3a7b380b3b08380b1b031) = box22008_13_gram41_run0 :=
  box22008_13_gram41_run0_eq

private def box22008_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram41_run0 0 0 1 11 (65639255542826) false).map Grid.toRows)
private def box22008_13_gram41_left : Option (Grid 12) := box22008_13_gram41_leftRows.map Grid.ofRows
private theorem box22008_13_gram41_left_eq : splitChild? row22008Orientation.signs box22008_13_gram41_run0 0 0 1 11 (65639255542826) false = box22008_13_gram41_left := by decide +kernel

private def box22008_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram41_run0 0 0 1 11 (65639255542826) true).map Grid.toRows)
private def box22008_13_gram41_right : Option (Grid 12) := box22008_13_gram41_rightRows.map Grid.ofRows
private theorem box22008_13_gram41_right_eq : splitChild? row22008Orientation.signs box22008_13_gram41_run0 0 0 1 11 (65639255542826) true = box22008_13_gram41_right := by decide +kernel

private def box22008_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram41_left.bind (run row22008Orientation.signs 5 0xb4a1a690a1b8a1b3a0b3))).map Grid.toRows)
private def box22008_13_gram42_run0 : Option (Grid 12) := box22008_13_gram42_run0Rows.map Grid.ofRows
private theorem box22008_13_gram42_run0_eq : (box22008_13_gram41_left.bind (run row22008Orientation.signs 5 0xb4a1a690a1b8a1b3a0b3)) = box22008_13_gram42_run0 := by decide +kernel

private theorem box22008_13_gram42_run : box22008_13_gram41_left.bind (run row22008Orientation.signs 5 0xb4a1a690a1b8a1b3a0b3) = box22008_13_gram42_run0 :=
  box22008_13_gram42_run0_eq

private def box22008_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram42_run0 0 0 3 11 (-129809676468671) false).map Grid.toRows)
private def box22008_13_gram42_left : Option (Grid 12) := box22008_13_gram42_leftRows.map Grid.ofRows
private theorem box22008_13_gram42_left_eq : splitChild? row22008Orientation.signs box22008_13_gram42_run0 0 0 3 11 (-129809676468671) false = box22008_13_gram42_left := by decide +kernel

private def box22008_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram42_run0 0 0 3 11 (-129809676468671) true).map Grid.toRows)
private def box22008_13_gram42_right : Option (Grid 12) := box22008_13_gram42_rightRows.map Grid.ofRows
private theorem box22008_13_gram42_right_eq : splitChild? row22008Orientation.signs box22008_13_gram42_run0 0 0 3 11 (-129809676468671) true = box22008_13_gram42_right := by decide +kernel

private def box22008_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram42_left.bind (run row22008Orientation.signs 32 0x7621619021307120321071b6219691a461a4a19492a3b690a690619094609160213071203210a1b8219661a4a064a2b3a0b392a390a381939183a253a5b140b1b4a1b251a69021303210a9b8a3b8a1b898b3a1b391b381b3a0b370b3b083215353b1b031))).map Grid.toRows)
private def box22008_13_gram43_run0 : Option (Grid 12) := box22008_13_gram43_run0Rows.map Grid.ofRows
private theorem box22008_13_gram43_run0_eq : (box22008_13_gram42_left.bind (run row22008Orientation.signs 32 0x7621619021307120321071b6219691a461a4a19492a3b690a690619094609160213071203210a1b8219661a4a064a2b3a0b392a390a381939183a253a5b140b1b4a1b251a69021303210a9b8a3b8a1b898b3a1b391b381b3a0b370b3b083215353b1b031)) = box22008_13_gram43_run0 := by decide +kernel

private def box22008_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram43_run0.bind (run row22008Orientation.signs 18 0x7621619021307120321071b6219691a461a4a19492a3b690a69061909460916021307120))).map Grid.toRows)
private def box22008_13_gram43_run32 : Option (Grid 12) := box22008_13_gram43_run32Rows.map Grid.ofRows
private theorem box22008_13_gram43_run32_eq : (box22008_13_gram43_run0.bind (run row22008Orientation.signs 18 0x7621619021307120321071b6219691a461a4a19492a3b690a69061909460916021307120)) = box22008_13_gram43_run32 := by decide +kernel

private theorem box22008_13_gram43_run : box22008_13_gram42_left.bind (run row22008Orientation.signs 50 0x7621619021307120321071b6219691a461a4a19492a3b690a690619094609160213071203210a1b8219661a4a064a2b3a0b392a390a381939183a253a5b140b1b4a1b251a69021303210a9b8a3b8a1b898b3a1b391b381b3a0b370b3b083215353b1b031) = box22008_13_gram43_run32 :=
  run_from_eq row22008Orientation.signs 32 18 0x7621619021307120321071b6219691a461a4a19492a3b690a690619094609160213071203210a1b8219661a4a064a2b3a0b392a390a381939183a253a5b140b1b4a1b251a69021303210a9b8a3b8a1b898b3a1b391b381b3a0b370b3b083215353b1b031 box22008_13_gram43_run0_eq (box22008_13_gram43_run32_eq)

def box22008_13_gram43 : Tree 12 := .close 50 0x7621619021307120321071b6219691a461a4a19492a3b690a690619094609160213071203210a1b8219661a4a064a2b3a0b392a390a381939183a253a5b140b1b4a1b251a69021303210a9b8a3b8a1b898b3a1b391b381b3a0b370b3b083215353b1b031
private theorem box22008_13_gram43_checked : box22008_13_gram43.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram43_run (by decide +kernel)

private def box22008_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram42_right.bind (run row22008Orientation.signs 15 0xa64161b0b690a690a9b861a4a094a9b398b3a1b3a0b390a3a0b140b1b031))).map Grid.toRows)
private def box22008_13_gram44_run0 : Option (Grid 12) := box22008_13_gram44_run0Rows.map Grid.ofRows
private theorem box22008_13_gram44_run0_eq : (box22008_13_gram42_right.bind (run row22008Orientation.signs 15 0xa64161b0b690a690a9b861a4a094a9b398b3a1b3a0b390a3a0b140b1b031)) = box22008_13_gram44_run0 := by decide +kernel

private theorem box22008_13_gram44_run : box22008_13_gram42_right.bind (run row22008Orientation.signs 15 0xa64161b0b690a690a9b861a4a094a9b398b3a1b3a0b390a3a0b140b1b031) = box22008_13_gram44_run0 :=
  box22008_13_gram44_run0_eq

def box22008_13_gram44 : Tree 12 := .close 15 0xa64161b0b690a690a9b861a4a094a9b398b3a1b3a0b390a3a0b140b1b031
private theorem box22008_13_gram44_checked : box22008_13_gram44.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram44_run (by decide +kernel)

def box22008_13_gram42 : Tree 12 := .split 5 0xb4a1a690a1b8a1b3a0b3 3 11 (-129809676468671) box22008_13_gram43 box22008_13_gram44
private theorem box22008_13_gram42_checked : box22008_13_gram42.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram42_run box22008_13_gram42_left_eq box22008_13_gram42_right_eq box22008_13_gram43_checked box22008_13_gram44_checked

private def box22008_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram41_right.bind (run row22008Orientation.signs 32 0x926494a392a342a3a253a24343a2a5b1a2b14321946021303210219661a4a194a16492a3a253a243a5b1b2514031432194a0a69061909460916021303210219661a4a094a164a2b392a3a25343a2a5b1b25140314321a690946091602130321043b8219661a4a094a164a2b392a3a25343a2a5b140b1b4a1a690b490946021303210219661a4a094a164a2b392a3a253b2514051a690946021303210219661a4a094a2b392a3a253a5b154b140b1b4a1b251a690946021303210219661a4a094a164a2b392a3a253a5b14091b251a6906190946021303210a1b8a2b38193908321534091b251503121303210a1b391b3a0b380b3215353b150b1b031))).map Grid.toRows)
private def box22008_13_gram45_run0 : Option (Grid 12) := box22008_13_gram45_run0Rows.map Grid.ofRows
private theorem box22008_13_gram45_run0_eq : (box22008_13_gram41_right.bind (run row22008Orientation.signs 32 0x926494a392a342a3a253a24343a2a5b1a2b14321946021303210219661a4a194a16492a3a253a243a5b1b2514031432194a0a69061909460916021303210219661a4a094a164a2b392a3a25343a2a5b1b25140314321a690946091602130321043b8219661a4a094a164a2b392a3a25343a2a5b140b1b4a1a690b490946021303210219661a4a094a164a2b392a3a253b2514051a690946021303210219661a4a094a2b392a3a253a5b154b140b1b4a1b251a690946021303210219661a4a094a164a2b392a3a253a5b14091b251a6906190946021303210a1b8a2b38193908321534091b251503121303210a1b391b3a0b380b3215353b150b1b031)) = box22008_13_gram45_run0 := by decide +kernel

private def box22008_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram45_run0.bind (run row22008Orientation.signs 32 0x926494a392a342a3a253a24343a2a5b1a2b14321946021303210219661a4a194a16492a3a253a243a5b1b2514031432194a0a69061909460916021303210219661a4a094a164a2b392a3a25343a2a5b1b25140314321a690946091602130321043b8219661a4a094a164a2b392a3a25343a2a5b140b1b4a1a690b490946021303210219661a4a094a164a2b392a3a253b2514051a690946021303210219661a4a094a2b392a3a253a5b154b140b1b4a1b251a6909460213032102196))).map Grid.toRows)
private def box22008_13_gram45_run32 : Option (Grid 12) := box22008_13_gram45_run32Rows.map Grid.ofRows
private theorem box22008_13_gram45_run32_eq : (box22008_13_gram45_run0.bind (run row22008Orientation.signs 32 0x926494a392a342a3a253a24343a2a5b1a2b14321946021303210219661a4a194a16492a3a253a243a5b1b2514031432194a0a69061909460916021303210219661a4a094a164a2b392a3a25343a2a5b1b25140314321a690946091602130321043b8219661a4a094a164a2b392a3a25343a2a5b140b1b4a1a690b490946021303210219661a4a094a164a2b392a3a253b2514051a690946021303210219661a4a094a2b392a3a253a5b154b140b1b4a1b251a6909460213032102196)) = box22008_13_gram45_run32 := by decide +kernel

private def box22008_13_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram45_run32.bind (run row22008Orientation.signs 32 0x926494a392a342a3a253a24343a2a5b1a2b14321946021303210219661a4a194a16492a3a253a243a5b1b2514031432194a0a69061909460916021303210219661a4a094a164a2b392a3a25343a2a5b1b25140314321a690946091602130321043b8219661a4a094a164a2b392a3a25343a2a5b140b1b4a1a690b490))).map Grid.toRows)
private def box22008_13_gram45_run64 : Option (Grid 12) := box22008_13_gram45_run64Rows.map Grid.ofRows
private theorem box22008_13_gram45_run64_eq : (box22008_13_gram45_run32.bind (run row22008Orientation.signs 32 0x926494a392a342a3a253a24343a2a5b1a2b14321946021303210219661a4a194a16492a3a253a243a5b1b2514031432194a0a69061909460916021303210219661a4a094a164a2b392a3a25343a2a5b1b25140314321a690946091602130321043b8219661a4a094a164a2b392a3a25343a2a5b140b1b4a1a690b490)) = box22008_13_gram45_run64 := by decide +kernel

private def box22008_13_gram45_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram45_run64.bind (run row22008Orientation.signs 30 0x926494a392a342a3a253a24343a2a5b1a2b14321946021303210219661a4a194a16492a3a253a243a5b1b2514031432194a0a6906190946091602130))).map Grid.toRows)
private def box22008_13_gram45_run96 : Option (Grid 12) := box22008_13_gram45_run96Rows.map Grid.ofRows
private theorem box22008_13_gram45_run96_eq : (box22008_13_gram45_run64.bind (run row22008Orientation.signs 30 0x926494a392a342a3a253a24343a2a5b1a2b14321946021303210219661a4a194a16492a3a253a243a5b1b2514031432194a0a6906190946091602130)) = box22008_13_gram45_run96 := by decide +kernel

private theorem box22008_13_gram45_run : box22008_13_gram41_right.bind (run row22008Orientation.signs 126 0x926494a392a342a3a253a24343a2a5b1a2b14321946021303210219661a4a194a16492a3a253a243a5b1b2514031432194a0a69061909460916021303210219661a4a094a164a2b392a3a25343a2a5b1b25140314321a690946091602130321043b8219661a4a094a164a2b392a3a25343a2a5b140b1b4a1a690b490946021303210219661a4a094a164a2b392a3a253b2514051a690946021303210219661a4a094a2b392a3a253a5b154b140b1b4a1b251a690946021303210219661a4a094a164a2b392a3a253a5b14091b251a6906190946021303210a1b8a2b38193908321534091b251503121303210a1b391b3a0b380b3215353b150b1b031) = box22008_13_gram45_run96 :=
  run_from_eq row22008Orientation.signs 32 94 0x926494a392a342a3a253a24343a2a5b1a2b14321946021303210219661a4a194a16492a3a253a243a5b1b2514031432194a0a69061909460916021303210219661a4a094a164a2b392a3a25343a2a5b1b25140314321a690946091602130321043b8219661a4a094a164a2b392a3a25343a2a5b140b1b4a1a690b490946021303210219661a4a094a164a2b392a3a253b2514051a690946021303210219661a4a094a2b392a3a253a5b154b140b1b4a1b251a690946021303210219661a4a094a164a2b392a3a253a5b14091b251a6906190946021303210a1b8a2b38193908321534091b251503121303210a1b391b3a0b380b3215353b150b1b031 box22008_13_gram45_run0_eq (run_from_eq row22008Orientation.signs 32 62 0x926494a392a342a3a253a24343a2a5b1a2b14321946021303210219661a4a194a16492a3a253a243a5b1b2514031432194a0a69061909460916021303210219661a4a094a164a2b392a3a25343a2a5b1b25140314321a690946091602130321043b8219661a4a094a164a2b392a3a25343a2a5b140b1b4a1a690b490946021303210219661a4a094a164a2b392a3a253b2514051a690946021303210219661a4a094a2b392a3a253a5b154b140b1b4a1b251a6909460213032102196 box22008_13_gram45_run32_eq (run_from_eq row22008Orientation.signs 32 30 0x926494a392a342a3a253a24343a2a5b1a2b14321946021303210219661a4a194a16492a3a253a243a5b1b2514031432194a0a69061909460916021303210219661a4a094a164a2b392a3a25343a2a5b1b25140314321a690946091602130321043b8219661a4a094a164a2b392a3a25343a2a5b140b1b4a1a690b490 box22008_13_gram45_run64_eq (box22008_13_gram45_run96_eq)))

def box22008_13_gram45 : Tree 12 := .close 126 0x926494a392a342a3a253a24343a2a5b1a2b14321946021303210219661a4a194a16492a3a253a243a5b1b2514031432194a0a69061909460916021303210219661a4a094a164a2b392a3a25343a2a5b1b25140314321a690946091602130321043b8219661a4a094a164a2b392a3a25343a2a5b140b1b4a1a690b490946021303210219661a4a094a164a2b392a3a253b2514051a690946021303210219661a4a094a2b392a3a253a5b154b140b1b4a1b251a690946021303210219661a4a094a164a2b392a3a253a5b14091b251a6906190946021303210a1b8a2b38193908321534091b251503121303210a1b391b3a0b380b3215353b150b1b031
private theorem box22008_13_gram45_checked : box22008_13_gram45.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram45_run (by decide +kernel)

def box22008_13_gram41 : Tree 12 := .split 14 0x94609183b083a0839083a273a9b8a3b898b3a7b380b3b08380b1b031 1 11 (65639255542826) box22008_13_gram42 box22008_13_gram45
private theorem box22008_13_gram41_checked : box22008_13_gram41.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram41_run box22008_13_gram41_left_eq box22008_13_gram41_right_eq box22008_13_gram42_checked box22008_13_gram45_checked

private def box22008_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram40_right.bind (run row22008Orientation.signs 24 0xa194a16491b391b061b094a0b690a69094609083a0b140b1b4a1b031a098a1b380b3b0838091a9b8a1b898b391b381b3))).map Grid.toRows)
private def box22008_13_gram46_run0 : Option (Grid 12) := box22008_13_gram46_run0Rows.map Grid.ofRows
private theorem box22008_13_gram46_run0_eq : (box22008_13_gram40_right.bind (run row22008Orientation.signs 24 0xa194a16491b391b061b094a0b690a69094609083a0b140b1b4a1b031a098a1b380b3b0838091a9b8a1b898b391b381b3)) = box22008_13_gram46_run0 := by decide +kernel

private theorem box22008_13_gram46_run : box22008_13_gram40_right.bind (run row22008Orientation.signs 24 0xa194a16491b391b061b094a0b690a69094609083a0b140b1b4a1b031a098a1b380b3b0838091a9b8a1b898b391b381b3) = box22008_13_gram46_run0 :=
  box22008_13_gram46_run0_eq

def box22008_13_gram46 : Tree 12 := .close 24 0xa194a16491b391b061b094a0b690a69094609083a0b140b1b4a1b031a098a1b380b3b0838091a9b8a1b898b391b381b3
private theorem box22008_13_gram46_checked : box22008_13_gram46.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram46_run (by decide +kernel)

def box22008_13_gram40 : Tree 12 := .split 4 0xb083809191b3b051 3 11 (-125774933677544) box22008_13_gram41 box22008_13_gram46
private theorem box22008_13_gram40_checked : box22008_13_gram40.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram40_run box22008_13_gram40_left_eq box22008_13_gram40_right_eq box22008_13_gram41_checked box22008_13_gram46_checked

def box22008_13_gram36 : Tree 12 := .split 3 0xa3b898b3b083 1 11 (60530272172937) box22008_13_gram37 box22008_13_gram40
private theorem box22008_13_gram36_checked : box22008_13_gram36.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram36_run box22008_13_gram36_left_eq box22008_13_gram36_right_eq box22008_13_gram37_checked box22008_13_gram40_checked

private def box22008_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram35_right.bind (run row22008Orientation.signs 32 0xa094a06440b1b4a094a09460a04343b140b1b4a0a690b490946090a3a04343b140b14391b4a094a0a0b140b1b4a09460a19340b1b4a091b340b191b0b4a0a0b39083a0b1b4a1a1b380b3a08380b1b031a9b8a3b8a1b898b381b3b083))).map Grid.toRows)
private def box22008_13_gram47_run0 : Option (Grid 12) := box22008_13_gram47_run0Rows.map Grid.ofRows
private theorem box22008_13_gram47_run0_eq : (box22008_13_gram35_right.bind (run row22008Orientation.signs 32 0xa094a06440b1b4a094a09460a04343b140b1b4a0a690b490946090a3a04343b140b14391b4a094a0a0b140b1b4a09460a19340b1b4a091b340b191b0b4a0a0b39083a0b1b4a1a1b380b3a08380b1b031a9b8a3b8a1b898b381b3b083)) = box22008_13_gram47_run0 := by decide +kernel

private def box22008_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram47_run0.bind (run row22008Orientation.signs 14 0xa094a06440b1b4a094a09460a04343b140b1b4a0a690b490946090a3))).map Grid.toRows)
private def box22008_13_gram47_run32 : Option (Grid 12) := box22008_13_gram47_run32Rows.map Grid.ofRows
private theorem box22008_13_gram47_run32_eq : (box22008_13_gram47_run0.bind (run row22008Orientation.signs 14 0xa094a06440b1b4a094a09460a04343b140b1b4a0a690b490946090a3)) = box22008_13_gram47_run32 := by decide +kernel

private theorem box22008_13_gram47_run : box22008_13_gram35_right.bind (run row22008Orientation.signs 46 0xa094a06440b1b4a094a09460a04343b140b1b4a0a690b490946090a3a04343b140b14391b4a094a0a0b140b1b4a09460a19340b1b4a091b340b191b0b4a0a0b39083a0b1b4a1a1b380b3a08380b1b031a9b8a3b8a1b898b381b3b083) = box22008_13_gram47_run32 :=
  run_from_eq row22008Orientation.signs 32 14 0xa094a06440b1b4a094a09460a04343b140b1b4a0a690b490946090a3a04343b140b14391b4a094a0a0b140b1b4a09460a19340b1b4a091b340b191b0b4a0a0b39083a0b1b4a1a1b380b3a08380b1b031a9b8a3b8a1b898b381b3b083 box22008_13_gram47_run0_eq (box22008_13_gram47_run32_eq)

def box22008_13_gram47 : Tree 12 := .close 46 0xa094a06440b1b4a094a09460a04343b140b1b4a0a690b490946090a3a04343b140b14391b4a094a0a0b140b1b4a09460a19340b1b4a091b340b191b0b4a0a0b39083a0b1b4a1a1b380b3a08380b1b031a9b8a3b8a1b898b381b3b083
private theorem box22008_13_gram47_checked : box22008_13_gram47.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram47_run (by decide +kernel)

def box22008_13_gram35 : Tree 12 := .split 1 0xb051 3 11 (-117705448095290) box22008_13_gram36 box22008_13_gram47
private theorem box22008_13_gram35_checked : box22008_13_gram35.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram35_run box22008_13_gram35_left_eq box22008_13_gram35_right_eq box22008_13_gram36_checked box22008_13_gram47_checked

def box22008_13_gram29 : Tree 12 := .split 0 0x0 1 11 (50312305433159) box22008_13_gram30 box22008_13_gram35
private theorem box22008_13_gram29_checked : box22008_13_gram29.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram29_run box22008_13_gram29_left_eq box22008_13_gram29_right_eq box22008_13_gram30_checked box22008_13_gram35_checked

private def box22008_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram28_right.bind (run row22008Orientation.signs 2 0x908698b3))).map Grid.toRows)
private def box22008_13_gram48_run0 : Option (Grid 12) := box22008_13_gram48_run0Rows.map Grid.ofRows
private theorem box22008_13_gram48_run0_eq : (box22008_13_gram28_right.bind (run row22008Orientation.signs 2 0x908698b3)) = box22008_13_gram48_run0 := by decide +kernel

private theorem box22008_13_gram48_run : box22008_13_gram28_right.bind (run row22008Orientation.signs 2 0x908698b3) = box22008_13_gram48_run0 :=
  box22008_13_gram48_run0_eq

def box22008_13_gram48 : Tree 12 := .close 2 0x908698b3
private theorem box22008_13_gram48_checked : box22008_13_gram48.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram48_run (by decide +kernel)

def box22008_13_gram28 : Tree 12 := .split 0 0x0 3 11 (-101566476930783) box22008_13_gram29 box22008_13_gram48
theorem box22008_13_gram28_checked : box22008_13_gram28.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram28_run box22008_13_gram28_left_eq box22008_13_gram28_right_eq box22008_13_gram29_checked box22008_13_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
