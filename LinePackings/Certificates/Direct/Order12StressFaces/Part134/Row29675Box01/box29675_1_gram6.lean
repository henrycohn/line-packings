module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box01.Bounds

/-! # Gram checks for row 29675 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29675_1_gram6_run : box29675_1_gram0_right.bind (run row29675Orientation.signs 0 0x0) = box29675_1_gram0_right :=
  run_from_zero row29675Orientation.signs 0 box29675_1_gram0_right

private def box29675_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram0_right 0 0 0 8 (112005162850217) false).map Grid.toRows)
private def box29675_1_gram6_left : Option (Grid 12) := box29675_1_gram6_leftRows.map Grid.ofRows
private theorem box29675_1_gram6_left_eq : splitChild? row29675Orientation.signs box29675_1_gram0_right 0 0 0 8 (112005162850217) false = box29675_1_gram6_left := by decide +kernel

private def box29675_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram0_right 0 0 0 8 (112005162850217) true).map Grid.toRows)
private def box29675_1_gram6_right : Option (Grid 12) := box29675_1_gram6_rightRows.map Grid.ofRows
private theorem box29675_1_gram6_right_eq : splitChild? row29675Orientation.signs box29675_1_gram0_right 0 0 0 8 (112005162850217) true = box29675_1_gram6_right := by decide +kernel

private def box29675_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram6_left.bind (run row29675Orientation.signs 8 0xa586b062a840a8746082807287408720))).map Grid.toRows)
private def box29675_1_gram7_run0 : Option (Grid 12) := box29675_1_gram7_run0Rows.map Grid.ofRows
private theorem box29675_1_gram7_run0_eq : (box29675_1_gram6_left.bind (run row29675Orientation.signs 8 0xa586b062a840a8746082807287408720)) = box29675_1_gram7_run0 := by decide +kernel

private theorem box29675_1_gram7_run : box29675_1_gram6_left.bind (run row29675Orientation.signs 8 0xa586b062a840a8746082807287408720) = box29675_1_gram7_run0 :=
  box29675_1_gram7_run0_eq

private def box29675_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram7_run0 0 0 1 8 (-62142239410325) false).map Grid.toRows)
private def box29675_1_gram7_left : Option (Grid 12) := box29675_1_gram7_leftRows.map Grid.ofRows
private theorem box29675_1_gram7_left_eq : splitChild? row29675Orientation.signs box29675_1_gram7_run0 0 0 1 8 (-62142239410325) false = box29675_1_gram7_left := by decide +kernel

private def box29675_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram7_run0 0 0 1 8 (-62142239410325) true).map Grid.toRows)
private def box29675_1_gram7_right : Option (Grid 12) := box29675_1_gram7_rightRows.map Grid.ofRows
private theorem box29675_1_gram7_right_eq : splitChild? row29675Orientation.signs box29675_1_gram7_run0 0 0 1 8 (-62142239410325) true = box29675_1_gram7_right := by decide +kernel

private def box29675_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram7_left.bind (run row29675Orientation.signs 2 0xb8919281))).map Grid.toRows)
private def box29675_1_gram8_run0 : Option (Grid 12) := box29675_1_gram8_run0Rows.map Grid.ofRows
private theorem box29675_1_gram8_run0_eq : (box29675_1_gram7_left.bind (run row29675Orientation.signs 2 0xb8919281)) = box29675_1_gram8_run0 := by decide +kernel

private theorem box29675_1_gram8_run : box29675_1_gram7_left.bind (run row29675Orientation.signs 2 0xb8919281) = box29675_1_gram8_run0 :=
  box29675_1_gram8_run0_eq

private def box29675_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram8_run0 0 0 0 8 (76086979949846) false).map Grid.toRows)
private def box29675_1_gram8_left : Option (Grid 12) := box29675_1_gram8_leftRows.map Grid.ofRows
private theorem box29675_1_gram8_left_eq : splitChild? row29675Orientation.signs box29675_1_gram8_run0 0 0 0 8 (76086979949846) false = box29675_1_gram8_left := by decide +kernel

private def box29675_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram8_run0 0 0 0 8 (76086979949846) true).map Grid.toRows)
private def box29675_1_gram8_right : Option (Grid 12) := box29675_1_gram8_rightRows.map Grid.ofRows
private theorem box29675_1_gram8_right_eq : splitChild? row29675Orientation.signs box29675_1_gram8_run0 0 0 0 8 (76086979949846) true = box29675_1_gram8_right := by decide +kernel

private def box29675_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram8_left.bind (run row29675Orientation.signs 6 0x871071848174718087408720))).map Grid.toRows)
private def box29675_1_gram9_run0 : Option (Grid 12) := box29675_1_gram9_run0Rows.map Grid.ofRows
private theorem box29675_1_gram9_run0_eq : (box29675_1_gram8_left.bind (run row29675Orientation.signs 6 0x871071848174718087408720)) = box29675_1_gram9_run0 := by decide +kernel

private theorem box29675_1_gram9_run : box29675_1_gram8_left.bind (run row29675Orientation.signs 6 0x871071848174718087408720) = box29675_1_gram9_run0 :=
  box29675_1_gram9_run0_eq

def box29675_1_gram9 : Tree 12 := .close 6 0x871071848174718087408720
private theorem box29675_1_gram9_checked : box29675_1_gram9.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box29675_1_gram9_run (by decide +kernel)

private def box29675_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram8_right.bind (run row29675Orientation.signs 6 0x768097408720978270828720))).map Grid.toRows)
private def box29675_1_gram10_run0 : Option (Grid 12) := box29675_1_gram10_run0Rows.map Grid.ofRows
private theorem box29675_1_gram10_run0_eq : (box29675_1_gram8_right.bind (run row29675Orientation.signs 6 0x768097408720978270828720)) = box29675_1_gram10_run0 := by decide +kernel

private theorem box29675_1_gram10_run : box29675_1_gram8_right.bind (run row29675Orientation.signs 6 0x768097408720978270828720) = box29675_1_gram10_run0 :=
  box29675_1_gram10_run0_eq

private def box29675_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram10_run0 0 0 1 8 (-85872992000668) false).map Grid.toRows)
private def box29675_1_gram10_left : Option (Grid 12) := box29675_1_gram10_leftRows.map Grid.ofRows
private theorem box29675_1_gram10_left_eq : splitChild? row29675Orientation.signs box29675_1_gram10_run0 0 0 1 8 (-85872992000668) false = box29675_1_gram10_left := by decide +kernel

private def box29675_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram10_run0 0 0 1 8 (-85872992000668) true).map Grid.toRows)
private def box29675_1_gram10_right : Option (Grid 12) := box29675_1_gram10_rightRows.map Grid.ofRows
private theorem box29675_1_gram10_right_eq : splitChild? row29675Orientation.signs box29675_1_gram10_run0 0 0 1 8 (-85872992000668) true = box29675_1_gram10_right := by decide +kernel

private def box29675_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram10_left.bind (run row29675Orientation.signs 11 0xb7a6ba40b09495819541b485b18575847184b8915481))).map Grid.toRows)
private def box29675_1_gram11_run0 : Option (Grid 12) := box29675_1_gram11_run0Rows.map Grid.ofRows
private theorem box29675_1_gram11_run0_eq : (box29675_1_gram10_left.bind (run row29675Orientation.signs 11 0xb7a6ba40b09495819541b485b18575847184b8915481)) = box29675_1_gram11_run0 := by decide +kernel

private theorem box29675_1_gram11_run : box29675_1_gram10_left.bind (run row29675Orientation.signs 11 0xb7a6ba40b09495819541b485b18575847184b8915481) = box29675_1_gram11_run0 :=
  box29675_1_gram11_run0_eq

private def box29675_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram11_run0 0 0 0 8 (94046071400031) false).map Grid.toRows)
private def box29675_1_gram11_left : Option (Grid 12) := box29675_1_gram11_leftRows.map Grid.ofRows
private theorem box29675_1_gram11_left_eq : splitChild? row29675Orientation.signs box29675_1_gram11_run0 0 0 0 8 (94046071400031) false = box29675_1_gram11_left := by decide +kernel

private def box29675_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram11_run0 0 0 0 8 (94046071400031) true).map Grid.toRows)
private def box29675_1_gram11_right : Option (Grid 12) := box29675_1_gram11_rightRows.map Grid.ofRows
private theorem box29675_1_gram11_right_eq : splitChild? row29675Orientation.signs box29675_1_gram11_run0 0 0 0 8 (94046071400031) true = box29675_1_gram11_right := by decide +kernel

private def box29675_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram11_left.bind (run row29675Orientation.signs 32 0xb19797b5b1857584718497a37352b791b7819781b87175a0a54087207310a5b6b7a6b1857584718497a370826572b87150217680738032802180874087208310))).map Grid.toRows)
private def box29675_1_gram12_run0 : Option (Grid 12) := box29675_1_gram12_run0Rows.map Grid.ofRows
private theorem box29675_1_gram12_run0_eq : (box29675_1_gram11_left.bind (run row29675Orientation.signs 32 0xb19797b5b1857584718497a37352b791b7819781b87175a0a54087207310a5b6b7a6b1857584718497a370826572b87150217680738032802180874087208310)) = box29675_1_gram12_run0 := by decide +kernel

private theorem box29675_1_gram12_run : box29675_1_gram11_left.bind (run row29675Orientation.signs 32 0xb19797b5b1857584718497a37352b791b7819781b87175a0a54087207310a5b6b7a6b1857584718497a370826572b87150217680738032802180874087208310) = box29675_1_gram12_run0 :=
  box29675_1_gram12_run0_eq

def box29675_1_gram12 : Tree 12 := .close 32 0xb19797b5b1857584718497a37352b791b7819781b87175a0a54087207310a5b6b7a6b1857584718497a370826572b87150217680738032802180874087208310
private theorem box29675_1_gram12_checked : box29675_1_gram12.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box29675_1_gram12_run (by decide +kernel)

private def box29675_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram11_right.bind (run row29675Orientation.signs 6 0x8720b7a67082768032808720))).map Grid.toRows)
private def box29675_1_gram13_run0 : Option (Grid 12) := box29675_1_gram13_run0Rows.map Grid.ofRows
private theorem box29675_1_gram13_run0_eq : (box29675_1_gram11_right.bind (run row29675Orientation.signs 6 0x8720b7a67082768032808720)) = box29675_1_gram13_run0 := by decide +kernel

private theorem box29675_1_gram13_run : box29675_1_gram11_right.bind (run row29675Orientation.signs 6 0x8720b7a67082768032808720) = box29675_1_gram13_run0 :=
  box29675_1_gram13_run0_eq

private def box29675_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram13_run0 0 0 1 8 (-97738368295839) false).map Grid.toRows)
private def box29675_1_gram13_left : Option (Grid 12) := box29675_1_gram13_leftRows.map Grid.ofRows
private theorem box29675_1_gram13_left_eq : splitChild? row29675Orientation.signs box29675_1_gram13_run0 0 0 1 8 (-97738368295839) false = box29675_1_gram13_left := by decide +kernel

private def box29675_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram13_run0 0 0 1 8 (-97738368295839) true).map Grid.toRows)
private def box29675_1_gram13_right : Option (Grid 12) := box29675_1_gram13_rightRows.map Grid.ofRows
private theorem box29675_1_gram13_right_eq : splitChild? row29675Orientation.signs box29675_1_gram13_run0 0 0 1 8 (-97738368295839) true = box29675_1_gram13_right := by decide +kernel

private def box29675_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram13_left.bind (run row29675Orientation.signs 28 0xb0a4b074b052b791b7819781b481b081b871b451a4708740b7a6b185b871504140314350ba40b485b185718497a354814381508173808310))).map Grid.toRows)
private def box29675_1_gram14_run0 : Option (Grid 12) := box29675_1_gram14_run0Rows.map Grid.ofRows
private theorem box29675_1_gram14_run0_eq : (box29675_1_gram13_left.bind (run row29675Orientation.signs 28 0xb0a4b074b052b791b7819781b481b081b871b451a4708740b7a6b185b871504140314350ba40b485b185718497a354814381508173808310)) = box29675_1_gram14_run0 := by decide +kernel

private theorem box29675_1_gram14_run : box29675_1_gram13_left.bind (run row29675Orientation.signs 28 0xb0a4b074b052b791b7819781b481b081b871b451a4708740b7a6b185b871504140314350ba40b485b185718497a354814381508173808310) = box29675_1_gram14_run0 :=
  box29675_1_gram14_run0_eq

def box29675_1_gram14 : Tree 12 := .close 28 0xb0a4b074b052b791b7819781b481b081b871b451a4708740b7a6b185b871504140314350ba40b485b185718497a354814381508173808310
private theorem box29675_1_gram14_checked : box29675_1_gram14.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box29675_1_gram14_run (by decide +kernel)

private def box29675_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram13_right.bind (run row29675Orientation.signs 32 0x70b4b0a4b794b094907497b1b791b7819781b485b185718487b1b891b871b7a6b185b871ba40b7a6b485b185b094b871ba40b7a6b485b185b09497a37352b871534173504350ba407540b4857584718454815081))).map Grid.toRows)
private def box29675_1_gram15_run0 : Option (Grid 12) := box29675_1_gram15_run0Rows.map Grid.ofRows
private theorem box29675_1_gram15_run0_eq : (box29675_1_gram13_right.bind (run row29675Orientation.signs 32 0x70b4b0a4b794b094907497b1b791b7819781b485b185718487b1b891b871b7a6b185b871ba40b7a6b485b185b094b871ba40b7a6b485b185b09497a37352b871534173504350ba407540b4857584718454815081)) = box29675_1_gram15_run0 := by decide +kernel

private def box29675_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram15_run0.bind (run row29675Orientation.signs 10 0x70b4b0a4b794b094907497b1b791b7819781b485))).map Grid.toRows)
private def box29675_1_gram15_run32 : Option (Grid 12) := box29675_1_gram15_run32Rows.map Grid.ofRows
private theorem box29675_1_gram15_run32_eq : (box29675_1_gram15_run0.bind (run row29675Orientation.signs 10 0x70b4b0a4b794b094907497b1b791b7819781b485)) = box29675_1_gram15_run32 := by decide +kernel

private theorem box29675_1_gram15_run : box29675_1_gram13_right.bind (run row29675Orientation.signs 42 0x70b4b0a4b794b094907497b1b791b7819781b485b185718487b1b891b871b7a6b185b871ba40b7a6b485b185b094b871ba40b7a6b485b185b09497a37352b871534173504350ba407540b4857584718454815081) = box29675_1_gram15_run32 :=
  run_from_eq row29675Orientation.signs 32 10 0x70b4b0a4b794b094907497b1b791b7819781b485b185718487b1b891b871b7a6b185b871ba40b7a6b485b185b094b871ba40b7a6b485b185b09497a37352b871534173504350ba407540b4857584718454815081 box29675_1_gram15_run0_eq (box29675_1_gram15_run32_eq)

def box29675_1_gram15 : Tree 12 := .close 42 0x70b4b0a4b794b094907497b1b791b7819781b485b185718487b1b891b871b7a6b185b871ba40b7a6b485b185b094b871ba40b7a6b485b185b09497a37352b871534173504350ba407540b4857584718454815081
private theorem box29675_1_gram15_checked : box29675_1_gram15.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box29675_1_gram15_run (by decide +kernel)

def box29675_1_gram13 : Tree 12 := .split 6 0x8720b7a67082768032808720 1 8 (-97738368295839) box29675_1_gram14 box29675_1_gram15
private theorem box29675_1_gram13_checked : box29675_1_gram13.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box29675_1_gram13_run box29675_1_gram13_left_eq box29675_1_gram13_right_eq box29675_1_gram14_checked box29675_1_gram15_checked

def box29675_1_gram11 : Tree 12 := .split 11 0xb7a6ba40b09495819541b485b18575847184b8915481 0 8 (94046071400031) box29675_1_gram12 box29675_1_gram13
private theorem box29675_1_gram11_checked : box29675_1_gram11.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box29675_1_gram11_run box29675_1_gram11_left_eq box29675_1_gram11_right_eq box29675_1_gram12_checked box29675_1_gram13_checked

private def box29675_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram10_right.bind (run row29675Orientation.signs 2 0xb4855481))).map Grid.toRows)
private def box29675_1_gram16_run0 : Option (Grid 12) := box29675_1_gram16_run0Rows.map Grid.ofRows
private theorem box29675_1_gram16_run0_eq : (box29675_1_gram10_right.bind (run row29675Orientation.signs 2 0xb4855481)) = box29675_1_gram16_run0 := by decide +kernel

private theorem box29675_1_gram16_run : box29675_1_gram10_right.bind (run row29675Orientation.signs 2 0xb4855481) = box29675_1_gram16_run0 :=
  box29675_1_gram16_run0_eq

private def box29675_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram16_run0 0 0 0 8 (94046071400031) false).map Grid.toRows)
private def box29675_1_gram16_left : Option (Grid 12) := box29675_1_gram16_leftRows.map Grid.ofRows
private theorem box29675_1_gram16_left_eq : splitChild? row29675Orientation.signs box29675_1_gram16_run0 0 0 0 8 (94046071400031) false = box29675_1_gram16_left := by decide +kernel

private def box29675_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram16_run0 0 0 0 8 (94046071400031) true).map Grid.toRows)
private def box29675_1_gram16_right : Option (Grid 12) := box29675_1_gram16_rightRows.map Grid.ofRows
private theorem box29675_1_gram16_right_eq : splitChild? row29675Orientation.signs box29675_1_gram16_run0 0 0 0 8 (94046071400031) true = box29675_1_gram16_right := by decide +kernel

private def box29675_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram16_left.bind (run row29675Orientation.signs 8 0xa480a470a840a094a893908340818310))).map Grid.toRows)
private def box29675_1_gram17_run0 : Option (Grid 12) := box29675_1_gram17_run0Rows.map Grid.ofRows
private theorem box29675_1_gram17_run0_eq : (box29675_1_gram16_left.bind (run row29675Orientation.signs 8 0xa480a470a840a094a893908340818310)) = box29675_1_gram17_run0 := by decide +kernel

private theorem box29675_1_gram17_run : box29675_1_gram16_left.bind (run row29675Orientation.signs 8 0xa480a470a840a094a893908340818310) = box29675_1_gram17_run0 :=
  box29675_1_gram17_run0_eq

def box29675_1_gram17 : Tree 12 := .close 8 0xa480a470a840a094a893908340818310
private theorem box29675_1_gram17_checked : box29675_1_gram17.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box29675_1_gram17_run (by decide +kernel)

private def box29675_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram16_right.bind (run row29675Orientation.signs 3 0x87a0a8938310))).map Grid.toRows)
private def box29675_1_gram18_run0 : Option (Grid 12) := box29675_1_gram18_run0Rows.map Grid.ofRows
private theorem box29675_1_gram18_run0_eq : (box29675_1_gram16_right.bind (run row29675Orientation.signs 3 0x87a0a8938310)) = box29675_1_gram18_run0 := by decide +kernel

private theorem box29675_1_gram18_run : box29675_1_gram16_right.bind (run row29675Orientation.signs 3 0x87a0a8938310) = box29675_1_gram18_run0 :=
  box29675_1_gram18_run0_eq

private def box29675_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram18_run0 0 0 1 8 (-74007615705497) false).map Grid.toRows)
private def box29675_1_gram18_left : Option (Grid 12) := box29675_1_gram18_leftRows.map Grid.ofRows
private theorem box29675_1_gram18_left_eq : splitChild? row29675Orientation.signs box29675_1_gram18_run0 0 0 1 8 (-74007615705497) false = box29675_1_gram18_left := by decide +kernel

private def box29675_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram18_run0 0 0 1 8 (-74007615705497) true).map Grid.toRows)
private def box29675_1_gram18_right : Option (Grid 12) := box29675_1_gram18_rightRows.map Grid.ofRows
private theorem box29675_1_gram18_right_eq : splitChild? row29675Orientation.signs box29675_1_gram18_run0 0 0 1 8 (-74007615705497) true = box29675_1_gram18_right := by decide +kernel

private def box29675_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram18_left.bind (run row29675Orientation.signs 30 0xa184a15454a1a891a451a470a5b6a184a174a09365727680a480a470ba40a9408740a540b48590a4b094758471845084a8939083b891548140818310))).map Grid.toRows)
private def box29675_1_gram19_run0 : Option (Grid 12) := box29675_1_gram19_run0Rows.map Grid.ofRows
private theorem box29675_1_gram19_run0_eq : (box29675_1_gram18_left.bind (run row29675Orientation.signs 30 0xa184a15454a1a891a451a470a5b6a184a174a09365727680a480a470ba40a9408740a540b48590a4b094758471845084a8939083b891548140818310)) = box29675_1_gram19_run0 := by decide +kernel

private theorem box29675_1_gram19_run : box29675_1_gram18_left.bind (run row29675Orientation.signs 30 0xa184a15454a1a891a451a470a5b6a184a174a09365727680a480a470ba40a9408740a540b48590a4b094758471845084a8939083b891548140818310) = box29675_1_gram19_run0 :=
  box29675_1_gram19_run0_eq

def box29675_1_gram19 : Tree 12 := .close 30 0xa184a15454a1a891a451a470a5b6a184a174a09365727680a480a470ba40a9408740a540b48590a4b094758471845084a8939083b891548140818310
private theorem box29675_1_gram19_checked : box29675_1_gram19.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box29675_1_gram19_run (by decide +kernel)

private def box29675_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram18_right.bind (run row29675Orientation.signs 7 0xa480a470a094a893908340818310))).map Grid.toRows)
private def box29675_1_gram20_run0 : Option (Grid 12) := box29675_1_gram20_run0Rows.map Grid.ofRows
private theorem box29675_1_gram20_run0_eq : (box29675_1_gram18_right.bind (run row29675Orientation.signs 7 0xa480a470a094a893908340818310)) = box29675_1_gram20_run0 := by decide +kernel

private theorem box29675_1_gram20_run : box29675_1_gram18_right.bind (run row29675Orientation.signs 7 0xa480a470a094a893908340818310) = box29675_1_gram20_run0 :=
  box29675_1_gram20_run0_eq

def box29675_1_gram20 : Tree 12 := .close 7 0xa480a470a094a893908340818310
private theorem box29675_1_gram20_checked : box29675_1_gram20.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box29675_1_gram20_run (by decide +kernel)

def box29675_1_gram18 : Tree 12 := .split 3 0x87a0a8938310 1 8 (-74007615705497) box29675_1_gram19 box29675_1_gram20
private theorem box29675_1_gram18_checked : box29675_1_gram18.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box29675_1_gram18_run box29675_1_gram18_left_eq box29675_1_gram18_right_eq box29675_1_gram19_checked box29675_1_gram20_checked

def box29675_1_gram16 : Tree 12 := .split 2 0xb4855481 0 8 (94046071400031) box29675_1_gram17 box29675_1_gram18
private theorem box29675_1_gram16_checked : box29675_1_gram16.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box29675_1_gram16_run box29675_1_gram16_left_eq box29675_1_gram16_right_eq box29675_1_gram17_checked box29675_1_gram18_checked

def box29675_1_gram10 : Tree 12 := .split 6 0x768097408720978270828720 1 8 (-85872992000668) box29675_1_gram11 box29675_1_gram16
private theorem box29675_1_gram10_checked : box29675_1_gram10.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box29675_1_gram10_run box29675_1_gram10_left_eq box29675_1_gram10_right_eq box29675_1_gram11_checked box29675_1_gram16_checked

def box29675_1_gram8 : Tree 12 := .split 2 0xb8919281 0 8 (76086979949846) box29675_1_gram9 box29675_1_gram10
private theorem box29675_1_gram8_checked : box29675_1_gram8.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box29675_1_gram8_run box29675_1_gram8_left_eq box29675_1_gram8_right_eq box29675_1_gram9_checked box29675_1_gram10_checked

private def box29675_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram7_right.bind (run row29675Orientation.signs 32 0x70b5b075b0947584508494a380939083b79297815481438192815081408187a071802180a470435097408740213087208310b7a6b48590a4718450848154a8938093b8539782548192814081502176803280ba402130872083103210b485b09481548093b853708254818310b48581548093b85354818310))).map Grid.toRows)
private def box29675_1_gram21_run0 : Option (Grid 12) := box29675_1_gram21_run0Rows.map Grid.ofRows
private theorem box29675_1_gram21_run0_eq : (box29675_1_gram7_right.bind (run row29675Orientation.signs 32 0x70b5b075b0947584508494a380939083b79297815481438192815081408187a071802180a470435097408740213087208310b7a6b48590a4718450848154a8938093b8539782548192814081502176803280ba402130872083103210b485b09481548093b853708254818310b48581548093b85354818310)) = box29675_1_gram21_run0 := by decide +kernel

private def box29675_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram21_run0.bind (run row29675Orientation.signs 28 0x70b5b075b0947584508494a380939083b79297815481438192815081408187a071802180a470435097408740213087208310b7a6b48590a4))).map Grid.toRows)
private def box29675_1_gram21_run32 : Option (Grid 12) := box29675_1_gram21_run32Rows.map Grid.ofRows
private theorem box29675_1_gram21_run32_eq : (box29675_1_gram21_run0.bind (run row29675Orientation.signs 28 0x70b5b075b0947584508494a380939083b79297815481438192815081408187a071802180a470435097408740213087208310b7a6b48590a4)) = box29675_1_gram21_run32 := by decide +kernel

private theorem box29675_1_gram21_run : box29675_1_gram7_right.bind (run row29675Orientation.signs 60 0x70b5b075b0947584508494a380939083b79297815481438192815081408187a071802180a470435097408740213087208310b7a6b48590a4718450848154a8938093b8539782548192814081502176803280ba402130872083103210b485b09481548093b853708254818310b48581548093b85354818310) = box29675_1_gram21_run32 :=
  run_from_eq row29675Orientation.signs 32 28 0x70b5b075b0947584508494a380939083b79297815481438192815081408187a071802180a470435097408740213087208310b7a6b48590a4718450848154a8938093b8539782548192814081502176803280ba402130872083103210b485b09481548093b853708254818310b48581548093b85354818310 box29675_1_gram21_run0_eq (box29675_1_gram21_run32_eq)

def box29675_1_gram21 : Tree 12 := .close 60 0x70b5b075b0947584508494a380939083b79297815481438192815081408187a071802180a470435097408740213087208310b7a6b48590a4718450848154a8938093b8539782548192814081502176803280ba402130872083103210b485b09481548093b853708254818310b48581548093b85354818310
private theorem box29675_1_gram21_checked : box29675_1_gram21.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box29675_1_gram21_run (by decide +kernel)

def box29675_1_gram7 : Tree 12 := .split 8 0xa586b062a840a8746082807287408720 1 8 (-62142239410325) box29675_1_gram8 box29675_1_gram21
private theorem box29675_1_gram7_checked : box29675_1_gram7.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box29675_1_gram7_run box29675_1_gram7_left_eq box29675_1_gram7_right_eq box29675_1_gram8_checked box29675_1_gram21_checked

private def box29675_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram6_right.bind (run row29675Orientation.signs 1 0x8740))).map Grid.toRows)
private def box29675_1_gram22_run0 : Option (Grid 12) := box29675_1_gram22_run0Rows.map Grid.ofRows
private theorem box29675_1_gram22_run0_eq : (box29675_1_gram6_right.bind (run row29675Orientation.signs 1 0x8740)) = box29675_1_gram22_run0 := by decide +kernel

private theorem box29675_1_gram22_run : box29675_1_gram6_right.bind (run row29675Orientation.signs 1 0x8740) = box29675_1_gram22_run0 :=
  box29675_1_gram22_run0_eq

private def box29675_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram22_run0 0 0 1 8 (-62142239410325) false).map Grid.toRows)
private def box29675_1_gram22_left : Option (Grid 12) := box29675_1_gram22_leftRows.map Grid.ofRows
private theorem box29675_1_gram22_left_eq : splitChild? row29675Orientation.signs box29675_1_gram22_run0 0 0 1 8 (-62142239410325) false = box29675_1_gram22_left := by decide +kernel

private def box29675_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram22_run0 0 0 1 8 (-62142239410325) true).map Grid.toRows)
private def box29675_1_gram22_right : Option (Grid 12) := box29675_1_gram22_rightRows.map Grid.ofRows
private theorem box29675_1_gram22_right_eq : splitChild? row29675Orientation.signs box29675_1_gram22_run0 0 0 1 8 (-62142239410325) true = box29675_1_gram22_right := by decide +kernel

private def box29675_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram22_left.bind (run row29675Orientation.signs 5 0xa541a1747184b8915481))).map Grid.toRows)
private def box29675_1_gram23_run0 : Option (Grid 12) := box29675_1_gram23_run0Rows.map Grid.ofRows
private theorem box29675_1_gram23_run0_eq : (box29675_1_gram22_left.bind (run row29675Orientation.signs 5 0xa541a1747184b8915481)) = box29675_1_gram23_run0 := by decide +kernel

private theorem box29675_1_gram23_run : box29675_1_gram22_left.bind (run row29675Orientation.signs 5 0xa541a1747184b8915481) = box29675_1_gram23_run0 :=
  box29675_1_gram23_run0_eq

private def box29675_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram23_run0 0 0 0 8 (158265958901298) false).map Grid.toRows)
private def box29675_1_gram23_left : Option (Grid 12) := box29675_1_gram23_leftRows.map Grid.ofRows
private theorem box29675_1_gram23_left_eq : splitChild? row29675Orientation.signs box29675_1_gram23_run0 0 0 0 8 (158265958901298) false = box29675_1_gram23_left := by decide +kernel

private def box29675_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram23_run0 0 0 0 8 (158265958901298) true).map Grid.toRows)
private def box29675_1_gram23_right : Option (Grid 12) := box29675_1_gram23_rightRows.map Grid.ofRows
private theorem box29675_1_gram23_right_eq : splitChild? row29675Orientation.signs box29675_1_gram23_run0 0 0 0 8 (158265958901298) true = box29675_1_gram23_right := by decide +kernel

private theorem box29675_1_gram24_run : box29675_1_gram23_left.bind (run row29675Orientation.signs 0 0x0) = box29675_1_gram23_left :=
  run_from_zero row29675Orientation.signs 0 box29675_1_gram23_left

private def box29675_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram23_left 0 0 1 8 (-85872992000668) false).map Grid.toRows)
private def box29675_1_gram24_left : Option (Grid 12) := box29675_1_gram24_leftRows.map Grid.ofRows
private theorem box29675_1_gram24_left_eq : splitChild? row29675Orientation.signs box29675_1_gram23_left 0 0 1 8 (-85872992000668) false = box29675_1_gram24_left := by decide +kernel

private def box29675_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram23_left 0 0 1 8 (-85872992000668) true).map Grid.toRows)
private def box29675_1_gram24_right : Option (Grid 12) := box29675_1_gram24_rightRows.map Grid.ofRows
private theorem box29675_1_gram24_right_eq : splitChild? row29675Orientation.signs box29675_1_gram23_left 0 0 1 8 (-85872992000668) true = box29675_1_gram24_right := by decide +kernel

private def box29675_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram24_left.bind (run row29675Orientation.signs 3 0x9541b185b891))).map Grid.toRows)
private def box29675_1_gram25_run0 : Option (Grid 12) := box29675_1_gram25_run0Rows.map Grid.ofRows
private theorem box29675_1_gram25_run0_eq : (box29675_1_gram24_left.bind (run row29675Orientation.signs 3 0x9541b185b891)) = box29675_1_gram25_run0 := by decide +kernel

private theorem box29675_1_gram25_run : box29675_1_gram24_left.bind (run row29675Orientation.signs 3 0x9541b185b891) = box29675_1_gram25_run0 :=
  box29675_1_gram25_run0_eq

private def box29675_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram25_run0 0 0 0 8 (135135560875757) false).map Grid.toRows)
private def box29675_1_gram25_left : Option (Grid 12) := box29675_1_gram25_leftRows.map Grid.ofRows
private theorem box29675_1_gram25_left_eq : splitChild? row29675Orientation.signs box29675_1_gram25_run0 0 0 0 8 (135135560875757) false = box29675_1_gram25_left := by decide +kernel

private def box29675_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram25_run0 0 0 0 8 (135135560875757) true).map Grid.toRows)
private def box29675_1_gram25_right : Option (Grid 12) := box29675_1_gram25_rightRows.map Grid.ofRows
private theorem box29675_1_gram25_right_eq : splitChild? row29675Orientation.signs box29675_1_gram25_run0 0 0 0 8 (135135560875757) true = box29675_1_gram25_right := by decide +kernel

private theorem box29675_1_gram26_run : box29675_1_gram25_left.bind (run row29675Orientation.signs 0 0x0) = box29675_1_gram25_left :=
  run_from_zero row29675Orientation.signs 0 box29675_1_gram25_left

private def box29675_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram25_left 0 0 1 8 (-97738368295839) false).map Grid.toRows)
private def box29675_1_gram26_left : Option (Grid 12) := box29675_1_gram26_leftRows.map Grid.ofRows
private theorem box29675_1_gram26_left_eq : splitChild? row29675Orientation.signs box29675_1_gram25_left 0 0 1 8 (-97738368295839) false = box29675_1_gram26_left := by decide +kernel

private def box29675_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram25_left 0 0 1 8 (-97738368295839) true).map Grid.toRows)
private def box29675_1_gram26_right : Option (Grid 12) := box29675_1_gram26_rightRows.map Grid.ofRows
private theorem box29675_1_gram26_right_eq : splitChild? row29675Orientation.signs box29675_1_gram25_left 0 0 1 8 (-97738368295839) true = box29675_1_gram26_right := by decide +kernel

private def box29675_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram26_left.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_1_gram27_run0 : Option (Grid 12) := box29675_1_gram27_run0Rows.map Grid.ofRows
private theorem box29675_1_gram27_run0_eq : (box29675_1_gram26_left.bind (run row29675Orientation.signs 1 0x8210)) = box29675_1_gram27_run0 := by decide +kernel

private theorem box29675_1_gram27_run : box29675_1_gram26_left.bind (run row29675Orientation.signs 1 0x8210) = box29675_1_gram27_run0 :=
  box29675_1_gram27_run0_eq

def box29675_1_gram27 : Tree 12 := .close 1 0x8210
private theorem box29675_1_gram27_checked : box29675_1_gram27.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box29675_1_gram27_run (by decide +kernel)

private def box29675_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram26_right.bind (run row29675Orientation.signs 18 0x7350ba409740a5407540b094975353414031735043507540b48575849581548143815081))).map Grid.toRows)
private def box29675_1_gram28_run0 : Option (Grid 12) := box29675_1_gram28_run0Rows.map Grid.ofRows
private theorem box29675_1_gram28_run0_eq : (box29675_1_gram26_right.bind (run row29675Orientation.signs 18 0x7350ba409740a5407540b094975353414031735043507540b48575849581548143815081)) = box29675_1_gram28_run0 := by decide +kernel

private theorem box29675_1_gram28_run : box29675_1_gram26_right.bind (run row29675Orientation.signs 18 0x7350ba409740a5407540b094975353414031735043507540b48575849581548143815081) = box29675_1_gram28_run0 :=
  box29675_1_gram28_run0_eq

private def box29675_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram28_run0 0 0 0 8 (123570361862987) false).map Grid.toRows)
private def box29675_1_gram28_left : Option (Grid 12) := box29675_1_gram28_leftRows.map Grid.ofRows
private theorem box29675_1_gram28_left_eq : splitChild? row29675Orientation.signs box29675_1_gram28_run0 0 0 0 8 (123570361862987) false = box29675_1_gram28_left := by decide +kernel

private def box29675_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram28_run0 0 0 0 8 (123570361862987) true).map Grid.toRows)
private def box29675_1_gram28_right : Option (Grid 12) := box29675_1_gram28_rightRows.map Grid.ofRows
private theorem box29675_1_gram28_right_eq : splitChild? row29675Orientation.signs box29675_1_gram28_run0 0 0 0 8 (123570361862987) true = box29675_1_gram28_right := by decide +kernel

private def box29675_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram28_left.bind (run row29675Orientation.signs 22 0x905195b7b781b87175a0a5b6b7a6b18597a365727352b8717680b7a671845283608265327680328087408310))).map Grid.toRows)
private def box29675_1_gram29_run0 : Option (Grid 12) := box29675_1_gram29_run0Rows.map Grid.ofRows
private theorem box29675_1_gram29_run0_eq : (box29675_1_gram28_left.bind (run row29675Orientation.signs 22 0x905195b7b781b87175a0a5b6b7a6b18597a365727352b8717680b7a671845283608265327680328087408310)) = box29675_1_gram29_run0 := by decide +kernel

private theorem box29675_1_gram29_run : box29675_1_gram28_left.bind (run row29675Orientation.signs 22 0x905195b7b781b87175a0a5b6b7a6b18597a365727352b8717680b7a671845283608265327680328087408310) = box29675_1_gram29_run0 :=
  box29675_1_gram29_run0_eq

def box29675_1_gram29 : Tree 12 := .close 22 0x905195b7b781b87175a0a5b6b7a6b18597a365727352b8717680b7a671845283608265327680328087408310
private theorem box29675_1_gram29_checked : box29675_1_gram29.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box29675_1_gram29_run (by decide +kernel)

private def box29675_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram28_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_1_gram30_run0 : Option (Grid 12) := box29675_1_gram30_run0Rows.map Grid.ofRows
private theorem box29675_1_gram30_run0_eq : (box29675_1_gram28_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_1_gram30_run0 := by decide +kernel

private theorem box29675_1_gram30_run : box29675_1_gram28_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_1_gram30_run0 :=
  box29675_1_gram30_run0_eq

def box29675_1_gram30 : Tree 12 := .close 1 0x8210
private theorem box29675_1_gram30_checked : box29675_1_gram30.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box29675_1_gram30_run (by decide +kernel)

def box29675_1_gram28 : Tree 12 := .split 18 0x7350ba409740a5407540b094975353414031735043507540b48575849581548143815081 0 8 (123570361862987) box29675_1_gram29 box29675_1_gram30
private theorem box29675_1_gram28_checked : box29675_1_gram28.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram26_right = true :=
  Tree.checkToFrom_split_eq box29675_1_gram28_run box29675_1_gram28_left_eq box29675_1_gram28_right_eq box29675_1_gram29_checked box29675_1_gram30_checked

def box29675_1_gram26 : Tree 12 := .split 0 0x0 1 8 (-97738368295839) box29675_1_gram27 box29675_1_gram28
private theorem box29675_1_gram26_checked : box29675_1_gram26.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram25_left = true :=
  Tree.checkToFrom_split_eq box29675_1_gram26_run box29675_1_gram26_left_eq box29675_1_gram26_right_eq box29675_1_gram27_checked box29675_1_gram28_checked

private def box29675_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram25_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_1_gram31_run0 : Option (Grid 12) := box29675_1_gram31_run0Rows.map Grid.ofRows
private theorem box29675_1_gram31_run0_eq : (box29675_1_gram25_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_1_gram31_run0 := by decide +kernel

private theorem box29675_1_gram31_run : box29675_1_gram25_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_1_gram31_run0 :=
  box29675_1_gram31_run0_eq

def box29675_1_gram31 : Tree 12 := .close 1 0x8210
private theorem box29675_1_gram31_checked : box29675_1_gram31.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box29675_1_gram31_run (by decide +kernel)

def box29675_1_gram25 : Tree 12 := .split 3 0x9541b185b891 0 8 (135135560875757) box29675_1_gram26 box29675_1_gram31
private theorem box29675_1_gram25_checked : box29675_1_gram25.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box29675_1_gram25_run box29675_1_gram25_left_eq box29675_1_gram25_right_eq box29675_1_gram26_checked box29675_1_gram31_checked

private def box29675_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram24_right.bind (run row29675Orientation.signs 1 0x9541))).map Grid.toRows)
private def box29675_1_gram32_run0 : Option (Grid 12) := box29675_1_gram32_run0Rows.map Grid.ofRows
private theorem box29675_1_gram32_run0_eq : (box29675_1_gram24_right.bind (run row29675Orientation.signs 1 0x9541)) = box29675_1_gram32_run0 := by decide +kernel

private theorem box29675_1_gram32_run : box29675_1_gram24_right.bind (run row29675Orientation.signs 1 0x9541) = box29675_1_gram32_run0 :=
  box29675_1_gram32_run0_eq

private def box29675_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram32_run0 0 0 0 8 (135135560875757) false).map Grid.toRows)
private def box29675_1_gram32_left : Option (Grid 12) := box29675_1_gram32_leftRows.map Grid.ofRows
private theorem box29675_1_gram32_left_eq : splitChild? row29675Orientation.signs box29675_1_gram32_run0 0 0 0 8 (135135560875757) false = box29675_1_gram32_left := by decide +kernel

private def box29675_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram32_run0 0 0 0 8 (135135560875757) true).map Grid.toRows)
private def box29675_1_gram32_right : Option (Grid 12) := box29675_1_gram32_rightRows.map Grid.ofRows
private theorem box29675_1_gram32_right_eq : splitChild? row29675Orientation.signs box29675_1_gram32_run0 0 0 0 8 (135135560875757) true = box29675_1_gram32_right := by decide +kernel

private def box29675_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram32_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_1_gram33_run0 : Option (Grid 12) := box29675_1_gram33_run0Rows.map Grid.ofRows
private theorem box29675_1_gram33_run0_eq : (box29675_1_gram32_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_1_gram33_run0 := by decide +kernel

private theorem box29675_1_gram33_run : box29675_1_gram32_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_1_gram33_run0 :=
  box29675_1_gram33_run0_eq

private def box29675_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram33_run0 0 0 1 8 (-74007615705497) false).map Grid.toRows)
private def box29675_1_gram33_left : Option (Grid 12) := box29675_1_gram33_leftRows.map Grid.ofRows
private theorem box29675_1_gram33_left_eq : splitChild? row29675Orientation.signs box29675_1_gram33_run0 0 0 1 8 (-74007615705497) false = box29675_1_gram33_left := by decide +kernel

private def box29675_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram33_run0 0 0 1 8 (-74007615705497) true).map Grid.toRows)
private def box29675_1_gram33_right : Option (Grid 12) := box29675_1_gram33_rightRows.map Grid.ofRows
private theorem box29675_1_gram33_right_eq : splitChild? row29675Orientation.signs box29675_1_gram33_run0 0 0 1 8 (-74007615705497) true = box29675_1_gram33_right := by decide +kernel

private def box29675_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram33_left.bind (run row29675Orientation.signs 7 0x4350b485b185b89154815081a841))).map Grid.toRows)
private def box29675_1_gram34_run0 : Option (Grid 12) := box29675_1_gram34_run0Rows.map Grid.ofRows
private theorem box29675_1_gram34_run0_eq : (box29675_1_gram33_left.bind (run row29675Orientation.signs 7 0x4350b485b185b89154815081a841)) = box29675_1_gram34_run0 := by decide +kernel

private theorem box29675_1_gram34_run : box29675_1_gram33_left.bind (run row29675Orientation.signs 7 0x4350b485b185b89154815081a841) = box29675_1_gram34_run0 :=
  box29675_1_gram34_run0_eq

private def box29675_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram34_run0 0 0 0 8 (123570361862987) false).map Grid.toRows)
private def box29675_1_gram34_left : Option (Grid 12) := box29675_1_gram34_leftRows.map Grid.ofRows
private theorem box29675_1_gram34_left_eq : splitChild? row29675Orientation.signs box29675_1_gram34_run0 0 0 0 8 (123570361862987) false = box29675_1_gram34_left := by decide +kernel

private def box29675_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram34_run0 0 0 0 8 (123570361862987) true).map Grid.toRows)
private def box29675_1_gram34_right : Option (Grid 12) := box29675_1_gram34_rightRows.map Grid.ofRows
private theorem box29675_1_gram34_right_eq : splitChild? row29675Orientation.signs box29675_1_gram34_run0 0 0 0 8 (123570361862987) true = box29675_1_gram34_right := by decide +kernel

private def box29675_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram34_left.bind (run row29675Orientation.signs 1 0x8740))).map Grid.toRows)
private def box29675_1_gram35_run0 : Option (Grid 12) := box29675_1_gram35_run0Rows.map Grid.ofRows
private theorem box29675_1_gram35_run0_eq : (box29675_1_gram34_left.bind (run row29675Orientation.signs 1 0x8740)) = box29675_1_gram35_run0 := by decide +kernel

private theorem box29675_1_gram35_run : box29675_1_gram34_left.bind (run row29675Orientation.signs 1 0x8740) = box29675_1_gram35_run0 :=
  box29675_1_gram35_run0_eq

private def box29675_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram35_run0 0 0 1 8 (-79940303853083) false).map Grid.toRows)
private def box29675_1_gram35_left : Option (Grid 12) := box29675_1_gram35_leftRows.map Grid.ofRows
private theorem box29675_1_gram35_left_eq : splitChild? row29675Orientation.signs box29675_1_gram35_run0 0 0 1 8 (-79940303853083) false = box29675_1_gram35_left := by decide +kernel

private def box29675_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram35_run0 0 0 1 8 (-79940303853083) true).map Grid.toRows)
private def box29675_1_gram35_right : Option (Grid 12) := box29675_1_gram35_rightRows.map Grid.ofRows
private theorem box29675_1_gram35_right_eq : splitChild? row29675Orientation.signs box29675_1_gram35_run0 0 0 1 8 (-79940303853083) true = box29675_1_gram35_right := by decide +kernel

private def box29675_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram35_left.bind (run row29675Orientation.signs 32 0xb9a5ba95a593a953a540509895b7b7a690a497a37352b7817680a4707350ba40974087407540b75497a35341403173507540b895b485b185b09475847184b8919581948154814381508132808310))).map Grid.toRows)
private def box29675_1_gram36_run0 : Option (Grid 12) := box29675_1_gram36_run0Rows.map Grid.ofRows
private theorem box29675_1_gram36_run0_eq : (box29675_1_gram35_left.bind (run row29675Orientation.signs 32 0xb9a5ba95a593a953a540509895b7b7a690a497a37352b7817680a4707350ba40974087407540b75497a35341403173507540b895b485b185b09475847184b8919581948154814381508132808310)) = box29675_1_gram36_run0 := by decide +kernel

private def box29675_1_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram36_run0.bind (run row29675Orientation.signs 7 0xb9a5ba95a593a953a540509895b7))).map Grid.toRows)
private def box29675_1_gram36_run32 : Option (Grid 12) := box29675_1_gram36_run32Rows.map Grid.ofRows
private theorem box29675_1_gram36_run32_eq : (box29675_1_gram36_run0.bind (run row29675Orientation.signs 7 0xb9a5ba95a593a953a540509895b7)) = box29675_1_gram36_run32 := by decide +kernel

private theorem box29675_1_gram36_run : box29675_1_gram35_left.bind (run row29675Orientation.signs 39 0xb9a5ba95a593a953a540509895b7b7a690a497a37352b7817680a4707350ba40974087407540b75497a35341403173507540b895b485b185b09475847184b8919581948154814381508132808310) = box29675_1_gram36_run32 :=
  run_from_eq row29675Orientation.signs 32 7 0xb9a5ba95a593a953a540509895b7b7a690a497a37352b7817680a4707350ba40974087407540b75497a35341403173507540b895b485b185b09475847184b8919581948154814381508132808310 box29675_1_gram36_run0_eq (box29675_1_gram36_run32_eq)

def box29675_1_gram36 : Tree 12 := .close 39 0xb9a5ba95a593a953a540509895b7b7a690a497a37352b7817680a4707350ba40974087407540b75497a35341403173507540b895b485b185b09475847184b8919581948154814381508132808310
private theorem box29675_1_gram36_checked : box29675_1_gram36.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram35_left = true :=
  Tree.checkToFrom_close_eq box29675_1_gram36_run (by decide +kernel)

private def box29675_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram35_right.bind (run row29675Orientation.signs 32 0xb075b0a4b09475847082b781b871b7a087a0a870a470ba408740b7a6b48590a4b09471845084a0934081403187a07680ba40a940b895b094a893908395819481548143818310))).map Grid.toRows)
private def box29675_1_gram37_run0 : Option (Grid 12) := box29675_1_gram37_run0Rows.map Grid.ofRows
private theorem box29675_1_gram37_run0_eq : (box29675_1_gram35_right.bind (run row29675Orientation.signs 32 0xb075b0a4b09475847082b781b871b7a087a0a870a470ba408740b7a6b48590a4b09471845084a0934081403187a07680ba40a940b895b094a893908395819481548143818310)) = box29675_1_gram37_run0 := by decide +kernel

private def box29675_1_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram37_run0.bind (run row29675Orientation.signs 3 0xb075b0a4b094))).map Grid.toRows)
private def box29675_1_gram37_run32 : Option (Grid 12) := box29675_1_gram37_run32Rows.map Grid.ofRows
private theorem box29675_1_gram37_run32_eq : (box29675_1_gram37_run0.bind (run row29675Orientation.signs 3 0xb075b0a4b094)) = box29675_1_gram37_run32 := by decide +kernel

private theorem box29675_1_gram37_run : box29675_1_gram35_right.bind (run row29675Orientation.signs 35 0xb075b0a4b09475847082b781b871b7a087a0a870a470ba408740b7a6b48590a4b09471845084a0934081403187a07680ba40a940b895b094a893908395819481548143818310) = box29675_1_gram37_run32 :=
  run_from_eq row29675Orientation.signs 32 3 0xb075b0a4b09475847082b781b871b7a087a0a870a470ba408740b7a6b48590a4b09471845084a0934081403187a07680ba40a940b895b094a893908395819481548143818310 box29675_1_gram37_run0_eq (box29675_1_gram37_run32_eq)

def box29675_1_gram37 : Tree 12 := .close 35 0xb075b0a4b09475847082b781b871b7a087a0a870a470ba408740b7a6b48590a4b09471845084a0934081403187a07680ba40a940b895b094a893908395819481548143818310
private theorem box29675_1_gram37_checked : box29675_1_gram37.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram35_right = true :=
  Tree.checkToFrom_close_eq box29675_1_gram37_run (by decide +kernel)

def box29675_1_gram35 : Tree 12 := .split 1 0x8740 1 8 (-79940303853083) box29675_1_gram36 box29675_1_gram37
private theorem box29675_1_gram35_checked : box29675_1_gram35.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram34_left = true :=
  Tree.checkToFrom_split_eq box29675_1_gram35_run box29675_1_gram35_left_eq box29675_1_gram35_right_eq box29675_1_gram36_checked box29675_1_gram37_checked

private def box29675_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram34_right.bind (run row29675Orientation.signs 10 0xa841a47040316183a14365324381908132808310))).map Grid.toRows)
private def box29675_1_gram38_run0 : Option (Grid 12) := box29675_1_gram38_run0Rows.map Grid.ofRows
private theorem box29675_1_gram38_run0_eq : (box29675_1_gram34_right.bind (run row29675Orientation.signs 10 0xa841a47040316183a14365324381908132808310)) = box29675_1_gram38_run0 := by decide +kernel

private theorem box29675_1_gram38_run : box29675_1_gram34_right.bind (run row29675Orientation.signs 10 0xa841a47040316183a14365324381908132808310) = box29675_1_gram38_run0 :=
  box29675_1_gram38_run0_eq

private def box29675_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram38_run0 0 0 1 8 (-79940303853083) false).map Grid.toRows)
private def box29675_1_gram38_left : Option (Grid 12) := box29675_1_gram38_leftRows.map Grid.ofRows
private theorem box29675_1_gram38_left_eq : splitChild? row29675Orientation.signs box29675_1_gram38_run0 0 0 1 8 (-79940303853083) false = box29675_1_gram38_left := by decide +kernel

private def box29675_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram38_run0 0 0 1 8 (-79940303853083) true).map Grid.toRows)
private def box29675_1_gram38_right : Option (Grid 12) := box29675_1_gram38_rightRows.map Grid.ofRows
private theorem box29675_1_gram38_right_eq : splitChild? row29675Orientation.signs box29675_1_gram38_run0 0 0 1 8 (-79940303853083) true = box29675_1_gram38_right := by decide +kernel

private def box29675_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram38_left.bind (run row29675Orientation.signs 32 0xb0a4b074b470b750b450b7407540b7a6b485b094b754768187414031b4a071a0ba4087407540b895b485b0947184a1836183b8919581948154814381908150814081a841a1806180a8108310))).map Grid.toRows)
private def box29675_1_gram39_run0 : Option (Grid 12) := box29675_1_gram39_run0Rows.map Grid.ofRows
private theorem box29675_1_gram39_run0_eq : (box29675_1_gram38_left.bind (run row29675Orientation.signs 32 0xb0a4b074b470b750b450b7407540b7a6b485b094b754768187414031b4a071a0ba4087407540b895b485b0947184a1836183b8919581948154814381908150814081a841a1806180a8108310)) = box29675_1_gram39_run0 := by decide +kernel

private def box29675_1_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram39_run0.bind (run row29675Orientation.signs 6 0xb0a4b074b470b750b450b740))).map Grid.toRows)
private def box29675_1_gram39_run32 : Option (Grid 12) := box29675_1_gram39_run32Rows.map Grid.ofRows
private theorem box29675_1_gram39_run32_eq : (box29675_1_gram39_run0.bind (run row29675Orientation.signs 6 0xb0a4b074b470b750b450b740)) = box29675_1_gram39_run32 := by decide +kernel

private theorem box29675_1_gram39_run : box29675_1_gram38_left.bind (run row29675Orientation.signs 38 0xb0a4b074b470b750b450b7407540b7a6b485b094b754768187414031b4a071a0ba4087407540b895b485b0947184a1836183b8919581948154814381908150814081a841a1806180a8108310) = box29675_1_gram39_run32 :=
  run_from_eq row29675Orientation.signs 32 6 0xb0a4b074b470b750b450b7407540b7a6b485b094b754768187414031b4a071a0ba4087407540b895b485b0947184a1836183b8919581948154814381908150814081a841a1806180a8108310 box29675_1_gram39_run0_eq (box29675_1_gram39_run32_eq)

def box29675_1_gram39 : Tree 12 := .close 38 0xb0a4b074b470b750b450b7407540b7a6b485b094b754768187414031b4a071a0ba4087407540b895b485b0947184a1836183b8919581948154814381908150814081a841a1806180a8108310
private theorem box29675_1_gram39_checked : box29675_1_gram39.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box29675_1_gram39_run (by decide +kernel)

private def box29675_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram38_right.bind (run row29675Orientation.signs 22 0xa5b6b7a665727681ba40a5406187b09471847680a47087407540b4854031b895958194815481438150816180))).map Grid.toRows)
private def box29675_1_gram40_run0 : Option (Grid 12) := box29675_1_gram40_run0Rows.map Grid.ofRows
private theorem box29675_1_gram40_run0_eq : (box29675_1_gram38_right.bind (run row29675Orientation.signs 22 0xa5b6b7a665727681ba40a5406187b09471847680a47087407540b4854031b895958194815481438150816180)) = box29675_1_gram40_run0 := by decide +kernel

private theorem box29675_1_gram40_run : box29675_1_gram38_right.bind (run row29675Orientation.signs 22 0xa5b6b7a665727681ba40a5406187b09471847680a47087407540b4854031b895958194815481438150816180) = box29675_1_gram40_run0 :=
  box29675_1_gram40_run0_eq

private def box29675_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram40_run0 0 0 0 8 (129352961369372) false).map Grid.toRows)
private def box29675_1_gram40_left : Option (Grid 12) := box29675_1_gram40_leftRows.map Grid.ofRows
private theorem box29675_1_gram40_left_eq : splitChild? row29675Orientation.signs box29675_1_gram40_run0 0 0 0 8 (129352961369372) false = box29675_1_gram40_left := by decide +kernel

private def box29675_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram40_run0 0 0 0 8 (129352961369372) true).map Grid.toRows)
private def box29675_1_gram40_right : Option (Grid 12) := box29675_1_gram40_rightRows.map Grid.ofRows
private theorem box29675_1_gram40_right_eq : splitChild? row29675Orientation.signs box29675_1_gram40_run0 0 0 0 8 (129352961369372) true = box29675_1_gram40_right := by decide +kernel

private def box29675_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram40_left.bind (run row29675Orientation.signs 12 0xa0b5b075b094b78175a0b4a0a450a5b6b7a6657276808740))).map Grid.toRows)
private def box29675_1_gram41_run0 : Option (Grid 12) := box29675_1_gram41_run0Rows.map Grid.ofRows
private theorem box29675_1_gram41_run0_eq : (box29675_1_gram40_left.bind (run row29675Orientation.signs 12 0xa0b5b075b094b78175a0b4a0a450a5b6b7a6657276808740)) = box29675_1_gram41_run0 := by decide +kernel

private theorem box29675_1_gram41_run : box29675_1_gram40_left.bind (run row29675Orientation.signs 12 0xa0b5b075b094b78175a0b4a0a450a5b6b7a6657276808740) = box29675_1_gram41_run0 :=
  box29675_1_gram41_run0_eq

def box29675_1_gram41 : Tree 12 := .close 12 0xa0b5b075b094b78175a0b4a0a450a5b6b7a6657276808740
private theorem box29675_1_gram41_checked : box29675_1_gram41.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram40_left = true :=
  Tree.checkToFrom_close_eq box29675_1_gram41_run (by decide +kernel)

private def box29675_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram40_right.bind (run row29675Orientation.signs 10 0xa470a450a530a0b5b075b0947082b78190815081))).map Grid.toRows)
private def box29675_1_gram42_run0 : Option (Grid 12) := box29675_1_gram42_run0Rows.map Grid.ofRows
private theorem box29675_1_gram42_run0_eq : (box29675_1_gram40_right.bind (run row29675Orientation.signs 10 0xa470a450a530a0b5b075b0947082b78190815081)) = box29675_1_gram42_run0 := by decide +kernel

private theorem box29675_1_gram42_run : box29675_1_gram40_right.bind (run row29675Orientation.signs 10 0xa470a450a530a0b5b075b0947082b78190815081) = box29675_1_gram42_run0 :=
  box29675_1_gram42_run0_eq

def box29675_1_gram42 : Tree 12 := .close 10 0xa470a450a530a0b5b075b0947082b78190815081
private theorem box29675_1_gram42_checked : box29675_1_gram42.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram40_right = true :=
  Tree.checkToFrom_close_eq box29675_1_gram42_run (by decide +kernel)

def box29675_1_gram40 : Tree 12 := .split 22 0xa5b6b7a665727681ba40a5406187b09471847680a47087407540b4854031b895958194815481438150816180 0 8 (129352961369372) box29675_1_gram41 box29675_1_gram42
private theorem box29675_1_gram40_checked : box29675_1_gram40.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram38_right = true :=
  Tree.checkToFrom_split_eq box29675_1_gram40_run box29675_1_gram40_left_eq box29675_1_gram40_right_eq box29675_1_gram41_checked box29675_1_gram42_checked

def box29675_1_gram38 : Tree 12 := .split 10 0xa841a47040316183a14365324381908132808310 1 8 (-79940303853083) box29675_1_gram39 box29675_1_gram40
private theorem box29675_1_gram38_checked : box29675_1_gram38.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram34_right = true :=
  Tree.checkToFrom_split_eq box29675_1_gram38_run box29675_1_gram38_left_eq box29675_1_gram38_right_eq box29675_1_gram39_checked box29675_1_gram40_checked

def box29675_1_gram34 : Tree 12 := .split 7 0x4350b485b185b89154815081a841 0 8 (123570361862987) box29675_1_gram35 box29675_1_gram38
private theorem box29675_1_gram34_checked : box29675_1_gram34.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram33_left = true :=
  Tree.checkToFrom_split_eq box29675_1_gram34_run box29675_1_gram34_left_eq box29675_1_gram34_right_eq box29675_1_gram35_checked box29675_1_gram38_checked

private def box29675_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram33_right.bind (run row29675Orientation.signs 4 0xa841a152a5405081))).map Grid.toRows)
private def box29675_1_gram43_run0 : Option (Grid 12) := box29675_1_gram43_run0Rows.map Grid.ofRows
private theorem box29675_1_gram43_run0_eq : (box29675_1_gram33_right.bind (run row29675Orientation.signs 4 0xa841a152a5405081)) = box29675_1_gram43_run0 := by decide +kernel

private theorem box29675_1_gram43_run : box29675_1_gram33_right.bind (run row29675Orientation.signs 4 0xa841a152a5405081) = box29675_1_gram43_run0 :=
  box29675_1_gram43_run0_eq

private def box29675_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram43_run0 0 0 0 8 (123570361862987) false).map Grid.toRows)
private def box29675_1_gram43_left : Option (Grid 12) := box29675_1_gram43_leftRows.map Grid.ofRows
private theorem box29675_1_gram43_left_eq : splitChild? row29675Orientation.signs box29675_1_gram43_run0 0 0 0 8 (123570361862987) false = box29675_1_gram43_left := by decide +kernel

private def box29675_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram43_run0 0 0 0 8 (123570361862987) true).map Grid.toRows)
private def box29675_1_gram43_right : Option (Grid 12) := box29675_1_gram43_rightRows.map Grid.ofRows
private theorem box29675_1_gram43_right_eq : splitChild? row29675Orientation.signs box29675_1_gram43_run0 0 0 0 8 (123570361862987) true = box29675_1_gram43_right := by decide +kernel

private def box29675_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram43_left.bind (run row29675Orientation.signs 15 0xa480a470a09370824081403187a04350a940a89390834381a87087408310))).map Grid.toRows)
private def box29675_1_gram44_run0 : Option (Grid 12) := box29675_1_gram44_run0Rows.map Grid.ofRows
private theorem box29675_1_gram44_run0_eq : (box29675_1_gram43_left.bind (run row29675Orientation.signs 15 0xa480a470a09370824081403187a04350a940a89390834381a87087408310)) = box29675_1_gram44_run0 := by decide +kernel

private theorem box29675_1_gram44_run : box29675_1_gram43_left.bind (run row29675Orientation.signs 15 0xa480a470a09370824081403187a04350a940a89390834381a87087408310) = box29675_1_gram44_run0 :=
  box29675_1_gram44_run0_eq

def box29675_1_gram44 : Tree 12 := .close 15 0xa480a470a09370824081403187a04350a940a89390834381a87087408310
private theorem box29675_1_gram44_checked : box29675_1_gram44.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram43_left = true :=
  Tree.checkToFrom_close_eq box29675_1_gram44_run (by decide +kernel)

private def box29675_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram43_right.bind (run row29675Orientation.signs 2 0x43505081))).map Grid.toRows)
private def box29675_1_gram45_run0 : Option (Grid 12) := box29675_1_gram45_run0Rows.map Grid.ofRows
private theorem box29675_1_gram45_run0_eq : (box29675_1_gram43_right.bind (run row29675Orientation.signs 2 0x43505081)) = box29675_1_gram45_run0 := by decide +kernel

private theorem box29675_1_gram45_run : box29675_1_gram43_right.bind (run row29675Orientation.signs 2 0x43505081) = box29675_1_gram45_run0 :=
  box29675_1_gram45_run0_eq

private def box29675_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram45_run0 0 0 1 8 (-68074927557911) false).map Grid.toRows)
private def box29675_1_gram45_left : Option (Grid 12) := box29675_1_gram45_leftRows.map Grid.ofRows
private theorem box29675_1_gram45_left_eq : splitChild? row29675Orientation.signs box29675_1_gram45_run0 0 0 1 8 (-68074927557911) false = box29675_1_gram45_left := by decide +kernel

private def box29675_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram45_run0 0 0 1 8 (-68074927557911) true).map Grid.toRows)
private def box29675_1_gram45_right : Option (Grid 12) := box29675_1_gram45_rightRows.map Grid.ofRows
private theorem box29675_1_gram45_right_eq : splitChild? row29675Orientation.signs box29675_1_gram45_run0 0 0 1 8 (-68074927557911) true = box29675_1_gram45_right := by decide +kernel

private def box29675_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram45_left.bind (run row29675Orientation.signs 17 0xba40a940a4707540b485b0944031b895b485b89195815481438190815081a8418310))).map Grid.toRows)
private def box29675_1_gram46_run0 : Option (Grid 12) := box29675_1_gram46_run0Rows.map Grid.ofRows
private theorem box29675_1_gram46_run0_eq : (box29675_1_gram45_left.bind (run row29675Orientation.signs 17 0xba40a940a4707540b485b0944031b895b485b89195815481438190815081a8418310)) = box29675_1_gram46_run0 := by decide +kernel

private theorem box29675_1_gram46_run : box29675_1_gram45_left.bind (run row29675Orientation.signs 17 0xba40a940a4707540b485b0944031b895b485b89195815481438190815081a8418310) = box29675_1_gram46_run0 :=
  box29675_1_gram46_run0_eq

private def box29675_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram46_run0 0 0 0 8 (129352961369372) false).map Grid.toRows)
private def box29675_1_gram46_left : Option (Grid 12) := box29675_1_gram46_leftRows.map Grid.ofRows
private theorem box29675_1_gram46_left_eq : splitChild? row29675Orientation.signs box29675_1_gram46_run0 0 0 0 8 (129352961369372) false = box29675_1_gram46_left := by decide +kernel

private def box29675_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram46_run0 0 0 0 8 (129352961369372) true).map Grid.toRows)
private def box29675_1_gram46_right : Option (Grid 12) := box29675_1_gram46_rightRows.map Grid.ofRows
private theorem box29675_1_gram46_right_eq : splitChild? row29675Orientation.signs box29675_1_gram46_run0 0 0 0 8 (129352961369372) true = box29675_1_gram46_right := by decide +kernel

private def box29675_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram46_left.bind (run row29675Orientation.signs 28 0xa5b2ba52a2815281a271a54171a0a2802180a4702130a5b6b2a6a1847184a893a293a09392839083a1436572438176803280a84087408310))).map Grid.toRows)
private def box29675_1_gram47_run0 : Option (Grid 12) := box29675_1_gram47_run0Rows.map Grid.ofRows
private theorem box29675_1_gram47_run0_eq : (box29675_1_gram46_left.bind (run row29675Orientation.signs 28 0xa5b2ba52a2815281a271a54171a0a2802180a4702130a5b6b2a6a1847184a893a293a09392839083a1436572438176803280a84087408310)) = box29675_1_gram47_run0 := by decide +kernel

private theorem box29675_1_gram47_run : box29675_1_gram46_left.bind (run row29675Orientation.signs 28 0xa5b2ba52a2815281a271a54171a0a2802180a4702130a5b6b2a6a1847184a893a293a09392839083a1436572438176803280a84087408310) = box29675_1_gram47_run0 :=
  box29675_1_gram47_run0_eq

def box29675_1_gram47 : Tree 12 := .close 28 0xa5b2ba52a2815281a271a54171a0a2802180a4702130a5b6b2a6a1847184a893a293a09392839083a1436572438176803280a84087408310
private theorem box29675_1_gram47_checked : box29675_1_gram47.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram46_left = true :=
  Tree.checkToFrom_close_eq box29675_1_gram47_run (by decide +kernel)

private def box29675_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram46_right.bind (run row29675Orientation.signs 30 0xb075b0a4b094b470b750a450a5b6b7a6b0946572b78171a07680a470a1508740b185b7544031a5707540718470826532438190815081328087408310))).map Grid.toRows)
private def box29675_1_gram48_run0 : Option (Grid 12) := box29675_1_gram48_run0Rows.map Grid.ofRows
private theorem box29675_1_gram48_run0_eq : (box29675_1_gram46_right.bind (run row29675Orientation.signs 30 0xb075b0a4b094b470b750a450a5b6b7a6b0946572b78171a07680a470a1508740b185b7544031a5707540718470826532438190815081328087408310)) = box29675_1_gram48_run0 := by decide +kernel

private theorem box29675_1_gram48_run : box29675_1_gram46_right.bind (run row29675Orientation.signs 30 0xb075b0a4b094b470b750a450a5b6b7a6b0946572b78171a07680a470a1508740b185b7544031a5707540718470826532438190815081328087408310) = box29675_1_gram48_run0 :=
  box29675_1_gram48_run0_eq

def box29675_1_gram48 : Tree 12 := .close 30 0xb075b0a4b094b470b750a450a5b6b7a6b0946572b78171a07680a470a1508740b185b7544031a5707540718470826532438190815081328087408310
private theorem box29675_1_gram48_checked : box29675_1_gram48.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram46_right = true :=
  Tree.checkToFrom_close_eq box29675_1_gram48_run (by decide +kernel)

def box29675_1_gram46 : Tree 12 := .split 17 0xba40a940a4707540b485b0944031b895b485b89195815481438190815081a8418310 0 8 (129352961369372) box29675_1_gram47 box29675_1_gram48
private theorem box29675_1_gram46_checked : box29675_1_gram46.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram45_left = true :=
  Tree.checkToFrom_split_eq box29675_1_gram46_run box29675_1_gram46_left_eq box29675_1_gram46_right_eq box29675_1_gram47_checked box29675_1_gram48_checked

private def box29675_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram45_right.bind (run row29675Orientation.signs 28 0xa5b6a58465727680a480a870a470ba408740b485b0947584a09370824081403187a0a940b895a8939083a853653295815481438132808310))).map Grid.toRows)
private def box29675_1_gram49_run0 : Option (Grid 12) := box29675_1_gram49_run0Rows.map Grid.ofRows
private theorem box29675_1_gram49_run0_eq : (box29675_1_gram45_right.bind (run row29675Orientation.signs 28 0xa5b6a58465727680a480a870a470ba408740b485b0947584a09370824081403187a0a940b895a8939083a853653295815481438132808310)) = box29675_1_gram49_run0 := by decide +kernel

private theorem box29675_1_gram49_run : box29675_1_gram45_right.bind (run row29675Orientation.signs 28 0xa5b6a58465727680a480a870a470ba408740b485b0947584a09370824081403187a0a940b895a8939083a853653295815481438132808310) = box29675_1_gram49_run0 :=
  box29675_1_gram49_run0_eq

def box29675_1_gram49 : Tree 12 := .close 28 0xa5b6a58465727680a480a870a470ba408740b485b0947584a09370824081403187a0a940b895a8939083a853653295815481438132808310
private theorem box29675_1_gram49_checked : box29675_1_gram49.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram45_right = true :=
  Tree.checkToFrom_close_eq box29675_1_gram49_run (by decide +kernel)

def box29675_1_gram45 : Tree 12 := .split 2 0x43505081 1 8 (-68074927557911) box29675_1_gram46 box29675_1_gram49
private theorem box29675_1_gram45_checked : box29675_1_gram45.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram43_right = true :=
  Tree.checkToFrom_split_eq box29675_1_gram45_run box29675_1_gram45_left_eq box29675_1_gram45_right_eq box29675_1_gram46_checked box29675_1_gram49_checked

def box29675_1_gram43 : Tree 12 := .split 4 0xa841a152a5405081 0 8 (123570361862987) box29675_1_gram44 box29675_1_gram45
private theorem box29675_1_gram43_checked : box29675_1_gram43.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram33_right = true :=
  Tree.checkToFrom_split_eq box29675_1_gram43_run box29675_1_gram43_left_eq box29675_1_gram43_right_eq box29675_1_gram44_checked box29675_1_gram45_checked

def box29675_1_gram33 : Tree 12 := .split 1 0x6082 1 8 (-74007615705497) box29675_1_gram34 box29675_1_gram43
private theorem box29675_1_gram33_checked : box29675_1_gram33.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box29675_1_gram33_run box29675_1_gram33_left_eq box29675_1_gram33_right_eq box29675_1_gram34_checked box29675_1_gram43_checked

private def box29675_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram32_right.bind (run row29675Orientation.signs 4 0x7184708290818740))).map Grid.toRows)
private def box29675_1_gram50_run0 : Option (Grid 12) := box29675_1_gram50_run0Rows.map Grid.ofRows
private theorem box29675_1_gram50_run0_eq : (box29675_1_gram32_right.bind (run row29675Orientation.signs 4 0x7184708290818740)) = box29675_1_gram50_run0 := by decide +kernel

private theorem box29675_1_gram50_run : box29675_1_gram32_right.bind (run row29675Orientation.signs 4 0x7184708290818740) = box29675_1_gram50_run0 :=
  box29675_1_gram50_run0_eq

private def box29675_1_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram50_run0 0 0 1 8 (-74007615705497) false).map Grid.toRows)
private def box29675_1_gram50_left : Option (Grid 12) := box29675_1_gram50_leftRows.map Grid.ofRows
private theorem box29675_1_gram50_left_eq : splitChild? row29675Orientation.signs box29675_1_gram50_run0 0 0 1 8 (-74007615705497) false = box29675_1_gram50_left := by decide +kernel

private def box29675_1_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram50_run0 0 0 1 8 (-74007615705497) true).map Grid.toRows)
private def box29675_1_gram50_right : Option (Grid 12) := box29675_1_gram50_rightRows.map Grid.ofRows
private theorem box29675_1_gram50_right_eq : splitChild? row29675Orientation.signs box29675_1_gram50_run0 0 0 1 8 (-74007615705497) true = box29675_1_gram50_right := by decide +kernel

private def box29675_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram50_left.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_1_gram51_run0 : Option (Grid 12) := box29675_1_gram51_run0Rows.map Grid.ofRows
private theorem box29675_1_gram51_run0_eq : (box29675_1_gram50_left.bind (run row29675Orientation.signs 1 0x8210)) = box29675_1_gram51_run0 := by decide +kernel

private theorem box29675_1_gram51_run : box29675_1_gram50_left.bind (run row29675Orientation.signs 1 0x8210) = box29675_1_gram51_run0 :=
  box29675_1_gram51_run0_eq

def box29675_1_gram51 : Tree 12 := .close 1 0x8210
private theorem box29675_1_gram51_checked : box29675_1_gram51.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram50_left = true :=
  Tree.checkToFrom_close_eq box29675_1_gram51_run (by decide +kernel)

private def box29675_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram50_right.bind (run row29675Orientation.signs 30 0xa074708287a140a1a891a481a184a891a941a170a150a8b9a941a841874171a0a570a470a150ba407540b0944031a57043507540b485548143815081))).map Grid.toRows)
private def box29675_1_gram52_run0 : Option (Grid 12) := box29675_1_gram52_run0Rows.map Grid.ofRows
private theorem box29675_1_gram52_run0_eq : (box29675_1_gram50_right.bind (run row29675Orientation.signs 30 0xa074708287a140a1a891a481a184a891a941a170a150a8b9a941a841874171a0a570a470a150ba407540b0944031a57043507540b485548143815081)) = box29675_1_gram52_run0 := by decide +kernel

private theorem box29675_1_gram52_run : box29675_1_gram50_right.bind (run row29675Orientation.signs 30 0xa074708287a140a1a891a481a184a891a941a170a150a8b9a941a841874171a0a570a470a150ba407540b0944031a57043507540b485548143815081) = box29675_1_gram52_run0 :=
  box29675_1_gram52_run0_eq

def box29675_1_gram52 : Tree 12 := .close 30 0xa074708287a140a1a891a481a184a891a941a170a150a8b9a941a841874171a0a570a470a150ba407540b0944031a57043507540b485548143815081
private theorem box29675_1_gram52_checked : box29675_1_gram52.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram50_right = true :=
  Tree.checkToFrom_close_eq box29675_1_gram52_run (by decide +kernel)

def box29675_1_gram50 : Tree 12 := .split 4 0x7184708290818740 1 8 (-74007615705497) box29675_1_gram51 box29675_1_gram52
private theorem box29675_1_gram50_checked : box29675_1_gram50.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram32_right = true :=
  Tree.checkToFrom_split_eq box29675_1_gram50_run box29675_1_gram50_left_eq box29675_1_gram50_right_eq box29675_1_gram51_checked box29675_1_gram52_checked

def box29675_1_gram32 : Tree 12 := .split 1 0x9541 0 8 (135135560875757) box29675_1_gram33 box29675_1_gram50
private theorem box29675_1_gram32_checked : box29675_1_gram32.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box29675_1_gram32_run box29675_1_gram32_left_eq box29675_1_gram32_right_eq box29675_1_gram33_checked box29675_1_gram50_checked

def box29675_1_gram24 : Tree 12 := .split 0 0x0 1 8 (-85872992000668) box29675_1_gram25 box29675_1_gram32
private theorem box29675_1_gram24_checked : box29675_1_gram24.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram23_left = true :=
  Tree.checkToFrom_split_eq box29675_1_gram24_run box29675_1_gram24_left_eq box29675_1_gram24_right_eq box29675_1_gram25_checked box29675_1_gram32_checked

private def box29675_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram23_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_1_gram53_run0 : Option (Grid 12) := box29675_1_gram53_run0Rows.map Grid.ofRows
private theorem box29675_1_gram53_run0_eq : (box29675_1_gram23_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_1_gram53_run0 := by decide +kernel

private theorem box29675_1_gram53_run : box29675_1_gram23_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_1_gram53_run0 :=
  box29675_1_gram53_run0_eq

def box29675_1_gram53 : Tree 12 := .close 1 0x8210
private theorem box29675_1_gram53_checked : box29675_1_gram53.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box29675_1_gram53_run (by decide +kernel)

def box29675_1_gram23 : Tree 12 := .split 5 0xa541a1747184b8915481 0 8 (158265958901298) box29675_1_gram24 box29675_1_gram53
private theorem box29675_1_gram23_checked : box29675_1_gram23.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box29675_1_gram23_run box29675_1_gram23_left_eq box29675_1_gram23_right_eq box29675_1_gram24_checked box29675_1_gram53_checked

private def box29675_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram22_right.bind (run row29675Orientation.signs 25 0xb4858154b8915481b895b1858154805495815481b89581549581548181545481815454818154548181545481954181545481))).map Grid.toRows)
private def box29675_1_gram54_run0 : Option (Grid 12) := box29675_1_gram54_run0Rows.map Grid.ofRows
private theorem box29675_1_gram54_run0_eq : (box29675_1_gram22_right.bind (run row29675Orientation.signs 25 0xb4858154b8915481b895b1858154805495815481b89581549581548181545481815454818154548181545481954181545481)) = box29675_1_gram54_run0 := by decide +kernel

private theorem box29675_1_gram54_run : box29675_1_gram22_right.bind (run row29675Orientation.signs 25 0xb4858154b8915481b895b1858154805495815481b89581549581548181545481815454818154548181545481954181545481) = box29675_1_gram54_run0 :=
  box29675_1_gram54_run0_eq

private def box29675_1_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram54_run0 0 0 0 8 (146647617682399) false).map Grid.toRows)
private def box29675_1_gram54_left : Option (Grid 12) := box29675_1_gram54_leftRows.map Grid.ofRows
private theorem box29675_1_gram54_left_eq : splitChild? row29675Orientation.signs box29675_1_gram54_run0 0 0 0 8 (146647617682399) false = box29675_1_gram54_left := by decide +kernel

private def box29675_1_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram54_run0 0 0 0 8 (146647617682399) true).map Grid.toRows)
private def box29675_1_gram54_right : Option (Grid 12) := box29675_1_gram54_rightRows.map Grid.ofRows
private theorem box29675_1_gram54_right_eq : splitChild? row29675Orientation.signs box29675_1_gram54_run0 0 0 0 8 (146647617682399) true = box29675_1_gram54_right := by decide +kernel

private def box29675_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram54_left.bind (run row29675Orientation.signs 1 0x4381))).map Grid.toRows)
private def box29675_1_gram55_run0 : Option (Grid 12) := box29675_1_gram55_run0Rows.map Grid.ofRows
private theorem box29675_1_gram55_run0_eq : (box29675_1_gram54_left.bind (run row29675Orientation.signs 1 0x4381)) = box29675_1_gram55_run0 := by decide +kernel

private theorem box29675_1_gram55_run : box29675_1_gram54_left.bind (run row29675Orientation.signs 1 0x4381) = box29675_1_gram55_run0 :=
  box29675_1_gram55_run0_eq

private def box29675_1_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram55_run0 0 0 0 8 (129326390266308) false).map Grid.toRows)
private def box29675_1_gram55_left : Option (Grid 12) := box29675_1_gram55_leftRows.map Grid.ofRows
private theorem box29675_1_gram55_left_eq : splitChild? row29675Orientation.signs box29675_1_gram55_run0 0 0 0 8 (129326390266308) false = box29675_1_gram55_left := by decide +kernel

private def box29675_1_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram55_run0 0 0 0 8 (129326390266308) true).map Grid.toRows)
private def box29675_1_gram55_right : Option (Grid 12) := box29675_1_gram55_rightRows.map Grid.ofRows
private theorem box29675_1_gram55_right_eq : splitChild? row29675Orientation.signs box29675_1_gram55_run0 0 0 0 8 (129326390266308) true = box29675_1_gram55_right := by decide +kernel

private def box29675_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram55_left.bind (run row29675Orientation.signs 9 0xa480a870a4708740a094a893908340818310))).map Grid.toRows)
private def box29675_1_gram56_run0 : Option (Grid 12) := box29675_1_gram56_run0Rows.map Grid.ofRows
private theorem box29675_1_gram56_run0_eq : (box29675_1_gram55_left.bind (run row29675Orientation.signs 9 0xa480a870a4708740a094a893908340818310)) = box29675_1_gram56_run0 := by decide +kernel

private theorem box29675_1_gram56_run : box29675_1_gram55_left.bind (run row29675Orientation.signs 9 0xa480a870a4708740a094a893908340818310) = box29675_1_gram56_run0 :=
  box29675_1_gram56_run0_eq

def box29675_1_gram56 : Tree 12 := .close 9 0xa480a870a4708740a094a893908340818310
private theorem box29675_1_gram56_checked : box29675_1_gram56.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram55_left = true :=
  Tree.checkToFrom_close_eq box29675_1_gram56_run (by decide +kernel)

private def box29675_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram55_right.bind (run row29675Orientation.signs 32 0xb76276b076a0b750b25050b7b2a660b5b075b0a4ba94b094a253657275a0b470b750b450a5b9b0a7b7a6a9b5b094b750ba40a940a5407540a5b690a4b094b7546572763265324031a470735043503250ba40754090a453414031a4704350b0947584708250818740))).map Grid.toRows)
private def box29675_1_gram57_run0 : Option (Grid 12) := box29675_1_gram57_run0Rows.map Grid.ofRows
private theorem box29675_1_gram57_run0_eq : (box29675_1_gram55_right.bind (run row29675Orientation.signs 32 0xb76276b076a0b750b25050b7b2a660b5b075b0a4ba94b094a253657275a0b470b750b450a5b9b0a7b7a6a9b5b094b750ba40a940a5407540a5b690a4b094b7546572763265324031a470735043503250ba40754090a453414031a4704350b0947584708250818740)) = box29675_1_gram57_run0 := by decide +kernel

private def box29675_1_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram57_run0.bind (run row29675Orientation.signs 20 0xb76276b076a0b750b25050b7b2a660b5b075b0a4ba94b094a253657275a0b470b750b450a5b9b0a7))).map Grid.toRows)
private def box29675_1_gram57_run32 : Option (Grid 12) := box29675_1_gram57_run32Rows.map Grid.ofRows
private theorem box29675_1_gram57_run32_eq : (box29675_1_gram57_run0.bind (run row29675Orientation.signs 20 0xb76276b076a0b750b25050b7b2a660b5b075b0a4ba94b094a253657275a0b470b750b450a5b9b0a7)) = box29675_1_gram57_run32 := by decide +kernel

private theorem box29675_1_gram57_run : box29675_1_gram55_right.bind (run row29675Orientation.signs 52 0xb76276b076a0b750b25050b7b2a660b5b075b0a4ba94b094a253657275a0b470b750b450a5b9b0a7b7a6a9b5b094b750ba40a940a5407540a5b690a4b094b7546572763265324031a470735043503250ba40754090a453414031a4704350b0947584708250818740) = box29675_1_gram57_run32 :=
  run_from_eq row29675Orientation.signs 32 20 0xb76276b076a0b750b25050b7b2a660b5b075b0a4ba94b094a253657275a0b470b750b450a5b9b0a7b7a6a9b5b094b750ba40a940a5407540a5b690a4b094b7546572763265324031a470735043503250ba40754090a453414031a4704350b0947584708250818740 box29675_1_gram57_run0_eq (box29675_1_gram57_run32_eq)

def box29675_1_gram57 : Tree 12 := .close 52 0xb76276b076a0b750b25050b7b2a660b5b075b0a4ba94b094a253657275a0b470b750b450a5b9b0a7b7a6a9b5b094b750ba40a940a5407540a5b690a4b094b7546572763265324031a470735043503250ba40754090a453414031a4704350b0947584708250818740
private theorem box29675_1_gram57_checked : box29675_1_gram57.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram55_right = true :=
  Tree.checkToFrom_close_eq box29675_1_gram57_run (by decide +kernel)

def box29675_1_gram55 : Tree 12 := .split 1 0x4381 0 8 (129326390266308) box29675_1_gram56 box29675_1_gram57
private theorem box29675_1_gram55_checked : box29675_1_gram55.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram54_left = true :=
  Tree.checkToFrom_split_eq box29675_1_gram55_run box29675_1_gram55_left_eq box29675_1_gram55_right_eq box29675_1_gram56_checked box29675_1_gram57_checked

private def box29675_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram54_right.bind (run row29675Orientation.signs 15 0xb184b854b154b4a0a470b450b185b0947082908150814081803187408310))).map Grid.toRows)
private def box29675_1_gram58_run0 : Option (Grid 12) := box29675_1_gram58_run0Rows.map Grid.ofRows
private theorem box29675_1_gram58_run0_eq : (box29675_1_gram54_right.bind (run row29675Orientation.signs 15 0xb184b854b154b4a0a470b450b185b0947082908150814081803187408310)) = box29675_1_gram58_run0 := by decide +kernel

private theorem box29675_1_gram58_run : box29675_1_gram54_right.bind (run row29675Orientation.signs 15 0xb184b854b154b4a0a470b450b185b0947082908150814081803187408310) = box29675_1_gram58_run0 :=
  box29675_1_gram58_run0_eq

def box29675_1_gram58 : Tree 12 := .close 15 0xb184b854b154b4a0a470b450b185b0947082908150814081803187408310
private theorem box29675_1_gram58_checked : box29675_1_gram58.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram54_right = true :=
  Tree.checkToFrom_close_eq box29675_1_gram58_run (by decide +kernel)

def box29675_1_gram54 : Tree 12 := .split 25 0xb4858154b8915481b895b1858154805495815481b89581549581548181545481815454818154548181545481954181545481 0 8 (146647617682399) box29675_1_gram55 box29675_1_gram58
private theorem box29675_1_gram54_checked : box29675_1_gram54.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box29675_1_gram54_run box29675_1_gram54_left_eq box29675_1_gram54_right_eq box29675_1_gram55_checked box29675_1_gram58_checked

def box29675_1_gram22 : Tree 12 := .split 1 0x8740 1 8 (-62142239410325) box29675_1_gram23 box29675_1_gram54
private theorem box29675_1_gram22_checked : box29675_1_gram22.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box29675_1_gram22_run box29675_1_gram22_left_eq box29675_1_gram22_right_eq box29675_1_gram23_checked box29675_1_gram54_checked

def box29675_1_gram6 : Tree 12 := .split 0 0x0 0 8 (112005162850217) box29675_1_gram7 box29675_1_gram22
theorem box29675_1_gram6_checked : box29675_1_gram6.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box29675_1_gram6_run box29675_1_gram6_left_eq box29675_1_gram6_right_eq box29675_1_gram7_checked box29675_1_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
