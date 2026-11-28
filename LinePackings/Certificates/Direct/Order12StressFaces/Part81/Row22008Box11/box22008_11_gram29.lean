module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box11.Bounds

/-! # Gram checks for row 22008 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22008_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram1_right.bind (run row22008Orientation.signs 4 0x7120b397637273b8))).map Grid.toRows)
private def box22008_11_gram29_run0 : Option (Grid 12) := box22008_11_gram29_run0Rows.map Grid.ofRows
private theorem box22008_11_gram29_run0_eq : (box22008_11_gram1_right.bind (run row22008Orientation.signs 4 0x7120b397637273b8)) = box22008_11_gram29_run0 := by decide +kernel

private theorem box22008_11_gram29_run : box22008_11_gram1_right.bind (run row22008Orientation.signs 4 0x7120b397637273b8) = box22008_11_gram29_run0 :=
  box22008_11_gram29_run0_eq

private def box22008_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram29_run0 0 0 1 11 (70720473647379) false).map Grid.toRows)
private def box22008_11_gram29_left : Option (Grid 12) := box22008_11_gram29_leftRows.map Grid.ofRows
private theorem box22008_11_gram29_left_eq : splitChild? row22008Orientation.signs box22008_11_gram29_run0 0 0 1 11 (70720473647379) false = box22008_11_gram29_left := by decide +kernel

private def box22008_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram29_run0 0 0 1 11 (70720473647379) true).map Grid.toRows)
private def box22008_11_gram29_right : Option (Grid 12) := box22008_11_gram29_rightRows.map Grid.ofRows
private theorem box22008_11_gram29_right_eq : splitChild? row22008Orientation.signs box22008_11_gram29_run0 0 0 1 11 (70720473647379) true = box22008_11_gram29_right := by decide +kernel

private theorem box22008_11_gram30_run : box22008_11_gram29_left.bind (run row22008Orientation.signs 0 0x0) = box22008_11_gram29_left :=
  run_from_zero row22008Orientation.signs 0 box22008_11_gram29_left

private def box22008_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram29_left 0 0 3 11 (-97906617601886) false).map Grid.toRows)
private def box22008_11_gram30_left : Option (Grid 12) := box22008_11_gram30_leftRows.map Grid.ofRows
private theorem box22008_11_gram30_left_eq : splitChild? row22008Orientation.signs box22008_11_gram29_left 0 0 3 11 (-97906617601886) false = box22008_11_gram30_left := by decide +kernel

private def box22008_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram29_left 0 0 3 11 (-97906617601886) true).map Grid.toRows)
private def box22008_11_gram30_right : Option (Grid 12) := box22008_11_gram30_rightRows.map Grid.ofRows
private theorem box22008_11_gram30_right_eq : splitChild? row22008Orientation.signs box22008_11_gram29_left 0 0 3 11 (-97906617601886) true = box22008_11_gram30_right := by decide +kernel

private def box22008_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram30_left.bind (run row22008Orientation.signs 3 0xa283a3b8b083))).map Grid.toRows)
private def box22008_11_gram31_run0 : Option (Grid 12) := box22008_11_gram31_run0Rows.map Grid.ofRows
private theorem box22008_11_gram31_run0_eq : (box22008_11_gram30_left.bind (run row22008Orientation.signs 3 0xa283a3b8b083)) = box22008_11_gram31_run0 := by decide +kernel

private theorem box22008_11_gram31_run : box22008_11_gram30_left.bind (run row22008Orientation.signs 3 0xa283a3b8b083) = box22008_11_gram31_run0 :=
  box22008_11_gram31_run0_eq

private def box22008_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram31_run0 0 0 1 11 (49201382874853) false).map Grid.toRows)
private def box22008_11_gram31_left : Option (Grid 12) := box22008_11_gram31_leftRows.map Grid.ofRows
private theorem box22008_11_gram31_left_eq : splitChild? row22008Orientation.signs box22008_11_gram31_run0 0 0 1 11 (49201382874853) false = box22008_11_gram31_left := by decide +kernel

private def box22008_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram31_run0 0 0 1 11 (49201382874853) true).map Grid.toRows)
private def box22008_11_gram31_right : Option (Grid 12) := box22008_11_gram31_rightRows.map Grid.ofRows
private theorem box22008_11_gram31_right_eq : splitChild? row22008Orientation.signs box22008_11_gram31_run0 0 0 1 11 (49201382874853) true = box22008_11_gram31_right := by decide +kernel

private def box22008_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram31_left.bind (run row22008Orientation.signs 2 0x54b1b251))).map Grid.toRows)
private def box22008_11_gram32_run0 : Option (Grid 12) := box22008_11_gram32_run0Rows.map Grid.ofRows
private theorem box22008_11_gram32_run0_eq : (box22008_11_gram31_left.bind (run row22008Orientation.signs 2 0x54b1b251)) = box22008_11_gram32_run0 := by decide +kernel

private theorem box22008_11_gram32_run : box22008_11_gram31_left.bind (run row22008Orientation.signs 2 0x54b1b251) = box22008_11_gram32_run0 :=
  box22008_11_gram32_run0_eq

private def box22008_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram32_run0 0 0 3 11 (-115233580248817) false).map Grid.toRows)
private def box22008_11_gram32_left : Option (Grid 12) := box22008_11_gram32_leftRows.map Grid.ofRows
private theorem box22008_11_gram32_left_eq : splitChild? row22008Orientation.signs box22008_11_gram32_run0 0 0 3 11 (-115233580248817) false = box22008_11_gram32_left := by decide +kernel

private def box22008_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram32_run0 0 0 3 11 (-115233580248817) true).map Grid.toRows)
private def box22008_11_gram32_right : Option (Grid 12) := box22008_11_gram32_rightRows.map Grid.ofRows
private theorem box22008_11_gram32_right_eq : splitChild? row22008Orientation.signs box22008_11_gram32_run0 0 0 3 11 (-115233580248817) true = box22008_11_gram32_right := by decide +kernel

private def box22008_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram32_left.bind (run row22008Orientation.signs 32 0xa094a064a04343b140b1b061a690946061a4a064b4a343a24391405194a0b690a6909460a640b0839083a253b4a154a15081a0518051a5418031a693a193819391b3a0b3a9b8a3b891b898b381b3b031))).map Grid.toRows)
private def box22008_11_gram33_run0 : Option (Grid 12) := box22008_11_gram33_run0Rows.map Grid.ofRows
private theorem box22008_11_gram33_run0_eq : (box22008_11_gram32_left.bind (run row22008Orientation.signs 32 0xa094a064a04343b140b1b061a690946061a4a064b4a343a24391405194a0b690a6909460a640b0839083a253b4a154a15081a0518051a5418031a693a193819391b3a0b3a9b8a3b891b898b381b3b031)) = box22008_11_gram33_run0 := by decide +kernel

private def box22008_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram33_run0.bind (run row22008Orientation.signs 8 0xa094a064a04343b140b1b061a6909460))).map Grid.toRows)
private def box22008_11_gram33_run32 : Option (Grid 12) := box22008_11_gram33_run32Rows.map Grid.ofRows
private theorem box22008_11_gram33_run32_eq : (box22008_11_gram33_run0.bind (run row22008Orientation.signs 8 0xa094a064a04343b140b1b061a6909460)) = box22008_11_gram33_run32 := by decide +kernel

private theorem box22008_11_gram33_run : box22008_11_gram32_left.bind (run row22008Orientation.signs 40 0xa094a064a04343b140b1b061a690946061a4a064b4a343a24391405194a0b690a6909460a640b0839083a253b4a154a15081a0518051a5418031a693a193819391b3a0b3a9b8a3b891b898b381b3b031) = box22008_11_gram33_run32 :=
  run_from_eq row22008Orientation.signs 32 8 0xa094a064a04343b140b1b061a690946061a4a064b4a343a24391405194a0b690a6909460a640b0839083a253b4a154a15081a0518051a5418031a693a193819391b3a0b3a9b8a3b891b898b381b3b031 box22008_11_gram33_run0_eq (box22008_11_gram33_run32_eq)

def box22008_11_gram33 : Tree 12 := .close 40 0xa094a064a04343b140b1b061a690946061a4a064b4a343a24391405194a0b690a6909460a640b0839083a253b4a154a15081a0518051a5418031a693a193819391b3a0b3a9b8a3b891b898b381b3b031
private theorem box22008_11_gram33_checked : box22008_11_gram33.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box22008_11_gram33_run (by decide +kernel)

private def box22008_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram32_right.bind (run row22008Orientation.signs 31 0x43b554b3b4a354a343a243b154a14391b4a0946053baa1b891b381939083a253b052a5b1a0b180b1b4a1a051a541b210a3b8a1b891b898b391b381b3b031))).map Grid.toRows)
private def box22008_11_gram34_run0 : Option (Grid 12) := box22008_11_gram34_run0Rows.map Grid.ofRows
private theorem box22008_11_gram34_run0_eq : (box22008_11_gram32_right.bind (run row22008Orientation.signs 31 0x43b554b3b4a354a343a243b154a14391b4a0946053baa1b891b381939083a253b052a5b1a0b180b1b4a1a051a541b210a3b8a1b891b898b391b381b3b031)) = box22008_11_gram34_run0 := by decide +kernel

private theorem box22008_11_gram34_run : box22008_11_gram32_right.bind (run row22008Orientation.signs 31 0x43b554b3b4a354a343a243b154a14391b4a0946053baa1b891b381939083a253b052a5b1a0b180b1b4a1a051a541b210a3b8a1b891b898b391b381b3b031) = box22008_11_gram34_run0 :=
  box22008_11_gram34_run0_eq

def box22008_11_gram34 : Tree 12 := .close 31 0x43b554b3b4a354a343a243b154a14391b4a0946053baa1b891b381939083a253b052a5b1a0b180b1b4a1a051a541b210a3b8a1b891b898b391b381b3b031
private theorem box22008_11_gram34_checked : box22008_11_gram34.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box22008_11_gram34_run (by decide +kernel)

def box22008_11_gram32 : Tree 12 := .split 2 0x54b1b251 3 11 (-115233580248817) box22008_11_gram33 box22008_11_gram34
private theorem box22008_11_gram32_checked : box22008_11_gram32.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box22008_11_gram32_run box22008_11_gram32_left_eq box22008_11_gram32_right_eq box22008_11_gram33_checked box22008_11_gram34_checked

private def box22008_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram31_right.bind (run row22008Orientation.signs 1 0xb051))).map Grid.toRows)
private def box22008_11_gram35_run0 : Option (Grid 12) := box22008_11_gram35_run0Rows.map Grid.ofRows
private theorem box22008_11_gram35_run0_eq : (box22008_11_gram31_right.bind (run row22008Orientation.signs 1 0xb051)) = box22008_11_gram35_run0 := by decide +kernel

private theorem box22008_11_gram35_run : box22008_11_gram31_right.bind (run row22008Orientation.signs 1 0xb051) = box22008_11_gram35_run0 :=
  box22008_11_gram35_run0_eq

private def box22008_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram35_run0 0 0 3 11 (-115233580248817) false).map Grid.toRows)
private def box22008_11_gram35_left : Option (Grid 12) := box22008_11_gram35_leftRows.map Grid.ofRows
private theorem box22008_11_gram35_left_eq : splitChild? row22008Orientation.signs box22008_11_gram35_run0 0 0 3 11 (-115233580248817) false = box22008_11_gram35_left := by decide +kernel

private def box22008_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram35_run0 0 0 3 11 (-115233580248817) true).map Grid.toRows)
private def box22008_11_gram35_right : Option (Grid 12) := box22008_11_gram35_rightRows.map Grid.ofRows
private theorem box22008_11_gram35_right_eq : splitChild? row22008Orientation.signs box22008_11_gram35_run0 0 0 3 11 (-115233580248817) true = box22008_11_gram35_right := by decide +kernel

private def box22008_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram35_left.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083))).map Grid.toRows)
private def box22008_11_gram36_run0 : Option (Grid 12) := box22008_11_gram36_run0Rows.map Grid.ofRows
private theorem box22008_11_gram36_run0_eq : (box22008_11_gram35_left.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083)) = box22008_11_gram36_run0 := by decide +kernel

private theorem box22008_11_gram36_run : box22008_11_gram35_left.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083) = box22008_11_gram36_run0 :=
  box22008_11_gram36_run0_eq

private def box22008_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram36_run0 0 0 1 11 (59960928261116) false).map Grid.toRows)
private def box22008_11_gram36_left : Option (Grid 12) := box22008_11_gram36_leftRows.map Grid.ofRows
private theorem box22008_11_gram36_left_eq : splitChild? row22008Orientation.signs box22008_11_gram36_run0 0 0 1 11 (59960928261116) false = box22008_11_gram36_left := by decide +kernel

private def box22008_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram36_run0 0 0 1 11 (59960928261116) true).map Grid.toRows)
private def box22008_11_gram36_right : Option (Grid 12) := box22008_11_gram36_rightRows.map Grid.ofRows
private theorem box22008_11_gram36_right_eq : splitChild? row22008Orientation.signs box22008_11_gram36_run0 0 0 1 11 (59960928261116) true = box22008_11_gram36_right := by decide +kernel

private def box22008_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram36_left.bind (run row22008Orientation.signs 30 0xa094a04343b1a0b1b4a14391b4609460a164a19340b161b0b4a094a0b690a690b49091b3a0b39083a0b180b191b0a1b881b3a083908380b1b051b031))).map Grid.toRows)
private def box22008_11_gram37_run0 : Option (Grid 12) := box22008_11_gram37_run0Rows.map Grid.ofRows
private theorem box22008_11_gram37_run0_eq : (box22008_11_gram36_left.bind (run row22008Orientation.signs 30 0xa094a04343b1a0b1b4a14391b4609460a164a19340b161b0b4a094a0b690a690b49091b3a0b39083a0b180b191b0a1b881b3a083908380b1b051b031)) = box22008_11_gram37_run0 := by decide +kernel

private theorem box22008_11_gram37_run : box22008_11_gram36_left.bind (run row22008Orientation.signs 30 0xa094a04343b1a0b1b4a14391b4609460a164a19340b161b0b4a094a0b690a690b49091b3a0b39083a0b180b191b0a1b881b3a083908380b1b051b031) = box22008_11_gram37_run0 :=
  box22008_11_gram37_run0_eq

def box22008_11_gram37 : Tree 12 := .close 30 0xa094a04343b1a0b1b4a14391b4609460a164a19340b161b0b4a094a0b690a690b49091b3a0b39083a0b180b191b0a1b881b3a083908380b1b051b031
private theorem box22008_11_gram37_checked : box22008_11_gram37.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box22008_11_gram37_run (by decide +kernel)

private def box22008_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram36_right.bind (run row22008Orientation.signs 10 0x80b1b08380b163b9b083b690a1b8908380b1b051))).map Grid.toRows)
private def box22008_11_gram38_run0 : Option (Grid 12) := box22008_11_gram38_run0Rows.map Grid.ofRows
private theorem box22008_11_gram38_run0_eq : (box22008_11_gram36_right.bind (run row22008Orientation.signs 10 0x80b1b08380b163b9b083b690a1b8908380b1b051)) = box22008_11_gram38_run0 := by decide +kernel

private theorem box22008_11_gram38_run : box22008_11_gram36_right.bind (run row22008Orientation.signs 10 0x80b1b08380b163b9b083b690a1b8908380b1b051) = box22008_11_gram38_run0 :=
  box22008_11_gram38_run0_eq

private def box22008_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram38_run0 0 0 3 11 (-123897061572282) false).map Grid.toRows)
private def box22008_11_gram38_left : Option (Grid 12) := box22008_11_gram38_leftRows.map Grid.ofRows
private theorem box22008_11_gram38_left_eq : splitChild? row22008Orientation.signs box22008_11_gram38_run0 0 0 3 11 (-123897061572282) false = box22008_11_gram38_left := by decide +kernel

private def box22008_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram38_run0 0 0 3 11 (-123897061572282) true).map Grid.toRows)
private def box22008_11_gram38_right : Option (Grid 12) := box22008_11_gram38_rightRows.map Grid.ofRows
private theorem box22008_11_gram38_right_eq : splitChild? row22008Orientation.signs box22008_11_gram38_run0 0 0 3 11 (-123897061572282) true = box22008_11_gram38_right := by decide +kernel

private def box22008_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram38_left.bind (run row22008Orientation.signs 32 0x9032926161909160213092103210219661a492a39083a253a5b180916091a6906190916021303210219661a4a094a164908394a0a69080a9a094a064a690a064a69061909460a1b8a0b392a3a69381939183b083a0839083a253a5b1a9b8a3b898b391b380b3b083))).map Grid.toRows)
private def box22008_11_gram39_run0 : Option (Grid 12) := box22008_11_gram39_run0Rows.map Grid.ofRows
private theorem box22008_11_gram39_run0_eq : (box22008_11_gram38_left.bind (run row22008Orientation.signs 32 0x9032926161909160213092103210219661a492a39083a253a5b180916091a6906190916021303210219661a4a094a164908394a0a69080a9a094a064a690a064a69061909460a1b8a0b392a3a69381939183b083a0839083a253a5b1a9b8a3b898b391b380b3b083)) = box22008_11_gram39_run0 := by decide +kernel

private def box22008_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram39_run0.bind (run row22008Orientation.signs 20 0x9032926161909160213092103210219661a492a39083a253a5b180916091a6906190916021303210))).map Grid.toRows)
private def box22008_11_gram39_run32 : Option (Grid 12) := box22008_11_gram39_run32Rows.map Grid.ofRows
private theorem box22008_11_gram39_run32_eq : (box22008_11_gram39_run0.bind (run row22008Orientation.signs 20 0x9032926161909160213092103210219661a492a39083a253a5b180916091a6906190916021303210)) = box22008_11_gram39_run32 := by decide +kernel

private theorem box22008_11_gram39_run : box22008_11_gram38_left.bind (run row22008Orientation.signs 52 0x9032926161909160213092103210219661a492a39083a253a5b180916091a6906190916021303210219661a4a094a164908394a0a69080a9a094a064a690a064a69061909460a1b8a0b392a3a69381939183b083a0839083a253a5b1a9b8a3b898b391b380b3b083) = box22008_11_gram39_run32 :=
  run_from_eq row22008Orientation.signs 32 20 0x9032926161909160213092103210219661a492a39083a253a5b180916091a6906190916021303210219661a4a094a164908394a0a69080a9a094a064a690a064a69061909460a1b8a0b392a3a69381939183b083a0839083a253a5b1a9b8a3b898b391b380b3b083 box22008_11_gram39_run0_eq (box22008_11_gram39_run32_eq)

def box22008_11_gram39 : Tree 12 := .close 52 0x9032926161909160213092103210219661a492a39083a253a5b180916091a6906190916021303210219661a4a094a164908394a0a69080a9a094a064a690a064a69061909460a1b8a0b392a3a69381939183b083a0839083a253a5b1a9b8a3b898b391b380b3b083
private theorem box22008_11_gram39_checked : box22008_11_gram39.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box22008_11_gram39_run (by decide +kernel)

private def box22008_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram38_right.bind (run row22008Orientation.signs 13 0xa164a1b361b0b690a690a9b8a3b898b3a0b3a083908380b1b031))).map Grid.toRows)
private def box22008_11_gram40_run0 : Option (Grid 12) := box22008_11_gram40_run0Rows.map Grid.ofRows
private theorem box22008_11_gram40_run0_eq : (box22008_11_gram38_right.bind (run row22008Orientation.signs 13 0xa164a1b361b0b690a690a9b8a3b898b3a0b3a083908380b1b031)) = box22008_11_gram40_run0 := by decide +kernel

private theorem box22008_11_gram40_run : box22008_11_gram38_right.bind (run row22008Orientation.signs 13 0xa164a1b361b0b690a690a9b8a3b898b3a0b3a083908380b1b031) = box22008_11_gram40_run0 :=
  box22008_11_gram40_run0_eq

def box22008_11_gram40 : Tree 12 := .close 13 0xa164a1b361b0b690a690a9b8a3b898b3a0b3a083908380b1b031
private theorem box22008_11_gram40_checked : box22008_11_gram40.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box22008_11_gram40_run (by decide +kernel)

def box22008_11_gram38 : Tree 12 := .split 10 0x80b1b08380b163b9b083b690a1b8908380b1b051 3 11 (-123897061572282) box22008_11_gram39 box22008_11_gram40
private theorem box22008_11_gram38_checked : box22008_11_gram38.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box22008_11_gram38_run box22008_11_gram38_left_eq box22008_11_gram38_right_eq box22008_11_gram39_checked box22008_11_gram40_checked

def box22008_11_gram36 : Tree 12 := .split 4 0xa9b8a3b898b3b083 1 11 (59960928261116) box22008_11_gram37 box22008_11_gram38
private theorem box22008_11_gram36_checked : box22008_11_gram36.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box22008_11_gram36_run box22008_11_gram36_left_eq box22008_11_gram36_right_eq box22008_11_gram37_checked box22008_11_gram38_checked

private def box22008_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram35_right.bind (run row22008Orientation.signs 24 0x43b1b4a143a143a0b4909460a164a064a19340b161b0b4a0b690a69091b3a0b3a083908391b0a9b8a3b898b380b3b031))).map Grid.toRows)
private def box22008_11_gram41_run0 : Option (Grid 12) := box22008_11_gram41_run0Rows.map Grid.ofRows
private theorem box22008_11_gram41_run0_eq : (box22008_11_gram35_right.bind (run row22008Orientation.signs 24 0x43b1b4a143a143a0b4909460a164a064a19340b161b0b4a0b690a69091b3a0b3a083908391b0a9b8a3b898b380b3b031)) = box22008_11_gram41_run0 := by decide +kernel

private theorem box22008_11_gram41_run : box22008_11_gram35_right.bind (run row22008Orientation.signs 24 0x43b1b4a143a143a0b4909460a164a064a19340b161b0b4a0b690a69091b3a0b3a083908391b0a9b8a3b898b380b3b031) = box22008_11_gram41_run0 :=
  box22008_11_gram41_run0_eq

def box22008_11_gram41 : Tree 12 := .close 24 0x43b1b4a143a143a0b4909460a164a064a19340b161b0b4a0b690a69091b3a0b3a083908391b0a9b8a3b898b380b3b031
private theorem box22008_11_gram41_checked : box22008_11_gram41.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box22008_11_gram41_run (by decide +kernel)

def box22008_11_gram35 : Tree 12 := .split 1 0xb051 3 11 (-115233580248817) box22008_11_gram36 box22008_11_gram41
private theorem box22008_11_gram35_checked : box22008_11_gram35.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box22008_11_gram35_run box22008_11_gram35_left_eq box22008_11_gram35_right_eq box22008_11_gram36_checked box22008_11_gram41_checked

def box22008_11_gram31 : Tree 12 := .split 3 0xa283a3b8b083 1 11 (49201382874853) box22008_11_gram32 box22008_11_gram35
private theorem box22008_11_gram31_checked : box22008_11_gram31.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box22008_11_gram31_run box22008_11_gram31_left_eq box22008_11_gram31_right_eq box22008_11_gram32_checked box22008_11_gram35_checked

private def box22008_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram30_right.bind (run row22008Orientation.signs 7 0xb983987373b973b8b7a8a79898b3))).map Grid.toRows)
private def box22008_11_gram42_run0 : Option (Grid 12) := box22008_11_gram42_run0Rows.map Grid.ofRows
private theorem box22008_11_gram42_run0_eq : (box22008_11_gram30_right.bind (run row22008Orientation.signs 7 0xb983987373b973b8b7a8a79898b3)) = box22008_11_gram42_run0 := by decide +kernel

private theorem box22008_11_gram42_run : box22008_11_gram30_right.bind (run row22008Orientation.signs 7 0xb983987373b973b8b7a8a79898b3) = box22008_11_gram42_run0 :=
  box22008_11_gram42_run0_eq

def box22008_11_gram42 : Tree 12 := .close 7 0xb983987373b973b8b7a8a79898b3
private theorem box22008_11_gram42_checked : box22008_11_gram42.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box22008_11_gram42_run (by decide +kernel)

def box22008_11_gram30 : Tree 12 := .split 0 0x0 3 11 (-97906617601886) box22008_11_gram31 box22008_11_gram42
private theorem box22008_11_gram30_checked : box22008_11_gram30.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box22008_11_gram30_run box22008_11_gram30_left_eq box22008_11_gram30_right_eq box22008_11_gram31_checked box22008_11_gram42_checked

private theorem box22008_11_gram43_run : box22008_11_gram29_right.bind (run row22008Orientation.signs 0 0x0) = box22008_11_gram29_right :=
  run_from_zero row22008Orientation.signs 0 box22008_11_gram29_right

private def box22008_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram29_right 0 0 3 11 (-97906617601886) false).map Grid.toRows)
private def box22008_11_gram43_left : Option (Grid 12) := box22008_11_gram43_leftRows.map Grid.ofRows
private theorem box22008_11_gram43_left_eq : splitChild? row22008Orientation.signs box22008_11_gram29_right 0 0 3 11 (-97906617601886) false = box22008_11_gram43_left := by decide +kernel

private def box22008_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram29_right 0 0 3 11 (-97906617601886) true).map Grid.toRows)
private def box22008_11_gram43_right : Option (Grid 12) := box22008_11_gram43_rightRows.map Grid.ofRows
private theorem box22008_11_gram43_right_eq : splitChild? row22008Orientation.signs box22008_11_gram29_right 0 0 3 11 (-97906617601886) true = box22008_11_gram43_right := by decide +kernel

private def box22008_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram43_left.bind (run row22008Orientation.signs 2 0xa283a3b8))).map Grid.toRows)
private def box22008_11_gram44_run0 : Option (Grid 12) := box22008_11_gram44_run0Rows.map Grid.ofRows
private theorem box22008_11_gram44_run0_eq : (box22008_11_gram43_left.bind (run row22008Orientation.signs 2 0xa283a3b8)) = box22008_11_gram44_run0 := by decide +kernel

private theorem box22008_11_gram44_run : box22008_11_gram43_left.bind (run row22008Orientation.signs 2 0xa283a3b8) = box22008_11_gram44_run0 :=
  box22008_11_gram44_run0_eq

private def box22008_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram44_run0 0 0 1 11 (92239564419905) false).map Grid.toRows)
private def box22008_11_gram44_left : Option (Grid 12) := box22008_11_gram44_leftRows.map Grid.ofRows
private theorem box22008_11_gram44_left_eq : splitChild? row22008Orientation.signs box22008_11_gram44_run0 0 0 1 11 (92239564419905) false = box22008_11_gram44_left := by decide +kernel

private def box22008_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram44_run0 0 0 1 11 (92239564419905) true).map Grid.toRows)
private def box22008_11_gram44_right : Option (Grid 12) := box22008_11_gram44_rightRows.map Grid.ofRows
private theorem box22008_11_gram44_right_eq : splitChild? row22008Orientation.signs box22008_11_gram44_run0 0 0 1 11 (92239564419905) true = box22008_11_gram44_right := by decide +kernel

private theorem box22008_11_gram45_run : box22008_11_gram44_left.bind (run row22008Orientation.signs 0 0x0) = box22008_11_gram44_left :=
  run_from_zero row22008Orientation.signs 0 box22008_11_gram44_left

private def box22008_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram44_left 0 0 3 11 (-115233580248817) false).map Grid.toRows)
private def box22008_11_gram45_left : Option (Grid 12) := box22008_11_gram45_leftRows.map Grid.ofRows
private theorem box22008_11_gram45_left_eq : splitChild? row22008Orientation.signs box22008_11_gram44_left 0 0 3 11 (-115233580248817) false = box22008_11_gram45_left := by decide +kernel

private def box22008_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram44_left 0 0 3 11 (-115233580248817) true).map Grid.toRows)
private def box22008_11_gram45_right : Option (Grid 12) := box22008_11_gram45_rightRows.map Grid.ofRows
private theorem box22008_11_gram45_right_eq : splitChild? row22008Orientation.signs box22008_11_gram44_left 0 0 3 11 (-115233580248817) true = box22008_11_gram45_right := by decide +kernel

private def box22008_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram45_left.bind (run row22008Orientation.signs 5 0xb0838091a3b898b391b3))).map Grid.toRows)
private def box22008_11_gram46_run0 : Option (Grid 12) := box22008_11_gram46_run0Rows.map Grid.ofRows
private theorem box22008_11_gram46_run0_eq : (box22008_11_gram45_left.bind (run row22008Orientation.signs 5 0xb0838091a3b898b391b3)) = box22008_11_gram46_run0 := by decide +kernel

private theorem box22008_11_gram46_run : box22008_11_gram45_left.bind (run row22008Orientation.signs 5 0xb0838091a3b898b391b3) = box22008_11_gram46_run0 :=
  box22008_11_gram46_run0_eq

private def box22008_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram46_run0 0 0 1 11 (81480019033642) false).map Grid.toRows)
private def box22008_11_gram46_left : Option (Grid 12) := box22008_11_gram46_leftRows.map Grid.ofRows
private theorem box22008_11_gram46_left_eq : splitChild? row22008Orientation.signs box22008_11_gram46_run0 0 0 1 11 (81480019033642) false = box22008_11_gram46_left := by decide +kernel

private def box22008_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram46_run0 0 0 1 11 (81480019033642) true).map Grid.toRows)
private def box22008_11_gram46_right : Option (Grid 12) := box22008_11_gram46_rightRows.map Grid.ofRows
private theorem box22008_11_gram46_right_eq : splitChild? row22008Orientation.signs box22008_11_gram46_run0 0 0 1 11 (81480019033642) true = box22008_11_gram46_right := by decide +kernel

private def box22008_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram46_left.bind (run row22008Orientation.signs 2 0xa1b8b051))).map Grid.toRows)
private def box22008_11_gram47_run0 : Option (Grid 12) := box22008_11_gram47_run0Rows.map Grid.ofRows
private theorem box22008_11_gram47_run0_eq : (box22008_11_gram46_left.bind (run row22008Orientation.signs 2 0xa1b8b051)) = box22008_11_gram47_run0 := by decide +kernel

private theorem box22008_11_gram47_run : box22008_11_gram46_left.bind (run row22008Orientation.signs 2 0xa1b8b051) = box22008_11_gram47_run0 :=
  box22008_11_gram47_run0_eq

private def box22008_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram47_run0 0 0 3 11 (-123897061572282) false).map Grid.toRows)
private def box22008_11_gram47_left : Option (Grid 12) := box22008_11_gram47_leftRows.map Grid.ofRows
private theorem box22008_11_gram47_left_eq : splitChild? row22008Orientation.signs box22008_11_gram47_run0 0 0 3 11 (-123897061572282) false = box22008_11_gram47_left := by decide +kernel

private def box22008_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram47_run0 0 0 3 11 (-123897061572282) true).map Grid.toRows)
private def box22008_11_gram47_right : Option (Grid 12) := box22008_11_gram47_rightRows.map Grid.ofRows
private theorem box22008_11_gram47_right_eq : splitChild? row22008Orientation.signs box22008_11_gram47_run0 0 0 3 11 (-123897061572282) true = box22008_11_gram47_right := by decide +kernel

private def box22008_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram47_left.bind (run row22008Orientation.signs 32 0x7621619021307120321071a9219691a461a4a19492a3a23194a0a690619094609160213032102196a27691a461a4a194a094a16492a3a693a253a5b17091409194a0a790a69061909460a1b871b8a094a5b3a0b381939183a08390839460a9b8a3b898b391b380b3b083908380b1b031))).map Grid.toRows)
private def box22008_11_gram48_run0 : Option (Grid 12) := box22008_11_gram48_run0Rows.map Grid.ofRows
private theorem box22008_11_gram48_run0_eq : (box22008_11_gram47_left.bind (run row22008Orientation.signs 32 0x7621619021307120321071a9219691a461a4a19492a3a23194a0a690619094609160213032102196a27691a461a4a194a094a16492a3a693a253a5b17091409194a0a790a69061909460a1b871b8a094a5b3a0b381939183a08390839460a9b8a3b898b391b380b3b083908380b1b031)) = box22008_11_gram48_run0 := by decide +kernel

private def box22008_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram48_run0.bind (run row22008Orientation.signs 24 0x7621619021307120321071a9219691a461a4a19492a3a23194a0a690619094609160213032102196a27691a461a4a194))).map Grid.toRows)
private def box22008_11_gram48_run32 : Option (Grid 12) := box22008_11_gram48_run32Rows.map Grid.ofRows
private theorem box22008_11_gram48_run32_eq : (box22008_11_gram48_run0.bind (run row22008Orientation.signs 24 0x7621619021307120321071a9219691a461a4a19492a3a23194a0a690619094609160213032102196a27691a461a4a194)) = box22008_11_gram48_run32 := by decide +kernel

private theorem box22008_11_gram48_run : box22008_11_gram47_left.bind (run row22008Orientation.signs 56 0x7621619021307120321071a9219691a461a4a19492a3a23194a0a690619094609160213032102196a27691a461a4a194a094a16492a3a693a253a5b17091409194a0a790a69061909460a1b871b8a094a5b3a0b381939183a08390839460a9b8a3b898b391b380b3b083908380b1b031) = box22008_11_gram48_run32 :=
  run_from_eq row22008Orientation.signs 32 24 0x7621619021307120321071a9219691a461a4a19492a3a23194a0a690619094609160213032102196a27691a461a4a194a094a16492a3a693a253a5b17091409194a0a790a69061909460a1b871b8a094a5b3a0b381939183a08390839460a9b8a3b898b391b380b3b083908380b1b031 box22008_11_gram48_run0_eq (box22008_11_gram48_run32_eq)

def box22008_11_gram48 : Tree 12 := .close 56 0x7621619021307120321071a9219691a461a4a19492a3a23194a0a690619094609160213032102196a27691a461a4a194a094a16492a3a693a253a5b17091409194a0a790a69061909460a1b871b8a094a5b3a0b381939183a08390839460a9b8a3b898b391b380b3b083908380b1b031
private theorem box22008_11_gram48_checked : box22008_11_gram48.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box22008_11_gram48_run (by decide +kernel)

private def box22008_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram47_right.bind (run row22008Orientation.signs 32 0x926494a392a342a3a253a24343a2a5b1a231432194a043909460213032102196a194a16492a340916190916021303210219661a492a3a253a5b1a6906190916061a4a094a164a69061909460a0b39183b083a0839083a273a253a5b173b9a9b8a3b873b8a798a9b398b3a1b391b380b3))).map Grid.toRows)
private def box22008_11_gram49_run0 : Option (Grid 12) := box22008_11_gram49_run0Rows.map Grid.ofRows
private theorem box22008_11_gram49_run0_eq : (box22008_11_gram47_right.bind (run row22008Orientation.signs 32 0x926494a392a342a3a253a24343a2a5b1a231432194a043909460213032102196a194a16492a340916190916021303210219661a492a3a253a5b1a6906190916061a4a094a164a69061909460a0b39183b083a0839083a273a253a5b173b9a9b8a3b873b8a798a9b398b3a1b391b380b3)) = box22008_11_gram49_run0 := by decide +kernel

private def box22008_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram49_run0.bind (run row22008Orientation.signs 24 0x926494a392a342a3a253a24343a2a5b1a231432194a043909460213032102196a194a16492a340916190916021303210))).map Grid.toRows)
private def box22008_11_gram49_run32 : Option (Grid 12) := box22008_11_gram49_run32Rows.map Grid.ofRows
private theorem box22008_11_gram49_run32_eq : (box22008_11_gram49_run0.bind (run row22008Orientation.signs 24 0x926494a392a342a3a253a24343a2a5b1a231432194a043909460213032102196a194a16492a340916190916021303210)) = box22008_11_gram49_run32 := by decide +kernel

private theorem box22008_11_gram49_run : box22008_11_gram47_right.bind (run row22008Orientation.signs 56 0x926494a392a342a3a253a24343a2a5b1a231432194a043909460213032102196a194a16492a340916190916021303210219661a492a3a253a5b1a6906190916061a4a094a164a69061909460a0b39183b083a0839083a273a253a5b173b9a9b8a3b873b8a798a9b398b3a1b391b380b3) = box22008_11_gram49_run32 :=
  run_from_eq row22008Orientation.signs 32 24 0x926494a392a342a3a253a24343a2a5b1a231432194a043909460213032102196a194a16492a340916190916021303210219661a492a3a253a5b1a6906190916061a4a094a164a69061909460a0b39183b083a0839083a273a253a5b173b9a9b8a3b873b8a798a9b398b3a1b391b380b3 box22008_11_gram49_run0_eq (box22008_11_gram49_run32_eq)

def box22008_11_gram49 : Tree 12 := .close 56 0x926494a392a342a3a253a24343a2a5b1a231432194a043909460213032102196a194a16492a340916190916021303210219661a492a3a253a5b1a6906190916061a4a094a164a69061909460a0b39183b083a0839083a273a253a5b173b9a9b8a3b873b8a798a9b398b3a1b391b380b3
private theorem box22008_11_gram49_checked : box22008_11_gram49.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box22008_11_gram49_run (by decide +kernel)

def box22008_11_gram47 : Tree 12 := .split 2 0xa1b8b051 3 11 (-123897061572282) box22008_11_gram48 box22008_11_gram49
private theorem box22008_11_gram47_checked : box22008_11_gram47.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box22008_11_gram47_run box22008_11_gram47_left_eq box22008_11_gram47_right_eq box22008_11_gram48_checked box22008_11_gram49_checked

private def box22008_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram46_right.bind (run row22008Orientation.signs 12 0x946021303210a08390832153a7b171b5a1b371b380b3b031))).map Grid.toRows)
private def box22008_11_gram50_run0 : Option (Grid 12) := box22008_11_gram50_run0Rows.map Grid.ofRows
private theorem box22008_11_gram50_run0_eq : (box22008_11_gram46_right.bind (run row22008Orientation.signs 12 0x946021303210a08390832153a7b171b5a1b371b380b3b031)) = box22008_11_gram50_run0 := by decide +kernel

private theorem box22008_11_gram50_run : box22008_11_gram46_right.bind (run row22008Orientation.signs 12 0x946021303210a08390832153a7b171b5a1b371b380b3b031) = box22008_11_gram50_run0 :=
  box22008_11_gram50_run0_eq

private def box22008_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram50_run0 0 0 3 11 (-123897061572282) false).map Grid.toRows)
private def box22008_11_gram50_left : Option (Grid 12) := box22008_11_gram50_leftRows.map Grid.ofRows
private theorem box22008_11_gram50_left_eq : splitChild? row22008Orientation.signs box22008_11_gram50_run0 0 0 3 11 (-123897061572282) false = box22008_11_gram50_left := by decide +kernel

private def box22008_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram50_run0 0 0 3 11 (-123897061572282) true).map Grid.toRows)
private def box22008_11_gram50_right : Option (Grid 12) := box22008_11_gram50_rightRows.map Grid.ofRows
private theorem box22008_11_gram50_right_eq : splitChild? row22008Orientation.signs box22008_11_gram50_run0 0 0 3 11 (-123897061572282) true = box22008_11_gram50_right := by decide +kernel

private def box22008_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram50_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_11_gram51_run0 : Option (Grid 12) := box22008_11_gram51_run0Rows.map Grid.ofRows
private theorem box22008_11_gram51_run0_eq : (box22008_11_gram50_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_11_gram51_run0 := by decide +kernel

private theorem box22008_11_gram51_run : box22008_11_gram50_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_11_gram51_run0 :=
  box22008_11_gram51_run0_eq

def box22008_11_gram51 : Tree 12 := .close 1 0xb031
private theorem box22008_11_gram51_checked : box22008_11_gram51.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box22008_11_gram51_run (by decide +kernel)

private def box22008_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram50_right.bind (run row22008Orientation.signs 32 0xa342a2314231432121303210219661a4a19492a39183a273a25343a2a5b1a23194a0a6906190946021303210a1b8219661a4a194a094a16492a381939183a273607273b14091b781a6906190946021303210a1b8219661a4a094a0b370b392a3819391839083a273a2536072a5b173b1b7815371a69021303210a9b8a3b873b8a1b898b391b381b371b3a0b370b3b083215373b121303210))).map Grid.toRows)
private def box22008_11_gram52_run0 : Option (Grid 12) := box22008_11_gram52_run0Rows.map Grid.ofRows
private theorem box22008_11_gram52_run0_eq : (box22008_11_gram50_right.bind (run row22008Orientation.signs 32 0xa342a2314231432121303210219661a4a19492a39183a273a25343a2a5b1a23194a0a6906190946021303210a1b8219661a4a194a094a16492a381939183a273607273b14091b781a6906190946021303210a1b8219661a4a094a0b370b392a3819391839083a273a2536072a5b173b1b7815371a69021303210a9b8a3b873b8a1b898b391b381b371b3a0b370b3b083215373b121303210)) = box22008_11_gram52_run0 := by decide +kernel

private def box22008_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram52_run0.bind (run row22008Orientation.signs 32 0xa342a2314231432121303210219661a4a19492a39183a273a25343a2a5b1a23194a0a6906190946021303210a1b8219661a4a194a094a16492a381939183a273607273b14091b781a6906190946021303210a1b8219661a4))).map Grid.toRows)
private def box22008_11_gram52_run32 : Option (Grid 12) := box22008_11_gram52_run32Rows.map Grid.ofRows
private theorem box22008_11_gram52_run32_eq : (box22008_11_gram52_run0.bind (run row22008Orientation.signs 32 0xa342a2314231432121303210219661a4a19492a39183a273a25343a2a5b1a23194a0a6906190946021303210a1b8219661a4a194a094a16492a381939183a273607273b14091b781a6906190946021303210a1b8219661a4)) = box22008_11_gram52_run32 := by decide +kernel

private def box22008_11_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram52_run32.bind (run row22008Orientation.signs 12 0xa342a2314231432121303210219661a4a19492a39183a273))).map Grid.toRows)
private def box22008_11_gram52_run64 : Option (Grid 12) := box22008_11_gram52_run64Rows.map Grid.ofRows
private theorem box22008_11_gram52_run64_eq : (box22008_11_gram52_run32.bind (run row22008Orientation.signs 12 0xa342a2314231432121303210219661a4a19492a39183a273)) = box22008_11_gram52_run64 := by decide +kernel

private theorem box22008_11_gram52_run : box22008_11_gram50_right.bind (run row22008Orientation.signs 76 0xa342a2314231432121303210219661a4a19492a39183a273a25343a2a5b1a23194a0a6906190946021303210a1b8219661a4a194a094a16492a381939183a273607273b14091b781a6906190946021303210a1b8219661a4a094a0b370b392a3819391839083a273a2536072a5b173b1b7815371a69021303210a9b8a3b873b8a1b898b391b381b371b3a0b370b3b083215373b121303210) = box22008_11_gram52_run64 :=
  run_from_eq row22008Orientation.signs 32 44 0xa342a2314231432121303210219661a4a19492a39183a273a25343a2a5b1a23194a0a6906190946021303210a1b8219661a4a194a094a16492a381939183a273607273b14091b781a6906190946021303210a1b8219661a4a094a0b370b392a3819391839083a273a2536072a5b173b1b7815371a69021303210a9b8a3b873b8a1b898b391b381b371b3a0b370b3b083215373b121303210 box22008_11_gram52_run0_eq (run_from_eq row22008Orientation.signs 32 12 0xa342a2314231432121303210219661a4a19492a39183a273a25343a2a5b1a23194a0a6906190946021303210a1b8219661a4a194a094a16492a381939183a273607273b14091b781a6906190946021303210a1b8219661a4 box22008_11_gram52_run32_eq (box22008_11_gram52_run64_eq))

def box22008_11_gram52 : Tree 12 := .close 76 0xa342a2314231432121303210219661a4a19492a39183a273a25343a2a5b1a23194a0a6906190946021303210a1b8219661a4a194a094a16492a381939183a273607273b14091b781a6906190946021303210a1b8219661a4a094a0b370b392a3819391839083a273a2536072a5b173b1b7815371a69021303210a9b8a3b873b8a1b898b391b381b371b3a0b370b3b083215373b121303210
private theorem box22008_11_gram52_checked : box22008_11_gram52.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box22008_11_gram52_run (by decide +kernel)

def box22008_11_gram50 : Tree 12 := .split 12 0x946021303210a08390832153a7b171b5a1b371b380b3b031 3 11 (-123897061572282) box22008_11_gram51 box22008_11_gram52
private theorem box22008_11_gram50_checked : box22008_11_gram50.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram46_right = true :=
  Tree.checkToFrom_split_eq box22008_11_gram50_run box22008_11_gram50_left_eq box22008_11_gram50_right_eq box22008_11_gram51_checked box22008_11_gram52_checked

def box22008_11_gram46 : Tree 12 := .split 5 0xb0838091a3b898b391b3 1 11 (81480019033642) box22008_11_gram47 box22008_11_gram50
private theorem box22008_11_gram46_checked : box22008_11_gram46.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box22008_11_gram46_run box22008_11_gram46_left_eq box22008_11_gram46_right_eq box22008_11_gram47_checked box22008_11_gram50_checked

private def box22008_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram45_right.bind (run row22008Orientation.signs 6 0x637273b9a3b873b898b3b083))).map Grid.toRows)
private def box22008_11_gram53_run0 : Option (Grid 12) := box22008_11_gram53_run0Rows.map Grid.ofRows
private theorem box22008_11_gram53_run0_eq : (box22008_11_gram45_right.bind (run row22008Orientation.signs 6 0x637273b9a3b873b898b3b083)) = box22008_11_gram53_run0 := by decide +kernel

private theorem box22008_11_gram53_run : box22008_11_gram45_right.bind (run row22008Orientation.signs 6 0x637273b9a3b873b898b3b083) = box22008_11_gram53_run0 :=
  box22008_11_gram53_run0_eq

private def box22008_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram53_run0 0 0 1 11 (81480019033642) false).map Grid.toRows)
private def box22008_11_gram53_left : Option (Grid 12) := box22008_11_gram53_leftRows.map Grid.ofRows
private theorem box22008_11_gram53_left_eq : splitChild? row22008Orientation.signs box22008_11_gram53_run0 0 0 1 11 (81480019033642) false = box22008_11_gram53_left := by decide +kernel

private def box22008_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram53_run0 0 0 1 11 (81480019033642) true).map Grid.toRows)
private def box22008_11_gram53_right : Option (Grid 12) := box22008_11_gram53_rightRows.map Grid.ofRows
private theorem box22008_11_gram53_right_eq : splitChild? row22008Orientation.signs box22008_11_gram53_run0 0 0 1 11 (81480019033642) true = box22008_11_gram53_right := by decide +kernel

private def box22008_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram53_left.bind (run row22008Orientation.signs 20 0xa690a0b3b083a0839083a273a253b4a1a051a7b3a1b380b3b083a5b180b180b9a1b881b350b1b051))).map Grid.toRows)
private def box22008_11_gram54_run0 : Option (Grid 12) := box22008_11_gram54_run0Rows.map Grid.ofRows
private theorem box22008_11_gram54_run0_eq : (box22008_11_gram53_left.bind (run row22008Orientation.signs 20 0xa690a0b3b083a0839083a273a253b4a1a051a7b3a1b380b3b083a5b180b180b9a1b881b350b1b051)) = box22008_11_gram54_run0 := by decide +kernel

private theorem box22008_11_gram54_run : box22008_11_gram53_left.bind (run row22008Orientation.signs 20 0xa690a0b3b083a0839083a273a253b4a1a051a7b3a1b380b3b083a5b180b180b9a1b881b350b1b051) = box22008_11_gram54_run0 :=
  box22008_11_gram54_run0_eq

private def box22008_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram54_run0 0 0 3 11 (-106570098925352) false).map Grid.toRows)
private def box22008_11_gram54_left : Option (Grid 12) := box22008_11_gram54_leftRows.map Grid.ofRows
private theorem box22008_11_gram54_left_eq : splitChild? row22008Orientation.signs box22008_11_gram54_run0 0 0 3 11 (-106570098925352) false = box22008_11_gram54_left := by decide +kernel

private def box22008_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram54_run0 0 0 3 11 (-106570098925352) true).map Grid.toRows)
private def box22008_11_gram54_right : Option (Grid 12) := box22008_11_gram54_rightRows.map Grid.ofRows
private theorem box22008_11_gram54_right_eq : splitChild? row22008Orientation.signs box22008_11_gram54_run0 0 0 3 11 (-106570098925352) true = box22008_11_gram54_right := by decide +kernel

private def box22008_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram54_left.bind (run row22008Orientation.signs 28 0x205454a342a3a253a243543254b143b140b1436161b0b4a032a0b690b4909460a2405310a3b861a4a5b3a1b3a0b390a3a0b150b140b1b031))).map Grid.toRows)
private def box22008_11_gram55_run0 : Option (Grid 12) := box22008_11_gram55_run0Rows.map Grid.ofRows
private theorem box22008_11_gram55_run0_eq : (box22008_11_gram54_left.bind (run row22008Orientation.signs 28 0x205454a342a3a253a243543254b143b140b1436161b0b4a032a0b690b4909460a2405310a3b861a4a5b3a1b3a0b390a3a0b150b140b1b031)) = box22008_11_gram55_run0 := by decide +kernel

private theorem box22008_11_gram55_run : box22008_11_gram54_left.bind (run row22008Orientation.signs 28 0x205454a342a3a253a243543254b143b140b1436161b0b4a032a0b690b4909460a2405310a3b861a4a5b3a1b3a0b390a3a0b150b140b1b031) = box22008_11_gram55_run0 :=
  box22008_11_gram55_run0_eq

def box22008_11_gram55 : Tree 12 := .close 28 0x205454a342a3a253a243543254b143b140b1436161b0b4a032a0b690b4909460a2405310a3b861a4a5b3a1b3a0b390a3a0b150b140b1b031
private theorem box22008_11_gram55_checked : box22008_11_gram55.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram54_left = true :=
  Tree.checkToFrom_close_eq box22008_11_gram55_run (by decide +kernel)

private def box22008_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram54_right.bind (run row22008Orientation.signs 4 0x105353b150b1b031))).map Grid.toRows)
private def box22008_11_gram56_run0 : Option (Grid 12) := box22008_11_gram56_run0Rows.map Grid.ofRows
private theorem box22008_11_gram56_run0_eq : (box22008_11_gram54_right.bind (run row22008Orientation.signs 4 0x105353b150b1b031)) = box22008_11_gram56_run0 := by decide +kernel

private theorem box22008_11_gram56_run : box22008_11_gram54_right.bind (run row22008Orientation.signs 4 0x105353b150b1b031) = box22008_11_gram56_run0 :=
  box22008_11_gram56_run0_eq

def box22008_11_gram56 : Tree 12 := .close 4 0x105353b150b1b031
private theorem box22008_11_gram56_checked : box22008_11_gram56.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box22008_11_gram56_run (by decide +kernel)

def box22008_11_gram54 : Tree 12 := .split 20 0xa690a0b3b083a0839083a273a253b4a1a051a7b3a1b380b3b083a5b180b180b9a1b881b350b1b051 3 11 (-106570098925352) box22008_11_gram55 box22008_11_gram56
private theorem box22008_11_gram54_checked : box22008_11_gram54.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram53_left = true :=
  Tree.checkToFrom_split_eq box22008_11_gram54_run box22008_11_gram54_left_eq box22008_11_gram54_right_eq box22008_11_gram55_checked box22008_11_gram56_checked

private def box22008_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram53_right.bind (run row22008Orientation.signs 32 0xa342423143213210427621b521a4b2a3a253a2437432a132423143212130321021a4a273a25343a243727462a13242312130321021a4a273a25343a2a13242312130321021a4a273a25343a274b1423121303210b4a821a484a3a273a25343a22130321021a4a273a2532130321073b9a7b3a5b32153a5b1b7815371a1b871b871b5))).map Grid.toRows)
private def box22008_11_gram57_run0 : Option (Grid 12) := box22008_11_gram57_run0Rows.map Grid.ofRows
private theorem box22008_11_gram57_run0_eq : (box22008_11_gram53_right.bind (run row22008Orientation.signs 32 0xa342423143213210427621b521a4b2a3a253a2437432a132423143212130321021a4a273a25343a243727462a13242312130321021a4a273a25343a2a13242312130321021a4a273a25343a274b1423121303210b4a821a484a3a273a25343a22130321021a4a273a2532130321073b9a7b3a5b32153a5b1b7815371a1b871b871b5)) = box22008_11_gram57_run0 := by decide +kernel

private def box22008_11_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram57_run0.bind (run row22008Orientation.signs 32 0xa342423143213210427621b521a4b2a3a253a2437432a132423143212130321021a4a273a25343a243727462a13242312130321021a4a273a25343a2a13242312130))).map Grid.toRows)
private def box22008_11_gram57_run32 : Option (Grid 12) := box22008_11_gram57_run32Rows.map Grid.ofRows
private theorem box22008_11_gram57_run32_eq : (box22008_11_gram57_run0.bind (run row22008Orientation.signs 32 0xa342423143213210427621b521a4b2a3a253a2437432a132423143212130321021a4a273a25343a243727462a13242312130321021a4a273a25343a2a13242312130)) = box22008_11_gram57_run32 := by decide +kernel

private def box22008_11_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram57_run32.bind (run row22008Orientation.signs 1 0xa342))).map Grid.toRows)
private def box22008_11_gram57_run64 : Option (Grid 12) := box22008_11_gram57_run64Rows.map Grid.ofRows
private theorem box22008_11_gram57_run64_eq : (box22008_11_gram57_run32.bind (run row22008Orientation.signs 1 0xa342)) = box22008_11_gram57_run64 := by decide +kernel

private theorem box22008_11_gram57_run : box22008_11_gram53_right.bind (run row22008Orientation.signs 65 0xa342423143213210427621b521a4b2a3a253a2437432a132423143212130321021a4a273a25343a243727462a13242312130321021a4a273a25343a2a13242312130321021a4a273a25343a274b1423121303210b4a821a484a3a273a25343a22130321021a4a273a2532130321073b9a7b3a5b32153a5b1b7815371a1b871b871b5) = box22008_11_gram57_run64 :=
  run_from_eq row22008Orientation.signs 32 33 0xa342423143213210427621b521a4b2a3a253a2437432a132423143212130321021a4a273a25343a243727462a13242312130321021a4a273a25343a2a13242312130321021a4a273a25343a274b1423121303210b4a821a484a3a273a25343a22130321021a4a273a2532130321073b9a7b3a5b32153a5b1b7815371a1b871b871b5 box22008_11_gram57_run0_eq (run_from_eq row22008Orientation.signs 32 1 0xa342423143213210427621b521a4b2a3a253a2437432a132423143212130321021a4a273a25343a243727462a13242312130321021a4a273a25343a2a13242312130 box22008_11_gram57_run32_eq (box22008_11_gram57_run64_eq))

def box22008_11_gram57 : Tree 12 := .close 65 0xa342423143213210427621b521a4b2a3a253a2437432a132423143212130321021a4a273a25343a243727462a13242312130321021a4a273a25343a2a13242312130321021a4a273a25343a274b1423121303210b4a821a484a3a273a25343a22130321021a4a273a2532130321073b9a7b3a5b32153a5b1b7815371a1b871b871b5
private theorem box22008_11_gram57_checked : box22008_11_gram57.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram53_right = true :=
  Tree.checkToFrom_close_eq box22008_11_gram57_run (by decide +kernel)

def box22008_11_gram53 : Tree 12 := .split 6 0x637273b9a3b873b898b3b083 1 11 (81480019033642) box22008_11_gram54 box22008_11_gram57
private theorem box22008_11_gram53_checked : box22008_11_gram53.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram45_right = true :=
  Tree.checkToFrom_split_eq box22008_11_gram53_run box22008_11_gram53_left_eq box22008_11_gram53_right_eq box22008_11_gram54_checked box22008_11_gram57_checked

def box22008_11_gram45 : Tree 12 := .split 0 0x0 3 11 (-115233580248817) box22008_11_gram46 box22008_11_gram53
private theorem box22008_11_gram45_checked : box22008_11_gram45.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box22008_11_gram45_run box22008_11_gram45_left_eq box22008_11_gram45_right_eq box22008_11_gram46_checked box22008_11_gram53_checked

private def box22008_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram44_right.bind (run row22008Orientation.signs 8 0xa5b1a1b7a7b1b7815371a1b871b871b5))).map Grid.toRows)
private def box22008_11_gram58_run0 : Option (Grid 12) := box22008_11_gram58_run0Rows.map Grid.ofRows
private theorem box22008_11_gram58_run0_eq : (box22008_11_gram44_right.bind (run row22008Orientation.signs 8 0xa5b1a1b7a7b1b7815371a1b871b871b5)) = box22008_11_gram58_run0 := by decide +kernel

private theorem box22008_11_gram58_run : box22008_11_gram44_right.bind (run row22008Orientation.signs 8 0xa5b1a1b7a7b1b7815371a1b871b871b5) = box22008_11_gram58_run0 :=
  box22008_11_gram58_run0_eq

private def box22008_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram58_run0 0 0 3 11 (-115233580248817) false).map Grid.toRows)
private def box22008_11_gram58_left : Option (Grid 12) := box22008_11_gram58_leftRows.map Grid.ofRows
private theorem box22008_11_gram58_left_eq : splitChild? row22008Orientation.signs box22008_11_gram58_run0 0 0 3 11 (-115233580248817) false = box22008_11_gram58_left := by decide +kernel

private def box22008_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram58_run0 0 0 3 11 (-115233580248817) true).map Grid.toRows)
private def box22008_11_gram58_right : Option (Grid 12) := box22008_11_gram58_rightRows.map Grid.ofRows
private theorem box22008_11_gram58_right_eq : splitChild? row22008Orientation.signs box22008_11_gram58_run0 0 0 3 11 (-115233580248817) true = box22008_11_gram58_right := by decide +kernel

private def box22008_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram58_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_11_gram59_run0 : Option (Grid 12) := box22008_11_gram59_run0Rows.map Grid.ofRows
private theorem box22008_11_gram59_run0_eq : (box22008_11_gram58_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_11_gram59_run0 := by decide +kernel

private theorem box22008_11_gram59_run : box22008_11_gram58_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_11_gram59_run0 :=
  box22008_11_gram59_run0_eq

def box22008_11_gram59 : Tree 12 := .close 1 0xb031
private theorem box22008_11_gram59_checked : box22008_11_gram59.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram58_left = true :=
  Tree.checkToFrom_close_eq box22008_11_gram59_run (by decide +kernel)

private def box22008_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram58_right.bind (run row22008Orientation.signs 15 0xb1727132b2512130321021b521a4b273a273a253537173b9a3b873b8a5b3))).map Grid.toRows)
private def box22008_11_gram60_run0 : Option (Grid 12) := box22008_11_gram60_run0Rows.map Grid.ofRows
private theorem box22008_11_gram60_run0_eq : (box22008_11_gram58_right.bind (run row22008Orientation.signs 15 0xb1727132b2512130321021b521a4b273a273a253537173b9a3b873b8a5b3)) = box22008_11_gram60_run0 := by decide +kernel

private theorem box22008_11_gram60_run : box22008_11_gram58_right.bind (run row22008Orientation.signs 15 0xb1727132b2512130321021b521a4b273a273a253537173b9a3b873b8a5b3) = box22008_11_gram60_run0 :=
  box22008_11_gram60_run0_eq

def box22008_11_gram60 : Tree 12 := .close 15 0xb1727132b2512130321021b521a4b273a273a253537173b9a3b873b8a5b3
private theorem box22008_11_gram60_checked : box22008_11_gram60.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box22008_11_gram60_run (by decide +kernel)

def box22008_11_gram58 : Tree 12 := .split 8 0xa5b1a1b7a7b1b7815371a1b871b871b5 3 11 (-115233580248817) box22008_11_gram59 box22008_11_gram60
private theorem box22008_11_gram58_checked : box22008_11_gram58.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box22008_11_gram58_run box22008_11_gram58_left_eq box22008_11_gram58_right_eq box22008_11_gram59_checked box22008_11_gram60_checked

def box22008_11_gram44 : Tree 12 := .split 2 0xa283a3b8 1 11 (92239564419905) box22008_11_gram45 box22008_11_gram58
private theorem box22008_11_gram44_checked : box22008_11_gram44.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box22008_11_gram44_run box22008_11_gram44_left_eq box22008_11_gram44_right_eq box22008_11_gram45_checked box22008_11_gram58_checked

private def box22008_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram43_right.bind (run row22008Orientation.signs 7 0xb983987373b973b8b7a8a79898b3))).map Grid.toRows)
private def box22008_11_gram61_run0 : Option (Grid 12) := box22008_11_gram61_run0Rows.map Grid.ofRows
private theorem box22008_11_gram61_run0_eq : (box22008_11_gram43_right.bind (run row22008Orientation.signs 7 0xb983987373b973b8b7a8a79898b3)) = box22008_11_gram61_run0 := by decide +kernel

private theorem box22008_11_gram61_run : box22008_11_gram43_right.bind (run row22008Orientation.signs 7 0xb983987373b973b8b7a8a79898b3) = box22008_11_gram61_run0 :=
  box22008_11_gram61_run0_eq

def box22008_11_gram61 : Tree 12 := .close 7 0xb983987373b973b8b7a8a79898b3
private theorem box22008_11_gram61_checked : box22008_11_gram61.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box22008_11_gram61_run (by decide +kernel)

def box22008_11_gram43 : Tree 12 := .split 0 0x0 3 11 (-97906617601886) box22008_11_gram44 box22008_11_gram61
private theorem box22008_11_gram43_checked : box22008_11_gram43.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box22008_11_gram43_run box22008_11_gram43_left_eq box22008_11_gram43_right_eq box22008_11_gram44_checked box22008_11_gram61_checked

def box22008_11_gram29 : Tree 12 := .split 4 0x7120b397637273b8 1 11 (70720473647379) box22008_11_gram30 box22008_11_gram43
theorem box22008_11_gram29_checked : box22008_11_gram29.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box22008_11_gram29_run box22008_11_gram29_left_eq box22008_11_gram29_right_eq box22008_11_gram30_checked box22008_11_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
