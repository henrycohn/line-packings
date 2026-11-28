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
private def box22008_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram51_right.bind (run row22008Orientation.signs 3 0xa3b873b898b3))).map Grid.toRows)
private def box22008_13_gram65_run0 : Option (Grid 12) := box22008_13_gram65_run0Rows.map Grid.ofRows
private theorem box22008_13_gram65_run0_eq : (box22008_13_gram51_right.bind (run row22008Orientation.signs 3 0xa3b873b898b3)) = box22008_13_gram65_run0 := by decide +kernel

private theorem box22008_13_gram65_run : box22008_13_gram51_right.bind (run row22008Orientation.signs 3 0xa3b873b898b3) = box22008_13_gram65_run0 :=
  box22008_13_gram65_run0_eq

private def box22008_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram65_run0 0 0 1 11 (80966205652494) false).map Grid.toRows)
private def box22008_13_gram65_left : Option (Grid 12) := box22008_13_gram65_leftRows.map Grid.ofRows
private theorem box22008_13_gram65_left_eq : splitChild? row22008Orientation.signs box22008_13_gram65_run0 0 0 1 11 (80966205652494) false = box22008_13_gram65_left := by decide +kernel

private def box22008_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram65_run0 0 0 1 11 (80966205652494) true).map Grid.toRows)
private def box22008_13_gram65_right : Option (Grid 12) := box22008_13_gram65_rightRows.map Grid.ofRows
private theorem box22008_13_gram65_right_eq : splitChild? row22008Orientation.signs box22008_13_gram65_run0 0 0 1 11 (80966205652494) true = box22008_13_gram65_right := by decide +kernel

private def box22008_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram65_left.bind (run row22008Orientation.signs 30 0xa08380b380b99083b07373b980b9b7a8a7b3908380b9b7a8a7b3908380b173b980b9b7a8a7b39083b07373b980b9b7a8a7b3908373b980b9a1b8b051))).map Grid.toRows)
private def box22008_13_gram66_run0 : Option (Grid 12) := box22008_13_gram66_run0Rows.map Grid.ofRows
private theorem box22008_13_gram66_run0_eq : (box22008_13_gram65_left.bind (run row22008Orientation.signs 30 0xa08380b380b99083b07373b980b9b7a8a7b3908380b9b7a8a7b3908380b173b980b9b7a8a7b39083b07373b980b9b7a8a7b3908373b980b9a1b8b051)) = box22008_13_gram66_run0 := by decide +kernel

private theorem box22008_13_gram66_run : box22008_13_gram65_left.bind (run row22008Orientation.signs 30 0xa08380b380b99083b07373b980b9b7a8a7b3908380b9b7a8a7b3908380b173b980b9b7a8a7b39083b07373b980b9b7a8a7b3908373b980b9a1b8b051) = box22008_13_gram66_run0 :=
  box22008_13_gram66_run0_eq

private def box22008_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram66_run0 0 0 3 11 (-109635962513037) false).map Grid.toRows)
private def box22008_13_gram66_left : Option (Grid 12) := box22008_13_gram66_leftRows.map Grid.ofRows
private theorem box22008_13_gram66_left_eq : splitChild? row22008Orientation.signs box22008_13_gram66_run0 0 0 3 11 (-109635962513037) false = box22008_13_gram66_left := by decide +kernel

private def box22008_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram66_run0 0 0 3 11 (-109635962513037) true).map Grid.toRows)
private def box22008_13_gram66_right : Option (Grid 12) := box22008_13_gram66_rightRows.map Grid.ofRows
private theorem box22008_13_gram66_right_eq : splitChild? row22008Orientation.signs box22008_13_gram66_run0 0 0 3 11 (-109635962513037) true = box22008_13_gram66_right := by decide +kernel

private def box22008_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram66_left.bind (run row22008Orientation.signs 11 0xa6909083a273a253a5b1a9b8a3b898b3a1b3a0b3b083))).map Grid.toRows)
private def box22008_13_gram67_run0 : Option (Grid 12) := box22008_13_gram67_run0Rows.map Grid.ofRows
private theorem box22008_13_gram67_run0_eq : (box22008_13_gram66_left.bind (run row22008Orientation.signs 11 0xa6909083a273a253a5b1a9b8a3b898b3a1b3a0b3b083)) = box22008_13_gram67_run0 := by decide +kernel

private theorem box22008_13_gram67_run : box22008_13_gram66_left.bind (run row22008Orientation.signs 11 0xa6909083a273a253a5b1a9b8a3b898b3a1b3a0b3b083) = box22008_13_gram67_run0 :=
  box22008_13_gram67_run0_eq

private def box22008_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram67_run0 0 0 1 11 (75857222282605) false).map Grid.toRows)
private def box22008_13_gram67_left : Option (Grid 12) := box22008_13_gram67_leftRows.map Grid.ofRows
private theorem box22008_13_gram67_left_eq : splitChild? row22008Orientation.signs box22008_13_gram67_run0 0 0 1 11 (75857222282605) false = box22008_13_gram67_left := by decide +kernel

private def box22008_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram67_run0 0 0 1 11 (75857222282605) true).map Grid.toRows)
private def box22008_13_gram67_right : Option (Grid 12) := box22008_13_gram67_rightRows.map Grid.ofRows
private theorem box22008_13_gram67_right_eq : splitChild? row22008Orientation.signs box22008_13_gram67_run0 0 0 1 11 (75857222282605) true = box22008_13_gram67_right := by decide +kernel

private def box22008_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram67_left.bind (run row22008Orientation.signs 8 0xb690b61061a4a1b3908380b1b051b031))).map Grid.toRows)
private def box22008_13_gram68_run0 : Option (Grid 12) := box22008_13_gram68_run0Rows.map Grid.ofRows
private theorem box22008_13_gram68_run0_eq : (box22008_13_gram67_left.bind (run row22008Orientation.signs 8 0xb690b61061a4a1b3908380b1b051b031)) = box22008_13_gram68_run0 := by decide +kernel

private theorem box22008_13_gram68_run : box22008_13_gram67_left.bind (run row22008Orientation.signs 8 0xb690b61061a4a1b3908380b1b051b031) = box22008_13_gram68_run0 :=
  box22008_13_gram68_run0_eq

def box22008_13_gram68 : Tree 12 := .close 8 0xb690b61061a4a1b3908380b1b051b031
private theorem box22008_13_gram68_checked : box22008_13_gram68.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram67_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram68_run (by decide +kernel)

private def box22008_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram67_right.bind (run row22008Orientation.signs 4 0xa253a5b3a5b1b051))).map Grid.toRows)
private def box22008_13_gram69_run0 : Option (Grid 12) := box22008_13_gram69_run0Rows.map Grid.ofRows
private theorem box22008_13_gram69_run0_eq : (box22008_13_gram67_right.bind (run row22008Orientation.signs 4 0xa253a5b3a5b1b051)) = box22008_13_gram69_run0 := by decide +kernel

private theorem box22008_13_gram69_run : box22008_13_gram67_right.bind (run row22008Orientation.signs 4 0xa253a5b3a5b1b051) = box22008_13_gram69_run0 :=
  box22008_13_gram69_run0_eq

private def box22008_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram69_run0 0 0 3 11 (-113670705304164) false).map Grid.toRows)
private def box22008_13_gram69_left : Option (Grid 12) := box22008_13_gram69_leftRows.map Grid.ofRows
private theorem box22008_13_gram69_left_eq : splitChild? row22008Orientation.signs box22008_13_gram69_run0 0 0 3 11 (-113670705304164) false = box22008_13_gram69_left := by decide +kernel

private def box22008_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram69_run0 0 0 3 11 (-113670705304164) true).map Grid.toRows)
private def box22008_13_gram69_right : Option (Grid 12) := box22008_13_gram69_rightRows.map Grid.ofRows
private theorem box22008_13_gram69_right_eq : splitChild? row22008Orientation.signs box22008_13_gram69_run0 0 0 3 11 (-113670705304164) true = box22008_13_gram69_right := by decide +kernel

private def box22008_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram69_left.bind (run row22008Orientation.signs 13 0x916061a4a1b391b3918390838031a690a9b8a1b898b381b3a0b3))).map Grid.toRows)
private def box22008_13_gram70_run0 : Option (Grid 12) := box22008_13_gram70_run0Rows.map Grid.ofRows
private theorem box22008_13_gram70_run0_eq : (box22008_13_gram69_left.bind (run row22008Orientation.signs 13 0x916061a4a1b391b3918390838031a690a9b8a1b898b381b3a0b3)) = box22008_13_gram70_run0 := by decide +kernel

private theorem box22008_13_gram70_run : box22008_13_gram69_left.bind (run row22008Orientation.signs 13 0x916061a4a1b391b3918390838031a690a9b8a1b898b381b3a0b3) = box22008_13_gram70_run0 :=
  box22008_13_gram70_run0_eq

def box22008_13_gram70 : Tree 12 := .close 13 0x916061a4a1b391b3918390838031a690a9b8a1b898b381b3a0b3
private theorem box22008_13_gram70_checked : box22008_13_gram70.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram70_run (by decide +kernel)

private def box22008_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram69_right.bind (run row22008Orientation.signs 5 0x521021a4a1b350b1b031))).map Grid.toRows)
private def box22008_13_gram71_run0 : Option (Grid 12) := box22008_13_gram71_run0Rows.map Grid.ofRows
private theorem box22008_13_gram71_run0_eq : (box22008_13_gram69_right.bind (run row22008Orientation.signs 5 0x521021a4a1b350b1b031)) = box22008_13_gram71_run0 := by decide +kernel

private theorem box22008_13_gram71_run : box22008_13_gram69_right.bind (run row22008Orientation.signs 5 0x521021a4a1b350b1b031) = box22008_13_gram71_run0 :=
  box22008_13_gram71_run0_eq

def box22008_13_gram71 : Tree 12 := .close 5 0x521021a4a1b350b1b031
private theorem box22008_13_gram71_checked : box22008_13_gram71.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram69_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram71_run (by decide +kernel)

def box22008_13_gram69 : Tree 12 := .split 4 0xa253a5b3a5b1b051 3 11 (-113670705304164) box22008_13_gram70 box22008_13_gram71
private theorem box22008_13_gram69_checked : box22008_13_gram69.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram67_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram69_run box22008_13_gram69_left_eq box22008_13_gram69_right_eq box22008_13_gram70_checked box22008_13_gram71_checked

def box22008_13_gram67 : Tree 12 := .split 11 0xa6909083a273a253a5b1a9b8a3b898b3a1b3a0b3b083 1 11 (75857222282605) box22008_13_gram68 box22008_13_gram69
private theorem box22008_13_gram67_checked : box22008_13_gram67.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram66_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram67_run box22008_13_gram67_left_eq box22008_13_gram67_right_eq box22008_13_gram68_checked box22008_13_gram69_checked

private def box22008_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram66_right.bind (run row22008Orientation.signs 17 0x5042543240b1b4a154a142314321b4a043a02150a3b8a1b5a5b3a1b3a0b350b1b031))).map Grid.toRows)
private def box22008_13_gram72_run0 : Option (Grid 12) := box22008_13_gram72_run0Rows.map Grid.ofRows
private theorem box22008_13_gram72_run0_eq : (box22008_13_gram66_right.bind (run row22008Orientation.signs 17 0x5042543240b1b4a154a142314321b4a043a02150a3b8a1b5a5b3a1b3a0b350b1b031)) = box22008_13_gram72_run0 := by decide +kernel

private theorem box22008_13_gram72_run : box22008_13_gram66_right.bind (run row22008Orientation.signs 17 0x5042543240b1b4a154a142314321b4a043a02150a3b8a1b5a5b3a1b3a0b350b1b031) = box22008_13_gram72_run0 :=
  box22008_13_gram72_run0_eq

def box22008_13_gram72 : Tree 12 := .close 17 0x5042543240b1b4a154a142314321b4a043a02150a3b8a1b5a5b3a1b3a0b350b1b031
private theorem box22008_13_gram72_checked : box22008_13_gram72.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram66_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram72_run (by decide +kernel)

def box22008_13_gram66 : Tree 12 := .split 30 0xa08380b380b99083b07373b980b9b7a8a7b3908380b9b7a8a7b3908380b173b980b9b7a8a7b39083b07373b980b9b7a8a7b3908373b980b9a1b8b051 3 11 (-109635962513037) box22008_13_gram67 box22008_13_gram72
private theorem box22008_13_gram66_checked : box22008_13_gram66.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram65_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram66_run box22008_13_gram66_left_eq box22008_13_gram66_right_eq box22008_13_gram67_checked box22008_13_gram72_checked

private def box22008_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram65_right.bind (run row22008Orientation.signs 13 0xa08380b3b07373b980b99083b781537180b971b871b5a7b3b051))).map Grid.toRows)
private def box22008_13_gram73_run0 : Option (Grid 12) := box22008_13_gram73_run0Rows.map Grid.ofRows
private theorem box22008_13_gram73_run0_eq : (box22008_13_gram65_right.bind (run row22008Orientation.signs 13 0xa08380b3b07373b980b99083b781537180b971b871b5a7b3b051)) = box22008_13_gram73_run0 := by decide +kernel

private theorem box22008_13_gram73_run : box22008_13_gram65_right.bind (run row22008Orientation.signs 13 0xa08380b3b07373b980b99083b781537180b971b871b5a7b3b051) = box22008_13_gram73_run0 :=
  box22008_13_gram73_run0_eq

private def box22008_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram73_run0 0 0 3 11 (-109635962513037) false).map Grid.toRows)
private def box22008_13_gram73_left : Option (Grid 12) := box22008_13_gram73_leftRows.map Grid.ofRows
private theorem box22008_13_gram73_left_eq : splitChild? row22008Orientation.signs box22008_13_gram73_run0 0 0 3 11 (-109635962513037) false = box22008_13_gram73_left := by decide +kernel

private def box22008_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram73_run0 0 0 3 11 (-109635962513037) true).map Grid.toRows)
private def box22008_13_gram73_right : Option (Grid 12) := box22008_13_gram73_rightRows.map Grid.ofRows
private theorem box22008_13_gram73_right_eq : splitChild? row22008Orientation.signs box22008_13_gram73_run0 0 0 3 11 (-109635962513037) true = box22008_13_gram73_right := by decide +kernel

private def box22008_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram73_left.bind (run row22008Orientation.signs 4 0x9083a9b8a3b898b3))).map Grid.toRows)
private def box22008_13_gram74_run0 : Option (Grid 12) := box22008_13_gram74_run0Rows.map Grid.ofRows
private theorem box22008_13_gram74_run0_eq : (box22008_13_gram73_left.bind (run row22008Orientation.signs 4 0x9083a9b8a3b898b3)) = box22008_13_gram74_run0 := by decide +kernel

private theorem box22008_13_gram74_run : box22008_13_gram73_left.bind (run row22008Orientation.signs 4 0x9083a9b8a3b898b3) = box22008_13_gram74_run0 :=
  box22008_13_gram74_run0_eq

private def box22008_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram74_run0 0 0 1 11 (86075189022383) false).map Grid.toRows)
private def box22008_13_gram74_left : Option (Grid 12) := box22008_13_gram74_leftRows.map Grid.ofRows
private theorem box22008_13_gram74_left_eq : splitChild? row22008Orientation.signs box22008_13_gram74_run0 0 0 1 11 (86075189022383) false = box22008_13_gram74_left := by decide +kernel

private def box22008_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram74_run0 0 0 1 11 (86075189022383) true).map Grid.toRows)
private def box22008_13_gram74_right : Option (Grid 12) := box22008_13_gram74_rightRows.map Grid.ofRows
private theorem box22008_13_gram74_right_eq : splitChild? row22008Orientation.signs box22008_13_gram74_run0 0 0 1 11 (86075189022383) true = box22008_13_gram74_right := by decide +kernel

private def box22008_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram74_left.bind (run row22008Orientation.signs 7 0x3210213032102153607270b3b051))).map Grid.toRows)
private def box22008_13_gram75_run0 : Option (Grid 12) := box22008_13_gram75_run0Rows.map Grid.ofRows
private theorem box22008_13_gram75_run0_eq : (box22008_13_gram74_left.bind (run row22008Orientation.signs 7 0x3210213032102153607270b3b051)) = box22008_13_gram75_run0 := by decide +kernel

private theorem box22008_13_gram75_run : box22008_13_gram74_left.bind (run row22008Orientation.signs 7 0x3210213032102153607270b3b051) = box22008_13_gram75_run0 :=
  box22008_13_gram75_run0_eq

private def box22008_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram75_run0 0 0 3 11 (-113670705304164) false).map Grid.toRows)
private def box22008_13_gram75_left : Option (Grid 12) := box22008_13_gram75_leftRows.map Grid.ofRows
private theorem box22008_13_gram75_left_eq : splitChild? row22008Orientation.signs box22008_13_gram75_run0 0 0 3 11 (-113670705304164) false = box22008_13_gram75_left := by decide +kernel

private def box22008_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram75_run0 0 0 3 11 (-113670705304164) true).map Grid.toRows)
private def box22008_13_gram75_right : Option (Grid 12) := box22008_13_gram75_rightRows.map Grid.ofRows
private theorem box22008_13_gram75_right_eq : splitChild? row22008Orientation.signs box22008_13_gram75_run0 0 0 3 11 (-113670705304164) true = box22008_13_gram75_right := by decide +kernel

private def box22008_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram75_left.bind (run row22008Orientation.signs 32 0x926494a392a342a3a253a24343a2a5b1a2b1b2514321946021303210a297219661a4a19492a3a1324031a6906190946021303210a297219661a492a3a273a25343a260724091a690946021303210a297219661a492a39783a273a073a253a5b14091537132a0a69094602130321073b9a798219661a4a9b3a1b370b392a391839083a273a073a2536072a5b175b1b781a69073b9a9b8a3b8a1b8b7a8a798a297a9b398b3a1b391b381b371b3a0b370b3b083b031))).map Grid.toRows)
private def box22008_13_gram76_run0 : Option (Grid 12) := box22008_13_gram76_run0Rows.map Grid.ofRows
private theorem box22008_13_gram76_run0_eq : (box22008_13_gram75_left.bind (run row22008Orientation.signs 32 0x926494a392a342a3a253a24343a2a5b1a2b1b2514321946021303210a297219661a4a19492a3a1324031a6906190946021303210a297219661a492a3a273a25343a260724091a690946021303210a297219661a492a39783a273a073a253a5b14091537132a0a69094602130321073b9a798219661a4a9b3a1b370b392a391839083a273a073a2536072a5b175b1b781a69073b9a9b8a3b8a1b8b7a8a798a297a9b398b3a1b391b381b371b3a0b370b3b083b031)) = box22008_13_gram76_run0 := by decide +kernel

private def box22008_13_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram76_run0.bind (run row22008Orientation.signs 32 0x926494a392a342a3a253a24343a2a5b1a2b1b2514321946021303210a297219661a4a19492a3a1324031a6906190946021303210a297219661a492a3a273a25343a260724091a690946021303210a297219661a492a39783a273a073a253a5b14091537132a0a69094602130321073b9a7982196))).map Grid.toRows)
private def box22008_13_gram76_run32 : Option (Grid 12) := box22008_13_gram76_run32Rows.map Grid.ofRows
private theorem box22008_13_gram76_run32_eq : (box22008_13_gram76_run0.bind (run row22008Orientation.signs 32 0x926494a392a342a3a253a24343a2a5b1a2b1b2514321946021303210a297219661a4a19492a3a1324031a6906190946021303210a297219661a492a3a273a25343a260724091a690946021303210a297219661a492a39783a273a073a253a5b14091537132a0a69094602130321073b9a7982196)) = box22008_13_gram76_run32 := by decide +kernel

private def box22008_13_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram76_run32.bind (run row22008Orientation.signs 26 0x926494a392a342a3a253a24343a2a5b1a2b1b2514321946021303210a297219661a4a19492a3a1324031a6906190946021303210))).map Grid.toRows)
private def box22008_13_gram76_run64 : Option (Grid 12) := box22008_13_gram76_run64Rows.map Grid.ofRows
private theorem box22008_13_gram76_run64_eq : (box22008_13_gram76_run32.bind (run row22008Orientation.signs 26 0x926494a392a342a3a253a24343a2a5b1a2b1b2514321946021303210a297219661a4a19492a3a1324031a6906190946021303210)) = box22008_13_gram76_run64 := by decide +kernel

private theorem box22008_13_gram76_run : box22008_13_gram75_left.bind (run row22008Orientation.signs 90 0x926494a392a342a3a253a24343a2a5b1a2b1b2514321946021303210a297219661a4a19492a3a1324031a6906190946021303210a297219661a492a3a273a25343a260724091a690946021303210a297219661a492a39783a273a073a253a5b14091537132a0a69094602130321073b9a798219661a4a9b3a1b370b392a391839083a273a073a2536072a5b175b1b781a69073b9a9b8a3b8a1b8b7a8a798a297a9b398b3a1b391b381b371b3a0b370b3b083b031) = box22008_13_gram76_run64 :=
  run_from_eq row22008Orientation.signs 32 58 0x926494a392a342a3a253a24343a2a5b1a2b1b2514321946021303210a297219661a4a19492a3a1324031a6906190946021303210a297219661a492a3a273a25343a260724091a690946021303210a297219661a492a39783a273a073a253a5b14091537132a0a69094602130321073b9a798219661a4a9b3a1b370b392a391839083a273a073a2536072a5b175b1b781a69073b9a9b8a3b8a1b8b7a8a798a297a9b398b3a1b391b381b371b3a0b370b3b083b031 box22008_13_gram76_run0_eq (run_from_eq row22008Orientation.signs 32 26 0x926494a392a342a3a253a24343a2a5b1a2b1b2514321946021303210a297219661a4a19492a3a1324031a6906190946021303210a297219661a492a3a273a25343a260724091a690946021303210a297219661a492a39783a273a073a253a5b14091537132a0a69094602130321073b9a7982196 box22008_13_gram76_run32_eq (box22008_13_gram76_run64_eq))

def box22008_13_gram76 : Tree 12 := .close 90 0x926494a392a342a3a253a24343a2a5b1a2b1b2514321946021303210a297219661a4a19492a3a1324031a6906190946021303210a297219661a492a3a273a25343a260724091a690946021303210a297219661a492a39783a273a073a253a5b14091537132a0a69094602130321073b9a798219661a4a9b3a1b370b392a391839083a273a073a2536072a5b175b1b781a69073b9a9b8a3b8a1b8b7a8a798a297a9b398b3a1b391b381b371b3a0b370b3b083b031
private theorem box22008_13_gram76_checked : box22008_13_gram76.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram75_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram76_run (by decide +kernel)

private def box22008_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram75_right.bind (run row22008Orientation.signs 32 0x43a243727462a2414231a130213032102196428621b561a4a064a0b384a392a3b273a27382739173a25343a2a13274b140b1b031b4a032a0a69061902130321073b9b7a8b4a8a798869721b521a4a9b384a390a39783b273a2739173b073a073a25373b9a9b8a3b873b8a1b8b7a8a798a297a9b398b3a5b391b381b3a0b3))).map Grid.toRows)
private def box22008_13_gram77_run0 : Option (Grid 12) := box22008_13_gram77_run0Rows.map Grid.ofRows
private theorem box22008_13_gram77_run0_eq : (box22008_13_gram75_right.bind (run row22008Orientation.signs 32 0x43a243727462a2414231a130213032102196428621b561a4a064a0b384a392a3b273a27382739173a25343a2a13274b140b1b031b4a032a0a69061902130321073b9b7a8b4a8a798869721b521a4a9b384a390a39783b273a2739173b073a073a25373b9a9b8a3b873b8a1b8b7a8a798a297a9b398b3a5b391b381b3a0b3)) = box22008_13_gram77_run0 := by decide +kernel

private def box22008_13_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram77_run0.bind (run row22008Orientation.signs 31 0x43a243727462a2414231a130213032102196428621b561a4a064a0b384a392a3b273a27382739173a25343a2a13274b140b1b031b4a032a0a69061902130))).map Grid.toRows)
private def box22008_13_gram77_run32 : Option (Grid 12) := box22008_13_gram77_run32Rows.map Grid.ofRows
private theorem box22008_13_gram77_run32_eq : (box22008_13_gram77_run0.bind (run row22008Orientation.signs 31 0x43a243727462a2414231a130213032102196428621b561a4a064a0b384a392a3b273a27382739173a25343a2a13274b140b1b031b4a032a0a69061902130)) = box22008_13_gram77_run32 := by decide +kernel

private theorem box22008_13_gram77_run : box22008_13_gram75_right.bind (run row22008Orientation.signs 63 0x43a243727462a2414231a130213032102196428621b561a4a064a0b384a392a3b273a27382739173a25343a2a13274b140b1b031b4a032a0a69061902130321073b9b7a8b4a8a798869721b521a4a9b384a390a39783b273a2739173b073a073a25373b9a9b8a3b873b8a1b8b7a8a798a297a9b398b3a5b391b381b3a0b3) = box22008_13_gram77_run32 :=
  run_from_eq row22008Orientation.signs 32 31 0x43a243727462a2414231a130213032102196428621b561a4a064a0b384a392a3b273a27382739173a25343a2a13274b140b1b031b4a032a0a69061902130321073b9b7a8b4a8a798869721b521a4a9b384a390a39783b273a2739173b073a073a25373b9a9b8a3b873b8a1b8b7a8a798a297a9b398b3a5b391b381b3a0b3 box22008_13_gram77_run0_eq (box22008_13_gram77_run32_eq)

def box22008_13_gram77 : Tree 12 := .close 63 0x43a243727462a2414231a130213032102196428621b561a4a064a0b384a392a3b273a27382739173a25343a2a13274b140b1b031b4a032a0a69061902130321073b9b7a8b4a8a798869721b521a4a9b384a390a39783b273a2739173b073a073a25373b9a9b8a3b873b8a1b8b7a8a798a297a9b398b3a5b391b381b3a0b3
private theorem box22008_13_gram77_checked : box22008_13_gram77.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram75_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram77_run (by decide +kernel)

def box22008_13_gram75 : Tree 12 := .split 7 0x3210213032102153607270b3b051 3 11 (-113670705304164) box22008_13_gram76 box22008_13_gram77
private theorem box22008_13_gram75_checked : box22008_13_gram75.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram74_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram75_run box22008_13_gram75_left_eq box22008_13_gram75_right_eq box22008_13_gram76_checked box22008_13_gram77_checked

private def box22008_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram74_right.bind (run row22008Orientation.signs 32 0x4031a1b543a2a53232a0a273a25332a0a2739173a073a253537173b9a7b88697a0979783a2736072a5b175b1b781a1b871b5a1b391b381b371b3a0b370b3b031))).map Grid.toRows)
private def box22008_13_gram78_run0 : Option (Grid 12) := box22008_13_gram78_run0Rows.map Grid.ofRows
private theorem box22008_13_gram78_run0_eq : (box22008_13_gram74_right.bind (run row22008Orientation.signs 32 0x4031a1b543a2a53232a0a273a25332a0a2739173a073a253537173b9a7b88697a0979783a2736072a5b175b1b781a1b871b5a1b391b381b371b3a0b370b3b031)) = box22008_13_gram78_run0 := by decide +kernel

private theorem box22008_13_gram78_run : box22008_13_gram74_right.bind (run row22008Orientation.signs 32 0x4031a1b543a2a53232a0a273a25332a0a2739173a073a253537173b9a7b88697a0979783a2736072a5b175b1b781a1b871b5a1b391b381b371b3a0b370b3b031) = box22008_13_gram78_run0 :=
  box22008_13_gram78_run0_eq

private def box22008_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram78_run0 0 0 3 11 (-113670705304164) false).map Grid.toRows)
private def box22008_13_gram78_left : Option (Grid 12) := box22008_13_gram78_leftRows.map Grid.ofRows
private theorem box22008_13_gram78_left_eq : splitChild? row22008Orientation.signs box22008_13_gram78_run0 0 0 3 11 (-113670705304164) false = box22008_13_gram78_left := by decide +kernel

private def box22008_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram78_run0 0 0 3 11 (-113670705304164) true).map Grid.toRows)
private def box22008_13_gram78_right : Option (Grid 12) := box22008_13_gram78_rightRows.map Grid.ofRows
private theorem box22008_13_gram78_right_eq : splitChild? row22008Orientation.signs box22008_13_gram78_run0 0 0 3 11 (-113670705304164) true = box22008_13_gram78_right := by decide +kernel

private def box22008_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram78_left.bind (run row22008Orientation.signs 13 0x735275b173b15371b751321071b521a4a1b371b3753273b153b1))).map Grid.toRows)
private def box22008_13_gram79_run0 : Option (Grid 12) := box22008_13_gram79_run0Rows.map Grid.ofRows
private theorem box22008_13_gram79_run0_eq : (box22008_13_gram78_left.bind (run row22008Orientation.signs 13 0x735275b173b15371b751321071b521a4a1b371b3753273b153b1)) = box22008_13_gram79_run0 := by decide +kernel

private theorem box22008_13_gram79_run : box22008_13_gram78_left.bind (run row22008Orientation.signs 13 0x735275b173b15371b751321071b521a4a1b371b3753273b153b1) = box22008_13_gram79_run0 :=
  box22008_13_gram79_run0_eq

def box22008_13_gram79 : Tree 12 := .close 13 0x735275b173b15371b751321071b521a4a1b371b3753273b153b1
private theorem box22008_13_gram79_checked : box22008_13_gram79.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram78_left = true :=
  Tree.checkToFrom_close_eq box22008_13_gram79_run (by decide +kernel)

private def box22008_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram78_right.bind (run row22008Orientation.signs 32 0x635454a343a26572637275325432a5b175b154b16581537143212130321073b9b4a8219621b561a4a194a9b3a1b371b392a3a193b273a2739173a25375b1b78132a0a6906190946073b9a9b8a3b873b8b7a8a7989486a9b398b3a5b391b381b371b3a0b384a3a273a253a5b140919460))).map Grid.toRows)
private def box22008_13_gram80_run0 : Option (Grid 12) := box22008_13_gram80_run0Rows.map Grid.ofRows
private theorem box22008_13_gram80_run0_eq : (box22008_13_gram78_right.bind (run row22008Orientation.signs 32 0x635454a343a26572637275325432a5b175b154b16581537143212130321073b9b4a8219621b561a4a194a9b3a1b371b392a3a193b273a2739173a25375b1b78132a0a6906190946073b9a9b8a3b873b8b7a8a7989486a9b398b3a5b391b381b371b3a0b384a3a273a253a5b140919460)) = box22008_13_gram80_run0 := by decide +kernel

private def box22008_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram80_run0.bind (run row22008Orientation.signs 24 0x635454a343a26572637275325432a5b175b154b16581537143212130321073b9b4a8219621b561a4a194a9b3a1b371b3))).map Grid.toRows)
private def box22008_13_gram80_run32 : Option (Grid 12) := box22008_13_gram80_run32Rows.map Grid.ofRows
private theorem box22008_13_gram80_run32_eq : (box22008_13_gram80_run0.bind (run row22008Orientation.signs 24 0x635454a343a26572637275325432a5b175b154b16581537143212130321073b9b4a8219621b561a4a194a9b3a1b371b3)) = box22008_13_gram80_run32 := by decide +kernel

private theorem box22008_13_gram80_run : box22008_13_gram78_right.bind (run row22008Orientation.signs 56 0x635454a343a26572637275325432a5b175b154b16581537143212130321073b9b4a8219621b561a4a194a9b3a1b371b392a3a193b273a2739173a25375b1b78132a0a6906190946073b9a9b8a3b873b8b7a8a7989486a9b398b3a5b391b381b371b3a0b384a3a273a253a5b140919460) = box22008_13_gram80_run32 :=
  run_from_eq row22008Orientation.signs 32 24 0x635454a343a26572637275325432a5b175b154b16581537143212130321073b9b4a8219621b561a4a194a9b3a1b371b392a3a193b273a2739173a25375b1b78132a0a6906190946073b9a9b8a3b873b8b7a8a7989486a9b398b3a5b391b381b371b3a0b384a3a273a253a5b140919460 box22008_13_gram80_run0_eq (box22008_13_gram80_run32_eq)

def box22008_13_gram80 : Tree 12 := .close 56 0x635454a343a26572637275325432a5b175b154b16581537143212130321073b9b4a8219621b561a4a194a9b3a1b371b392a3a193b273a2739173a25375b1b78132a0a6906190946073b9a9b8a3b873b8b7a8a7989486a9b398b3a5b391b381b371b3a0b384a3a273a253a5b140919460
private theorem box22008_13_gram80_checked : box22008_13_gram80.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram80_run (by decide +kernel)

def box22008_13_gram78 : Tree 12 := .split 32 0x4031a1b543a2a53232a0a273a25332a0a2739173a073a253537173b9a7b88697a0979783a2736072a5b175b1b781a1b871b5a1b391b381b371b3a0b370b3b031 3 11 (-113670705304164) box22008_13_gram79 box22008_13_gram80
private theorem box22008_13_gram78_checked : box22008_13_gram78.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram74_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram78_run box22008_13_gram78_left_eq box22008_13_gram78_right_eq box22008_13_gram79_checked box22008_13_gram80_checked

def box22008_13_gram74 : Tree 12 := .split 4 0x9083a9b8a3b898b3 1 11 (86075189022383) box22008_13_gram75 box22008_13_gram78
private theorem box22008_13_gram74_checked : box22008_13_gram74.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram73_left = true :=
  Tree.checkToFrom_split_eq box22008_13_gram74_run box22008_13_gram74_left_eq box22008_13_gram74_right_eq box22008_13_gram75_checked box22008_13_gram78_checked

private def box22008_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram73_right.bind (run row22008Orientation.signs 32 0x2186827621b561a4b2738273a632a1322130321073b9b7a8a7988697639721b521a4a9b3a1939783b273a2739173a2535371321073b9a9b8a3b873b8b7a8a798a9b398b3a5b391b3a2732153))).map Grid.toRows)
private def box22008_13_gram81_run0 : Option (Grid 12) := box22008_13_gram81_run0Rows.map Grid.ofRows
private theorem box22008_13_gram81_run0_eq : (box22008_13_gram73_right.bind (run row22008Orientation.signs 32 0x2186827621b561a4b2738273a632a1322130321073b9b7a8a7988697639721b521a4a9b3a1939783b273a2739173a2535371321073b9a9b8a3b873b8b7a8a798a9b398b3a5b391b3a2732153)) = box22008_13_gram81_run0 := by decide +kernel

private def box22008_13_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram81_run0.bind (run row22008Orientation.signs 6 0x2186827621b561a4b2738273))).map Grid.toRows)
private def box22008_13_gram81_run32 : Option (Grid 12) := box22008_13_gram81_run32Rows.map Grid.ofRows
private theorem box22008_13_gram81_run32_eq : (box22008_13_gram81_run0.bind (run row22008Orientation.signs 6 0x2186827621b561a4b2738273)) = box22008_13_gram81_run32 := by decide +kernel

private theorem box22008_13_gram81_run : box22008_13_gram73_right.bind (run row22008Orientation.signs 38 0x2186827621b561a4b2738273a632a1322130321073b9b7a8a7988697639721b521a4a9b3a1939783b273a2739173a2535371321073b9a9b8a3b873b8b7a8a798a9b398b3a5b391b3a2732153) = box22008_13_gram81_run32 :=
  run_from_eq row22008Orientation.signs 32 6 0x2186827621b561a4b2738273a632a1322130321073b9b7a8a7988697639721b521a4a9b3a1939783b273a2739173a2535371321073b9a9b8a3b873b8b7a8a798a9b398b3a5b391b3a2732153 box22008_13_gram81_run0_eq (box22008_13_gram81_run32_eq)

def box22008_13_gram81 : Tree 12 := .close 38 0x2186827621b561a4b2738273a632a1322130321073b9b7a8a7988697639721b521a4a9b3a1939783b273a2739173a2535371321073b9a9b8a3b873b8b7a8a798a9b398b3a5b391b3a2732153
private theorem box22008_13_gram81_checked : box22008_13_gram81.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram73_right = true :=
  Tree.checkToFrom_close_eq box22008_13_gram81_run (by decide +kernel)

def box22008_13_gram73 : Tree 12 := .split 13 0xa08380b3b07373b980b99083b781537180b971b871b5a7b3b051 3 11 (-109635962513037) box22008_13_gram74 box22008_13_gram81
private theorem box22008_13_gram73_checked : box22008_13_gram73.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram65_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram73_run box22008_13_gram73_left_eq box22008_13_gram73_right_eq box22008_13_gram74_checked box22008_13_gram81_checked

def box22008_13_gram65 : Tree 12 := .split 3 0xa3b873b898b3 1 11 (80966205652494) box22008_13_gram66 box22008_13_gram73
theorem box22008_13_gram65_checked : box22008_13_gram65.checkToFrom row22008Orientation.signs (fun _ => false) box22008_13_gram51_right = true :=
  Tree.checkToFrom_split_eq box22008_13_gram65_run box22008_13_gram65_left_eq box22008_13_gram65_right_eq box22008_13_gram66_checked box22008_13_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
