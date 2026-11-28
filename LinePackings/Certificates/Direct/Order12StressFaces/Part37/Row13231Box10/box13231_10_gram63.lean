module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box10.Bounds

/-! # Gram checks for row 13231 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram19_right.bind (run row13231Orientation.signs 5 0x74baa9b7b1a7ba749174))).map Grid.toRows)
private def box13231_10_gram63_run0 : Option (Grid 12) := box13231_10_gram63_run0Rows.map Grid.ofRows
private theorem box13231_10_gram63_run0_eq : (box13231_10_gram19_right.bind (run row13231Orientation.signs 5 0x74baa9b7b1a7ba749174)) = box13231_10_gram63_run0 := by decide +kernel

private theorem box13231_10_gram63_run : box13231_10_gram19_right.bind (run row13231Orientation.signs 5 0x74baa9b7b1a7ba749174) = box13231_10_gram63_run0 :=
  box13231_10_gram63_run0_eq

private def box13231_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram63_run0 0 0 3 4 (68964585593736) false).map Grid.toRows)
private def box13231_10_gram63_left : Option (Grid 12) := box13231_10_gram63_leftRows.map Grid.ofRows
private theorem box13231_10_gram63_left_eq : splitChild? row13231Orientation.signs box13231_10_gram63_run0 0 0 3 4 (68964585593736) false = box13231_10_gram63_left := by decide +kernel

private def box13231_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram63_run0 0 0 3 4 (68964585593736) true).map Grid.toRows)
private def box13231_10_gram63_right : Option (Grid 12) := box13231_10_gram63_rightRows.map Grid.ofRows
private theorem box13231_10_gram63_right_eq : splitChild? row13231Orientation.signs box13231_10_gram63_run0 0 0 3 4 (68964585593736) true = box13231_10_gram63_right := by decide +kernel

private def box13231_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram63_left.bind (run row13231Orientation.signs 23 0x7694a97474ba64a9a5b7b3a792a6ba74a97474baba74754374baba7454b3a073903174baa394ba74a97493749341))).map Grid.toRows)
private def box13231_10_gram64_run0 : Option (Grid 12) := box13231_10_gram64_run0Rows.map Grid.ofRows
private theorem box13231_10_gram64_run0_eq : (box13231_10_gram63_left.bind (run row13231Orientation.signs 23 0x7694a97474ba64a9a5b7b3a792a6ba74a97474baba74754374baba7454b3a073903174baa394ba74a97493749341)) = box13231_10_gram64_run0 := by decide +kernel

private theorem box13231_10_gram64_run : box13231_10_gram63_left.bind (run row13231Orientation.signs 23 0x7694a97474ba64a9a5b7b3a792a6ba74a97474baba74754374baba7454b3a073903174baa394ba74a97493749341) = box13231_10_gram64_run0 :=
  box13231_10_gram64_run0_eq

private def box13231_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram64_run0 0 0 3 4 (46685152228993) false).map Grid.toRows)
private def box13231_10_gram64_left : Option (Grid 12) := box13231_10_gram64_leftRows.map Grid.ofRows
private theorem box13231_10_gram64_left_eq : splitChild? row13231Orientation.signs box13231_10_gram64_run0 0 0 3 4 (46685152228993) false = box13231_10_gram64_left := by decide +kernel

private def box13231_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram64_run0 0 0 3 4 (46685152228993) true).map Grid.toRows)
private def box13231_10_gram64_right : Option (Grid 12) := box13231_10_gram64_rightRows.map Grid.ofRows
private theorem box13231_10_gram64_right_eq : splitChild? row13231Orientation.signs box13231_10_gram64_run0 0 0 3 4 (46685152228993) true = box13231_10_gram64_right := by decide +kernel

private def box13231_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram64_left.bind (run row13231Orientation.signs 4 0x5384537454838473))).map Grid.toRows)
private def box13231_10_gram65_run0 : Option (Grid 12) := box13231_10_gram65_run0Rows.map Grid.ofRows
private theorem box13231_10_gram65_run0_eq : (box13231_10_gram64_left.bind (run row13231Orientation.signs 4 0x5384537454838473)) = box13231_10_gram65_run0 := by decide +kernel

private theorem box13231_10_gram65_run : box13231_10_gram64_left.bind (run row13231Orientation.signs 4 0x5384537454838473) = box13231_10_gram65_run0 :=
  box13231_10_gram65_run0_eq

def box13231_10_gram65 : Tree 12 := .close 4 0x5384537454838473
private theorem box13231_10_gram65_checked : box13231_10_gram65.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram64_left = true :=
  Tree.checkToFrom_close_eq box13231_10_gram65_run (by decide +kernel)

private def box13231_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram64_right.bind (run row13231Orientation.signs 18 0x905292a0a260a94060a990a6a09695a4a584a07490746074507454b38473704350434031))).map Grid.toRows)
private def box13231_10_gram66_run0 : Option (Grid 12) := box13231_10_gram66_run0Rows.map Grid.ofRows
private theorem box13231_10_gram66_run0_eq : (box13231_10_gram64_right.bind (run row13231Orientation.signs 18 0x905292a0a260a94060a990a6a09695a4a584a07490746074507454b38473704350434031)) = box13231_10_gram66_run0 := by decide +kernel

private theorem box13231_10_gram66_run : box13231_10_gram64_right.bind (run row13231Orientation.signs 18 0x905292a0a260a94060a990a6a09695a4a584a07490746074507454b38473704350434031) = box13231_10_gram66_run0 :=
  box13231_10_gram66_run0_eq

def box13231_10_gram66 : Tree 12 := .close 18 0x905292a0a260a94060a990a6a09695a4a584a07490746074507454b38473704350434031
private theorem box13231_10_gram66_checked : box13231_10_gram66.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram64_right = true :=
  Tree.checkToFrom_close_eq box13231_10_gram66_run (by decide +kernel)

def box13231_10_gram64 : Tree 12 := .split 23 0x7694a97474ba64a9a5b7b3a792a6ba74a97474baba74754374baba7454b3a073903174baa394ba74a97493749341 3 4 (46685152228993) box13231_10_gram65 box13231_10_gram66
private theorem box13231_10_gram64_checked : box13231_10_gram64.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram63_left = true :=
  Tree.checkToFrom_split_eq box13231_10_gram64_run box13231_10_gram64_left_eq box13231_10_gram64_right_eq box13231_10_gram65_checked box13231_10_gram66_checked

private def box13231_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram63_right.bind (run row13231Orientation.signs 13 0x769474ba64a9ba74a97474baba7474baba7474baba7474baba74))).map Grid.toRows)
private def box13231_10_gram67_run0 : Option (Grid 12) := box13231_10_gram67_run0Rows.map Grid.ofRows
private theorem box13231_10_gram67_run0_eq : (box13231_10_gram63_right.bind (run row13231Orientation.signs 13 0x769474ba64a9ba74a97474baba7474baba7474baba7474baba74)) = box13231_10_gram67_run0 := by decide +kernel

private theorem box13231_10_gram67_run : box13231_10_gram63_right.bind (run row13231Orientation.signs 13 0x769474ba64a9ba74a97474baba7474baba7474baba7474baba74) = box13231_10_gram67_run0 :=
  box13231_10_gram67_run0_eq

private def box13231_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram67_run0 0 0 3 4 (91244018958479) false).map Grid.toRows)
private def box13231_10_gram67_left : Option (Grid 12) := box13231_10_gram67_leftRows.map Grid.ofRows
private theorem box13231_10_gram67_left_eq : splitChild? row13231Orientation.signs box13231_10_gram67_run0 0 0 3 4 (91244018958479) false = box13231_10_gram67_left := by decide +kernel

private def box13231_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram67_run0 0 0 3 4 (91244018958479) true).map Grid.toRows)
private def box13231_10_gram67_right : Option (Grid 12) := box13231_10_gram67_rightRows.map Grid.ofRows
private theorem box13231_10_gram67_right_eq : splitChild? row13231Orientation.signs box13231_10_gram67_run0 0 0 3 4 (91244018958479) true = box13231_10_gram67_right := by decide +kernel

private def box13231_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram67_left.bind (run row13231Orientation.signs 9 0x409890a6a0746074847380737043a0414031))).map Grid.toRows)
private def box13231_10_gram68_run0 : Option (Grid 12) := box13231_10_gram68_run0Rows.map Grid.ofRows
private theorem box13231_10_gram68_run0_eq : (box13231_10_gram67_left.bind (run row13231Orientation.signs 9 0x409890a6a0746074847380737043a0414031)) = box13231_10_gram68_run0 := by decide +kernel

private theorem box13231_10_gram68_run : box13231_10_gram67_left.bind (run row13231Orientation.signs 9 0x409890a6a0746074847380737043a0414031) = box13231_10_gram68_run0 :=
  box13231_10_gram68_run0_eq

def box13231_10_gram68 : Tree 12 := .close 9 0x409890a6a0746074847380737043a0414031
private theorem box13231_10_gram68_checked : box13231_10_gram68.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram67_left = true :=
  Tree.checkToFrom_close_eq box13231_10_gram68_run (by decide +kernel)

private def box13231_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram67_right.bind (run row13231Orientation.signs 12 0x83748490431090a6a0b4b074607480737043b04190414031))).map Grid.toRows)
private def box13231_10_gram69_run0 : Option (Grid 12) := box13231_10_gram69_run0Rows.map Grid.ofRows
private theorem box13231_10_gram69_run0_eq : (box13231_10_gram67_right.bind (run row13231Orientation.signs 12 0x83748490431090a6a0b4b074607480737043b04190414031)) = box13231_10_gram69_run0 := by decide +kernel

private theorem box13231_10_gram69_run : box13231_10_gram67_right.bind (run row13231Orientation.signs 12 0x83748490431090a6a0b4b074607480737043b04190414031) = box13231_10_gram69_run0 :=
  box13231_10_gram69_run0_eq

def box13231_10_gram69 : Tree 12 := .close 12 0x83748490431090a6a0b4b074607480737043b04190414031
private theorem box13231_10_gram69_checked : box13231_10_gram69.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box13231_10_gram69_run (by decide +kernel)

def box13231_10_gram67 : Tree 12 := .split 13 0x769474ba64a9ba74a97474baba7474baba7474baba7474baba74 3 4 (91244018958479) box13231_10_gram68 box13231_10_gram69
private theorem box13231_10_gram67_checked : box13231_10_gram67.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram63_right = true :=
  Tree.checkToFrom_split_eq box13231_10_gram67_run box13231_10_gram67_left_eq box13231_10_gram67_right_eq box13231_10_gram68_checked box13231_10_gram69_checked

def box13231_10_gram63 : Tree 12 := .split 5 0x74baa9b7b1a7ba749174 3 4 (68964585593736) box13231_10_gram64 box13231_10_gram67
theorem box13231_10_gram63_checked : box13231_10_gram63.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box13231_10_gram63_run box13231_10_gram63_left_eq box13231_10_gram63_right_eq box13231_10_gram64_checked box13231_10_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
