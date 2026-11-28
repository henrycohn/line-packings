module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

/-! # Gram checks for row 12133 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_9_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram135_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_9_gram145_run0 : Option (Grid 12) := box12133_9_gram145_run0Rows.map Grid.ofRows
private theorem box12133_9_gram145_run0_eq : (box12133_9_gram135_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_9_gram145_run0 := by decide +kernel

private theorem box12133_9_gram145_run : box12133_9_gram135_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_9_gram145_run0 :=
  box12133_9_gram145_run0_eq

private def box12133_9_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram145_run0 0 0 1 10 (46338011280154) false).map Grid.toRows)
private def box12133_9_gram145_left : Option (Grid 12) := box12133_9_gram145_leftRows.map Grid.ofRows
private theorem box12133_9_gram145_left_eq : splitChild? row12133Orientation.signs box12133_9_gram145_run0 0 0 1 10 (46338011280154) false = box12133_9_gram145_left := by decide +kernel

private def box12133_9_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram145_run0 0 0 1 10 (46338011280154) true).map Grid.toRows)
private def box12133_9_gram145_right : Option (Grid 12) := box12133_9_gram145_rightRows.map Grid.ofRows
private theorem box12133_9_gram145_right_eq : splitChild? row12133Orientation.signs box12133_9_gram145_run0 0 0 1 10 (46338011280154) true = box12133_9_gram145_right := by decide +kernel

private def box12133_9_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram145_left.bind (run row12133Orientation.signs 2 0x74a142a1))).map Grid.toRows)
private def box12133_9_gram146_run0 : Option (Grid 12) := box12133_9_gram146_run0Rows.map Grid.ofRows
private theorem box12133_9_gram146_run0_eq : (box12133_9_gram145_left.bind (run row12133Orientation.signs 2 0x74a142a1)) = box12133_9_gram146_run0 := by decide +kernel

private theorem box12133_9_gram146_run : box12133_9_gram145_left.bind (run row12133Orientation.signs 2 0x74a142a1) = box12133_9_gram146_run0 :=
  box12133_9_gram146_run0_eq

private def box12133_9_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram146_run0 0 0 1 8 (184993823925872) false).map Grid.toRows)
private def box12133_9_gram146_left : Option (Grid 12) := box12133_9_gram146_leftRows.map Grid.ofRows
private theorem box12133_9_gram146_left_eq : splitChild? row12133Orientation.signs box12133_9_gram146_run0 0 0 1 8 (184993823925872) false = box12133_9_gram146_left := by decide +kernel

private def box12133_9_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram146_run0 0 0 1 8 (184993823925872) true).map Grid.toRows)
private def box12133_9_gram146_right : Option (Grid 12) := box12133_9_gram146_rightRows.map Grid.ofRows
private theorem box12133_9_gram146_right_eq : splitChild? row12133Orientation.signs box12133_9_gram146_run0 0 0 1 8 (184993823925872) true = box12133_9_gram146_right := by decide +kernel

private def box12133_9_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram146_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_9_gram147_run0 : Option (Grid 12) := box12133_9_gram147_run0Rows.map Grid.ofRows
private theorem box12133_9_gram147_run0_eq : (box12133_9_gram146_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_9_gram147_run0 := by decide +kernel

private theorem box12133_9_gram147_run : box12133_9_gram146_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_9_gram147_run0 :=
  box12133_9_gram147_run0_eq

private def box12133_9_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram147_run0 0 0 4 8 (82679849466494) false).map Grid.toRows)
private def box12133_9_gram147_left : Option (Grid 12) := box12133_9_gram147_leftRows.map Grid.ofRows
private theorem box12133_9_gram147_left_eq : splitChild? row12133Orientation.signs box12133_9_gram147_run0 0 0 4 8 (82679849466494) false = box12133_9_gram147_left := by decide +kernel

private def box12133_9_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram147_run0 0 0 4 8 (82679849466494) true).map Grid.toRows)
private def box12133_9_gram147_right : Option (Grid 12) := box12133_9_gram147_rightRows.map Grid.ofRows
private theorem box12133_9_gram147_right_eq : splitChild? row12133Orientation.signs box12133_9_gram147_run0 0 0 4 8 (82679849466494) true = box12133_9_gram147_right := by decide +kernel

private def box12133_9_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram147_left.bind (run row12133Orientation.signs 20 0x54b85183b243b5805398b3849384b04343b1b7314031ba84b384b18443b1b498b198b38491844381))).map Grid.toRows)
private def box12133_9_gram148_run0 : Option (Grid 12) := box12133_9_gram148_run0Rows.map Grid.ofRows
private theorem box12133_9_gram148_run0_eq : (box12133_9_gram147_left.bind (run row12133Orientation.signs 20 0x54b85183b243b5805398b3849384b04343b1b7314031ba84b384b18443b1b498b198b38491844381)) = box12133_9_gram148_run0 := by decide +kernel

private theorem box12133_9_gram148_run : box12133_9_gram147_left.bind (run row12133Orientation.signs 20 0x54b85183b243b5805398b3849384b04343b1b7314031ba84b384b18443b1b498b198b38491844381) = box12133_9_gram148_run0 :=
  box12133_9_gram148_run0_eq

private def box12133_9_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram148_run0 0 0 1 10 (34827709071034) false).map Grid.toRows)
private def box12133_9_gram148_left : Option (Grid 12) := box12133_9_gram148_leftRows.map Grid.ofRows
private theorem box12133_9_gram148_left_eq : splitChild? row12133Orientation.signs box12133_9_gram148_run0 0 0 1 10 (34827709071034) false = box12133_9_gram148_left := by decide +kernel

private def box12133_9_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram148_run0 0 0 1 10 (34827709071034) true).map Grid.toRows)
private def box12133_9_gram148_right : Option (Grid 12) := box12133_9_gram148_rightRows.map Grid.ofRows
private theorem box12133_9_gram148_right_eq : splitChild? row12133Orientation.signs box12133_9_gram148_run0 0 0 1 10 (34827709071034) true = box12133_9_gram148_right := by decide +kernel

private def box12133_9_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram148_left.bind (run row12133Orientation.signs 32 0x72b6b27172b6b7a1b27172b6ba85a871b27172b687b3b7a1b5a1b27172b6ba85a871b27172b687b3b7a1b5a1b27172b6ba85a871b27172b687b3b7a1b5a1b27172b6ba85a871b27172b687b3b7a1b5a1ba85a87187b370b3b7a1b5a174a1ba71ba51ba41a841))).map Grid.toRows)
private def box12133_9_gram149_run0 : Option (Grid 12) := box12133_9_gram149_run0Rows.map Grid.ofRows
private theorem box12133_9_gram149_run0_eq : (box12133_9_gram148_left.bind (run row12133Orientation.signs 32 0x72b6b27172b6b7a1b27172b6ba85a871b27172b687b3b7a1b5a1b27172b6ba85a871b27172b687b3b7a1b5a1b27172b6ba85a871b27172b687b3b7a1b5a1b27172b6ba85a871b27172b687b3b7a1b5a1ba85a87187b370b3b7a1b5a174a1ba71ba51ba41a841)) = box12133_9_gram149_run0 := by decide +kernel

private def box12133_9_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram149_run0.bind (run row12133Orientation.signs 19 0x72b6b27172b6b7a1b27172b6ba85a871b27172b687b3b7a1b5a1b27172b6ba85a871b27172b6))).map Grid.toRows)
private def box12133_9_gram149_run32 : Option (Grid 12) := box12133_9_gram149_run32Rows.map Grid.ofRows
private theorem box12133_9_gram149_run32_eq : (box12133_9_gram149_run0.bind (run row12133Orientation.signs 19 0x72b6b27172b6b7a1b27172b6ba85a871b27172b687b3b7a1b5a1b27172b6ba85a871b27172b6)) = box12133_9_gram149_run32 := by decide +kernel

private theorem box12133_9_gram149_run : box12133_9_gram148_left.bind (run row12133Orientation.signs 51 0x72b6b27172b6b7a1b27172b6ba85a871b27172b687b3b7a1b5a1b27172b6ba85a871b27172b687b3b7a1b5a1b27172b6ba85a871b27172b687b3b7a1b5a1b27172b6ba85a871b27172b687b3b7a1b5a1ba85a87187b370b3b7a1b5a174a1ba71ba51ba41a841) = box12133_9_gram149_run32 :=
  run_from_eq row12133Orientation.signs 32 19 0x72b6b27172b6b7a1b27172b6ba85a871b27172b687b3b7a1b5a1b27172b6ba85a871b27172b687b3b7a1b5a1b27172b6ba85a871b27172b687b3b7a1b5a1b27172b6ba85a871b27172b687b3b7a1b5a1ba85a87187b370b3b7a1b5a174a1ba71ba51ba41a841 box12133_9_gram149_run0_eq (box12133_9_gram149_run32_eq)

private def box12133_9_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram149_run32 0 0 1 8 (173749614784888) false).map Grid.toRows)
private def box12133_9_gram149_left : Option (Grid 12) := box12133_9_gram149_leftRows.map Grid.ofRows
private theorem box12133_9_gram149_left_eq : splitChild? row12133Orientation.signs box12133_9_gram149_run32 0 0 1 8 (173749614784888) false = box12133_9_gram149_left := by decide +kernel

private def box12133_9_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram149_run32 0 0 1 8 (173749614784888) true).map Grid.toRows)
private def box12133_9_gram149_right : Option (Grid 12) := box12133_9_gram149_rightRows.map Grid.ofRows
private theorem box12133_9_gram149_right_eq : splitChild? row12133Orientation.signs box12133_9_gram149_run32 0 0 1 8 (173749614784888) true = box12133_9_gram149_right := by decide +kernel

private def box12133_9_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram149_left.bind (run row12133Orientation.signs 13 0xb0766072b7a1ba51b731b1989184b084708387a1a871a8418031))).map Grid.toRows)
private def box12133_9_gram150_run0 : Option (Grid 12) := box12133_9_gram150_run0Rows.map Grid.ofRows
private theorem box12133_9_gram150_run0_eq : (box12133_9_gram149_left.bind (run row12133Orientation.signs 13 0xb0766072b7a1ba51b731b1989184b084708387a1a871a8418031)) = box12133_9_gram150_run0 := by decide +kernel

private theorem box12133_9_gram150_run : box12133_9_gram149_left.bind (run row12133Orientation.signs 13 0xb0766072b7a1ba51b731b1989184b084708387a1a871a8418031) = box12133_9_gram150_run0 :=
  box12133_9_gram150_run0_eq

def box12133_9_gram150 : Tree 12 := .close 13 0xb0766072b7a1ba51b731b1989184b084708387a1a871a8418031
private theorem box12133_9_gram150_checked : box12133_9_gram150.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram149_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram150_run (by decide +kernel)

private def box12133_9_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram149_right.bind (run row12133Orientation.signs 32 0x40b880b4b08440b3b062b271403172b6b384607243b1b7a170a1b271a041403172b6ba85b384a073a3b143b1b7a1b5a170a1ba71a871b271a041b731b19872b6ba8587b4a3b4b3849184a073a3b1b5a174814381a871b271a8418031))).map Grid.toRows)
private def box12133_9_gram151_run0 : Option (Grid 12) := box12133_9_gram151_run0Rows.map Grid.ofRows
private theorem box12133_9_gram151_run0_eq : (box12133_9_gram149_right.bind (run row12133Orientation.signs 32 0x40b880b4b08440b3b062b271403172b6b384607243b1b7a170a1b271a041403172b6ba85b384a073a3b143b1b7a1b5a170a1ba71a871b271a041b731b19872b6ba8587b4a3b4b3849184a073a3b1b5a174814381a871b271a8418031)) = box12133_9_gram151_run0 := by decide +kernel

private def box12133_9_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram151_run0.bind (run row12133Orientation.signs 14 0x40b880b4b08440b3b062b271403172b6b384607243b1b7a170a1b271))).map Grid.toRows)
private def box12133_9_gram151_run32 : Option (Grid 12) := box12133_9_gram151_run32Rows.map Grid.ofRows
private theorem box12133_9_gram151_run32_eq : (box12133_9_gram151_run0.bind (run row12133Orientation.signs 14 0x40b880b4b08440b3b062b271403172b6b384607243b1b7a170a1b271)) = box12133_9_gram151_run32 := by decide +kernel

private theorem box12133_9_gram151_run : box12133_9_gram149_right.bind (run row12133Orientation.signs 46 0x40b880b4b08440b3b062b271403172b6b384607243b1b7a170a1b271a041403172b6ba85b384a073a3b143b1b7a1b5a170a1ba71a871b271a041b731b19872b6ba8587b4a3b4b3849184a073a3b1b5a174814381a871b271a8418031) = box12133_9_gram151_run32 :=
  run_from_eq row12133Orientation.signs 32 14 0x40b880b4b08440b3b062b271403172b6b384607243b1b7a170a1b271a041403172b6ba85b384a073a3b143b1b7a1b5a170a1ba71a871b271a041b731b19872b6ba8587b4a3b4b3849184a073a3b1b5a174814381a871b271a8418031 box12133_9_gram151_run0_eq (box12133_9_gram151_run32_eq)

def box12133_9_gram151 : Tree 12 := .close 46 0x40b880b4b08440b3b062b271403172b6b384607243b1b7a170a1b271a041403172b6ba85b384a073a3b143b1b7a1b5a170a1ba71a871b271a041b731b19872b6ba8587b4a3b4b3849184a073a3b1b5a174814381a871b271a8418031
private theorem box12133_9_gram151_checked : box12133_9_gram151.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram149_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram151_run (by decide +kernel)

def box12133_9_gram149 : Tree 12 := .split 51 0x72b6b27172b6b7a1b27172b6ba85a871b27172b687b3b7a1b5a1b27172b6ba85a871b27172b687b3b7a1b5a1b27172b6ba85a871b27172b687b3b7a1b5a1b27172b6ba85a871b27172b687b3b7a1b5a1ba85a87187b370b3b7a1b5a174a1ba71ba51ba41a841 1 8 (173749614784888) box12133_9_gram150 box12133_9_gram151
private theorem box12133_9_gram149_checked : box12133_9_gram149.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram148_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram149_run box12133_9_gram149_left_eq box12133_9_gram149_right_eq box12133_9_gram150_checked box12133_9_gram151_checked

private def box12133_9_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram148_right.bind (run row12133Orientation.signs 32 0xb062603232b1b130213032102175b06275a1b2a1a25172b651a46072b7a1b2a1a271a25154b872b6ba85a8b451a470b3b7a1b5a1b2a1ba51a25154b851a4b5a154b8ba85b5a1ba51ba8551a4ba84a841))).map Grid.toRows)
private def box12133_9_gram152_run0 : Option (Grid 12) := box12133_9_gram152_run0Rows.map Grid.ofRows
private theorem box12133_9_gram152_run0_eq : (box12133_9_gram148_right.bind (run row12133Orientation.signs 32 0xb062603232b1b130213032102175b06275a1b2a1a25172b651a46072b7a1b2a1a271a25154b872b6ba85a8b451a470b3b7a1b5a1b2a1ba51a25154b851a4b5a154b8ba85b5a1ba51ba8551a4ba84a841)) = box12133_9_gram152_run0 := by decide +kernel

private def box12133_9_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram152_run0.bind (run row12133Orientation.signs 8 0xb062603232b1b130213032102175b062))).map Grid.toRows)
private def box12133_9_gram152_run32 : Option (Grid 12) := box12133_9_gram152_run32Rows.map Grid.ofRows
private theorem box12133_9_gram152_run32_eq : (box12133_9_gram152_run0.bind (run row12133Orientation.signs 8 0xb062603232b1b130213032102175b062)) = box12133_9_gram152_run32 := by decide +kernel

private theorem box12133_9_gram152_run : box12133_9_gram148_right.bind (run row12133Orientation.signs 40 0xb062603232b1b130213032102175b06275a1b2a1a25172b651a46072b7a1b2a1a271a25154b872b6ba85a8b451a470b3b7a1b5a1b2a1ba51a25154b851a4b5a154b8ba85b5a1ba51ba8551a4ba84a841) = box12133_9_gram152_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0xb062603232b1b130213032102175b06275a1b2a1a25172b651a46072b7a1b2a1a271a25154b872b6ba85a8b451a470b3b7a1b5a1b2a1ba51a25154b851a4b5a154b8ba85b5a1ba51ba8551a4ba84a841 box12133_9_gram152_run0_eq (box12133_9_gram152_run32_eq)

def box12133_9_gram152 : Tree 12 := .close 40 0xb062603232b1b130213032102175b06275a1b2a1a25172b651a46072b7a1b2a1a271a25154b872b6ba85a8b451a470b3b7a1b5a1b2a1ba51a25154b851a4b5a154b8ba85b5a1ba51ba8551a4ba84a841
private theorem box12133_9_gram152_checked : box12133_9_gram152.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram148_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram152_run (by decide +kernel)

def box12133_9_gram148 : Tree 12 := .split 20 0x54b85183b243b5805398b3849384b04343b1b7314031ba84b384b18443b1b498b198b38491844381 1 10 (34827709071034) box12133_9_gram149 box12133_9_gram152
private theorem box12133_9_gram148_checked : box12133_9_gram148.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram147_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram148_run box12133_9_gram148_left_eq box12133_9_gram148_right_eq box12133_9_gram149_checked box12133_9_gram152_checked

private def box12133_9_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram147_right.bind (run row12133Orientation.signs 32 0xb08440b3b062b2712130321072b6b3846072b2712130321072b670b3b04343b1b7a1b2712130321021b772b6ba85a8b4b7a1b27172b6ba85a8b4b5a1a871b271ba5172b687b4b3845183b7a1b2a1ba51b58053989384b084518374b143b1ba71ba41b731b4985398b198ba84b3849384918443814081))).map Grid.toRows)
private def box12133_9_gram153_run0 : Option (Grid 12) := box12133_9_gram153_run0Rows.map Grid.ofRows
private theorem box12133_9_gram153_run0_eq : (box12133_9_gram147_right.bind (run row12133Orientation.signs 32 0xb08440b3b062b2712130321072b6b3846072b2712130321072b670b3b04343b1b7a1b2712130321021b772b6ba85a8b4b7a1b27172b6ba85a8b4b5a1a871b271ba5172b687b4b3845183b7a1b2a1ba51b58053989384b084518374b143b1ba71ba41b731b4985398b198ba84b3849384918443814081)) = box12133_9_gram153_run0 := by decide +kernel

private def box12133_9_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram153_run0.bind (run row12133Orientation.signs 27 0xb08440b3b062b2712130321072b6b3846072b2712130321072b670b3b04343b1b7a1b2712130321021b772b6ba85a8b4b7a1b27172b6))).map Grid.toRows)
private def box12133_9_gram153_run32 : Option (Grid 12) := box12133_9_gram153_run32Rows.map Grid.ofRows
private theorem box12133_9_gram153_run32_eq : (box12133_9_gram153_run0.bind (run row12133Orientation.signs 27 0xb08440b3b062b2712130321072b6b3846072b2712130321072b670b3b04343b1b7a1b2712130321021b772b6ba85a8b4b7a1b27172b6)) = box12133_9_gram153_run32 := by decide +kernel

private theorem box12133_9_gram153_run : box12133_9_gram147_right.bind (run row12133Orientation.signs 59 0xb08440b3b062b2712130321072b6b3846072b2712130321072b670b3b04343b1b7a1b2712130321021b772b6ba85a8b4b7a1b27172b6ba85a8b4b5a1a871b271ba5172b687b4b3845183b7a1b2a1ba51b58053989384b084518374b143b1ba71ba41b731b4985398b198ba84b3849384918443814081) = box12133_9_gram153_run32 :=
  run_from_eq row12133Orientation.signs 32 27 0xb08440b3b062b2712130321072b6b3846072b2712130321072b670b3b04343b1b7a1b2712130321021b772b6ba85a8b4b7a1b27172b6ba85a8b4b5a1a871b271ba5172b687b4b3845183b7a1b2a1ba51b58053989384b084518374b143b1ba71ba41b731b4985398b198ba84b3849384918443814081 box12133_9_gram153_run0_eq (box12133_9_gram153_run32_eq)

def box12133_9_gram153 : Tree 12 := .close 59 0xb08440b3b062b2712130321072b6b3846072b2712130321072b670b3b04343b1b7a1b2712130321021b772b6ba85a8b4b7a1b27172b6ba85a8b4b5a1a871b271ba5172b687b4b3845183b7a1b2a1ba51b58053989384b084518374b143b1ba71ba41b731b4985398b198ba84b3849384918443814081
private theorem box12133_9_gram153_checked : box12133_9_gram153.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram147_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram153_run (by decide +kernel)

def box12133_9_gram147 : Tree 12 := .split 1 0x8031 4 8 (82679849466494) box12133_9_gram148 box12133_9_gram153
private theorem box12133_9_gram147_checked : box12133_9_gram147.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram146_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram147_run box12133_9_gram147_left_eq box12133_9_gram147_right_eq box12133_9_gram148_checked box12133_9_gram153_checked

private def box12133_9_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram146_right.bind (run row12133Orientation.signs 6 0x904140319184408343818031))).map Grid.toRows)
private def box12133_9_gram154_run0 : Option (Grid 12) := box12133_9_gram154_run0Rows.map Grid.ofRows
private theorem box12133_9_gram154_run0_eq : (box12133_9_gram146_right.bind (run row12133Orientation.signs 6 0x904140319184408343818031)) = box12133_9_gram154_run0 := by decide +kernel

private theorem box12133_9_gram154_run : box12133_9_gram146_right.bind (run row12133Orientation.signs 6 0x904140319184408343818031) = box12133_9_gram154_run0 :=
  box12133_9_gram154_run0_eq

private def box12133_9_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram154_run0 0 0 4 8 (82679849466494) false).map Grid.toRows)
private def box12133_9_gram154_left : Option (Grid 12) := box12133_9_gram154_leftRows.map Grid.ofRows
private theorem box12133_9_gram154_left_eq : splitChild? row12133Orientation.signs box12133_9_gram154_run0 0 0 4 8 (82679849466494) false = box12133_9_gram154_left := by decide +kernel

private def box12133_9_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram154_run0 0 0 4 8 (82679849466494) true).map Grid.toRows)
private def box12133_9_gram154_right : Option (Grid 12) := box12133_9_gram154_rightRows.map Grid.ofRows
private theorem box12133_9_gram154_right_eq : splitChild? row12133Orientation.signs box12133_9_gram154_run0 0 0 4 8 (82679849466494) true = box12133_9_gram154_right := by decide +kernel

private def box12133_9_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram154_left.bind (run row12133Orientation.signs 31 0xb0626032b2312130321063b421b332402130421064a742b3403132407430421070b34083b04343b180314031b198b384814343b164b9b498b198b3849184))).map Grid.toRows)
private def box12133_9_gram155_run0 : Option (Grid 12) := box12133_9_gram155_run0Rows.map Grid.ofRows
private theorem box12133_9_gram155_run0_eq : (box12133_9_gram154_left.bind (run row12133Orientation.signs 31 0xb0626032b2312130321063b421b332402130421064a742b3403132407430421070b34083b04343b180314031b198b384814343b164b9b498b198b3849184)) = box12133_9_gram155_run0 := by decide +kernel

private theorem box12133_9_gram155_run : box12133_9_gram154_left.bind (run row12133Orientation.signs 31 0xb0626032b2312130321063b421b332402130421064a742b3403132407430421070b34083b04343b180314031b198b384814343b164b9b498b198b3849184) = box12133_9_gram155_run0 :=
  box12133_9_gram155_run0_eq

def box12133_9_gram155 : Tree 12 := .close 31 0xb0626032b2312130321063b421b332402130421064a742b3403132407430421070b34083b04343b180314031b198b384814343b164b9b498b198b3849184
private theorem box12133_9_gram155_checked : box12133_9_gram155.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram154_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram155_run (by decide +kernel)

private def box12133_9_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram154_right.bind (run row12133Orientation.signs 19 0x928054b8b580908470b35183b04343b140315398b384938443b1b38443b164b9b498b1989184))).map Grid.toRows)
private def box12133_9_gram156_run0 : Option (Grid 12) := box12133_9_gram156_run0Rows.map Grid.ofRows
private theorem box12133_9_gram156_run0_eq : (box12133_9_gram154_right.bind (run row12133Orientation.signs 19 0x928054b8b580908470b35183b04343b140315398b384938443b1b38443b164b9b498b1989184)) = box12133_9_gram156_run0 := by decide +kernel

private theorem box12133_9_gram156_run : box12133_9_gram154_right.bind (run row12133Orientation.signs 19 0x928054b8b580908470b35183b04343b140315398b384938443b1b38443b164b9b498b1989184) = box12133_9_gram156_run0 :=
  box12133_9_gram156_run0_eq

private def box12133_9_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram156_run0 0 0 1 10 (34827709071034) false).map Grid.toRows)
private def box12133_9_gram156_left : Option (Grid 12) := box12133_9_gram156_leftRows.map Grid.ofRows
private theorem box12133_9_gram156_left_eq : splitChild? row12133Orientation.signs box12133_9_gram156_run0 0 0 1 10 (34827709071034) false = box12133_9_gram156_left := by decide +kernel

private def box12133_9_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram156_run0 0 0 1 10 (34827709071034) true).map Grid.toRows)
private def box12133_9_gram156_right : Option (Grid 12) := box12133_9_gram156_rightRows.map Grid.ofRows
private theorem box12133_9_gram156_right_eq : splitChild? row12133Orientation.signs box12133_9_gram156_run0 0 0 1 10 (34827709071034) true = box12133_9_gram156_right := by decide +kernel

private def box12133_9_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram156_left.bind (run row12133Orientation.signs 7 0xa073a3b4ba8442a1ba41a341a041))).map Grid.toRows)
private def box12133_9_gram157_run0 : Option (Grid 12) := box12133_9_gram157_run0Rows.map Grid.ofRows
private theorem box12133_9_gram157_run0_eq : (box12133_9_gram156_left.bind (run row12133Orientation.signs 7 0xa073a3b4ba8442a1ba41a341a041)) = box12133_9_gram157_run0 := by decide +kernel

private theorem box12133_9_gram157_run : box12133_9_gram156_left.bind (run row12133Orientation.signs 7 0xa073a3b4ba8442a1ba41a341a041) = box12133_9_gram157_run0 :=
  box12133_9_gram157_run0_eq

private def box12133_9_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram157_run0 0 0 1 8 (196238033066856) false).map Grid.toRows)
private def box12133_9_gram157_left : Option (Grid 12) := box12133_9_gram157_leftRows.map Grid.ofRows
private theorem box12133_9_gram157_left_eq : splitChild? row12133Orientation.signs box12133_9_gram157_run0 0 0 1 8 (196238033066856) false = box12133_9_gram157_left := by decide +kernel

private def box12133_9_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram157_run0 0 0 1 8 (196238033066856) true).map Grid.toRows)
private def box12133_9_gram157_right : Option (Grid 12) := box12133_9_gram157_rightRows.map Grid.ofRows
private theorem box12133_9_gram157_right_eq : splitChild? row12133Orientation.signs box12133_9_gram157_run0 0 0 1 8 (196238033066856) true = box12133_9_gram157_right := by decide +kernel

private def box12133_9_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram157_left.bind (run row12133Orientation.signs 32 0x80b440b3b062b23132402130421042b3607270a1403132402130421072b63295a073a3b143b1b7a1b271ba51a041403121305398519872b63295b384938470b3518343b1b7a1b2a1ba71ba51b731958053809280a250b1985198509891849084518340818031))).map Grid.toRows)
private def box12133_9_gram158_run0 : Option (Grid 12) := box12133_9_gram158_run0Rows.map Grid.ofRows
private theorem box12133_9_gram158_run0_eq : (box12133_9_gram157_left.bind (run row12133Orientation.signs 32 0x80b440b3b062b23132402130421042b3607270a1403132402130421072b63295a073a3b143b1b7a1b271ba51a041403121305398519872b63295b384938470b3518343b1b7a1b2a1ba71ba51b731958053809280a250b1985198509891849084518340818031)) = box12133_9_gram158_run0 := by decide +kernel

private def box12133_9_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram158_run0.bind (run row12133Orientation.signs 19 0x80b440b3b062b23132402130421042b3607270a1403132402130421072b63295a073a3b143b1))).map Grid.toRows)
private def box12133_9_gram158_run32 : Option (Grid 12) := box12133_9_gram158_run32Rows.map Grid.ofRows
private theorem box12133_9_gram158_run32_eq : (box12133_9_gram158_run0.bind (run row12133Orientation.signs 19 0x80b440b3b062b23132402130421042b3607270a1403132402130421072b63295a073a3b143b1)) = box12133_9_gram158_run32 := by decide +kernel

private theorem box12133_9_gram158_run : box12133_9_gram157_left.bind (run row12133Orientation.signs 51 0x80b440b3b062b23132402130421042b3607270a1403132402130421072b63295a073a3b143b1b7a1b271ba51a041403121305398519872b63295b384938470b3518343b1b7a1b2a1ba71ba51b731958053809280a250b1985198509891849084518340818031) = box12133_9_gram158_run32 :=
  run_from_eq row12133Orientation.signs 32 19 0x80b440b3b062b23132402130421042b3607270a1403132402130421072b63295a073a3b143b1b7a1b271ba51a041403121305398519872b63295b384938470b3518343b1b7a1b2a1ba71ba51b731958053809280a250b1985198509891849084518340818031 box12133_9_gram158_run0_eq (box12133_9_gram158_run32_eq)

def box12133_9_gram158 : Tree 12 := .close 51 0x80b440b3b062b23132402130421042b3607270a1403132402130421072b63295a073a3b143b1b7a1b271ba51a041403121305398519872b63295b384938470b3518343b1b7a1b2a1ba71ba51b731958053809280a250b1985198509891849084518340818031
private theorem box12133_9_gram158_checked : box12133_9_gram158.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram157_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram158_run (by decide +kernel)

private def box12133_9_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram157_right.bind (run row12133Orientation.signs 32 0xb062b2312130321021b3b04360722130321072b6b38421b3b7a170a1ba51a041b23140313240214042b370b3518343b1b7a1538032404210b19851985098ba85918490844083a8418031))).map Grid.toRows)
private def box12133_9_gram159_run0 : Option (Grid 12) := box12133_9_gram159_run0Rows.map Grid.ofRows
private theorem box12133_9_gram159_run0_eq : (box12133_9_gram157_right.bind (run row12133Orientation.signs 32 0xb062b2312130321021b3b04360722130321072b6b38421b3b7a170a1ba51a041b23140313240214042b370b3518343b1b7a1538032404210b19851985098ba85918490844083a8418031)) = box12133_9_gram159_run0 := by decide +kernel

private def box12133_9_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram159_run0.bind (run row12133Orientation.signs 5 0xb062b2312130321021b3))).map Grid.toRows)
private def box12133_9_gram159_run32 : Option (Grid 12) := box12133_9_gram159_run32Rows.map Grid.ofRows
private theorem box12133_9_gram159_run32_eq : (box12133_9_gram159_run0.bind (run row12133Orientation.signs 5 0xb062b2312130321021b3)) = box12133_9_gram159_run32 := by decide +kernel

private theorem box12133_9_gram159_run : box12133_9_gram157_right.bind (run row12133Orientation.signs 37 0xb062b2312130321021b3b04360722130321072b6b38421b3b7a170a1ba51a041b23140313240214042b370b3518343b1b7a1538032404210b19851985098ba85918490844083a8418031) = box12133_9_gram159_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0xb062b2312130321021b3b04360722130321072b6b38421b3b7a170a1ba51a041b23140313240214042b370b3518343b1b7a1538032404210b19851985098ba85918490844083a8418031 box12133_9_gram159_run0_eq (box12133_9_gram159_run32_eq)

def box12133_9_gram159 : Tree 12 := .close 37 0xb062b2312130321021b3b04360722130321072b6b38421b3b7a170a1ba51a041b23140313240214042b370b3518343b1b7a1538032404210b19851985098ba85918490844083a8418031
private theorem box12133_9_gram159_checked : box12133_9_gram159.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram157_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram159_run (by decide +kernel)

def box12133_9_gram157 : Tree 12 := .split 7 0xa073a3b4ba8442a1ba41a341a041 1 8 (196238033066856) box12133_9_gram158 box12133_9_gram159
private theorem box12133_9_gram157_checked : box12133_9_gram157.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram156_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram157_run box12133_9_gram157_left_eq box12133_9_gram157_right_eq box12133_9_gram158_checked box12133_9_gram159_checked

private def box12133_9_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram156_right.bind (run row12133Orientation.signs 32 0xb41040b880b4b1a440b3b043b0626032b2a1a271ba51a251ba4140312130321021b772b6b7a663b4b1a451a4b384518343b1b7a1b271ba41213064ba54b85398a6b772b6b7a63295ba85a8b4b1a4b384938443b1b7a1b5a1b2a1ba4121305398a6b73295ba85a8b4b1a4b384938443b1b7a1b5a1ba85a8b4b1a4ba8551a4ba84a841))).map Grid.toRows)
private def box12133_9_gram160_run0 : Option (Grid 12) := box12133_9_gram160_run0Rows.map Grid.ofRows
private theorem box12133_9_gram160_run0_eq : (box12133_9_gram156_right.bind (run row12133Orientation.signs 32 0xb41040b880b4b1a440b3b043b0626032b2a1a271ba51a251ba4140312130321021b772b6b7a663b4b1a451a4b384518343b1b7a1b271ba41213064ba54b85398a6b772b6b7a63295ba85a8b4b1a4b384938443b1b7a1b5a1b2a1ba4121305398a6b73295ba85a8b4b1a4b384938443b1b7a1b5a1ba85a8b4b1a4ba8551a4ba84a841)) = box12133_9_gram160_run0 := by decide +kernel

private def box12133_9_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram160_run0.bind (run row12133Orientation.signs 32 0xb41040b880b4b1a440b3b043b0626032b2a1a271ba51a251ba4140312130321021b772b6b7a663b4b1a451a4b384518343b1b7a1b271ba41213064ba54b85398a6b7))).map Grid.toRows)
private def box12133_9_gram160_run32 : Option (Grid 12) := box12133_9_gram160_run32Rows.map Grid.ofRows
private theorem box12133_9_gram160_run32_eq : (box12133_9_gram160_run0.bind (run row12133Orientation.signs 32 0xb41040b880b4b1a440b3b043b0626032b2a1a271ba51a251ba4140312130321021b772b6b7a663b4b1a451a4b384518343b1b7a1b271ba41213064ba54b85398a6b7)) = box12133_9_gram160_run32 := by decide +kernel

private def box12133_9_gram160_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram160_run32.bind (run row12133Orientation.signs 1 0xb410))).map Grid.toRows)
private def box12133_9_gram160_run64 : Option (Grid 12) := box12133_9_gram160_run64Rows.map Grid.ofRows
private theorem box12133_9_gram160_run64_eq : (box12133_9_gram160_run32.bind (run row12133Orientation.signs 1 0xb410)) = box12133_9_gram160_run64 := by decide +kernel

private theorem box12133_9_gram160_run : box12133_9_gram156_right.bind (run row12133Orientation.signs 65 0xb41040b880b4b1a440b3b043b0626032b2a1a271ba51a251ba4140312130321021b772b6b7a663b4b1a451a4b384518343b1b7a1b271ba41213064ba54b85398a6b772b6b7a63295ba85a8b4b1a4b384938443b1b7a1b5a1b2a1ba4121305398a6b73295ba85a8b4b1a4b384938443b1b7a1b5a1ba85a8b4b1a4ba8551a4ba84a841) = box12133_9_gram160_run64 :=
  run_from_eq row12133Orientation.signs 32 33 0xb41040b880b4b1a440b3b043b0626032b2a1a271ba51a251ba4140312130321021b772b6b7a663b4b1a451a4b384518343b1b7a1b271ba41213064ba54b85398a6b772b6b7a63295ba85a8b4b1a4b384938443b1b7a1b5a1b2a1ba4121305398a6b73295ba85a8b4b1a4b384938443b1b7a1b5a1ba85a8b4b1a4ba8551a4ba84a841 box12133_9_gram160_run0_eq (run_from_eq row12133Orientation.signs 32 1 0xb41040b880b4b1a440b3b043b0626032b2a1a271ba51a251ba4140312130321021b772b6b7a663b4b1a451a4b384518343b1b7a1b271ba41213064ba54b85398a6b7 box12133_9_gram160_run32_eq (box12133_9_gram160_run64_eq))

def box12133_9_gram160 : Tree 12 := .close 65 0xb41040b880b4b1a440b3b043b0626032b2a1a271ba51a251ba4140312130321021b772b6b7a663b4b1a451a4b384518343b1b7a1b271ba41213064ba54b85398a6b772b6b7a63295ba85a8b4b1a4b384938443b1b7a1b5a1b2a1ba4121305398a6b73295ba85a8b4b1a4b384938443b1b7a1b5a1ba85a8b4b1a4ba8551a4ba84a841
private theorem box12133_9_gram160_checked : box12133_9_gram160.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram156_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram160_run (by decide +kernel)

def box12133_9_gram156 : Tree 12 := .split 19 0x928054b8b580908470b35183b04343b140315398b384938443b1b38443b164b9b498b1989184 1 10 (34827709071034) box12133_9_gram157 box12133_9_gram160
private theorem box12133_9_gram156_checked : box12133_9_gram156.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram154_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram156_run box12133_9_gram156_left_eq box12133_9_gram156_right_eq box12133_9_gram157_checked box12133_9_gram160_checked

def box12133_9_gram154 : Tree 12 := .split 6 0x904140319184408343818031 4 8 (82679849466494) box12133_9_gram155 box12133_9_gram156
private theorem box12133_9_gram154_checked : box12133_9_gram154.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram146_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram154_run box12133_9_gram154_left_eq box12133_9_gram154_right_eq box12133_9_gram155_checked box12133_9_gram156_checked

def box12133_9_gram146 : Tree 12 := .split 2 0x74a142a1 1 8 (184993823925872) box12133_9_gram147 box12133_9_gram154
private theorem box12133_9_gram146_checked : box12133_9_gram146.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram145_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram146_run box12133_9_gram146_left_eq box12133_9_gram146_right_eq box12133_9_gram147_checked box12133_9_gram154_checked

private theorem box12133_9_gram161_run : box12133_9_gram145_right.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram145_right :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram145_right

private def box12133_9_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram145_right 0 0 1 8 (184993823925872) false).map Grid.toRows)
private def box12133_9_gram161_left : Option (Grid 12) := box12133_9_gram161_leftRows.map Grid.ofRows
private theorem box12133_9_gram161_left_eq : splitChild? row12133Orientation.signs box12133_9_gram145_right 0 0 1 8 (184993823925872) false = box12133_9_gram161_left := by decide +kernel

private def box12133_9_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram145_right 0 0 1 8 (184993823925872) true).map Grid.toRows)
private def box12133_9_gram161_right : Option (Grid 12) := box12133_9_gram161_rightRows.map Grid.ofRows
private theorem box12133_9_gram161_right_eq : splitChild? row12133Orientation.signs box12133_9_gram145_right 0 0 1 8 (184993823925872) true = box12133_9_gram161_right := by decide +kernel

private def box12133_9_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram161_left.bind (run row12133Orientation.signs 8 0xb5805183b04340315398b38493844381))).map Grid.toRows)
private def box12133_9_gram162_run0 : Option (Grid 12) := box12133_9_gram162_run0Rows.map Grid.ofRows
private theorem box12133_9_gram162_run0_eq : (box12133_9_gram161_left.bind (run row12133Orientation.signs 8 0xb5805183b04340315398b38493844381)) = box12133_9_gram162_run0 := by decide +kernel

private theorem box12133_9_gram162_run : box12133_9_gram161_left.bind (run row12133Orientation.signs 8 0xb5805183b04340315398b38493844381) = box12133_9_gram162_run0 :=
  box12133_9_gram162_run0_eq

private def box12133_9_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram162_run0 0 0 4 8 (82679849466494) false).map Grid.toRows)
private def box12133_9_gram162_left : Option (Grid 12) := box12133_9_gram162_leftRows.map Grid.ofRows
private theorem box12133_9_gram162_left_eq : splitChild? row12133Orientation.signs box12133_9_gram162_run0 0 0 4 8 (82679849466494) false = box12133_9_gram162_left := by decide +kernel

private def box12133_9_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram162_run0 0 0 4 8 (82679849466494) true).map Grid.toRows)
private def box12133_9_gram162_right : Option (Grid 12) := box12133_9_gram162_rightRows.map Grid.ofRows
private theorem box12133_9_gram162_right_eq : splitChild? row12133Orientation.signs box12133_9_gram162_run0 0 0 4 8 (82679849466494) true = box12133_9_gram162_right := by decide +kernel

private def box12133_9_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram162_left.bind (run row12133Orientation.signs 32 0xb3212130321021baba85a8b4b1a4b5a1b2a1ba51a25151a4b384518354b85398b5a1ba41ba859384b184518343b1b580b4985398b198ba84b38493849184b0844381a841))).map Grid.toRows)
private def box12133_9_gram163_run0 : Option (Grid 12) := box12133_9_gram163_run0Rows.map Grid.ofRows
private theorem box12133_9_gram163_run0_eq : (box12133_9_gram162_left.bind (run row12133Orientation.signs 32 0xb3212130321021baba85a8b4b1a4b5a1b2a1ba51a25151a4b384518354b85398b5a1ba41ba859384b184518343b1b580b4985398b198ba84b38493849184b0844381a841)) = box12133_9_gram163_run0 := by decide +kernel

private def box12133_9_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram163_run0.bind (run row12133Orientation.signs 2 0xb3212130))).map Grid.toRows)
private def box12133_9_gram163_run32 : Option (Grid 12) := box12133_9_gram163_run32Rows.map Grid.ofRows
private theorem box12133_9_gram163_run32_eq : (box12133_9_gram163_run0.bind (run row12133Orientation.signs 2 0xb3212130)) = box12133_9_gram163_run32 := by decide +kernel

private theorem box12133_9_gram163_run : box12133_9_gram162_left.bind (run row12133Orientation.signs 34 0xb3212130321021baba85a8b4b1a4b5a1b2a1ba51a25151a4b384518354b85398b5a1ba41ba859384b184518343b1b580b4985398b198ba84b38493849184b0844381a841) = box12133_9_gram163_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xb3212130321021baba85a8b4b1a4b5a1b2a1ba51a25151a4b384518354b85398b5a1ba41ba859384b184518343b1b580b4985398b198ba84b38493849184b0844381a841 box12133_9_gram163_run0_eq (box12133_9_gram163_run32_eq)

def box12133_9_gram163 : Tree 12 := .close 34 0xb3212130321021baba85a8b4b1a4b5a1b2a1ba51a25151a4b384518354b85398b5a1ba41ba859384b184518343b1b580b4985398b198ba84b38493849184b0844381a841
private theorem box12133_9_gram163_checked : box12133_9_gram163.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram162_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram163_run (by decide +kernel)

private def box12133_9_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram162_right.bind (run row12133Orientation.signs 32 0xb13232b1b2a1ba51a2512130321021b772b6b7a6b1a4b7a1b2a1ba51a251ba41b1a451a4518354b85398a6b7b7a6ba85a8b4b384938443b1b7a1b5a1ba85b384518343b1b5a1ba41b4985398b1985198ba85ba84b384938491844381a841))).map Grid.toRows)
private def box12133_9_gram164_run0 : Option (Grid 12) := box12133_9_gram164_run0Rows.map Grid.ofRows
private theorem box12133_9_gram164_run0_eq : (box12133_9_gram162_right.bind (run row12133Orientation.signs 32 0xb13232b1b2a1ba51a2512130321021b772b6b7a6b1a4b7a1b2a1ba51a251ba41b1a451a4518354b85398a6b7b7a6ba85a8b4b384938443b1b7a1b5a1ba85b384518343b1b5a1ba41b4985398b1985198ba85ba84b384938491844381a841)) = box12133_9_gram164_run0 := by decide +kernel

private def box12133_9_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram164_run0.bind (run row12133Orientation.signs 15 0xb13232b1b2a1ba51a2512130321021b772b6b7a6b1a4b7a1b2a1ba51a251))).map Grid.toRows)
private def box12133_9_gram164_run32 : Option (Grid 12) := box12133_9_gram164_run32Rows.map Grid.ofRows
private theorem box12133_9_gram164_run32_eq : (box12133_9_gram164_run0.bind (run row12133Orientation.signs 15 0xb13232b1b2a1ba51a2512130321021b772b6b7a6b1a4b7a1b2a1ba51a251)) = box12133_9_gram164_run32 := by decide +kernel

private theorem box12133_9_gram164_run : box12133_9_gram162_right.bind (run row12133Orientation.signs 47 0xb13232b1b2a1ba51a2512130321021b772b6b7a6b1a4b7a1b2a1ba51a251ba41b1a451a4518354b85398a6b7b7a6ba85a8b4b384938443b1b7a1b5a1ba85b384518343b1b5a1ba41b4985398b1985198ba85ba84b384938491844381a841) = box12133_9_gram164_run32 :=
  run_from_eq row12133Orientation.signs 32 15 0xb13232b1b2a1ba51a2512130321021b772b6b7a6b1a4b7a1b2a1ba51a251ba41b1a451a4518354b85398a6b7b7a6ba85a8b4b384938443b1b7a1b5a1ba85b384518343b1b5a1ba41b4985398b1985198ba85ba84b384938491844381a841 box12133_9_gram164_run0_eq (box12133_9_gram164_run32_eq)

def box12133_9_gram164 : Tree 12 := .close 47 0xb13232b1b2a1ba51a2512130321021b772b6b7a6b1a4b7a1b2a1ba51a251ba41b1a451a4518354b85398a6b7b7a6ba85a8b4b384938443b1b7a1b5a1ba85b384518343b1b5a1ba41b4985398b1985198ba85ba84b384938491844381a841
private theorem box12133_9_gram164_checked : box12133_9_gram164.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram162_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram164_run (by decide +kernel)

def box12133_9_gram162 : Tree 12 := .split 8 0xb5805183b04340315398b38493844381 4 8 (82679849466494) box12133_9_gram163 box12133_9_gram164
private theorem box12133_9_gram162_checked : box12133_9_gram162.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram161_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram162_run box12133_9_gram162_left_eq box12133_9_gram162_right_eq box12133_9_gram163_checked box12133_9_gram164_checked

private def box12133_9_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram161_right.bind (run row12133Orientation.signs 12 0x51a454b8b580b0434031b38443b1b198b384918443818031))).map Grid.toRows)
private def box12133_9_gram165_run0 : Option (Grid 12) := box12133_9_gram165_run0Rows.map Grid.ofRows
private theorem box12133_9_gram165_run0_eq : (box12133_9_gram161_right.bind (run row12133Orientation.signs 12 0x51a454b8b580b0434031b38443b1b198b384918443818031)) = box12133_9_gram165_run0 := by decide +kernel

private theorem box12133_9_gram165_run : box12133_9_gram161_right.bind (run row12133Orientation.signs 12 0x51a454b8b580b0434031b38443b1b198b384918443818031) = box12133_9_gram165_run0 :=
  box12133_9_gram165_run0_eq

private def box12133_9_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram165_run0 0 0 4 8 (82679849466494) false).map Grid.toRows)
private def box12133_9_gram165_left : Option (Grid 12) := box12133_9_gram165_leftRows.map Grid.ofRows
private theorem box12133_9_gram165_left_eq : splitChild? row12133Orientation.signs box12133_9_gram165_run0 0 0 4 8 (82679849466494) false = box12133_9_gram165_left := by decide +kernel

private def box12133_9_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram165_run0 0 0 4 8 (82679849466494) true).map Grid.toRows)
private def box12133_9_gram165_right : Option (Grid 12) := box12133_9_gram165_rightRows.map Grid.ofRows
private theorem box12133_9_gram165_right_eq : splitChild? row12133Orientation.signs box12133_9_gram165_run0 0 0 4 8 (82679849466494) true = box12133_9_gram165_right := by decide +kernel

private def box12133_9_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram165_left.bind (run row12133Orientation.signs 32 0x51a991b851b8b1a5ba85a8b4a1b4b1a451a45183b5a1ba51ba4154b85398b1985198ba8551a4ba949384814343b1a941a841b58054b8b498b198b3849184b08440838143))).map Grid.toRows)
private def box12133_9_gram166_run0 : Option (Grid 12) := box12133_9_gram166_run0Rows.map Grid.ofRows
private theorem box12133_9_gram166_run0_eq : (box12133_9_gram165_left.bind (run row12133Orientation.signs 32 0x51a991b851b8b1a5ba85a8b4a1b4b1a451a45183b5a1ba51ba4154b85398b1985198ba8551a4ba949384814343b1a941a841b58054b8b498b198b3849184b08440838143)) = box12133_9_gram166_run0 := by decide +kernel

private def box12133_9_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram166_run0.bind (run row12133Orientation.signs 2 0x51a991b8))).map Grid.toRows)
private def box12133_9_gram166_run32 : Option (Grid 12) := box12133_9_gram166_run32Rows.map Grid.ofRows
private theorem box12133_9_gram166_run32_eq : (box12133_9_gram166_run0.bind (run row12133Orientation.signs 2 0x51a991b8)) = box12133_9_gram166_run32 := by decide +kernel

private theorem box12133_9_gram166_run : box12133_9_gram165_left.bind (run row12133Orientation.signs 34 0x51a991b851b8b1a5ba85a8b4a1b4b1a451a45183b5a1ba51ba4154b85398b1985198ba8551a4ba949384814343b1a941a841b58054b8b498b198b3849184b08440838143) = box12133_9_gram166_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0x51a991b851b8b1a5ba85a8b4a1b4b1a451a45183b5a1ba51ba4154b85398b1985198ba8551a4ba949384814343b1a941a841b58054b8b498b198b3849184b08440838143 box12133_9_gram166_run0_eq (box12133_9_gram166_run32_eq)

def box12133_9_gram166 : Tree 12 := .close 34 0x51a991b851b8b1a5ba85a8b4a1b4b1a451a45183b5a1ba51ba4154b85398b1985198ba8551a4ba949384814343b1a941a841b58054b8b498b198b3849184b08440838143
private theorem box12133_9_gram166_checked : box12133_9_gram166.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram165_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram166_run (by decide +kernel)

private def box12133_9_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram165_right.bind (run row12133Orientation.signs 24 0xb1a5a1b451a4ba51ba4154b8b5a4b1a451a454b8ba85a8b4b5a1ba41ba85a8b4b1a4ba84b498b1985198ba859184a841))).map Grid.toRows)
private def box12133_9_gram167_run0 : Option (Grid 12) := box12133_9_gram167_run0Rows.map Grid.ofRows
private theorem box12133_9_gram167_run0_eq : (box12133_9_gram165_right.bind (run row12133Orientation.signs 24 0xb1a5a1b451a4ba51ba4154b8b5a4b1a451a454b8ba85a8b4b5a1ba41ba85a8b4b1a4ba84b498b1985198ba859184a841)) = box12133_9_gram167_run0 := by decide +kernel

private theorem box12133_9_gram167_run : box12133_9_gram165_right.bind (run row12133Orientation.signs 24 0xb1a5a1b451a4ba51ba4154b8b5a4b1a451a454b8ba85a8b4b5a1ba41ba85a8b4b1a4ba84b498b1985198ba859184a841) = box12133_9_gram167_run0 :=
  box12133_9_gram167_run0_eq

def box12133_9_gram167 : Tree 12 := .close 24 0xb1a5a1b451a4ba51ba4154b8b5a4b1a451a454b8ba85a8b4b5a1ba41ba85a8b4b1a4ba84b498b1985198ba859184a841
private theorem box12133_9_gram167_checked : box12133_9_gram167.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram165_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram167_run (by decide +kernel)

def box12133_9_gram165 : Tree 12 := .split 12 0x51a454b8b580b0434031b38443b1b198b384918443818031 4 8 (82679849466494) box12133_9_gram166 box12133_9_gram167
private theorem box12133_9_gram165_checked : box12133_9_gram165.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram161_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram165_run box12133_9_gram165_left_eq box12133_9_gram165_right_eq box12133_9_gram166_checked box12133_9_gram167_checked

def box12133_9_gram161 : Tree 12 := .split 0 0x0 1 8 (184993823925872) box12133_9_gram162 box12133_9_gram165
private theorem box12133_9_gram161_checked : box12133_9_gram161.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram145_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram161_run box12133_9_gram161_left_eq box12133_9_gram161_right_eq box12133_9_gram162_checked box12133_9_gram165_checked

def box12133_9_gram145 : Tree 12 := .split 1 0xb498 1 10 (46338011280154) box12133_9_gram146 box12133_9_gram161
theorem box12133_9_gram145_checked : box12133_9_gram145.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram135_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram145_run box12133_9_gram145_left_eq box12133_9_gram145_right_eq box12133_9_gram146_checked box12133_9_gram161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
