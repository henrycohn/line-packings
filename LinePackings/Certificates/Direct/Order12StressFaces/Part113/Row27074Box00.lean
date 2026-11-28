module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27074 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27074_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27074Pattern row27074Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27074_0_start : Option (Grid 12) := box27074_0_startRows.map Grid.ofRows
private theorem box27074_0_start_eq : (some (angleStart row27074Pattern row27074Cuts (203787883138514, 204157319045446))) = box27074_0_start := by decide +kernel

private def box27074_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_0_start.bind (run row27074Orientation.signs 5 0xa25332102150a0435021))).map Grid.toRows)
private def box27074_0_gram0_run0 : Option (Grid 12) := box27074_0_gram0_run0Rows.map Grid.ofRows
private theorem box27074_0_gram0_run0_eq : (box27074_0_start.bind (run row27074Orientation.signs 5 0xa25332102150a0435021)) = box27074_0_gram0_run0 := by decide +kernel

private theorem box27074_0_gram0_run : box27074_0_start.bind (run row27074Orientation.signs 5 0xa25332102150a0435021) = box27074_0_gram0_run0 :=
  box27074_0_gram0_run0_eq

private def box27074_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_0_gram0_run0 0 0 0 7 (108883598559678) false).map Grid.toRows)
private def box27074_0_gram0_left : Option (Grid 12) := box27074_0_gram0_leftRows.map Grid.ofRows
private theorem box27074_0_gram0_left_eq : splitChild? row27074Orientation.signs box27074_0_gram0_run0 0 0 0 7 (108883598559678) false = box27074_0_gram0_left := by decide +kernel

private def box27074_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_0_gram0_run0 0 0 0 7 (108883598559678) true).map Grid.toRows)
private def box27074_0_gram0_right : Option (Grid 12) := box27074_0_gram0_rightRows.map Grid.ofRows
private theorem box27074_0_gram0_right_eq : splitChild? row27074Orientation.signs box27074_0_gram0_run0 0 0 0 7 (108883598559678) true = box27074_0_gram0_right := by decide +kernel

private theorem box27074_0_gram1_run : box27074_0_gram0_left.bind (run row27074Orientation.signs 0 0x0) = box27074_0_gram0_left :=
  run_from_zero row27074Orientation.signs 0 box27074_0_gram0_left

private def box27074_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_0_gram0_left 0 0 4 7 (-108883598559678) false).map Grid.toRows)
private def box27074_0_gram1_left : Option (Grid 12) := box27074_0_gram1_leftRows.map Grid.ofRows
private theorem box27074_0_gram1_left_eq : splitChild? row27074Orientation.signs box27074_0_gram0_left 0 0 4 7 (-108883598559678) false = box27074_0_gram1_left := by decide +kernel

private def box27074_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_0_gram0_left 0 0 4 7 (-108883598559678) true).map Grid.toRows)
private def box27074_0_gram1_right : Option (Grid 12) := box27074_0_gram1_rightRows.map Grid.ofRows
private theorem box27074_0_gram1_right_eq : splitChild? row27074Orientation.signs box27074_0_gram0_left 0 0 4 7 (-108883598559678) true = box27074_0_gram1_right := by decide +kernel

private theorem box27074_0_gram2_run : box27074_0_gram1_left.bind (run row27074Orientation.signs 0 0x0) = box27074_0_gram1_left :=
  run_from_zero row27074Orientation.signs 0 box27074_0_gram1_left

private def box27074_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_0_gram1_left 0 0 0 7 (61246738316794) false).map Grid.toRows)
private def box27074_0_gram2_left : Option (Grid 12) := box27074_0_gram2_leftRows.map Grid.ofRows
private theorem box27074_0_gram2_left_eq : splitChild? row27074Orientation.signs box27074_0_gram1_left 0 0 0 7 (61246738316794) false = box27074_0_gram2_left := by decide +kernel

private def box27074_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_0_gram1_left 0 0 0 7 (61246738316794) true).map Grid.toRows)
private def box27074_0_gram2_right : Option (Grid 12) := box27074_0_gram2_rightRows.map Grid.ofRows
private theorem box27074_0_gram2_right_eq : splitChild? row27074Orientation.signs box27074_0_gram1_left 0 0 0 7 (61246738316794) true = box27074_0_gram2_right := by decide +kernel

private def box27074_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_0_gram2_left.bind (run row27074Orientation.signs 3 0x312032a77340))).map Grid.toRows)
private def box27074_0_gram3_run0 : Option (Grid 12) := box27074_0_gram3_run0Rows.map Grid.ofRows
private theorem box27074_0_gram3_run0_eq : (box27074_0_gram2_left.bind (run row27074Orientation.signs 3 0x312032a77340)) = box27074_0_gram3_run0 := by decide +kernel

private theorem box27074_0_gram3_run : box27074_0_gram2_left.bind (run row27074Orientation.signs 3 0x312032a77340) = box27074_0_gram3_run0 :=
  box27074_0_gram3_run0_eq

def box27074_0_gram3 : Tree 12 := .close 3 0x312032a77340
private theorem box27074_0_gram3_checked : box27074_0_gram3.checkToFrom row27074Orientation.signs (fun _ => false) box27074_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27074_0_gram3_run (by decide +kernel)

private def box27074_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_0_gram2_right.bind (run row27074Orientation.signs 2 0x70a4a072))).map Grid.toRows)
private def box27074_0_gram4_run0 : Option (Grid 12) := box27074_0_gram4_run0Rows.map Grid.ofRows
private theorem box27074_0_gram4_run0_eq : (box27074_0_gram2_right.bind (run row27074Orientation.signs 2 0x70a4a072)) = box27074_0_gram4_run0 := by decide +kernel

private theorem box27074_0_gram4_run : box27074_0_gram2_right.bind (run row27074Orientation.signs 2 0x70a4a072) = box27074_0_gram4_run0 :=
  box27074_0_gram4_run0_eq

def box27074_0_gram4 : Tree 12 := .close 2 0x70a4a072
private theorem box27074_0_gram4_checked : box27074_0_gram4.checkToFrom row27074Orientation.signs (fun _ => false) box27074_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box27074_0_gram4_run (by decide +kernel)

def box27074_0_gram2 : Tree 12 := .split 0 0x0 0 7 (61246738316794) box27074_0_gram3 box27074_0_gram4
private theorem box27074_0_gram2_checked : box27074_0_gram2.checkToFrom row27074Orientation.signs (fun _ => false) box27074_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27074_0_gram2_run box27074_0_gram2_left_eq box27074_0_gram2_right_eq box27074_0_gram3_checked box27074_0_gram4_checked

private theorem box27074_0_gram5_run : box27074_0_gram1_right.bind (run row27074Orientation.signs 0 0x0) = box27074_0_gram1_right :=
  run_from_zero row27074Orientation.signs 0 box27074_0_gram1_right

private def box27074_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_0_gram1_right 0 0 0 7 (61246738316794) false).map Grid.toRows)
private def box27074_0_gram5_left : Option (Grid 12) := box27074_0_gram5_leftRows.map Grid.ofRows
private theorem box27074_0_gram5_left_eq : splitChild? row27074Orientation.signs box27074_0_gram1_right 0 0 0 7 (61246738316794) false = box27074_0_gram5_left := by decide +kernel

private def box27074_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_0_gram1_right 0 0 0 7 (61246738316794) true).map Grid.toRows)
private def box27074_0_gram5_right : Option (Grid 12) := box27074_0_gram5_rightRows.map Grid.ofRows
private theorem box27074_0_gram5_right_eq : splitChild? row27074Orientation.signs box27074_0_gram1_right 0 0 0 7 (61246738316794) true = box27074_0_gram5_right := by decide +kernel

private def box27074_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_0_gram5_left.bind (run row27074Orientation.signs 19 0xa053a043a3725321502121307320321032a7a573a27353212130732032102130a07232707340))).map Grid.toRows)
private def box27074_0_gram6_run0 : Option (Grid 12) := box27074_0_gram6_run0Rows.map Grid.ofRows
private theorem box27074_0_gram6_run0_eq : (box27074_0_gram5_left.bind (run row27074Orientation.signs 19 0xa053a043a3725321502121307320321032a7a573a27353212130732032102130a07232707340)) = box27074_0_gram6_run0 := by decide +kernel

private theorem box27074_0_gram6_run : box27074_0_gram5_left.bind (run row27074Orientation.signs 19 0xa053a043a3725321502121307320321032a7a573a27353212130732032102130a07232707340) = box27074_0_gram6_run0 :=
  box27074_0_gram6_run0_eq

def box27074_0_gram6 : Tree 12 := .close 19 0xa053a043a3725321502121307320321032a7a573a27353212130732032102130a07232707340
private theorem box27074_0_gram6_checked : box27074_0_gram6.checkToFrom row27074Orientation.signs (fun _ => false) box27074_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box27074_0_gram6_run (by decide +kernel)

private def box27074_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_0_gram5_right.bind (run row27074Orientation.signs 32 0x98b5982195218521823021308120321085b995b8328792a6a28398438043a9628291a9819281982195218521932184a0214042303210328792a6a2538043a96282919281a54073402140423021305410321042a792a650a3a25354a1a9819821502184a074a021808270427032707340a140a530321092a68043a041423184a074a042a021808270a13080a3a072))).map Grid.toRows)
private def box27074_0_gram7_run0 : Option (Grid 12) := box27074_0_gram7_run0Rows.map Grid.ofRows
private theorem box27074_0_gram7_run0_eq : (box27074_0_gram5_right.bind (run row27074Orientation.signs 32 0x98b5982195218521823021308120321085b995b8328792a6a28398438043a9628291a9819281982195218521932184a0214042303210328792a6a2538043a96282919281a54073402140423021305410321042a792a650a3a25354a1a9819821502184a074a021808270427032707340a140a530321092a68043a041423184a074a042a021808270a13080a3a072)) = box27074_0_gram7_run0 := by decide +kernel

private def box27074_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_0_gram7_run0.bind (run row27074Orientation.signs 32 0x98b5982195218521823021308120321085b995b8328792a6a28398438043a9628291a9819281982195218521932184a0214042303210328792a6a2538043a96282919281a5407340214042302130))).map Grid.toRows)
private def box27074_0_gram7_run32 : Option (Grid 12) := box27074_0_gram7_run32Rows.map Grid.ofRows
private theorem box27074_0_gram7_run32_eq : (box27074_0_gram7_run0.bind (run row27074Orientation.signs 32 0x98b5982195218521823021308120321085b995b8328792a6a28398438043a9628291a9819281982195218521932184a0214042303210328792a6a2538043a96282919281a5407340214042302130)) = box27074_0_gram7_run32 := by decide +kernel

private def box27074_0_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_0_gram7_run32.bind (run row27074Orientation.signs 7 0x98b5982195218521823021308120))).map Grid.toRows)
private def box27074_0_gram7_run64 : Option (Grid 12) := box27074_0_gram7_run64Rows.map Grid.ofRows
private theorem box27074_0_gram7_run64_eq : (box27074_0_gram7_run32.bind (run row27074Orientation.signs 7 0x98b5982195218521823021308120)) = box27074_0_gram7_run64 := by decide +kernel

private theorem box27074_0_gram7_run : box27074_0_gram5_right.bind (run row27074Orientation.signs 71 0x98b5982195218521823021308120321085b995b8328792a6a28398438043a9628291a9819281982195218521932184a0214042303210328792a6a2538043a96282919281a54073402140423021305410321042a792a650a3a25354a1a9819821502184a074a021808270427032707340a140a530321092a68043a041423184a074a042a021808270a13080a3a072) = box27074_0_gram7_run64 :=
  run_from_eq row27074Orientation.signs 32 39 0x98b5982195218521823021308120321085b995b8328792a6a28398438043a9628291a9819281982195218521932184a0214042303210328792a6a2538043a96282919281a54073402140423021305410321042a792a650a3a25354a1a9819821502184a074a021808270427032707340a140a530321092a68043a041423184a074a042a021808270a13080a3a072 box27074_0_gram7_run0_eq (run_from_eq row27074Orientation.signs 32 7 0x98b5982195218521823021308120321085b995b8328792a6a28398438043a9628291a9819281982195218521932184a0214042303210328792a6a2538043a96282919281a5407340214042302130 box27074_0_gram7_run32_eq (box27074_0_gram7_run64_eq))

def box27074_0_gram7 : Tree 12 := .close 71 0x98b5982195218521823021308120321085b995b8328792a6a28398438043a9628291a9819281982195218521932184a0214042303210328792a6a2538043a96282919281a54073402140423021305410321042a792a650a3a25354a1a9819821502184a074a021808270427032707340a140a530321092a68043a041423184a074a042a021808270a13080a3a072
private theorem box27074_0_gram7_checked : box27074_0_gram7.checkToFrom row27074Orientation.signs (fun _ => false) box27074_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box27074_0_gram7_run (by decide +kernel)

def box27074_0_gram5 : Tree 12 := .split 0 0x0 0 7 (61246738316794) box27074_0_gram6 box27074_0_gram7
private theorem box27074_0_gram5_checked : box27074_0_gram5.checkToFrom row27074Orientation.signs (fun _ => false) box27074_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27074_0_gram5_run box27074_0_gram5_left_eq box27074_0_gram5_right_eq box27074_0_gram6_checked box27074_0_gram7_checked

def box27074_0_gram1 : Tree 12 := .split 0 0x0 4 7 (-108883598559678) box27074_0_gram2 box27074_0_gram5
private theorem box27074_0_gram1_checked : box27074_0_gram1.checkToFrom row27074Orientation.signs (fun _ => false) box27074_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27074_0_gram1_run box27074_0_gram1_left_eq box27074_0_gram1_right_eq box27074_0_gram2_checked box27074_0_gram5_checked

private def box27074_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_0_gram0_right.bind (run row27074Orientation.signs 5 0x84a0a13080a3a0727130))).map Grid.toRows)
private def box27074_0_gram8_run0 : Option (Grid 12) := box27074_0_gram8_run0Rows.map Grid.ofRows
private theorem box27074_0_gram8_run0_eq : (box27074_0_gram0_right.bind (run row27074Orientation.signs 5 0x84a0a13080a3a0727130)) = box27074_0_gram8_run0 := by decide +kernel

private theorem box27074_0_gram8_run : box27074_0_gram0_right.bind (run row27074Orientation.signs 5 0x84a0a13080a3a0727130) = box27074_0_gram8_run0 :=
  box27074_0_gram8_run0_eq

private def box27074_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_0_gram8_run0 0 0 4 7 (-107959854395684) false).map Grid.toRows)
private def box27074_0_gram8_left : Option (Grid 12) := box27074_0_gram8_leftRows.map Grid.ofRows
private theorem box27074_0_gram8_left_eq : splitChild? row27074Orientation.signs box27074_0_gram8_run0 0 0 4 7 (-107959854395684) false = box27074_0_gram8_left := by decide +kernel

private def box27074_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_0_gram8_run0 0 0 4 7 (-107959854395684) true).map Grid.toRows)
private def box27074_0_gram8_right : Option (Grid 12) := box27074_0_gram8_rightRows.map Grid.ofRows
private theorem box27074_0_gram8_right_eq : splitChild? row27074Orientation.signs box27074_0_gram8_run0 0 0 4 7 (-107959854395684) true = box27074_0_gram8_right := by decide +kernel

private def box27074_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_0_gram8_left.bind (run row27074Orientation.signs 20 0x704274a170814231718021808270a140a130813071a4a17480a3a083a07270818071748042a771a4))).map Grid.toRows)
private def box27074_0_gram9_run0 : Option (Grid 12) := box27074_0_gram9_run0Rows.map Grid.ofRows
private theorem box27074_0_gram9_run0_eq : (box27074_0_gram8_left.bind (run row27074Orientation.signs 20 0x704274a170814231718021808270a140a130813071a4a17480a3a083a07270818071748042a771a4)) = box27074_0_gram9_run0 := by decide +kernel

private theorem box27074_0_gram9_run : box27074_0_gram8_left.bind (run row27074Orientation.signs 20 0x704274a170814231718021808270a140a130813071a4a17480a3a083a07270818071748042a771a4) = box27074_0_gram9_run0 :=
  box27074_0_gram9_run0_eq

def box27074_0_gram9 : Tree 12 := .close 20 0x704274a170814231718021808270a140a130813071a4a17480a3a083a07270818071748042a771a4
private theorem box27074_0_gram9_checked : box27074_0_gram9.checkToFrom row27074Orientation.signs (fun _ => false) box27074_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box27074_0_gram9_run (by decide +kernel)

private theorem box27074_0_gram10_run : box27074_0_gram8_right.bind (run row27074Orientation.signs 0 0x0) = box27074_0_gram8_right :=
  run_from_zero row27074Orientation.signs 0 box27074_0_gram8_right

private def box27074_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_0_gram8_right 0 0 0 7 (156400309107064) false).map Grid.toRows)
private def box27074_0_gram10_left : Option (Grid 12) := box27074_0_gram10_leftRows.map Grid.ofRows
private theorem box27074_0_gram10_left_eq : splitChild? row27074Orientation.signs box27074_0_gram8_right 0 0 0 7 (156400309107064) false = box27074_0_gram10_left := by decide +kernel

private def box27074_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_0_gram8_right 0 0 0 7 (156400309107064) true).map Grid.toRows)
private def box27074_0_gram10_right : Option (Grid 12) := box27074_0_gram10_rightRows.map Grid.ofRows
private theorem box27074_0_gram10_right_eq : splitChild? row27074Orientation.signs box27074_0_gram8_right 0 0 0 7 (156400309107064) true = box27074_0_gram10_right := by decide +kernel

private def box27074_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_0_gram10_left.bind (run row27074Orientation.signs 27 0xa083a0728072829198212180827092a6a296a2538043a9819281982184a021808270a140a530a130321092a680a3a072a98121808270))).map Grid.toRows)
private def box27074_0_gram11_run0 : Option (Grid 12) := box27074_0_gram11_run0Rows.map Grid.ofRows
private theorem box27074_0_gram11_run0_eq : (box27074_0_gram10_left.bind (run row27074Orientation.signs 27 0xa083a0728072829198212180827092a6a296a2538043a9819281982184a021808270a140a530a130321092a680a3a072a98121808270)) = box27074_0_gram11_run0 := by decide +kernel

private theorem box27074_0_gram11_run : box27074_0_gram10_left.bind (run row27074Orientation.signs 27 0xa083a0728072829198212180827092a6a296a2538043a9819281982184a021808270a140a530a130321092a680a3a072a98121808270) = box27074_0_gram11_run0 :=
  box27074_0_gram11_run0_eq

def box27074_0_gram11 : Tree 12 := .close 27 0xa083a0728072829198212180827092a6a296a2538043a9819281982184a021808270a140a530a130321092a680a3a072a98121808270
private theorem box27074_0_gram11_checked : box27074_0_gram11.checkToFrom row27074Orientation.signs (fun _ => false) box27074_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box27074_0_gram11_run (by decide +kernel)

private def box27074_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_0_gram10_right.bind (run row27074Orientation.signs 15 0x7052704250425432423142a0a28021808270325042a7a053507280717410))).map Grid.toRows)
private def box27074_0_gram12_run0 : Option (Grid 12) := box27074_0_gram12_run0Rows.map Grid.ofRows
private theorem box27074_0_gram12_run0_eq : (box27074_0_gram10_right.bind (run row27074Orientation.signs 15 0x7052704250425432423142a0a28021808270325042a7a053507280717410)) = box27074_0_gram12_run0 := by decide +kernel

private theorem box27074_0_gram12_run : box27074_0_gram10_right.bind (run row27074Orientation.signs 15 0x7052704250425432423142a0a28021808270325042a7a053507280717410) = box27074_0_gram12_run0 :=
  box27074_0_gram12_run0_eq

def box27074_0_gram12 : Tree 12 := .close 15 0x7052704250425432423142a0a28021808270325042a7a053507280717410
private theorem box27074_0_gram12_checked : box27074_0_gram12.checkToFrom row27074Orientation.signs (fun _ => false) box27074_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box27074_0_gram12_run (by decide +kernel)

def box27074_0_gram10 : Tree 12 := .split 0 0x0 0 7 (156400309107064) box27074_0_gram11 box27074_0_gram12
private theorem box27074_0_gram10_checked : box27074_0_gram10.checkToFrom row27074Orientation.signs (fun _ => false) box27074_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box27074_0_gram10_run box27074_0_gram10_left_eq box27074_0_gram10_right_eq box27074_0_gram11_checked box27074_0_gram12_checked

def box27074_0_gram8 : Tree 12 := .split 5 0x84a0a13080a3a0727130 4 7 (-107959854395684) box27074_0_gram9 box27074_0_gram10
private theorem box27074_0_gram8_checked : box27074_0_gram8.checkToFrom row27074Orientation.signs (fun _ => false) box27074_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27074_0_gram8_run box27074_0_gram8_left_eq box27074_0_gram8_right_eq box27074_0_gram9_checked box27074_0_gram10_checked

def box27074_0_gram0 : Tree 12 := .split 5 0xa25332102150a0435021 0 7 (108883598559678) box27074_0_gram1 box27074_0_gram8
private theorem box27074_0_gram0_checked : box27074_0_gram0.checkToFrom row27074Orientation.signs (fun _ => false) box27074_0_start = true :=
  Tree.checkToFrom_split_eq box27074_0_gram0_run box27074_0_gram0_left_eq box27074_0_gram0_right_eq box27074_0_gram1_checked box27074_0_gram8_checked

def box27074_0 : CoherenceTree 12 := .box box27074_0_gram0

theorem box27074_0_checked : box27074_0.withAngles row27074Pattern row27074Orientation.signs row27074Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27074Pattern) (s := row27074Orientation.signs) (cuts := row27074Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27074_0_gram0)
    box27074_0_start_eq box27074_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
