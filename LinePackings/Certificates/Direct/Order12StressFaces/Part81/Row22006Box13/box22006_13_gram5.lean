module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box13.Bounds

/-! # Gram checks for row 22006 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22006_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram4_left.bind (run row22006Orientation.signs 1 0xb096))).map Grid.toRows)
private def box22006_13_gram5_run0 : Option (Grid 12) := box22006_13_gram5_run0Rows.map Grid.ofRows
private theorem box22006_13_gram5_run0_eq : (box22006_13_gram4_left.bind (run row22006Orientation.signs 1 0xb096)) = box22006_13_gram5_run0 := by decide +kernel

private theorem box22006_13_gram5_run : box22006_13_gram4_left.bind (run row22006Orientation.signs 1 0xb096) = box22006_13_gram5_run0 :=
  box22006_13_gram5_run0_eq

private def box22006_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram5_run0 0 0 7 11 (-93262376314769) false).map Grid.toRows)
private def box22006_13_gram5_left : Option (Grid 12) := box22006_13_gram5_leftRows.map Grid.ofRows
private theorem box22006_13_gram5_left_eq : splitChild? row22006Orientation.signs box22006_13_gram5_run0 0 0 7 11 (-93262376314769) false = box22006_13_gram5_left := by decide +kernel

private def box22006_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram5_run0 0 0 7 11 (-93262376314769) true).map Grid.toRows)
private def box22006_13_gram5_right : Option (Grid 12) := box22006_13_gram5_rightRows.map Grid.ofRows
private theorem box22006_13_gram5_right_eq : splitChild? row22006Orientation.signs box22006_13_gram5_run0 0 0 7 11 (-93262376314769) true = box22006_13_gram5_right := by decide +kernel

private def box22006_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram5_left.bind (run row22006Orientation.signs 6 0xb083a3b8b38773b8a8b7b397))).map Grid.toRows)
private def box22006_13_gram6_run0 : Option (Grid 12) := box22006_13_gram6_run0Rows.map Grid.ofRows
private theorem box22006_13_gram6_run0_eq : (box22006_13_gram5_left.bind (run row22006Orientation.signs 6 0xb083a3b8b38773b8a8b7b397)) = box22006_13_gram6_run0 := by decide +kernel

private theorem box22006_13_gram6_run : box22006_13_gram5_left.bind (run row22006Orientation.signs 6 0xb083a3b8b38773b8a8b7b397) = box22006_13_gram6_run0 :=
  box22006_13_gram6_run0_eq

private def box22006_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram6_run0 0 0 6 11 (46196566651278) false).map Grid.toRows)
private def box22006_13_gram6_left : Option (Grid 12) := box22006_13_gram6_leftRows.map Grid.ofRows
private theorem box22006_13_gram6_left_eq : splitChild? row22006Orientation.signs box22006_13_gram6_run0 0 0 6 11 (46196566651278) false = box22006_13_gram6_left := by decide +kernel

private def box22006_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram6_run0 0 0 6 11 (46196566651278) true).map Grid.toRows)
private def box22006_13_gram6_right : Option (Grid 12) := box22006_13_gram6_rightRows.map Grid.ofRows
private theorem box22006_13_gram6_right_eq : splitChild? row22006Orientation.signs box22006_13_gram6_run0 0 0 6 11 (46196566651278) true = box22006_13_gram6_right := by decide +kernel

private def box22006_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram6_left.bind (run row22006Orientation.signs 32 0xa382a34282414231842143212130321084a774b621964276618492a3825343a28421b4602130321074ba84a774b691b62196b186b0864276618492a360727042b4602130321074ba84a774b691b62196b186b0864276618492a39183b460846074ba84a798b674b682b691b680b6b186b086b46074ba86a7b08661a4a132b460a6b784b680b670b6b086a6b886b792b680b6b096b086b276))).map Grid.toRows)
private def box22006_13_gram7_run0 : Option (Grid 12) := box22006_13_gram7_run0Rows.map Grid.ofRows
private theorem box22006_13_gram7_run0_eq : (box22006_13_gram6_left.bind (run row22006Orientation.signs 32 0xa382a34282414231842143212130321084a774b621964276618492a3825343a28421b4602130321074ba84a774b691b62196b186b0864276618492a360727042b4602130321074ba84a774b691b62196b186b0864276618492a39183b460846074ba84a798b674b682b691b680b6b186b086b46074ba86a7b08661a4a132b460a6b784b680b670b6b086a6b886b792b680b6b096b086b276)) = box22006_13_gram7_run0 := by decide +kernel

private def box22006_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram7_run0.bind (run row22006Orientation.signs 32 0xa382a34282414231842143212130321084a774b621964276618492a3825343a28421b4602130321074ba84a774b691b62196b186b0864276618492a360727042b4602130321074ba84a774b691b62196b186b08642766184))).map Grid.toRows)
private def box22006_13_gram7_run32 : Option (Grid 12) := box22006_13_gram7_run32Rows.map Grid.ofRows
private theorem box22006_13_gram7_run32_eq : (box22006_13_gram7_run0.bind (run row22006Orientation.signs 32 0xa382a34282414231842143212130321084a774b621964276618492a3825343a28421b4602130321074ba84a774b691b62196b186b0864276618492a360727042b4602130321074ba84a774b691b62196b186b08642766184)) = box22006_13_gram7_run32 := by decide +kernel

private def box22006_13_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram7_run32.bind (run row22006Orientation.signs 12 0xa382a34282414231842143212130321084a774b621964276))).map Grid.toRows)
private def box22006_13_gram7_run64 : Option (Grid 12) := box22006_13_gram7_run64Rows.map Grid.ofRows
private theorem box22006_13_gram7_run64_eq : (box22006_13_gram7_run32.bind (run row22006Orientation.signs 12 0xa382a34282414231842143212130321084a774b621964276)) = box22006_13_gram7_run64 := by decide +kernel

private theorem box22006_13_gram7_run : box22006_13_gram6_left.bind (run row22006Orientation.signs 76 0xa382a34282414231842143212130321084a774b621964276618492a3825343a28421b4602130321074ba84a774b691b62196b186b0864276618492a360727042b4602130321074ba84a774b691b62196b186b0864276618492a39183b460846074ba84a798b674b682b691b680b6b186b086b46074ba86a7b08661a4a132b460a6b784b680b670b6b086a6b886b792b680b6b096b086b276) = box22006_13_gram7_run64 :=
  run_from_eq row22006Orientation.signs 32 44 0xa382a34282414231842143212130321084a774b621964276618492a3825343a28421b4602130321074ba84a774b691b62196b186b0864276618492a360727042b4602130321074ba84a774b691b62196b186b0864276618492a39183b460846074ba84a798b674b682b691b680b6b186b086b46074ba86a7b08661a4a132b460a6b784b680b670b6b086a6b886b792b680b6b096b086b276 box22006_13_gram7_run0_eq (run_from_eq row22006Orientation.signs 32 12 0xa382a34282414231842143212130321084a774b621964276618492a3825343a28421b4602130321074ba84a774b691b62196b186b0864276618492a360727042b4602130321074ba84a774b691b62196b186b08642766184 box22006_13_gram7_run32_eq (box22006_13_gram7_run64_eq))

def box22006_13_gram7 : Tree 12 := .close 76 0xa382a34282414231842143212130321084a774b621964276618492a3825343a28421b4602130321074ba84a774b691b62196b186b0864276618492a360727042b4602130321074ba84a774b691b62196b186b0864276618492a39183b460846074ba84a798b674b682b691b680b6b186b086b46074ba86a7b08661a4a132b460a6b784b680b670b6b086a6b886b792b680b6b096b086b276
private theorem box22006_13_gram7_checked : box22006_13_gram7.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box22006_13_gram7_run (by decide +kernel)

private def box22006_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram6_right.bind (run row22006Orientation.signs 9 0x846086a7a6b7a0977064a6b886b784b674b6))).map Grid.toRows)
private def box22006_13_gram8_run0 : Option (Grid 12) := box22006_13_gram8_run0Rows.map Grid.ofRows
private theorem box22006_13_gram8_run0_eq : (box22006_13_gram6_right.bind (run row22006Orientation.signs 9 0x846086a7a6b7a0977064a6b886b784b674b6)) = box22006_13_gram8_run0 := by decide +kernel

private theorem box22006_13_gram8_run : box22006_13_gram6_right.bind (run row22006Orientation.signs 9 0x846086a7a6b7a0977064a6b886b784b674b6) = box22006_13_gram8_run0 :=
  box22006_13_gram8_run0_eq

private def box22006_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram8_run0 0 0 7 11 (-103826710374963) false).map Grid.toRows)
private def box22006_13_gram8_left : Option (Grid 12) := box22006_13_gram8_leftRows.map Grid.ofRows
private theorem box22006_13_gram8_left_eq : splitChild? row22006Orientation.signs box22006_13_gram8_run0 0 0 7 11 (-103826710374963) false = box22006_13_gram8_left := by decide +kernel

private def box22006_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram8_run0 0 0 7 11 (-103826710374963) true).map Grid.toRows)
private def box22006_13_gram8_right : Option (Grid 12) := box22006_13_gram8_rightRows.map Grid.ofRows
private theorem box22006_13_gram8_right_eq : splitChild? row22006Orientation.signs box22006_13_gram8_run0 0 0 7 11 (-103826710374963) true = box22006_13_gram8_right := by decide +kernel

private def box22006_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram8_left.bind (run row22006Orientation.signs 32 0x43212130431032104086427621a443a26072a132703232a0a19070baa3b886a784a7b38774a6b086a086a276a064806484a2b04273b8a8b7a6b7b4a784a7b39774b682b6b276))).map Grid.toRows)
private def box22006_13_gram9_run0 : Option (Grid 12) := box22006_13_gram9_run0Rows.map Grid.ofRows
private theorem box22006_13_gram9_run0_eq : (box22006_13_gram8_left.bind (run row22006Orientation.signs 32 0x43212130431032104086427621a443a26072a132703232a0a19070baa3b886a784a7b38774a6b086a086a276a064806484a2b04273b8a8b7a6b7b4a784a7b39774b682b6b276)) = box22006_13_gram9_run0 := by decide +kernel

private def box22006_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram9_run0.bind (run row22006Orientation.signs 3 0x432121304310))).map Grid.toRows)
private def box22006_13_gram9_run32 : Option (Grid 12) := box22006_13_gram9_run32Rows.map Grid.ofRows
private theorem box22006_13_gram9_run32_eq : (box22006_13_gram9_run0.bind (run row22006Orientation.signs 3 0x432121304310)) = box22006_13_gram9_run32 := by decide +kernel

private theorem box22006_13_gram9_run : box22006_13_gram8_left.bind (run row22006Orientation.signs 35 0x43212130431032104086427621a443a26072a132703232a0a19070baa3b886a784a7b38774a6b086a086a276a064806484a2b04273b8a8b7a6b7b4a784a7b39774b682b6b276) = box22006_13_gram9_run32 :=
  run_from_eq row22006Orientation.signs 32 3 0x43212130431032104086427621a443a26072a132703232a0a19070baa3b886a784a7b38774a6b086a086a276a064806484a2b04273b8a8b7a6b7b4a784a7b39774b682b6b276 box22006_13_gram9_run0_eq (box22006_13_gram9_run32_eq)

def box22006_13_gram9 : Tree 12 := .close 35 0x43212130431032104086427621a443a26072a132703232a0a19070baa3b886a784a7b38774a6b086a086a276a064806484a2b04273b8a8b7a6b7b4a784a7b39774b682b6b276
private theorem box22006_13_gram9_checked : box22006_13_gram9.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box22006_13_gram9_run (by decide +kernel)

private def box22006_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram8_right.bind (run row22006Orientation.signs 31 0xa083a342a042804282614231403143212130321061a421a4a06443a221303210a18621864276618486a784a782b674a6a276a164a3b8a8b7a6b786b7b276))).map Grid.toRows)
private def box22006_13_gram10_run0 : Option (Grid 12) := box22006_13_gram10_run0Rows.map Grid.ofRows
private theorem box22006_13_gram10_run0_eq : (box22006_13_gram8_right.bind (run row22006Orientation.signs 31 0xa083a342a042804282614231403143212130321061a421a4a06443a221303210a18621864276618486a784a782b674a6a276a164a3b8a8b7a6b786b7b276)) = box22006_13_gram10_run0 := by decide +kernel

private theorem box22006_13_gram10_run : box22006_13_gram8_right.bind (run row22006Orientation.signs 31 0xa083a342a042804282614231403143212130321061a421a4a06443a221303210a18621864276618486a784a782b674a6a276a164a3b8a8b7a6b786b7b276) = box22006_13_gram10_run0 :=
  box22006_13_gram10_run0_eq

def box22006_13_gram10 : Tree 12 := .close 31 0xa083a342a042804282614231403143212130321061a421a4a06443a221303210a18621864276618486a784a782b674a6a276a164a3b8a8b7a6b786b7b276
private theorem box22006_13_gram10_checked : box22006_13_gram10.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box22006_13_gram10_run (by decide +kernel)

def box22006_13_gram8 : Tree 12 := .split 9 0x846086a7a6b7a0977064a6b886b784b674b6 7 11 (-103826710374963) box22006_13_gram9 box22006_13_gram10
private theorem box22006_13_gram8_checked : box22006_13_gram8.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box22006_13_gram8_run box22006_13_gram8_left_eq box22006_13_gram8_right_eq box22006_13_gram9_checked box22006_13_gram10_checked

def box22006_13_gram6 : Tree 12 := .split 6 0xb083a3b8b38773b8a8b7b397 6 11 (46196566651278) box22006_13_gram7 box22006_13_gram8
private theorem box22006_13_gram6_checked : box22006_13_gram6.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box22006_13_gram6_run box22006_13_gram6_left_eq box22006_13_gram6_right_eq box22006_13_gram7_checked box22006_13_gram8_checked

private def box22006_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram5_right.bind (run row22006Orientation.signs 5 0xb062a6b8a8b786b7b276))).map Grid.toRows)
private def box22006_13_gram11_run0 : Option (Grid 12) := box22006_13_gram11_run0Rows.map Grid.ofRows
private theorem box22006_13_gram11_run0_eq : (box22006_13_gram5_right.bind (run row22006Orientation.signs 5 0xb062a6b8a8b786b7b276)) = box22006_13_gram11_run0 := by decide +kernel

private theorem box22006_13_gram11_run : box22006_13_gram5_right.bind (run row22006Orientation.signs 5 0xb062a6b8a8b786b7b276) = box22006_13_gram11_run0 :=
  box22006_13_gram11_run0_eq

private def box22006_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram11_run0 0 0 6 11 (46196566651278) false).map Grid.toRows)
private def box22006_13_gram11_left : Option (Grid 12) := box22006_13_gram11_leftRows.map Grid.ofRows
private theorem box22006_13_gram11_left_eq : splitChild? row22006Orientation.signs box22006_13_gram11_run0 0 0 6 11 (46196566651278) false = box22006_13_gram11_left := by decide +kernel

private def box22006_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram11_run0 0 0 6 11 (46196566651278) true).map Grid.toRows)
private def box22006_13_gram11_right : Option (Grid 12) := box22006_13_gram11_rightRows.map Grid.ofRows
private theorem box22006_13_gram11_right_eq : splitChild? row22006Orientation.signs box22006_13_gram11_run0 0 0 6 11 (46196566651278) true = box22006_13_gram11_right := by decide +kernel

private def box22006_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram11_left.bind (run row22006Orientation.signs 11 0x86a770b6b096b36565b26372b06263b9a6b792b6b276))).map Grid.toRows)
private def box22006_13_gram12_run0 : Option (Grid 12) := box22006_13_gram12_run0Rows.map Grid.ofRows
private theorem box22006_13_gram12_run0_eq : (box22006_13_gram11_left.bind (run row22006Orientation.signs 11 0x86a770b6b096b36565b26372b06263b9a6b792b6b276)) = box22006_13_gram12_run0 := by decide +kernel

private theorem box22006_13_gram12_run : box22006_13_gram11_left.bind (run row22006Orientation.signs 11 0x86a770b6b096b36565b26372b06263b9a6b792b6b276) = box22006_13_gram12_run0 :=
  box22006_13_gram12_run0_eq

private def box22006_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram12_run0 0 0 7 11 (-82698042254575) false).map Grid.toRows)
private def box22006_13_gram12_left : Option (Grid 12) := box22006_13_gram12_leftRows.map Grid.ofRows
private theorem box22006_13_gram12_left_eq : splitChild? row22006Orientation.signs box22006_13_gram12_run0 0 0 7 11 (-82698042254575) false = box22006_13_gram12_left := by decide +kernel

private def box22006_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram12_run0 0 0 7 11 (-82698042254575) true).map Grid.toRows)
private def box22006_13_gram12_right : Option (Grid 12) := box22006_13_gram12_rightRows.map Grid.ofRows
private theorem box22006_13_gram12_right_eq : splitChild? row22006Orientation.signs box22006_13_gram12_run0 0 0 7 11 (-82698042254575) true = box22006_13_gram12_right := by decide +kernel

private def box22006_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram12_left.bind (run row22006Orientation.signs 32 0xa26442a3a28343a2a382a34282714231432121307120321071baa18771b6b1962196b186427661a492a3918343a2a3826182a142a13221307120321098b674b682b691b6b1862186427661a4a1646182a132b460213032b9a3b886a7b38774b682b674a6b086a27692a32153607232b9a3b873b8a8b7a6b786b7b397b38797b680b670b6b096b2766072b460))).map Grid.toRows)
private def box22006_13_gram13_run0 : Option (Grid 12) := box22006_13_gram13_run0Rows.map Grid.ofRows
private theorem box22006_13_gram13_run0_eq : (box22006_13_gram12_left.bind (run row22006Orientation.signs 32 0xa26442a3a28343a2a382a34282714231432121307120321071baa18771b6b1962196b186427661a492a3918343a2a3826182a142a13221307120321098b674b682b691b6b1862186427661a4a1646182a132b460213032b9a3b886a7b38774b682b674a6b086a27692a32153607232b9a3b873b8a8b7a6b786b7b397b38797b680b670b6b096b2766072b460)) = box22006_13_gram13_run0 := by decide +kernel

private def box22006_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram13_run0.bind (run row22006Orientation.signs 32 0xa26442a3a28343a2a382a34282714231432121307120321071baa18771b6b1962196b186427661a492a3918343a2a3826182a142a13221307120321098b674b682b691b6b1862186427661a4))).map Grid.toRows)
private def box22006_13_gram13_run32 : Option (Grid 12) := box22006_13_gram13_run32Rows.map Grid.ofRows
private theorem box22006_13_gram13_run32_eq : (box22006_13_gram13_run0.bind (run row22006Orientation.signs 32 0xa26442a3a28343a2a382a34282714231432121307120321071baa18771b6b1962196b186427661a492a3918343a2a3826182a142a13221307120321098b674b682b691b6b1862186427661a4)) = box22006_13_gram13_run32 := by decide +kernel

private def box22006_13_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram13_run32.bind (run row22006Orientation.signs 6 0xa26442a3a28343a2a382a342))).map Grid.toRows)
private def box22006_13_gram13_run64 : Option (Grid 12) := box22006_13_gram13_run64Rows.map Grid.ofRows
private theorem box22006_13_gram13_run64_eq : (box22006_13_gram13_run32.bind (run row22006Orientation.signs 6 0xa26442a3a28343a2a382a342)) = box22006_13_gram13_run64 := by decide +kernel

private theorem box22006_13_gram13_run : box22006_13_gram12_left.bind (run row22006Orientation.signs 70 0xa26442a3a28343a2a382a34282714231432121307120321071baa18771b6b1962196b186427661a492a3918343a2a3826182a142a13221307120321098b674b682b691b6b1862186427661a4a1646182a132b460213032b9a3b886a7b38774b682b674a6b086a27692a32153607232b9a3b873b8a8b7a6b786b7b397b38797b680b670b6b096b2766072b460) = box22006_13_gram13_run64 :=
  run_from_eq row22006Orientation.signs 32 38 0xa26442a3a28343a2a382a34282714231432121307120321071baa18771b6b1962196b186427661a492a3918343a2a3826182a142a13221307120321098b674b682b691b6b1862186427661a4a1646182a132b460213032b9a3b886a7b38774b682b674a6b086a27692a32153607232b9a3b873b8a8b7a6b786b7b397b38797b680b670b6b096b2766072b460 box22006_13_gram13_run0_eq (run_from_eq row22006Orientation.signs 32 6 0xa26442a3a28343a2a382a34282714231432121307120321071baa18771b6b1962196b186427661a492a3918343a2a3826182a142a13221307120321098b674b682b691b6b1862186427661a4 box22006_13_gram13_run32_eq (box22006_13_gram13_run64_eq))

def box22006_13_gram13 : Tree 12 := .close 70 0xa26442a3a28343a2a382a34282714231432121307120321071baa18771b6b1962196b186427661a492a3918343a2a3826182a142a13221307120321098b674b682b691b6b1862186427661a4a1646182a132b460213032b9a3b886a7b38774b682b674a6b086a27692a32153607232b9a3b873b8a8b7a6b786b7b397b38797b680b670b6b096b2766072b460
private theorem box22006_13_gram13_checked : box22006_13_gram13.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box22006_13_gram13_run (by decide +kernel)

private def box22006_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram12_right.bind (run row22006Orientation.signs 32 0x217661a461727162a132a67121307120321071bab1862186b16561a4a164a3826182a132213032b986a7b186a27692a32153a382b35232b9a8b7a6b765b7b39797b692b682b6b276))).map Grid.toRows)
private def box22006_13_gram14_run0 : Option (Grid 12) := box22006_13_gram14_run0Rows.map Grid.ofRows
private theorem box22006_13_gram14_run0_eq : (box22006_13_gram12_right.bind (run row22006Orientation.signs 32 0x217661a461727162a132a67121307120321071bab1862186b16561a4a164a3826182a132213032b986a7b186a27692a32153a382b35232b9a8b7a6b765b7b39797b692b682b6b276)) = box22006_13_gram14_run0 := by decide +kernel

private def box22006_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram14_run0.bind (run row22006Orientation.signs 4 0x217661a461727162))).map Grid.toRows)
private def box22006_13_gram14_run32 : Option (Grid 12) := box22006_13_gram14_run32Rows.map Grid.ofRows
private theorem box22006_13_gram14_run32_eq : (box22006_13_gram14_run0.bind (run row22006Orientation.signs 4 0x217661a461727162)) = box22006_13_gram14_run32 := by decide +kernel

private theorem box22006_13_gram14_run : box22006_13_gram12_right.bind (run row22006Orientation.signs 36 0x217661a461727162a132a67121307120321071bab1862186b16561a4a164a3826182a132213032b986a7b186a27692a32153a382b35232b9a8b7a6b765b7b39797b692b682b6b276) = box22006_13_gram14_run32 :=
  run_from_eq row22006Orientation.signs 32 4 0x217661a461727162a132a67121307120321071bab1862186b16561a4a164a3826182a132213032b986a7b186a27692a32153a382b35232b9a8b7a6b765b7b39797b692b682b6b276 box22006_13_gram14_run0_eq (box22006_13_gram14_run32_eq)

def box22006_13_gram14 : Tree 12 := .close 36 0x217661a461727162a132a67121307120321071bab1862186b16561a4a164a3826182a132213032b986a7b186a27692a32153a382b35232b9a8b7a6b765b7b39797b692b682b6b276
private theorem box22006_13_gram14_checked : box22006_13_gram14.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box22006_13_gram14_run (by decide +kernel)

def box22006_13_gram12 : Tree 12 := .split 11 0x86a770b6b096b36565b26372b06263b9a6b792b6b276 7 11 (-82698042254575) box22006_13_gram13 box22006_13_gram14
private theorem box22006_13_gram12_checked : box22006_13_gram12.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box22006_13_gram12_run box22006_13_gram12_left_eq box22006_13_gram12_right_eq box22006_13_gram13_checked box22006_13_gram14_checked

private def box22006_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram11_right.bind (run row22006Orientation.signs 2 0xa09770b6))).map Grid.toRows)
private def box22006_13_gram15_run0 : Option (Grid 12) := box22006_13_gram15_run0Rows.map Grid.ofRows
private theorem box22006_13_gram15_run0_eq : (box22006_13_gram11_right.bind (run row22006Orientation.signs 2 0xa09770b6)) = box22006_13_gram15_run0 := by decide +kernel

private theorem box22006_13_gram15_run : box22006_13_gram11_right.bind (run row22006Orientation.signs 2 0xa09770b6) = box22006_13_gram15_run0 :=
  box22006_13_gram15_run0_eq

private def box22006_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram15_run0 0 0 7 11 (-82698042254575) false).map Grid.toRows)
private def box22006_13_gram15_left : Option (Grid 12) := box22006_13_gram15_leftRows.map Grid.ofRows
private theorem box22006_13_gram15_left_eq : splitChild? row22006Orientation.signs box22006_13_gram15_run0 0 0 7 11 (-82698042254575) false = box22006_13_gram15_left := by decide +kernel

private def box22006_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram15_run0 0 0 7 11 (-82698042254575) true).map Grid.toRows)
private def box22006_13_gram15_right : Option (Grid 12) := box22006_13_gram15_rightRows.map Grid.ofRows
private theorem box22006_13_gram15_right_eq : splitChild? row22006Orientation.signs box22006_13_gram15_run0 0 0 7 11 (-82698042254575) true = box22006_13_gram15_right := by decide +kernel

private def box22006_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram15_left.bind (run row22006Orientation.signs 15 0x427686a780b684a674a6a276a064a8b798b7a6b786b798a7b39797b674b6))).map Grid.toRows)
private def box22006_13_gram16_run0 : Option (Grid 12) := box22006_13_gram16_run0Rows.map Grid.ofRows
private theorem box22006_13_gram16_run0_eq : (box22006_13_gram15_left.bind (run row22006Orientation.signs 15 0x427686a780b684a674a6a276a064a8b798b7a6b786b798a7b39797b674b6)) = box22006_13_gram16_run0 := by decide +kernel

private theorem box22006_13_gram16_run : box22006_13_gram15_left.bind (run row22006Orientation.signs 15 0x427686a780b684a674a6a276a064a8b798b7a6b786b798a7b39797b674b6) = box22006_13_gram16_run0 :=
  box22006_13_gram16_run0_eq

private def box22006_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram16_run0 0 0 6 11 (54356664000116) false).map Grid.toRows)
private def box22006_13_gram16_left : Option (Grid 12) := box22006_13_gram16_leftRows.map Grid.ofRows
private theorem box22006_13_gram16_left_eq : splitChild? row22006Orientation.signs box22006_13_gram16_run0 0 0 6 11 (54356664000116) false = box22006_13_gram16_left := by decide +kernel

private def box22006_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram16_run0 0 0 6 11 (54356664000116) true).map Grid.toRows)
private def box22006_13_gram16_right : Option (Grid 12) := box22006_13_gram16_rightRows.map Grid.ofRows
private theorem box22006_13_gram16_right_eq : splitChild? row22006Orientation.signs box22006_13_gram16_run0 0 0 6 11 (54356664000116) true = box22006_13_gram16_right := by decide +kernel

private def box22006_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram16_left.bind (run row22006Orientation.signs 32 0x712071baa18721b671a6b186b16561a4a16461b27042a13221307120321074a6b1862186a276b165618465b284a261828460213032b970a9a3b8b398a9b7a6b798b697b692b682b6b186b276))).map Grid.toRows)
private def box22006_13_gram17_run0 : Option (Grid 12) := box22006_13_gram17_run0Rows.map Grid.ofRows
private theorem box22006_13_gram17_run0_eq : (box22006_13_gram16_left.bind (run row22006Orientation.signs 32 0x712071baa18721b671a6b186b16561a4a16461b27042a13221307120321074a6b1862186a276b165618465b284a261828460213032b970a9a3b8b398a9b7a6b798b697b692b682b6b186b276)) = box22006_13_gram17_run0 := by decide +kernel

private def box22006_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram17_run0.bind (run row22006Orientation.signs 6 0x712071baa18721b671a6b186))).map Grid.toRows)
private def box22006_13_gram17_run32 : Option (Grid 12) := box22006_13_gram17_run32Rows.map Grid.ofRows
private theorem box22006_13_gram17_run32_eq : (box22006_13_gram17_run0.bind (run row22006Orientation.signs 6 0x712071baa18721b671a6b186)) = box22006_13_gram17_run32 := by decide +kernel

private theorem box22006_13_gram17_run : box22006_13_gram16_left.bind (run row22006Orientation.signs 38 0x712071baa18721b671a6b186b16561a4a16461b27042a13221307120321074a6b1862186a276b165618465b284a261828460213032b970a9a3b8b398a9b7a6b798b697b692b682b6b186b276) = box22006_13_gram17_run32 :=
  run_from_eq row22006Orientation.signs 32 6 0x712071baa18721b671a6b186b16561a4a16461b27042a13221307120321074a6b1862186a276b165618465b284a261828460213032b970a9a3b8b398a9b7a6b798b697b692b682b6b186b276 box22006_13_gram17_run0_eq (box22006_13_gram17_run32_eq)

def box22006_13_gram17 : Tree 12 := .close 38 0x712071baa18721b671a6b186b16561a4a16461b27042a13221307120321074a6b1862186a276b165618465b284a261828460213032b970a9a3b8b398a9b7a6b798b697b692b682b6b186b276
private theorem box22006_13_gram17_checked : box22006_13_gram17.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box22006_13_gram17_run (by decide +kernel)

private def box22006_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram16_right.bind (run row22006Orientation.signs 32 0xa382a34282414231842143212130321021b6b186427661a484a243a2b1a2a142a132a1902130321074a6b1862186a276427691756184908384a26182846080a9a3b8b398a9b7a6b798b697b695b674b682b6b276))).map Grid.toRows)
private def box22006_13_gram18_run0 : Option (Grid 12) := box22006_13_gram18_run0Rows.map Grid.ofRows
private theorem box22006_13_gram18_run0_eq : (box22006_13_gram16_right.bind (run row22006Orientation.signs 32 0xa382a34282414231842143212130321021b6b186427661a484a243a2b1a2a142a132a1902130321074a6b1862186a276427691756184908384a26182846080a9a3b8b398a9b7a6b798b697b695b674b682b6b276)) = box22006_13_gram18_run0 := by decide +kernel

private def box22006_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram18_run0.bind (run row22006Orientation.signs 10 0xa382a34282414231842143212130321021b6b186))).map Grid.toRows)
private def box22006_13_gram18_run32 : Option (Grid 12) := box22006_13_gram18_run32Rows.map Grid.ofRows
private theorem box22006_13_gram18_run32_eq : (box22006_13_gram18_run0.bind (run row22006Orientation.signs 10 0xa382a34282414231842143212130321021b6b186)) = box22006_13_gram18_run32 := by decide +kernel

private theorem box22006_13_gram18_run : box22006_13_gram16_right.bind (run row22006Orientation.signs 42 0xa382a34282414231842143212130321021b6b186427661a484a243a2b1a2a142a132a1902130321074a6b1862186a276427691756184908384a26182846080a9a3b8b398a9b7a6b798b697b695b674b682b6b276) = box22006_13_gram18_run32 :=
  run_from_eq row22006Orientation.signs 32 10 0xa382a34282414231842143212130321021b6b186427661a484a243a2b1a2a142a132a1902130321074a6b1862186a276427691756184908384a26182846080a9a3b8b398a9b7a6b798b697b695b674b682b6b276 box22006_13_gram18_run0_eq (box22006_13_gram18_run32_eq)

def box22006_13_gram18 : Tree 12 := .close 42 0xa382a34282414231842143212130321021b6b186427661a484a243a2b1a2a142a132a1902130321074a6b1862186a276427691756184908384a26182846080a9a3b8b398a9b7a6b798b697b695b674b682b6b276
private theorem box22006_13_gram18_checked : box22006_13_gram18.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box22006_13_gram18_run (by decide +kernel)

def box22006_13_gram16 : Tree 12 := .split 15 0x427686a780b684a674a6a276a064a8b798b7a6b786b798a7b39797b674b6 6 11 (54356664000116) box22006_13_gram17 box22006_13_gram18
private theorem box22006_13_gram16_checked : box22006_13_gram16.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box22006_13_gram16_run box22006_13_gram16_left_eq box22006_13_gram16_right_eq box22006_13_gram17_checked box22006_13_gram18_checked

private def box22006_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram15_right.bind (run row22006Orientation.signs 11 0x4276846086a774a6a27684a2a8b798b7a6b798a797b6))).map Grid.toRows)
private def box22006_13_gram19_run0 : Option (Grid 12) := box22006_13_gram19_run0Rows.map Grid.ofRows
private theorem box22006_13_gram19_run0_eq : (box22006_13_gram15_right.bind (run row22006Orientation.signs 11 0x4276846086a774a6a27684a2a8b798b7a6b798a797b6)) = box22006_13_gram19_run0 := by decide +kernel

private theorem box22006_13_gram19_run : box22006_13_gram15_right.bind (run row22006Orientation.signs 11 0x4276846086a774a6a27684a2a8b798b7a6b798a797b6) = box22006_13_gram19_run0 :=
  box22006_13_gram19_run0_eq

private def box22006_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram19_run0 0 0 6 11 (54356664000116) false).map Grid.toRows)
private def box22006_13_gram19_left : Option (Grid 12) := box22006_13_gram19_leftRows.map Grid.ofRows
private theorem box22006_13_gram19_left_eq : splitChild? row22006Orientation.signs box22006_13_gram19_run0 0 0 6 11 (54356664000116) false = box22006_13_gram19_left := by decide +kernel

private def box22006_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram19_run0 0 0 6 11 (54356664000116) true).map Grid.toRows)
private def box22006_13_gram19_right : Option (Grid 12) := box22006_13_gram19_rightRows.map Grid.ofRows
private theorem box22006_13_gram19_right_eq : splitChild? row22006Orientation.signs box22006_13_gram19_run0 0 0 6 11 (54356664000116) true = box22006_13_gram19_right := by decide +kernel

private def box22006_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram19_left.bind (run row22006Orientation.signs 22 0xa283a382a3428241423143212130321042862186a276618484a243a2a3826182213032b9a6b792b682b6b276))).map Grid.toRows)
private def box22006_13_gram20_run0 : Option (Grid 12) := box22006_13_gram20_run0Rows.map Grid.ofRows
private theorem box22006_13_gram20_run0_eq : (box22006_13_gram19_left.bind (run row22006Orientation.signs 22 0xa283a382a3428241423143212130321042862186a276618484a243a2a3826182213032b9a6b792b682b6b276)) = box22006_13_gram20_run0 := by decide +kernel

private theorem box22006_13_gram20_run : box22006_13_gram19_left.bind (run row22006Orientation.signs 22 0xa283a382a3428241423143212130321042862186a276618484a243a2a3826182213032b9a6b792b682b6b276) = box22006_13_gram20_run0 :=
  box22006_13_gram20_run0_eq

def box22006_13_gram20 : Tree 12 := .close 22 0xa283a382a3428241423143212130321042862186a276618484a243a2a3826182213032b9a6b792b682b6b276
private theorem box22006_13_gram20_checked : box22006_13_gram20.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box22006_13_gram20_run (by decide +kernel)

private def box22006_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram19_right.bind (run row22006Orientation.signs 32 0xa382a3428241423143212130321082b62186427661a484a243a2a382a1322130321086a774a62186a2764276618484a26182a3b8b398a6b798b674b682b6b276))).map Grid.toRows)
private def box22006_13_gram21_run0 : Option (Grid 12) := box22006_13_gram21_run0Rows.map Grid.ofRows
private theorem box22006_13_gram21_run0_eq : (box22006_13_gram19_right.bind (run row22006Orientation.signs 32 0xa382a3428241423143212130321082b62186427661a484a243a2a382a1322130321086a774a62186a2764276618484a26182a3b8b398a6b798b674b682b6b276)) = box22006_13_gram21_run0 := by decide +kernel

private theorem box22006_13_gram21_run : box22006_13_gram19_right.bind (run row22006Orientation.signs 32 0xa382a3428241423143212130321082b62186427661a484a243a2a382a1322130321086a774a62186a2764276618484a26182a3b8b398a6b798b674b682b6b276) = box22006_13_gram21_run0 :=
  box22006_13_gram21_run0_eq

def box22006_13_gram21 : Tree 12 := .close 32 0xa382a3428241423143212130321082b62186427661a484a243a2a382a1322130321086a774a62186a2764276618484a26182a3b8b398a6b798b674b682b6b276
private theorem box22006_13_gram21_checked : box22006_13_gram21.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box22006_13_gram21_run (by decide +kernel)

def box22006_13_gram19 : Tree 12 := .split 11 0x4276846086a774a6a27684a2a8b798b7a6b798a797b6 6 11 (54356664000116) box22006_13_gram20 box22006_13_gram21
private theorem box22006_13_gram19_checked : box22006_13_gram19.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box22006_13_gram19_run box22006_13_gram19_left_eq box22006_13_gram19_right_eq box22006_13_gram20_checked box22006_13_gram21_checked

def box22006_13_gram15 : Tree 12 := .split 2 0xa09770b6 7 11 (-82698042254575) box22006_13_gram16 box22006_13_gram19
private theorem box22006_13_gram15_checked : box22006_13_gram15.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box22006_13_gram15_run box22006_13_gram15_left_eq box22006_13_gram15_right_eq box22006_13_gram16_checked box22006_13_gram19_checked

def box22006_13_gram11 : Tree 12 := .split 5 0xb062a6b8a8b786b7b276 6 11 (46196566651278) box22006_13_gram12 box22006_13_gram15
private theorem box22006_13_gram11_checked : box22006_13_gram11.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box22006_13_gram11_run box22006_13_gram11_left_eq box22006_13_gram11_right_eq box22006_13_gram12_checked box22006_13_gram15_checked

def box22006_13_gram5 : Tree 12 := .split 1 0xb096 7 11 (-93262376314769) box22006_13_gram6 box22006_13_gram11
theorem box22006_13_gram5_checked : box22006_13_gram5.checkToFrom row22006Orientation.signs (fun _ => false) box22006_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box22006_13_gram5_run box22006_13_gram5_left_eq box22006_13_gram5_right_eq box22006_13_gram6_checked box22006_13_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
