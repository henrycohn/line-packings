module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22006 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22006_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22006Pattern row22006Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box22006_3_start : Option (Grid 12) := box22006_3_startRows.map Grid.ofRows
private theorem box22006_3_start_eq : (some (angleStart row22006Pattern row22006Cuts (205635062673177, 206004498580110))) = box22006_3_start := by decide +kernel

private def box22006_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_3_start.bind (run row22006Orientation.signs 27 0x21532130742032107064215321307420321070642153805150212130742032107385618570642153a642b68132517490946021303210))).map Grid.toRows)
private def box22006_3_gram0_run0 : Option (Grid 12) := box22006_3_gram0_run0Rows.map Grid.ofRows
private theorem box22006_3_gram0_run0_eq : (box22006_3_start.bind (run row22006Orientation.signs 27 0x21532130742032107064215321307420321070642153805150212130742032107385618570642153a642b68132517490946021303210)) = box22006_3_gram0_run0 := by decide +kernel

private theorem box22006_3_gram0_run : box22006_3_start.bind (run row22006Orientation.signs 27 0x21532130742032107064215321307420321070642153805150212130742032107385618570642153a642b68132517490946021303210) = box22006_3_gram0_run0 :=
  box22006_3_gram0_run0_eq

private def box22006_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_3_gram0_run0 0 0 7 11 (-112494026408898) false).map Grid.toRows)
private def box22006_3_gram0_left : Option (Grid 12) := box22006_3_gram0_leftRows.map Grid.ofRows
private theorem box22006_3_gram0_left_eq : splitChild? row22006Orientation.signs box22006_3_gram0_run0 0 0 7 11 (-112494026408898) false = box22006_3_gram0_left := by decide +kernel

private def box22006_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_3_gram0_run0 0 0 7 11 (-112494026408898) true).map Grid.toRows)
private def box22006_3_gram0_right : Option (Grid 12) := box22006_3_gram0_rightRows.map Grid.ofRows
private theorem box22006_3_gram0_right_eq : splitChild? row22006Orientation.signs box22006_3_gram0_run0 0 0 7 11 (-112494026408898) true = box22006_3_gram0_right := by decide +kernel

private def box22006_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_3_gram0_left.bind (run row22006Orientation.signs 32 0x74323241423143212130321074a973b8427621a443a2b762a342a132946021307420321074a9a397a3874276a875b27560727532703294602130742074a973b8a5974276706421536072b7627032321074ba73b895b7b397b275))).map Grid.toRows)
private def box22006_3_gram1_run0 : Option (Grid 12) := box22006_3_gram1_run0Rows.map Grid.ofRows
private theorem box22006_3_gram1_run0_eq : (box22006_3_gram0_left.bind (run row22006Orientation.signs 32 0x74323241423143212130321074a973b8427621a443a2b762a342a132946021307420321074a9a397a3874276a875b27560727532703294602130742074a973b8a5974276706421536072b7627032321074ba73b895b7b397b275)) = box22006_3_gram1_run0 := by decide +kernel

private def box22006_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_3_gram1_run0.bind (run row22006Orientation.signs 13 0x74323241423143212130321074a973b8427621a443a2b762a342))).map Grid.toRows)
private def box22006_3_gram1_run32 : Option (Grid 12) := box22006_3_gram1_run32Rows.map Grid.ofRows
private theorem box22006_3_gram1_run32_eq : (box22006_3_gram1_run0.bind (run row22006Orientation.signs 13 0x74323241423143212130321074a973b8427621a443a2b762a342)) = box22006_3_gram1_run32 := by decide +kernel

private theorem box22006_3_gram1_run : box22006_3_gram0_left.bind (run row22006Orientation.signs 45 0x74323241423143212130321074a973b8427621a443a2b762a342a132946021307420321074a9a397a3874276a875b27560727532703294602130742074a973b8a5974276706421536072b7627032321074ba73b895b7b397b275) = box22006_3_gram1_run32 :=
  run_from_eq row22006Orientation.signs 32 13 0x74323241423143212130321074a973b8427621a443a2b762a342a132946021307420321074a9a397a3874276a875b27560727532703294602130742074a973b8a5974276706421536072b7627032321074ba73b895b7b397b275 box22006_3_gram1_run0_eq (box22006_3_gram1_run32_eq)

def box22006_3_gram1 : Tree 12 := .close 45 0x74323241423143212130321074a973b8427621a443a2b762a342a132946021307420321074a9a397a3874276a875b27560727532703294602130742074a973b8a5974276706421536072b7627032321074ba73b895b7b397b275
private theorem box22006_3_gram1_checked : box22006_3_gram1.checkToFrom row22006Orientation.signs (fun _ => false) box22006_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box22006_3_gram1_run (by decide +kernel)

private def box22006_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_3_gram0_right.bind (run row22006Orientation.signs 17 0x63723210215321303210825321532130321084a7215321303210a8b7215321303210))).map Grid.toRows)
private def box22006_3_gram2_run0 : Option (Grid 12) := box22006_3_gram2_run0Rows.map Grid.ofRows
private theorem box22006_3_gram2_run0_eq : (box22006_3_gram0_right.bind (run row22006Orientation.signs 17 0x63723210215321303210825321532130321084a7215321303210a8b7215321303210)) = box22006_3_gram2_run0 := by decide +kernel

private theorem box22006_3_gram2_run : box22006_3_gram0_right.bind (run row22006Orientation.signs 17 0x63723210215321303210825321532130321084a7215321303210a8b7215321303210) = box22006_3_gram2_run0 :=
  box22006_3_gram2_run0_eq

private def box22006_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_3_gram2_run0 0 0 6 11 (100337879047748) false).map Grid.toRows)
private def box22006_3_gram2_left : Option (Grid 12) := box22006_3_gram2_leftRows.map Grid.ofRows
private theorem box22006_3_gram2_left_eq : splitChild? row22006Orientation.signs box22006_3_gram2_run0 0 0 6 11 (100337879047748) false = box22006_3_gram2_left := by decide +kernel

private def box22006_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_3_gram2_run0 0 0 6 11 (100337879047748) true).map Grid.toRows)
private def box22006_3_gram2_right : Option (Grid 12) := box22006_3_gram2_rightRows.map Grid.ofRows
private theorem box22006_3_gram2_right_eq : splitChild? row22006Orientation.signs box22006_3_gram2_run0 0 0 6 11 (100337879047748) true = box22006_3_gram2_right := by decide +kernel

private theorem box22006_3_gram3_run : box22006_3_gram2_left.bind (run row22006Orientation.signs 0 0x0) = box22006_3_gram2_left :=
  run_from_zero row22006Orientation.signs 0 box22006_3_gram2_left

private def box22006_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_3_gram2_left 0 0 7 11 (-65738790323292) false).map Grid.toRows)
private def box22006_3_gram3_left : Option (Grid 12) := box22006_3_gram3_leftRows.map Grid.ofRows
private theorem box22006_3_gram3_left_eq : splitChild? row22006Orientation.signs box22006_3_gram2_left 0 0 7 11 (-65738790323292) false = box22006_3_gram3_left := by decide +kernel

private def box22006_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_3_gram2_left 0 0 7 11 (-65738790323292) true).map Grid.toRows)
private def box22006_3_gram3_right : Option (Grid 12) := box22006_3_gram3_rightRows.map Grid.ofRows
private theorem box22006_3_gram3_right_eq : splitChild? row22006Orientation.signs box22006_3_gram2_left 0 0 7 11 (-65738790323292) true = box22006_3_gram3_right := by decide +kernel

private theorem box22006_3_gram4_run : box22006_3_gram3_left.bind (run row22006Orientation.signs 0 0x0) = box22006_3_gram3_left :=
  run_from_zero row22006Orientation.signs 0 box22006_3_gram3_left

private def box22006_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_3_gram3_left 0 0 6 11 (59660716642717) false).map Grid.toRows)
private def box22006_3_gram4_left : Option (Grid 12) := box22006_3_gram4_leftRows.map Grid.ofRows
private theorem box22006_3_gram4_left_eq : splitChild? row22006Orientation.signs box22006_3_gram3_left 0 0 6 11 (59660716642717) false = box22006_3_gram4_left := by decide +kernel

private def box22006_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_3_gram3_left 0 0 6 11 (59660716642717) true).map Grid.toRows)
private def box22006_3_gram4_right : Option (Grid 12) := box22006_3_gram4_rightRows.map Grid.ofRows
private theorem box22006_3_gram4_right_eq : splitChild? row22006Orientation.signs box22006_3_gram3_left 0 0 6 11 (59660716642717) true = box22006_3_gram4_right := by decide +kernel

private theorem box22006_3_gram5_run : box22006_3_gram4_left.bind (run row22006Orientation.signs 0 0x0) = box22006_3_gram4_left :=
  run_from_zero row22006Orientation.signs 0 box22006_3_gram4_left

private def box22006_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_3_gram4_left 0 0 7 11 (-89116408366095) false).map Grid.toRows)
private def box22006_3_gram5_left : Option (Grid 12) := box22006_3_gram5_leftRows.map Grid.ofRows
private theorem box22006_3_gram5_left_eq : splitChild? row22006Orientation.signs box22006_3_gram4_left 0 0 7 11 (-89116408366095) false = box22006_3_gram5_left := by decide +kernel

private def box22006_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_3_gram4_left 0 0 7 11 (-89116408366095) true).map Grid.toRows)
private def box22006_3_gram5_right : Option (Grid 12) := box22006_3_gram5_rightRows.map Grid.ofRows
private theorem box22006_3_gram5_right_eq : splitChild? row22006Orientation.signs box22006_3_gram4_left 0 0 7 11 (-89116408366095) true = box22006_3_gram5_right := by decide +kernel

private def box22006_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_3_gram5_left.bind (run row22006Orientation.signs 18 0x814242818241846084ba86a784b6b460a6b7b086b083b042a6b8a8b7b4a7b397b097b276))).map Grid.toRows)
private def box22006_3_gram6_run0 : Option (Grid 12) := box22006_3_gram6_run0Rows.map Grid.ofRows
private theorem box22006_3_gram6_run0_eq : (box22006_3_gram5_left.bind (run row22006Orientation.signs 18 0x814242818241846084ba86a784b6b460a6b7b086b083b042a6b8a8b7b4a7b397b097b276)) = box22006_3_gram6_run0 := by decide +kernel

private theorem box22006_3_gram6_run : box22006_3_gram5_left.bind (run row22006Orientation.signs 18 0x814242818241846084ba86a784b6b460a6b7b086b083b042a6b8a8b7b4a7b397b097b276) = box22006_3_gram6_run0 :=
  box22006_3_gram6_run0_eq

def box22006_3_gram6 : Tree 12 := .close 18 0x814242818241846084ba86a784b6b460a6b7b086b083b042a6b8a8b7b4a7b397b097b276
private theorem box22006_3_gram6_checked : box22006_3_gram6.checkToFrom row22006Orientation.signs (fun _ => false) box22006_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box22006_3_gram6_run (by decide +kernel)

private def box22006_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_3_gram5_right.bind (run row22006Orientation.signs 21 0x542154b721864276618482745481846084ba74ba86a7b460a6b784a7b086b062b052a6b8a8b7b4a7b276))).map Grid.toRows)
private def box22006_3_gram7_run0 : Option (Grid 12) := box22006_3_gram7_run0Rows.map Grid.ofRows
private theorem box22006_3_gram7_run0_eq : (box22006_3_gram5_right.bind (run row22006Orientation.signs 21 0x542154b721864276618482745481846084ba74ba86a7b460a6b784a7b086b062b052a6b8a8b7b4a7b276)) = box22006_3_gram7_run0 := by decide +kernel

private theorem box22006_3_gram7_run : box22006_3_gram5_right.bind (run row22006Orientation.signs 21 0x542154b721864276618482745481846084ba74ba86a7b460a6b784a7b086b062b052a6b8a8b7b4a7b276) = box22006_3_gram7_run0 :=
  box22006_3_gram7_run0_eq

def box22006_3_gram7 : Tree 12 := .close 21 0x542154b721864276618482745481846084ba74ba86a7b460a6b784a7b086b062b052a6b8a8b7b4a7b276
private theorem box22006_3_gram7_checked : box22006_3_gram7.checkToFrom row22006Orientation.signs (fun _ => false) box22006_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box22006_3_gram7_run (by decide +kernel)

def box22006_3_gram5 : Tree 12 := .split 0 0x0 7 11 (-89116408366095) box22006_3_gram6 box22006_3_gram7
private theorem box22006_3_gram5_checked : box22006_3_gram5.checkToFrom row22006Orientation.signs (fun _ => false) box22006_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box22006_3_gram5_run box22006_3_gram5_left_eq box22006_3_gram5_right_eq box22006_3_gram6_checked box22006_3_gram7_checked

private def box22006_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_3_gram4_right.bind (run row22006Orientation.signs 1 0x84b6))).map Grid.toRows)
private def box22006_3_gram8_run0 : Option (Grid 12) := box22006_3_gram8_run0Rows.map Grid.ofRows
private theorem box22006_3_gram8_run0_eq : (box22006_3_gram4_right.bind (run row22006Orientation.signs 1 0x84b6)) = box22006_3_gram8_run0 := by decide +kernel

private theorem box22006_3_gram8_run : box22006_3_gram4_right.bind (run row22006Orientation.signs 1 0x84b6) = box22006_3_gram8_run0 :=
  box22006_3_gram8_run0_eq

private def box22006_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_3_gram8_run0 0 0 7 11 (-89116408366095) false).map Grid.toRows)
private def box22006_3_gram8_left : Option (Grid 12) := box22006_3_gram8_leftRows.map Grid.ofRows
private theorem box22006_3_gram8_left_eq : splitChild? row22006Orientation.signs box22006_3_gram8_run0 0 0 7 11 (-89116408366095) false = box22006_3_gram8_left := by decide +kernel

private def box22006_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_3_gram8_run0 0 0 7 11 (-89116408366095) true).map Grid.toRows)
private def box22006_3_gram8_right : Option (Grid 12) := box22006_3_gram8_rightRows.map Grid.ofRows
private theorem box22006_3_gram8_right_eq : splitChild? row22006Orientation.signs box22006_3_gram8_run0 0 0 7 11 (-89116408366095) true = box22006_3_gram8_right := by decide +kernel

private def box22006_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_3_gram8_left.bind (run row22006Orientation.signs 30 0xa432a34132414231432121303210a3b8b39621a443a26372a342a1322130321063b9a3b873b8b396b38621a46310a186618484a76185a8b7a6b765b7))).map Grid.toRows)
private def box22006_3_gram9_run0 : Option (Grid 12) := box22006_3_gram9_run0Rows.map Grid.ofRows
private theorem box22006_3_gram9_run0_eq : (box22006_3_gram8_left.bind (run row22006Orientation.signs 30 0xa432a34132414231432121303210a3b8b39621a443a26372a342a1322130321063b9a3b873b8b396b38621a46310a186618484a76185a8b7a6b765b7)) = box22006_3_gram9_run0 := by decide +kernel

private theorem box22006_3_gram9_run : box22006_3_gram8_left.bind (run row22006Orientation.signs 30 0xa432a34132414231432121303210a3b8b39621a443a26372a342a1322130321063b9a3b873b8b396b38621a46310a186618484a76185a8b7a6b765b7) = box22006_3_gram9_run0 :=
  box22006_3_gram9_run0_eq

def box22006_3_gram9 : Tree 12 := .close 30 0xa432a34132414231432121303210a3b8b39621a443a26372a342a1322130321063b9a3b873b8b396b38621a46310a186618484a76185a8b7a6b765b7
private theorem box22006_3_gram9_checked : box22006_3_gram9.checkToFrom row22006Orientation.signs (fun _ => false) box22006_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box22006_3_gram9_run (by decide +kernel)

private def box22006_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_3_gram8_right.bind (run row22006Orientation.signs 3 0x63b9a8b7b375))).map Grid.toRows)
private def box22006_3_gram10_run0 : Option (Grid 12) := box22006_3_gram10_run0Rows.map Grid.ofRows
private theorem box22006_3_gram10_run0_eq : (box22006_3_gram8_right.bind (run row22006Orientation.signs 3 0x63b9a8b7b375)) = box22006_3_gram10_run0 := by decide +kernel

private theorem box22006_3_gram10_run : box22006_3_gram8_right.bind (run row22006Orientation.signs 3 0x63b9a8b7b375) = box22006_3_gram10_run0 :=
  box22006_3_gram10_run0_eq

private def box22006_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_3_gram10_run0 0 0 6 11 (79999297845232) false).map Grid.toRows)
private def box22006_3_gram10_left : Option (Grid 12) := box22006_3_gram10_leftRows.map Grid.ofRows
private theorem box22006_3_gram10_left_eq : splitChild? row22006Orientation.signs box22006_3_gram10_run0 0 0 6 11 (79999297845232) false = box22006_3_gram10_left := by decide +kernel

private def box22006_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_3_gram10_run0 0 0 6 11 (79999297845232) true).map Grid.toRows)
private def box22006_3_gram10_right : Option (Grid 12) := box22006_3_gram10_rightRows.map Grid.ofRows
private theorem box22006_3_gram10_right_eq : splitChild? row22006Orientation.signs box22006_3_gram10_run0 0 0 6 11 (79999297845232) true = box22006_3_gram10_right := by decide +kernel

private def box22006_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_3_gram10_left.bind (run row22006Orientation.signs 29 0x85425481428182418421824084ba54bab4a742768064a532b460846074bab496b096b065806465b294a2b062a3b886b7b397b09797b692b6b276))).map Grid.toRows)
private def box22006_3_gram11_run0 : Option (Grid 12) := box22006_3_gram11_run0Rows.map Grid.ofRows
private theorem box22006_3_gram11_run0_eq : (box22006_3_gram10_left.bind (run row22006Orientation.signs 29 0x85425481428182418421824084ba54bab4a742768064a532b460846074bab496b096b065806465b294a2b062a3b886b7b397b09797b692b6b276)) = box22006_3_gram11_run0 := by decide +kernel

private theorem box22006_3_gram11_run : box22006_3_gram10_left.bind (run row22006Orientation.signs 29 0x85425481428182418421824084ba54bab4a742768064a532b460846074bab496b096b065806465b294a2b062a3b886b7b397b09797b692b6b276) = box22006_3_gram11_run0 :=
  box22006_3_gram11_run0_eq

def box22006_3_gram11 : Tree 12 := .close 29 0x85425481428182418421824084ba54bab4a742768064a532b460846074bab496b096b065806465b294a2b062a3b886b7b397b09797b692b6b276
private theorem box22006_3_gram11_checked : box22006_3_gram11.checkToFrom row22006Orientation.signs (fun _ => false) box22006_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box22006_3_gram11_run (by decide +kernel)

private def box22006_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_3_gram10_right.bind (run row22006Orientation.signs 32 0xb096b08660848064904394a243a2a342b04286414231403143219240613021306310321084baa3b8b4a774b6b496b396439621a46184a16494a243a2a13284609240613063b9a3b886b794a784a797b674b692b6b396b386b276))).map Grid.toRows)
private def box22006_3_gram12_run0 : Option (Grid 12) := box22006_3_gram12_run0Rows.map Grid.ofRows
private theorem box22006_3_gram12_run0_eq : (box22006_3_gram10_right.bind (run row22006Orientation.signs 32 0xb096b08660848064904394a243a2a342b04286414231403143219240613021306310321084baa3b8b4a774b6b496b396439621a46184a16494a243a2a13284609240613063b9a3b886b794a784a797b674b692b6b396b386b276)) = box22006_3_gram12_run0 := by decide +kernel

private def box22006_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_3_gram12_run0.bind (run row22006Orientation.signs 13 0xb096b08660848064904394a243a2a342b0428641423140314321))).map Grid.toRows)
private def box22006_3_gram12_run32 : Option (Grid 12) := box22006_3_gram12_run32Rows.map Grid.ofRows
private theorem box22006_3_gram12_run32_eq : (box22006_3_gram12_run0.bind (run row22006Orientation.signs 13 0xb096b08660848064904394a243a2a342b0428641423140314321)) = box22006_3_gram12_run32 := by decide +kernel

private theorem box22006_3_gram12_run : box22006_3_gram10_right.bind (run row22006Orientation.signs 45 0xb096b08660848064904394a243a2a342b04286414231403143219240613021306310321084baa3b8b4a774b6b496b396439621a46184a16494a243a2a13284609240613063b9a3b886b794a784a797b674b692b6b396b386b276) = box22006_3_gram12_run32 :=
  run_from_eq row22006Orientation.signs 32 13 0xb096b08660848064904394a243a2a342b04286414231403143219240613021306310321084baa3b8b4a774b6b496b396439621a46184a16494a243a2a13284609240613063b9a3b886b794a784a797b674b692b6b396b386b276 box22006_3_gram12_run0_eq (box22006_3_gram12_run32_eq)

def box22006_3_gram12 : Tree 12 := .close 45 0xb096b08660848064904394a243a2a342b04286414231403143219240613021306310321084baa3b8b4a774b6b496b396439621a46184a16494a243a2a13284609240613063b9a3b886b794a784a797b674b692b6b396b386b276
private theorem box22006_3_gram12_checked : box22006_3_gram12.checkToFrom row22006Orientation.signs (fun _ => false) box22006_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box22006_3_gram12_run (by decide +kernel)

def box22006_3_gram10 : Tree 12 := .split 3 0x63b9a8b7b375 6 11 (79999297845232) box22006_3_gram11 box22006_3_gram12
private theorem box22006_3_gram10_checked : box22006_3_gram10.checkToFrom row22006Orientation.signs (fun _ => false) box22006_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box22006_3_gram10_run box22006_3_gram10_left_eq box22006_3_gram10_right_eq box22006_3_gram11_checked box22006_3_gram12_checked

def box22006_3_gram8 : Tree 12 := .split 1 0x84b6 7 11 (-89116408366095) box22006_3_gram9 box22006_3_gram10
private theorem box22006_3_gram8_checked : box22006_3_gram8.checkToFrom row22006Orientation.signs (fun _ => false) box22006_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box22006_3_gram8_run box22006_3_gram8_left_eq box22006_3_gram8_right_eq box22006_3_gram9_checked box22006_3_gram10_checked

def box22006_3_gram4 : Tree 12 := .split 0 0x0 6 11 (59660716642717) box22006_3_gram5 box22006_3_gram8
private theorem box22006_3_gram4_checked : box22006_3_gram4.checkToFrom row22006Orientation.signs (fun _ => false) box22006_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box22006_3_gram4_run box22006_3_gram4_left_eq box22006_3_gram4_right_eq box22006_3_gram5_checked box22006_3_gram8_checked

private def box22006_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_3_gram3_right.bind (run row22006Orientation.signs 32 0xa083a043a342a0428042a03242314031432121303210a3b8b398a8b798b7a097b37521a490839853825343a2a042a132423121303210b7a8a8b798b795b798a721a4806443a2a13284baa3b8b7a8a8b7b375))).map Grid.toRows)
private def box22006_3_gram13_run0 : Option (Grid 12) := box22006_3_gram13_run0Rows.map Grid.ofRows
private theorem box22006_3_gram13_run0_eq : (box22006_3_gram3_right.bind (run row22006Orientation.signs 32 0xa083a043a342a0428042a03242314031432121303210a3b8b398a8b798b7a097b37521a490839853825343a2a042a132423121303210b7a8a8b798b795b798a721a4806443a2a13284baa3b8b7a8a8b7b375)) = box22006_3_gram13_run0 := by decide +kernel

private def box22006_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_3_gram13_run0.bind (run row22006Orientation.signs 9 0xa083a043a342a0428042a032423140314321))).map Grid.toRows)
private def box22006_3_gram13_run32 : Option (Grid 12) := box22006_3_gram13_run32Rows.map Grid.ofRows
private theorem box22006_3_gram13_run32_eq : (box22006_3_gram13_run0.bind (run row22006Orientation.signs 9 0xa083a043a342a0428042a032423140314321)) = box22006_3_gram13_run32 := by decide +kernel

private theorem box22006_3_gram13_run : box22006_3_gram3_right.bind (run row22006Orientation.signs 41 0xa083a043a342a0428042a03242314031432121303210a3b8b398a8b798b7a097b37521a490839853825343a2a042a132423121303210b7a8a8b798b795b798a721a4806443a2a13284baa3b8b7a8a8b7b375) = box22006_3_gram13_run32 :=
  run_from_eq row22006Orientation.signs 32 9 0xa083a043a342a0428042a03242314031432121303210a3b8b398a8b798b7a097b37521a490839853825343a2a042a132423121303210b7a8a8b798b795b798a721a4806443a2a13284baa3b8b7a8a8b7b375 box22006_3_gram13_run0_eq (box22006_3_gram13_run32_eq)

def box22006_3_gram13 : Tree 12 := .close 41 0xa083a043a342a0428042a03242314031432121303210a3b8b398a8b798b7a097b37521a490839853825343a2a042a132423121303210b7a8a8b798b795b798a721a4806443a2a13284baa3b8b7a8a8b7b375
private theorem box22006_3_gram13_checked : box22006_3_gram13.checkToFrom row22006Orientation.signs (fun _ => false) box22006_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box22006_3_gram13_run (by decide +kernel)

def box22006_3_gram3 : Tree 12 := .split 0 0x0 7 11 (-65738790323292) box22006_3_gram4 box22006_3_gram13
private theorem box22006_3_gram3_checked : box22006_3_gram3.checkToFrom row22006Orientation.signs (fun _ => false) box22006_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box22006_3_gram3_run box22006_3_gram3_left_eq box22006_3_gram3_right_eq box22006_3_gram4_checked box22006_3_gram13_checked

private def box22006_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_3_gram2_right.bind (run row22006Orientation.signs 14 0x1086608561848164806465838063864165318460613063b984b6b386))).map Grid.toRows)
private def box22006_3_gram14_run0 : Option (Grid 12) := box22006_3_gram14_run0Rows.map Grid.ofRows
private theorem box22006_3_gram14_run0_eq : (box22006_3_gram2_right.bind (run row22006Orientation.signs 14 0x1086608561848164806465838063864165318460613063b984b6b386)) = box22006_3_gram14_run0 := by decide +kernel

private theorem box22006_3_gram14_run : box22006_3_gram2_right.bind (run row22006Orientation.signs 14 0x1086608561848164806465838063864165318460613063b984b6b386) = box22006_3_gram14_run0 :=
  box22006_3_gram14_run0_eq

def box22006_3_gram14 : Tree 12 := .close 14 0x1086608561848164806465838063864165318460613063b984b6b386
private theorem box22006_3_gram14_checked : box22006_3_gram14.checkToFrom row22006Orientation.signs (fun _ => false) box22006_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box22006_3_gram14_run (by decide +kernel)

def box22006_3_gram2 : Tree 12 := .split 17 0x63723210215321303210825321532130321084a7215321303210a8b7215321303210 6 11 (100337879047748) box22006_3_gram3 box22006_3_gram14
private theorem box22006_3_gram2_checked : box22006_3_gram2.checkToFrom row22006Orientation.signs (fun _ => false) box22006_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box22006_3_gram2_run box22006_3_gram2_left_eq box22006_3_gram2_right_eq box22006_3_gram3_checked box22006_3_gram14_checked

def box22006_3_gram0 : Tree 12 := .split 27 0x21532130742032107064215321307420321070642153805150212130742032107385618570642153a642b68132517490946021303210 7 11 (-112494026408898) box22006_3_gram1 box22006_3_gram2
private theorem box22006_3_gram0_checked : box22006_3_gram0.checkToFrom row22006Orientation.signs (fun _ => false) box22006_3_start = true :=
  Tree.checkToFrom_split_eq box22006_3_gram0_run box22006_3_gram0_left_eq box22006_3_gram0_right_eq box22006_3_gram1_checked box22006_3_gram2_checked

def box22006_3 : CoherenceTree 12 := .box box22006_3_gram0

theorem box22006_3_checked : box22006_3.withAngles row22006Pattern row22006Orientation.signs row22006Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22006Pattern) (s := row22006Orientation.signs) (cuts := row22006Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box22006_3_gram0)
    box22006_3_start_eq box22006_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
