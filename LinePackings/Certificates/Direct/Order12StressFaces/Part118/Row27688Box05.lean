module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27688 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27688_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27688Pattern row27688Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27688_5_start : Option (Grid 12) := box27688_5_startRows.map Grid.ofRows
private theorem box27688_5_start_eq : (some (angleStart row27688Pattern row27688Cuts (205635062673177, 206004498580110))) = box27688_5_start := by decide +kernel

private def box27688_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_start.bind (run row27688Orientation.signs 11 0x8051b276508376b28051508373a8438597b480545481))).map Grid.toRows)
private def box27688_5_gram0_run0 : Option (Grid 12) := box27688_5_gram0_run0Rows.map Grid.ofRows
private theorem box27688_5_gram0_run0_eq : (box27688_5_start.bind (run row27688Orientation.signs 11 0x8051b276508376b28051508373a8438597b480545481)) = box27688_5_gram0_run0 := by decide +kernel

private theorem box27688_5_gram0_run : box27688_5_start.bind (run row27688Orientation.signs 11 0x8051b276508376b28051508373a8438597b480545481) = box27688_5_gram0_run0 :=
  box27688_5_gram0_run0_eq

private def box27688_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram0_run0 0 0 1 7 (-112494026408898) false).map Grid.toRows)
private def box27688_5_gram0_left : Option (Grid 12) := box27688_5_gram0_leftRows.map Grid.ofRows
private theorem box27688_5_gram0_left_eq : splitChild? row27688Orientation.signs box27688_5_gram0_run0 0 0 1 7 (-112494026408898) false = box27688_5_gram0_left := by decide +kernel

private def box27688_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram0_run0 0 0 1 7 (-112494026408898) true).map Grid.toRows)
private def box27688_5_gram0_right : Option (Grid 12) := box27688_5_gram0_rightRows.map Grid.ofRows
private theorem box27688_5_gram0_right_eq : splitChild? row27688Orientation.signs box27688_5_gram0_run0 0 0 1 7 (-112494026408898) true = box27688_5_gram0_right := by decide +kernel

private def box27688_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram0_left.bind (run row27688Orientation.signs 2 0x73417041))).map Grid.toRows)
private def box27688_5_gram1_run0 : Option (Grid 12) := box27688_5_gram1_run0Rows.map Grid.ofRows
private theorem box27688_5_gram1_run0_eq : (box27688_5_gram0_left.bind (run row27688Orientation.signs 2 0x73417041)) = box27688_5_gram1_run0 := by decide +kernel

private theorem box27688_5_gram1_run : box27688_5_gram0_left.bind (run row27688Orientation.signs 2 0x73417041) = box27688_5_gram1_run0 :=
  box27688_5_gram1_run0_eq

private def box27688_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram1_run0 0 0 3 7 (70707222080915) false).map Grid.toRows)
private def box27688_5_gram1_left : Option (Grid 12) := box27688_5_gram1_leftRows.map Grid.ofRows
private theorem box27688_5_gram1_left_eq : splitChild? row27688Orientation.signs box27688_5_gram1_run0 0 0 3 7 (70707222080915) false = box27688_5_gram1_left := by decide +kernel

private def box27688_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram1_run0 0 0 3 7 (70707222080915) true).map Grid.toRows)
private def box27688_5_gram1_right : Option (Grid 12) := box27688_5_gram1_rightRows.map Grid.ofRows
private theorem box27688_5_gram1_right_eq : splitChild? row27688Orientation.signs box27688_5_gram1_run0 0 0 3 7 (70707222080915) true = box27688_5_gram1_right := by decide +kernel

private theorem box27688_5_gram2_run : box27688_5_gram1_left.bind (run row27688Orientation.signs 0 0x0) = box27688_5_gram1_left :=
  run_from_zero row27688Orientation.signs 0 box27688_5_gram1_left

private def box27688_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram1_left 0 0 1 7 (-154758891578294) false).map Grid.toRows)
private def box27688_5_gram2_left : Option (Grid 12) := box27688_5_gram2_leftRows.map Grid.ofRows
private theorem box27688_5_gram2_left_eq : splitChild? row27688Orientation.signs box27688_5_gram1_left 0 0 1 7 (-154758891578294) false = box27688_5_gram2_left := by decide +kernel

private def box27688_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram1_left 0 0 1 7 (-154758891578294) true).map Grid.toRows)
private def box27688_5_gram2_right : Option (Grid 12) := box27688_5_gram2_rightRows.map Grid.ofRows
private theorem box27688_5_gram2_right_eq : splitChild? row27688Orientation.signs box27688_5_gram1_left 0 0 1 7 (-154758891578294) true = box27688_5_gram2_right := by decide +kernel

private def box27688_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram2_left.bind (run row27688Orientation.signs 6 0x321021a7a287a18782713271))).map Grid.toRows)
private def box27688_5_gram3_run0 : Option (Grid 12) := box27688_5_gram3_run0Rows.map Grid.ofRows
private theorem box27688_5_gram3_run0_eq : (box27688_5_gram2_left.bind (run row27688Orientation.signs 6 0x321021a7a287a18782713271)) = box27688_5_gram3_run0 := by decide +kernel

private theorem box27688_5_gram3_run : box27688_5_gram2_left.bind (run row27688Orientation.signs 6 0x321021a7a287a18782713271) = box27688_5_gram3_run0 :=
  box27688_5_gram3_run0_eq

def box27688_5_gram3 : Tree 12 := .close 6 0x321021a7a287a18782713271
private theorem box27688_5_gram3_checked : box27688_5_gram3.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27688_5_gram3_run (by decide +kernel)

private theorem box27688_5_gram4_run : box27688_5_gram2_right.bind (run row27688Orientation.signs 0 0x0) = box27688_5_gram2_right :=
  run_from_zero row27688Orientation.signs 0 box27688_5_gram2_right

private def box27688_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram2_right 0 0 3 7 (44845388159300) false).map Grid.toRows)
private def box27688_5_gram4_left : Option (Grid 12) := box27688_5_gram4_leftRows.map Grid.ofRows
private theorem box27688_5_gram4_left_eq : splitChild? row27688Orientation.signs box27688_5_gram2_right 0 0 3 7 (44845388159300) false = box27688_5_gram4_left := by decide +kernel

private def box27688_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram2_right 0 0 3 7 (44845388159300) true).map Grid.toRows)
private def box27688_5_gram4_right : Option (Grid 12) := box27688_5_gram4_rightRows.map Grid.ofRows
private theorem box27688_5_gram4_right_eq : splitChild? row27688Orientation.signs box27688_5_gram2_right 0 0 3 7 (44845388159300) true = box27688_5_gram4_right := by decide +kernel

private def box27688_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram4_left.bind (run row27688Orientation.signs 6 0x21733210217332102173a387))).map Grid.toRows)
private def box27688_5_gram5_run0 : Option (Grid 12) := box27688_5_gram5_run0Rows.map Grid.ofRows
private theorem box27688_5_gram5_run0_eq : (box27688_5_gram4_left.bind (run row27688Orientation.signs 6 0x21733210217332102173a387)) = box27688_5_gram5_run0 := by decide +kernel

private theorem box27688_5_gram5_run : box27688_5_gram4_left.bind (run row27688Orientation.signs 6 0x21733210217332102173a387) = box27688_5_gram5_run0 :=
  box27688_5_gram5_run0_eq

private def box27688_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram5_run0 0 0 1 7 (-133626458993596) false).map Grid.toRows)
private def box27688_5_gram5_left : Option (Grid 12) := box27688_5_gram5_leftRows.map Grid.ofRows
private theorem box27688_5_gram5_left_eq : splitChild? row27688Orientation.signs box27688_5_gram5_run0 0 0 1 7 (-133626458993596) false = box27688_5_gram5_left := by decide +kernel

private def box27688_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram5_run0 0 0 1 7 (-133626458993596) true).map Grid.toRows)
private def box27688_5_gram5_right : Option (Grid 12) := box27688_5_gram5_rightRows.map Grid.ofRows
private theorem box27688_5_gram5_right_eq : splitChild? row27688Orientation.signs box27688_5_gram5_run0 0 0 1 7 (-133626458993596) true = box27688_5_gram5_right := by decide +kernel

private def box27688_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram5_left.bind (run row27688Orientation.signs 32 0xa741a4b0b49040b9b073a0739073b062a352a15270b1b2a152a1b471a471a051b741b321b490974052b6b276b1a5b1745083b273b073907380736073a172b062a152763270b1b521b321b490321063b952b6b276b1a5b17452a39673b273607376b2b062a352a152b521b3216021b49021306320321063b952b6b276b1a5b17452a39673b573b2736173b073907376b2b062a352a15275a1b3216021b49021306320321063b9b39752b6b276b1a5b17452a39673b573b2736173b07376b2a172b062a352a1526021b490b3709740213063203210b497b39752b6b27652a3b573b2736173b073907376b2b062632160219740213063203210b397b27361739073602196709740213063203210b397617390739740213063203210a287a1872173b07260728271327170313210))).map Grid.toRows)
private def box27688_5_gram6_run0 : Option (Grid 12) := box27688_5_gram6_run0Rows.map Grid.ofRows
private theorem box27688_5_gram6_run0_eq : (box27688_5_gram5_left.bind (run row27688Orientation.signs 32 0xa741a4b0b49040b9b073a0739073b062a352a15270b1b2a152a1b471a471a051b741b321b490974052b6b276b1a5b1745083b273b073907380736073a172b062a152763270b1b521b321b490321063b952b6b276b1a5b17452a39673b273607376b2b062a352a152b521b3216021b49021306320321063b952b6b276b1a5b17452a39673b573b2736173b073907376b2b062a352a15275a1b3216021b49021306320321063b9b39752b6b276b1a5b17452a39673b573b2736173b07376b2a172b062a352a1526021b490b3709740213063203210b497b39752b6b27652a3b573b2736173b073907376b2b062632160219740213063203210b397b27361739073602196709740213063203210b397617390739740213063203210a287a1872173b07260728271327170313210)) = box27688_5_gram6_run0 := by decide +kernel

private def box27688_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram6_run0.bind (run row27688Orientation.signs 32 0xa741a4b0b49040b9b073a0739073b062a352a15270b1b2a152a1b471a471a051b741b321b490974052b6b276b1a5b1745083b273b073907380736073a172b062a152763270b1b521b321b490321063b952b6b276b1a5b17452a39673b273607376b2b062a352a152b521b3216021b49021306320321063b952b6b276b1a5b17452a39673b573b2736173b073907376b2b062a352a15275a1b3216021b49021306320321063b9b39752b6b276b1a5b17452a39673b573b2736173b07376b2a172b062a352a1526021b490b3709740213063203210b497b39752b6b27652a3b573b2736173b073907376b2b062))).map Grid.toRows)
private def box27688_5_gram6_run32 : Option (Grid 12) := box27688_5_gram6_run32Rows.map Grid.ofRows
private theorem box27688_5_gram6_run32_eq : (box27688_5_gram6_run0.bind (run row27688Orientation.signs 32 0xa741a4b0b49040b9b073a0739073b062a352a15270b1b2a152a1b471a471a051b741b321b490974052b6b276b1a5b1745083b273b073907380736073a172b062a152763270b1b521b321b490321063b952b6b276b1a5b17452a39673b273607376b2b062a352a152b521b3216021b49021306320321063b952b6b276b1a5b17452a39673b573b2736173b073907376b2b062a352a15275a1b3216021b49021306320321063b9b39752b6b276b1a5b17452a39673b573b2736173b07376b2a172b062a352a1526021b490b3709740213063203210b497b39752b6b27652a3b573b2736173b073907376b2b062)) = box27688_5_gram6_run32 := by decide +kernel

private def box27688_5_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram6_run32.bind (run row27688Orientation.signs 32 0xa741a4b0b49040b9b073a0739073b062a352a15270b1b2a152a1b471a471a051b741b321b490974052b6b276b1a5b1745083b273b073907380736073a172b062a152763270b1b521b321b490321063b952b6b276b1a5b17452a39673b273607376b2b062a352a152b521b3216021b49021306320321063b952b6b276b1a5b17452a39673b573b2736173b073907376b2b062a352a15275a1b3216021b49021306320321063b9b39752b6b276))).map Grid.toRows)
private def box27688_5_gram6_run64 : Option (Grid 12) := box27688_5_gram6_run64Rows.map Grid.ofRows
private theorem box27688_5_gram6_run64_eq : (box27688_5_gram6_run32.bind (run row27688Orientation.signs 32 0xa741a4b0b49040b9b073a0739073b062a352a15270b1b2a152a1b471a471a051b741b321b490974052b6b276b1a5b1745083b273b073907380736073a172b062a152763270b1b521b321b490321063b952b6b276b1a5b17452a39673b273607376b2b062a352a152b521b3216021b49021306320321063b952b6b276b1a5b17452a39673b573b2736173b073907376b2b062a352a15275a1b3216021b49021306320321063b9b39752b6b276)) = box27688_5_gram6_run64 := by decide +kernel

private def box27688_5_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram6_run64.bind (run row27688Orientation.signs 32 0xa741a4b0b49040b9b073a0739073b062a352a15270b1b2a152a1b471a471a051b741b321b490974052b6b276b1a5b1745083b273b073907380736073a172b062a152763270b1b521b321b490321063b952b6b276b1a5b17452a39673b273607376b2b062a352a152b521b321))).map Grid.toRows)
private def box27688_5_gram6_run96 : Option (Grid 12) := box27688_5_gram6_run96Rows.map Grid.ofRows
private theorem box27688_5_gram6_run96_eq : (box27688_5_gram6_run64.bind (run row27688Orientation.signs 32 0xa741a4b0b49040b9b073a0739073b062a352a15270b1b2a152a1b471a471a051b741b321b490974052b6b276b1a5b1745083b273b073907380736073a172b062a152763270b1b521b321b490321063b952b6b276b1a5b17452a39673b273607376b2b062a352a152b521b321)) = box27688_5_gram6_run96 := by decide +kernel

private def box27688_5_gram6_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram6_run96.bind (run row27688Orientation.signs 22 0xa741a4b0b49040b9b073a0739073b062a352a15270b1b2a152a1b471a471a051b741b321b490974052b6b276))).map Grid.toRows)
private def box27688_5_gram6_run128 : Option (Grid 12) := box27688_5_gram6_run128Rows.map Grid.ofRows
private theorem box27688_5_gram6_run128_eq : (box27688_5_gram6_run96.bind (run row27688Orientation.signs 22 0xa741a4b0b49040b9b073a0739073b062a352a15270b1b2a152a1b471a471a051b741b321b490974052b6b276)) = box27688_5_gram6_run128 := by decide +kernel

private theorem box27688_5_gram6_run : box27688_5_gram5_left.bind (run row27688Orientation.signs 150 0xa741a4b0b49040b9b073a0739073b062a352a15270b1b2a152a1b471a471a051b741b321b490974052b6b276b1a5b1745083b273b073907380736073a172b062a152763270b1b521b321b490321063b952b6b276b1a5b17452a39673b273607376b2b062a352a152b521b3216021b49021306320321063b952b6b276b1a5b17452a39673b573b2736173b073907376b2b062a352a15275a1b3216021b49021306320321063b9b39752b6b276b1a5b17452a39673b573b2736173b07376b2a172b062a352a1526021b490b3709740213063203210b497b39752b6b27652a3b573b2736173b073907376b2b062632160219740213063203210b397b27361739073602196709740213063203210b397617390739740213063203210a287a1872173b07260728271327170313210) = box27688_5_gram6_run128 :=
  run_from_eq row27688Orientation.signs 32 118 0xa741a4b0b49040b9b073a0739073b062a352a15270b1b2a152a1b471a471a051b741b321b490974052b6b276b1a5b1745083b273b073907380736073a172b062a152763270b1b521b321b490321063b952b6b276b1a5b17452a39673b273607376b2b062a352a152b521b3216021b49021306320321063b952b6b276b1a5b17452a39673b573b2736173b073907376b2b062a352a15275a1b3216021b49021306320321063b9b39752b6b276b1a5b17452a39673b573b2736173b07376b2a172b062a352a1526021b490b3709740213063203210b497b39752b6b27652a3b573b2736173b073907376b2b062632160219740213063203210b397b27361739073602196709740213063203210b397617390739740213063203210a287a1872173b07260728271327170313210 box27688_5_gram6_run0_eq (run_from_eq row27688Orientation.signs 32 86 0xa741a4b0b49040b9b073a0739073b062a352a15270b1b2a152a1b471a471a051b741b321b490974052b6b276b1a5b1745083b273b073907380736073a172b062a152763270b1b521b321b490321063b952b6b276b1a5b17452a39673b273607376b2b062a352a152b521b3216021b49021306320321063b952b6b276b1a5b17452a39673b573b2736173b073907376b2b062a352a15275a1b3216021b49021306320321063b9b39752b6b276b1a5b17452a39673b573b2736173b07376b2a172b062a352a1526021b490b3709740213063203210b497b39752b6b27652a3b573b2736173b073907376b2b062 box27688_5_gram6_run32_eq (run_from_eq row27688Orientation.signs 32 54 0xa741a4b0b49040b9b073a0739073b062a352a15270b1b2a152a1b471a471a051b741b321b490974052b6b276b1a5b1745083b273b073907380736073a172b062a152763270b1b521b321b490321063b952b6b276b1a5b17452a39673b273607376b2b062a352a152b521b3216021b49021306320321063b952b6b276b1a5b17452a39673b573b2736173b073907376b2b062a352a15275a1b3216021b49021306320321063b9b39752b6b276 box27688_5_gram6_run64_eq (run_from_eq row27688Orientation.signs 32 22 0xa741a4b0b49040b9b073a0739073b062a352a15270b1b2a152a1b471a471a051b741b321b490974052b6b276b1a5b1745083b273b073907380736073a172b062a152763270b1b521b321b490321063b952b6b276b1a5b17452a39673b273607376b2b062a352a152b521b321 box27688_5_gram6_run96_eq (box27688_5_gram6_run128_eq))))

def box27688_5_gram6 : Tree 12 := .close 150 0xa741a4b0b49040b9b073a0739073b062a352a15270b1b2a152a1b471a471a051b741b321b490974052b6b276b1a5b1745083b273b073907380736073a172b062a152763270b1b521b321b490321063b952b6b276b1a5b17452a39673b273607376b2b062a352a152b521b3216021b49021306320321063b952b6b276b1a5b17452a39673b573b2736173b073907376b2b062a352a15275a1b3216021b49021306320321063b9b39752b6b276b1a5b17452a39673b573b2736173b07376b2a172b062a352a1526021b490b3709740213063203210b497b39752b6b27652a3b573b2736173b073907376b2b062632160219740213063203210b397b27361739073602196709740213063203210b397617390739740213063203210a287a1872173b07260728271327170313210
private theorem box27688_5_gram6_checked : box27688_5_gram6.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box27688_5_gram6_run (by decide +kernel)

private def box27688_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram5_right.bind (run row27688Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27688_5_gram7_run0 : Option (Grid 12) := box27688_5_gram7_run0Rows.map Grid.ofRows
private theorem box27688_5_gram7_run0_eq : (box27688_5_gram5_right.bind (run row27688Orientation.signs 2 0x40314371)) = box27688_5_gram7_run0 := by decide +kernel

private theorem box27688_5_gram7_run : box27688_5_gram5_right.bind (run row27688Orientation.signs 2 0x40314371) = box27688_5_gram7_run0 :=
  box27688_5_gram7_run0_eq

private def box27688_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram7_run0 0 0 3 7 (31914471198493) false).map Grid.toRows)
private def box27688_5_gram7_left : Option (Grid 12) := box27688_5_gram7_leftRows.map Grid.ofRows
private theorem box27688_5_gram7_left_eq : splitChild? row27688Orientation.signs box27688_5_gram7_run0 0 0 3 7 (31914471198493) false = box27688_5_gram7_left := by decide +kernel

private def box27688_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram7_run0 0 0 3 7 (31914471198493) true).map Grid.toRows)
private def box27688_5_gram7_right : Option (Grid 12) := box27688_5_gram7_rightRows.map Grid.ofRows
private theorem box27688_5_gram7_right_eq : splitChild? row27688Orientation.signs box27688_5_gram7_run0 0 0 3 7 (31914471198493) true = box27688_5_gram7_right := by decide +kernel

private def box27688_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram7_left.bind (run row27688Orientation.signs 11 0xb397b19391739740b397907340319740a38743717031))).map Grid.toRows)
private def box27688_5_gram8_run0 : Option (Grid 12) := box27688_5_gram8_run0Rows.map Grid.ofRows
private theorem box27688_5_gram8_run0_eq : (box27688_5_gram7_left.bind (run row27688Orientation.signs 11 0xb397b19391739740b397907340319740a38743717031)) = box27688_5_gram8_run0 := by decide +kernel

private theorem box27688_5_gram8_run : box27688_5_gram7_left.bind (run row27688Orientation.signs 11 0xb397b19391739740b397907340319740a38743717031) = box27688_5_gram8_run0 :=
  box27688_5_gram8_run0_eq

private def box27688_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram8_run0 0 0 1 7 (-123060242701247) false).map Grid.toRows)
private def box27688_5_gram8_left : Option (Grid 12) := box27688_5_gram8_leftRows.map Grid.ofRows
private theorem box27688_5_gram8_left_eq : splitChild? row27688Orientation.signs box27688_5_gram8_run0 0 0 1 7 (-123060242701247) false = box27688_5_gram8_left := by decide +kernel

private def box27688_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram8_run0 0 0 1 7 (-123060242701247) true).map Grid.toRows)
private def box27688_5_gram8_right : Option (Grid 12) := box27688_5_gram8_rightRows.map Grid.ofRows
private theorem box27688_5_gram8_right_eq : splitChild? row27688Orientation.signs box27688_5_gram8_run0 0 0 1 7 (-123060242701247) true = box27688_5_gram8_right := by decide +kernel

private def box27688_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram8_left.bind (run row27688Orientation.signs 23 0xb175b17475b375a3b793b493b7537531974053bab397b3a5b37140319740b1a5b573b173a1739073a17243717031))).map Grid.toRows)
private def box27688_5_gram9_run0 : Option (Grid 12) := box27688_5_gram9_run0Rows.map Grid.ofRows
private theorem box27688_5_gram9_run0_eq : (box27688_5_gram8_left.bind (run row27688Orientation.signs 23 0xb175b17475b375a3b793b493b7537531974053bab397b3a5b37140319740b1a5b573b173a1739073a17243717031)) = box27688_5_gram9_run0 := by decide +kernel

private theorem box27688_5_gram9_run : box27688_5_gram8_left.bind (run row27688Orientation.signs 23 0xb175b17475b375a3b793b493b7537531974053bab397b3a5b37140319740b1a5b573b173a1739073a17243717031) = box27688_5_gram9_run0 :=
  box27688_5_gram9_run0_eq

def box27688_5_gram9 : Tree 12 := .close 23 0xb175b17475b375a3b793b493b7537531974053bab397b3a5b37140319740b1a5b573b173a1739073a17243717031
private theorem box27688_5_gram9_checked : box27688_5_gram9.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box27688_5_gram9_run (by decide +kernel)

private def box27688_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram8_right.bind (run row27688Orientation.signs 23 0x75323251532153b7b39752b6b26575a3b573b273527321733270974053ba52b6b37575b3b5a375a3b57375417031))).map Grid.toRows)
private def box27688_5_gram10_run0 : Option (Grid 12) := box27688_5_gram10_run0Rows.map Grid.ofRows
private theorem box27688_5_gram10_run0_eq : (box27688_5_gram8_right.bind (run row27688Orientation.signs 23 0x75323251532153b7b39752b6b26575a3b573b273527321733270974053ba52b6b37575b3b5a375a3b57375417031)) = box27688_5_gram10_run0 := by decide +kernel

private theorem box27688_5_gram10_run : box27688_5_gram8_right.bind (run row27688Orientation.signs 23 0x75323251532153b7b39752b6b26575a3b573b273527321733270974053ba52b6b37575b3b5a375a3b57375417031) = box27688_5_gram10_run0 :=
  box27688_5_gram10_run0_eq

def box27688_5_gram10 : Tree 12 := .close 23 0x75323251532153b7b39752b6b26575a3b573b273527321733270974053ba52b6b37575b3b5a375a3b57375417031
private theorem box27688_5_gram10_checked : box27688_5_gram10.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box27688_5_gram10_run (by decide +kernel)

def box27688_5_gram8 : Tree 12 := .split 11 0xb397b19391739740b397907340319740a38743717031 1 7 (-123060242701247) box27688_5_gram9 box27688_5_gram10
private theorem box27688_5_gram8_checked : box27688_5_gram8.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box27688_5_gram8_run box27688_5_gram8_left_eq box27688_5_gram8_right_eq box27688_5_gram9_checked box27688_5_gram10_checked

private def box27688_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram7_right.bind (run row27688Orientation.signs 7 0x53a7a38773a575a353a7a3877531))).map Grid.toRows)
private def box27688_5_gram11_run0 : Option (Grid 12) := box27688_5_gram11_run0Rows.map Grid.ofRows
private theorem box27688_5_gram11_run0_eq : (box27688_5_gram7_right.bind (run row27688Orientation.signs 7 0x53a7a38773a575a353a7a3877531)) = box27688_5_gram11_run0 := by decide +kernel

private theorem box27688_5_gram11_run : box27688_5_gram7_right.bind (run row27688Orientation.signs 7 0x53a7a38773a575a353a7a3877531) = box27688_5_gram11_run0 :=
  box27688_5_gram11_run0_eq

def box27688_5_gram11 : Tree 12 := .close 7 0x53a7a38773a575a353a7a3877531
private theorem box27688_5_gram11_checked : box27688_5_gram11.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box27688_5_gram11_run (by decide +kernel)

def box27688_5_gram7 : Tree 12 := .split 2 0x40314371 3 7 (31914471198493) box27688_5_gram8 box27688_5_gram11
private theorem box27688_5_gram7_checked : box27688_5_gram7.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box27688_5_gram7_run box27688_5_gram7_left_eq box27688_5_gram7_right_eq box27688_5_gram8_checked box27688_5_gram11_checked

def box27688_5_gram5 : Tree 12 := .split 6 0x21733210217332102173a387 1 7 (-133626458993596) box27688_5_gram6 box27688_5_gram7
private theorem box27688_5_gram5_checked : box27688_5_gram5.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box27688_5_gram5_run box27688_5_gram5_left_eq box27688_5_gram5_right_eq box27688_5_gram6_checked box27688_5_gram7_checked

private def box27688_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531))).map Grid.toRows)
private def box27688_5_gram12_run0 : Option (Grid 12) := box27688_5_gram12_run0Rows.map Grid.ofRows
private theorem box27688_5_gram12_run0_eq : (box27688_5_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531)) = box27688_5_gram12_run0 := by decide +kernel

private theorem box27688_5_gram12_run : box27688_5_gram4_right.bind (run row27688Orientation.signs 4 0x53a7a38775837531) = box27688_5_gram12_run0 :=
  box27688_5_gram12_run0_eq

def box27688_5_gram12 : Tree 12 := .close 4 0x53a7a38775837531
private theorem box27688_5_gram12_checked : box27688_5_gram12.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box27688_5_gram12_run (by decide +kernel)

def box27688_5_gram4 : Tree 12 := .split 0 0x0 3 7 (44845388159300) box27688_5_gram5 box27688_5_gram12
private theorem box27688_5_gram4_checked : box27688_5_gram4.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27688_5_gram4_run box27688_5_gram4_left_eq box27688_5_gram4_right_eq box27688_5_gram5_checked box27688_5_gram12_checked

def box27688_5_gram2 : Tree 12 := .split 0 0x0 1 7 (-154758891578294) box27688_5_gram3 box27688_5_gram4
private theorem box27688_5_gram2_checked : box27688_5_gram2.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27688_5_gram2_run box27688_5_gram2_left_eq box27688_5_gram2_right_eq box27688_5_gram3_checked box27688_5_gram4_checked

private def box27688_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram1_right.bind (run row27688Orientation.signs 4 0x7310708370317130))).map Grid.toRows)
private def box27688_5_gram13_run0 : Option (Grid 12) := box27688_5_gram13_run0Rows.map Grid.ofRows
private theorem box27688_5_gram13_run0_eq : (box27688_5_gram1_right.bind (run row27688Orientation.signs 4 0x7310708370317130)) = box27688_5_gram13_run0 := by decide +kernel

private theorem box27688_5_gram13_run : box27688_5_gram1_right.bind (run row27688Orientation.signs 4 0x7310708370317130) = box27688_5_gram13_run0 :=
  box27688_5_gram13_run0_eq

def box27688_5_gram13 : Tree 12 := .close 4 0x7310708370317130
private theorem box27688_5_gram13_checked : box27688_5_gram13.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27688_5_gram13_run (by decide +kernel)

def box27688_5_gram1 : Tree 12 := .split 2 0x73417041 3 7 (70707222080915) box27688_5_gram2 box27688_5_gram13
private theorem box27688_5_gram1_checked : box27688_5_gram1.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27688_5_gram1_run box27688_5_gram1_left_eq box27688_5_gram1_right_eq box27688_5_gram2_checked box27688_5_gram13_checked

private def box27688_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram0_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27688_5_gram14_run0 : Option (Grid 12) := box27688_5_gram14_run0Rows.map Grid.ofRows
private theorem box27688_5_gram14_run0_eq : (box27688_5_gram0_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_5_gram14_run0 := by decide +kernel

private theorem box27688_5_gram14_run : box27688_5_gram0_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_5_gram14_run0 :=
  box27688_5_gram14_run0_eq

private def box27688_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram14_run0 0 0 3 7 (96776882242099) false).map Grid.toRows)
private def box27688_5_gram14_left : Option (Grid 12) := box27688_5_gram14_leftRows.map Grid.ofRows
private theorem box27688_5_gram14_left_eq : splitChild? row27688Orientation.signs box27688_5_gram14_run0 0 0 3 7 (96776882242099) false = box27688_5_gram14_left := by decide +kernel

private def box27688_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram14_run0 0 0 3 7 (96776882242099) true).map Grid.toRows)
private def box27688_5_gram14_right : Option (Grid 12) := box27688_5_gram14_rightRows.map Grid.ofRows
private theorem box27688_5_gram14_right_eq : splitChild? row27688Orientation.signs box27688_5_gram14_run0 0 0 3 7 (96776882242099) true = box27688_5_gram14_right := by decide +kernel

private theorem box27688_5_gram15_run : box27688_5_gram14_left.bind (run row27688Orientation.signs 0 0x0) = box27688_5_gram14_left :=
  run_from_zero row27688Orientation.signs 0 box27688_5_gram14_left

private def box27688_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram14_left 0 0 1 7 (-65738790323292) false).map Grid.toRows)
private def box27688_5_gram15_left : Option (Grid 12) := box27688_5_gram15_leftRows.map Grid.ofRows
private theorem box27688_5_gram15_left_eq : splitChild? row27688Orientation.signs box27688_5_gram14_left 0 0 1 7 (-65738790323292) false = box27688_5_gram15_left := by decide +kernel

private def box27688_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram14_left 0 0 1 7 (-65738790323292) true).map Grid.toRows)
private def box27688_5_gram15_right : Option (Grid 12) := box27688_5_gram15_rightRows.map Grid.ofRows
private theorem box27688_5_gram15_right_eq : splitChild? row27688Orientation.signs box27688_5_gram14_left 0 0 1 7 (-65738790323292) true = box27688_5_gram15_right := by decide +kernel

private theorem box27688_5_gram16_run : box27688_5_gram15_left.bind (run row27688Orientation.signs 0 0x0) = box27688_5_gram15_left :=
  run_from_zero row27688Orientation.signs 0 box27688_5_gram15_left

private def box27688_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram15_left 0 0 3 7 (57880218239892) false).map Grid.toRows)
private def box27688_5_gram16_left : Option (Grid 12) := box27688_5_gram16_leftRows.map Grid.ofRows
private theorem box27688_5_gram16_left_eq : splitChild? row27688Orientation.signs box27688_5_gram15_left 0 0 3 7 (57880218239892) false = box27688_5_gram16_left := by decide +kernel

private def box27688_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram15_left 0 0 3 7 (57880218239892) true).map Grid.toRows)
private def box27688_5_gram16_right : Option (Grid 12) := box27688_5_gram16_rightRows.map Grid.ofRows
private theorem box27688_5_gram16_right_eq : splitChild? row27688Orientation.signs box27688_5_gram15_left 0 0 3 7 (57880218239892) true = box27688_5_gram16_right := by decide +kernel

private theorem box27688_5_gram17_run : box27688_5_gram16_left.bind (run row27688Orientation.signs 0 0x0) = box27688_5_gram16_left :=
  run_from_zero row27688Orientation.signs 0 box27688_5_gram16_left

private def box27688_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram16_left 0 0 1 7 (-89116408366095) false).map Grid.toRows)
private def box27688_5_gram17_left : Option (Grid 12) := box27688_5_gram17_leftRows.map Grid.ofRows
private theorem box27688_5_gram17_left_eq : splitChild? row27688Orientation.signs box27688_5_gram16_left 0 0 1 7 (-89116408366095) false = box27688_5_gram17_left := by decide +kernel

private def box27688_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram16_left 0 0 1 7 (-89116408366095) true).map Grid.toRows)
private def box27688_5_gram17_right : Option (Grid 12) := box27688_5_gram17_rightRows.map Grid.ofRows
private theorem box27688_5_gram17_right_eq : splitChild? row27688Orientation.signs box27688_5_gram16_left 0 0 1 7 (-89116408366095) true = box27688_5_gram17_right := by decide +kernel

private theorem box27688_5_gram18_run : box27688_5_gram17_left.bind (run row27688Orientation.signs 0 0x0) = box27688_5_gram17_left :=
  run_from_zero row27688Orientation.signs 0 box27688_5_gram17_left

private def box27688_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram17_left 0 0 3 7 (38431886238789) false).map Grid.toRows)
private def box27688_5_gram18_left : Option (Grid 12) := box27688_5_gram18_leftRows.map Grid.ofRows
private theorem box27688_5_gram18_left_eq : splitChild? row27688Orientation.signs box27688_5_gram17_left 0 0 3 7 (38431886238789) false = box27688_5_gram18_left := by decide +kernel

private def box27688_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram17_left 0 0 3 7 (38431886238789) true).map Grid.toRows)
private def box27688_5_gram18_right : Option (Grid 12) := box27688_5_gram18_rightRows.map Grid.ofRows
private theorem box27688_5_gram18_right_eq : splitChild? row27688Orientation.signs box27688_5_gram17_left 0 0 3 7 (38431886238789) true = box27688_5_gram18_right := by decide +kernel

private def box27688_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram18_left.bind (run row27688Orientation.signs 2 0x75a3a387))).map Grid.toRows)
private def box27688_5_gram19_run0 : Option (Grid 12) := box27688_5_gram19_run0Rows.map Grid.ofRows
private theorem box27688_5_gram19_run0_eq : (box27688_5_gram18_left.bind (run row27688Orientation.signs 2 0x75a3a387)) = box27688_5_gram19_run0 := by decide +kernel

private theorem box27688_5_gram19_run : box27688_5_gram18_left.bind (run row27688Orientation.signs 2 0x75a3a387) = box27688_5_gram19_run0 :=
  box27688_5_gram19_run0_eq

private def box27688_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram19_run0 0 0 1 7 (-100805217387497) false).map Grid.toRows)
private def box27688_5_gram19_left : Option (Grid 12) := box27688_5_gram19_leftRows.map Grid.ofRows
private theorem box27688_5_gram19_left_eq : splitChild? row27688Orientation.signs box27688_5_gram19_run0 0 0 1 7 (-100805217387497) false = box27688_5_gram19_left := by decide +kernel

private def box27688_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram19_run0 0 0 1 7 (-100805217387497) true).map Grid.toRows)
private def box27688_5_gram19_right : Option (Grid 12) := box27688_5_gram19_rightRows.map Grid.ofRows
private theorem box27688_5_gram19_right_eq : splitChild? row27688Orientation.signs box27688_5_gram19_run0 0 0 1 7 (-100805217387497) true = box27688_5_gram19_right := by decide +kernel

private def box27688_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram19_left.bind (run row27688Orientation.signs 12 0xa15252b6b573b273b3979740217340313270a18743717031))).map Grid.toRows)
private def box27688_5_gram20_run0 : Option (Grid 12) := box27688_5_gram20_run0Rows.map Grid.ofRows
private theorem box27688_5_gram20_run0_eq : (box27688_5_gram19_left.bind (run row27688Orientation.signs 12 0xa15252b6b573b273b3979740217340313270a18743717031)) = box27688_5_gram20_run0 := by decide +kernel

private theorem box27688_5_gram20_run : box27688_5_gram19_left.bind (run row27688Orientation.signs 12 0xa15252b6b573b273b3979740217340313270a18743717031) = box27688_5_gram20_run0 :=
  box27688_5_gram20_run0_eq

def box27688_5_gram20 : Tree 12 := .close 12 0xa15252b6b573b273b3979740217340313270a18743717031
private theorem box27688_5_gram20_checked : box27688_5_gram20.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box27688_5_gram20_run (by decide +kernel)

private def box27688_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram19_right.bind (run row27688Orientation.signs 10 0x97409140b1a5b5734031a187b375758143717031))).map Grid.toRows)
private def box27688_5_gram21_run0 : Option (Grid 12) := box27688_5_gram21_run0Rows.map Grid.ofRows
private theorem box27688_5_gram21_run0_eq : (box27688_5_gram19_right.bind (run row27688Orientation.signs 10 0x97409140b1a5b5734031a187b375758143717031)) = box27688_5_gram21_run0 := by decide +kernel

private theorem box27688_5_gram21_run : box27688_5_gram19_right.bind (run row27688Orientation.signs 10 0x97409140b1a5b5734031a187b375758143717031) = box27688_5_gram21_run0 :=
  box27688_5_gram21_run0_eq

private def box27688_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram21_run0 0 0 3 7 (28707720238237) false).map Grid.toRows)
private def box27688_5_gram21_left : Option (Grid 12) := box27688_5_gram21_leftRows.map Grid.ofRows
private theorem box27688_5_gram21_left_eq : splitChild? row27688Orientation.signs box27688_5_gram21_run0 0 0 3 7 (28707720238237) false = box27688_5_gram21_left := by decide +kernel

private def box27688_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram21_run0 0 0 3 7 (28707720238237) true).map Grid.toRows)
private def box27688_5_gram21_right : Option (Grid 12) := box27688_5_gram21_rightRows.map Grid.ofRows
private theorem box27688_5_gram21_right_eq : splitChild? row27688Orientation.signs box27688_5_gram21_run0 0 0 3 7 (28707720238237) true = box27688_5_gram21_right := by decide +kernel

private def box27688_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram21_left.bind (run row27688Orientation.signs 14 0x43b9b471b371b197b1a5a173b5719740b197a387b173914343717031))).map Grid.toRows)
private def box27688_5_gram22_run0 : Option (Grid 12) := box27688_5_gram22_run0Rows.map Grid.ofRows
private theorem box27688_5_gram22_run0_eq : (box27688_5_gram21_left.bind (run row27688Orientation.signs 14 0x43b9b471b371b197b1a5a173b5719740b197a387b173914343717031)) = box27688_5_gram22_run0 := by decide +kernel

private theorem box27688_5_gram22_run : box27688_5_gram21_left.bind (run row27688Orientation.signs 14 0x43b9b471b371b197b1a5a173b5719740b197a387b173914343717031) = box27688_5_gram22_run0 :=
  box27688_5_gram22_run0_eq

def box27688_5_gram22 : Tree 12 := .close 14 0x43b9b471b371b197b1a5a173b5719740b197a387b173914343717031
private theorem box27688_5_gram22_checked : box27688_5_gram22.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box27688_5_gram22_run (by decide +kernel)

private def box27688_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram21_right.bind (run row27688Orientation.signs 21 0xa15252b6b2735273b571b3a9b197b375b17575a3a973a273a173217332709740a387b173914343717031))).map Grid.toRows)
private def box27688_5_gram23_run0 : Option (Grid 12) := box27688_5_gram23_run0Rows.map Grid.ofRows
private theorem box27688_5_gram23_run0_eq : (box27688_5_gram21_right.bind (run row27688Orientation.signs 21 0xa15252b6b2735273b571b3a9b197b375b17575a3a973a273a173217332709740a387b173914343717031)) = box27688_5_gram23_run0 := by decide +kernel

private theorem box27688_5_gram23_run : box27688_5_gram21_right.bind (run row27688Orientation.signs 21 0xa15252b6b2735273b571b3a9b197b375b17575a3a973a273a173217332709740a387b173914343717031) = box27688_5_gram23_run0 :=
  box27688_5_gram23_run0_eq

def box27688_5_gram23 : Tree 12 := .close 21 0xa15252b6b2735273b571b3a9b197b375b17575a3a973a273a173217332709740a387b173914343717031
private theorem box27688_5_gram23_checked : box27688_5_gram23.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box27688_5_gram23_run (by decide +kernel)

def box27688_5_gram21 : Tree 12 := .split 10 0x97409140b1a5b5734031a187b375758143717031 3 7 (28707720238237) box27688_5_gram22 box27688_5_gram23
private theorem box27688_5_gram21_checked : box27688_5_gram21.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box27688_5_gram21_run box27688_5_gram21_left_eq box27688_5_gram21_right_eq box27688_5_gram22_checked box27688_5_gram23_checked

def box27688_5_gram19 : Tree 12 := .split 2 0x75a3a387 1 7 (-100805217387497) box27688_5_gram20 box27688_5_gram21
private theorem box27688_5_gram19_checked : box27688_5_gram19.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box27688_5_gram19_run box27688_5_gram19_left_eq box27688_5_gram19_right_eq box27688_5_gram20_checked box27688_5_gram21_checked

private def box27688_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram18_right.bind (run row27688Orientation.signs 13 0x503140314375b5735471537175a35371b3a975a3a973a3874371))).map Grid.toRows)
private def box27688_5_gram24_run0 : Option (Grid 12) := box27688_5_gram24_run0Rows.map Grid.ofRows
private theorem box27688_5_gram24_run0_eq : (box27688_5_gram18_right.bind (run row27688Orientation.signs 13 0x503140314375b5735471537175a35371b3a975a3a973a3874371)) = box27688_5_gram24_run0 := by decide +kernel

private theorem box27688_5_gram24_run : box27688_5_gram18_right.bind (run row27688Orientation.signs 13 0x503140314375b5735471537175a35371b3a975a3a973a3874371) = box27688_5_gram24_run0 :=
  box27688_5_gram24_run0_eq

private def box27688_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram24_run0 0 0 1 7 (-100805217387497) false).map Grid.toRows)
private def box27688_5_gram24_left : Option (Grid 12) := box27688_5_gram24_leftRows.map Grid.ofRows
private theorem box27688_5_gram24_left_eq : splitChild? row27688Orientation.signs box27688_5_gram24_run0 0 0 1 7 (-100805217387497) false = box27688_5_gram24_left := by decide +kernel

private def box27688_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram24_run0 0 0 1 7 (-100805217387497) true).map Grid.toRows)
private def box27688_5_gram24_right : Option (Grid 12) := box27688_5_gram24_rightRows.map Grid.ofRows
private theorem box27688_5_gram24_right_eq : splitChild? row27688Orientation.signs box27688_5_gram24_run0 0 0 1 7 (-100805217387497) true = box27688_5_gram24_right := by decide +kernel

private def box27688_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram24_left.bind (run row27688Orientation.signs 7 0x43b9b3a5b4755471537143717531))).map Grid.toRows)
private def box27688_5_gram25_run0 : Option (Grid 12) := box27688_5_gram25_run0Rows.map Grid.ofRows
private theorem box27688_5_gram25_run0_eq : (box27688_5_gram24_left.bind (run row27688Orientation.signs 7 0x43b9b3a5b4755471537143717531)) = box27688_5_gram25_run0 := by decide +kernel

private theorem box27688_5_gram25_run : box27688_5_gram24_left.bind (run row27688Orientation.signs 7 0x43b9b3a5b4755471537143717531) = box27688_5_gram25_run0 :=
  box27688_5_gram25_run0_eq

def box27688_5_gram25 : Tree 12 := .close 7 0x43b9b3a5b4755471537143717531
private theorem box27688_5_gram25_checked : box27688_5_gram25.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box27688_5_gram25_run (by decide +kernel)

private def box27688_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram24_right.bind (run row27688Orientation.signs 29 0x7521213032b7b39752b6b265b573b273527332709740b39752b6b573b2737051503140313270974043b9b475b37575a354715371437170517031))).map Grid.toRows)
private def box27688_5_gram26_run0 : Option (Grid 12) := box27688_5_gram26_run0Rows.map Grid.ofRows
private theorem box27688_5_gram26_run0_eq : (box27688_5_gram24_right.bind (run row27688Orientation.signs 29 0x7521213032b7b39752b6b265b573b273527332709740b39752b6b573b2737051503140313270974043b9b475b37575a354715371437170517031)) = box27688_5_gram26_run0 := by decide +kernel

private theorem box27688_5_gram26_run : box27688_5_gram24_right.bind (run row27688Orientation.signs 29 0x7521213032b7b39752b6b265b573b273527332709740b39752b6b573b2737051503140313270974043b9b475b37575a354715371437170517031) = box27688_5_gram26_run0 :=
  box27688_5_gram26_run0_eq

def box27688_5_gram26 : Tree 12 := .close 29 0x7521213032b7b39752b6b265b573b273527332709740b39752b6b573b2737051503140313270974043b9b475b37575a354715371437170517031
private theorem box27688_5_gram26_checked : box27688_5_gram26.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box27688_5_gram26_run (by decide +kernel)

def box27688_5_gram24 : Tree 12 := .split 13 0x503140314375b5735471537175a35371b3a975a3a973a3874371 1 7 (-100805217387497) box27688_5_gram25 box27688_5_gram26
private theorem box27688_5_gram24_checked : box27688_5_gram24.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box27688_5_gram24_run box27688_5_gram24_left_eq box27688_5_gram24_right_eq box27688_5_gram25_checked box27688_5_gram26_checked

def box27688_5_gram18 : Tree 12 := .split 0 0x0 3 7 (38431886238789) box27688_5_gram19 box27688_5_gram24
private theorem box27688_5_gram18_checked : box27688_5_gram18.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box27688_5_gram18_run box27688_5_gram18_left_eq box27688_5_gram18_right_eq box27688_5_gram19_checked box27688_5_gram24_checked

private theorem box27688_5_gram27_run : box27688_5_gram17_right.bind (run row27688Orientation.signs 0 0x0) = box27688_5_gram17_right :=
  run_from_zero row27688Orientation.signs 0 box27688_5_gram17_right

private def box27688_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram17_right 0 0 3 7 (38431886238789) false).map Grid.toRows)
private def box27688_5_gram27_left : Option (Grid 12) := box27688_5_gram27_leftRows.map Grid.ofRows
private theorem box27688_5_gram27_left_eq : splitChild? row27688Orientation.signs box27688_5_gram17_right 0 0 3 7 (38431886238789) false = box27688_5_gram27_left := by decide +kernel

private def box27688_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram17_right 0 0 3 7 (38431886238789) true).map Grid.toRows)
private def box27688_5_gram27_right : Option (Grid 12) := box27688_5_gram27_rightRows.map Grid.ofRows
private theorem box27688_5_gram27_right_eq : splitChild? row27688Orientation.signs box27688_5_gram17_right 0 0 3 7 (38431886238789) true = box27688_5_gram27_right := by decide +kernel

private def box27688_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram27_left.bind (run row27688Orientation.signs 4 0xb573758175a3a387))).map Grid.toRows)
private def box27688_5_gram28_run0 : Option (Grid 12) := box27688_5_gram28_run0Rows.map Grid.ofRows
private theorem box27688_5_gram28_run0_eq : (box27688_5_gram27_left.bind (run row27688Orientation.signs 4 0xb573758175a3a387)) = box27688_5_gram28_run0 := by decide +kernel

private theorem box27688_5_gram28_run : box27688_5_gram27_left.bind (run row27688Orientation.signs 4 0xb573758175a3a387) = box27688_5_gram28_run0 :=
  box27688_5_gram28_run0_eq

private def box27688_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram28_run0 0 0 1 7 (-77427599344694) false).map Grid.toRows)
private def box27688_5_gram28_left : Option (Grid 12) := box27688_5_gram28_leftRows.map Grid.ofRows
private theorem box27688_5_gram28_left_eq : splitChild? row27688Orientation.signs box27688_5_gram28_run0 0 0 1 7 (-77427599344694) false = box27688_5_gram28_left := by decide +kernel

private def box27688_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram28_run0 0 0 1 7 (-77427599344694) true).map Grid.toRows)
private def box27688_5_gram28_right : Option (Grid 12) := box27688_5_gram28_rightRows.map Grid.ofRows
private theorem box27688_5_gram28_right_eq : splitChild? row27688Orientation.signs box27688_5_gram28_run0 0 0 1 7 (-77427599344694) true = box27688_5_gram28_right := by decide +kernel

private def box27688_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram28_left.bind (run row27688Orientation.signs 14 0xa940b175b173a073a4714031b0a7a187a087b375b175537143717031))).map Grid.toRows)
private def box27688_5_gram29_run0 : Option (Grid 12) := box27688_5_gram29_run0Rows.map Grid.ofRows
private theorem box27688_5_gram29_run0_eq : (box27688_5_gram28_left.bind (run row27688Orientation.signs 14 0xa940b175b173a073a4714031b0a7a187a087b375b175537143717031)) = box27688_5_gram29_run0 := by decide +kernel

private theorem box27688_5_gram29_run : box27688_5_gram28_left.bind (run row27688Orientation.signs 14 0xa940b175b173a073a4714031b0a7a187a087b375b175537143717031) = box27688_5_gram29_run0 :=
  box27688_5_gram29_run0_eq

private def box27688_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram29_run0 0 0 3 7 (28707720238237) false).map Grid.toRows)
private def box27688_5_gram29_left : Option (Grid 12) := box27688_5_gram29_leftRows.map Grid.ofRows
private theorem box27688_5_gram29_left_eq : splitChild? row27688Orientation.signs box27688_5_gram29_run0 0 0 3 7 (28707720238237) false = box27688_5_gram29_left := by decide +kernel

private def box27688_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram29_run0 0 0 3 7 (28707720238237) true).map Grid.toRows)
private def box27688_5_gram29_right : Option (Grid 12) := box27688_5_gram29_rightRows.map Grid.ofRows
private theorem box27688_5_gram29_right_eq : splitChild? row27688Orientation.signs box27688_5_gram29_run0 0 0 3 7 (28707720238237) true = box27688_5_gram29_right := by decide +kernel

private def box27688_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram29_left.bind (run row27688Orientation.signs 19 0x71a5753252b6b573b273b371b1a5b394b573b4903270a187b4938173b073b371537143717031))).map Grid.toRows)
private def box27688_5_gram30_run0 : Option (Grid 12) := box27688_5_gram30_run0Rows.map Grid.ofRows
private theorem box27688_5_gram30_run0_eq : (box27688_5_gram29_left.bind (run row27688Orientation.signs 19 0x71a5753252b6b573b273b371b1a5b394b573b4903270a187b4938173b073b371537143717031)) = box27688_5_gram30_run0 := by decide +kernel

private theorem box27688_5_gram30_run : box27688_5_gram29_left.bind (run row27688Orientation.signs 19 0x71a5753252b6b573b273b371b1a5b394b573b4903270a187b4938173b073b371537143717031) = box27688_5_gram30_run0 :=
  box27688_5_gram30_run0_eq

def box27688_5_gram30 : Tree 12 := .close 19 0x71a5753252b6b573b273b371b1a5b394b573b4903270a187b4938173b073b371537143717031
private theorem box27688_5_gram30_checked : box27688_5_gram30.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box27688_5_gram30_run (by decide +kernel)

private def box27688_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram29_right.bind (run row27688Orientation.signs 14 0xa15252b652a3b573b273a273a173217375813270b3a9a38781737031))).map Grid.toRows)
private def box27688_5_gram31_run0 : Option (Grid 12) := box27688_5_gram31_run0Rows.map Grid.ofRows
private theorem box27688_5_gram31_run0_eq : (box27688_5_gram29_right.bind (run row27688Orientation.signs 14 0xa15252b652a3b573b273a273a173217375813270b3a9a38781737031)) = box27688_5_gram31_run0 := by decide +kernel

private theorem box27688_5_gram31_run : box27688_5_gram29_right.bind (run row27688Orientation.signs 14 0xa15252b652a3b573b273a273a173217375813270b3a9a38781737031) = box27688_5_gram31_run0 :=
  box27688_5_gram31_run0_eq

def box27688_5_gram31 : Tree 12 := .close 14 0xa15252b652a3b573b273a273a173217375813270b3a9a38781737031
private theorem box27688_5_gram31_checked : box27688_5_gram31.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box27688_5_gram31_run (by decide +kernel)

def box27688_5_gram29 : Tree 12 := .split 14 0xa940b175b173a073a4714031b0a7a187a087b375b175537143717031 3 7 (28707720238237) box27688_5_gram30 box27688_5_gram31
private theorem box27688_5_gram29_checked : box27688_5_gram29.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box27688_5_gram29_run box27688_5_gram29_left_eq box27688_5_gram29_right_eq box27688_5_gram30_checked box27688_5_gram31_checked

private def box27688_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram28_right.bind (run row27688Orientation.signs 8 0xb3755371705150315083758153717031))).map Grid.toRows)
private def box27688_5_gram32_run0 : Option (Grid 12) := box27688_5_gram32_run0Rows.map Grid.ofRows
private theorem box27688_5_gram32_run0_eq : (box27688_5_gram28_right.bind (run row27688Orientation.signs 8 0xb3755371705150315083758153717031)) = box27688_5_gram32_run0 := by decide +kernel

private theorem box27688_5_gram32_run : box27688_5_gram28_right.bind (run row27688Orientation.signs 8 0xb3755371705150315083758153717031) = box27688_5_gram32_run0 :=
  box27688_5_gram32_run0_eq

private def box27688_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram32_run0 0 0 3 7 (28707720238237) false).map Grid.toRows)
private def box27688_5_gram32_left : Option (Grid 12) := box27688_5_gram32_leftRows.map Grid.ofRows
private theorem box27688_5_gram32_left_eq : splitChild? row27688Orientation.signs box27688_5_gram32_run0 0 0 3 7 (28707720238237) false = box27688_5_gram32_left := by decide +kernel

private def box27688_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram32_run0 0 0 3 7 (28707720238237) true).map Grid.toRows)
private def box27688_5_gram32_right : Option (Grid 12) := box27688_5_gram32_rightRows.map Grid.ofRows
private theorem box27688_5_gram32_right_eq : splitChild? row27688Orientation.signs box27688_5_gram32_run0 0 0 3 7 (28707720238237) true = box27688_5_gram32_right := by decide +kernel

private def box27688_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram32_left.bind (run row27688Orientation.signs 10 0x71a575323270a18752b6b573b273537170313270))).map Grid.toRows)
private def box27688_5_gram33_run0 : Option (Grid 12) := box27688_5_gram33_run0Rows.map Grid.ofRows
private theorem box27688_5_gram33_run0_eq : (box27688_5_gram32_left.bind (run row27688Orientation.signs 10 0x71a575323270a18752b6b573b273537170313270)) = box27688_5_gram33_run0 := by decide +kernel

private theorem box27688_5_gram33_run : box27688_5_gram32_left.bind (run row27688Orientation.signs 10 0x71a575323270a18752b6b573b273537170313270) = box27688_5_gram33_run0 :=
  box27688_5_gram33_run0_eq

def box27688_5_gram33 : Tree 12 := .close 10 0x71a575323270a18752b6b573b273537170313270
private theorem box27688_5_gram33_checked : box27688_5_gram33.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box27688_5_gram33_run (by decide +kernel)

private def box27688_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram32_right.bind (run row27688Orientation.signs 13 0x75a353a275323270a387a28752b6b573b2738273527370313270))).map Grid.toRows)
private def box27688_5_gram34_run0 : Option (Grid 12) := box27688_5_gram34_run0Rows.map Grid.ofRows
private theorem box27688_5_gram34_run0_eq : (box27688_5_gram32_right.bind (run row27688Orientation.signs 13 0x75a353a275323270a387a28752b6b573b2738273527370313270)) = box27688_5_gram34_run0 := by decide +kernel

private theorem box27688_5_gram34_run : box27688_5_gram32_right.bind (run row27688Orientation.signs 13 0x75a353a275323270a387a28752b6b573b2738273527370313270) = box27688_5_gram34_run0 :=
  box27688_5_gram34_run0_eq

def box27688_5_gram34 : Tree 12 := .close 13 0x75a353a275323270a387a28752b6b573b2738273527370313270
private theorem box27688_5_gram34_checked : box27688_5_gram34.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box27688_5_gram34_run (by decide +kernel)

def box27688_5_gram32 : Tree 12 := .split 8 0xb3755371705150315083758153717031 3 7 (28707720238237) box27688_5_gram33 box27688_5_gram34
private theorem box27688_5_gram32_checked : box27688_5_gram32.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box27688_5_gram32_run box27688_5_gram32_left_eq box27688_5_gram32_right_eq box27688_5_gram33_checked box27688_5_gram34_checked

def box27688_5_gram28 : Tree 12 := .split 4 0xb573758175a3a387 1 7 (-77427599344694) box27688_5_gram29 box27688_5_gram32
private theorem box27688_5_gram28_checked : box27688_5_gram28.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box27688_5_gram28_run box27688_5_gram28_left_eq box27688_5_gram28_right_eq box27688_5_gram29_checked box27688_5_gram32_checked

private def box27688_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram27_right.bind (run row27688Orientation.signs 4 0xb3a975a3a973a387))).map Grid.toRows)
private def box27688_5_gram35_run0 : Option (Grid 12) := box27688_5_gram35_run0Rows.map Grid.ofRows
private theorem box27688_5_gram35_run0_eq : (box27688_5_gram27_right.bind (run row27688Orientation.signs 4 0xb3a975a3a973a387)) = box27688_5_gram35_run0 := by decide +kernel

private theorem box27688_5_gram35_run : box27688_5_gram27_right.bind (run row27688Orientation.signs 4 0xb3a975a3a973a387) = box27688_5_gram35_run0 :=
  box27688_5_gram35_run0_eq

private def box27688_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram35_run0 0 0 1 7 (-77427599344694) false).map Grid.toRows)
private def box27688_5_gram35_left : Option (Grid 12) := box27688_5_gram35_leftRows.map Grid.ofRows
private theorem box27688_5_gram35_left_eq : splitChild? row27688Orientation.signs box27688_5_gram35_run0 0 0 1 7 (-77427599344694) false = box27688_5_gram35_left := by decide +kernel

private def box27688_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram35_run0 0 0 1 7 (-77427599344694) true).map Grid.toRows)
private def box27688_5_gram35_right : Option (Grid 12) := box27688_5_gram35_rightRows.map Grid.ofRows
private theorem box27688_5_gram35_right_eq : splitChild? row27688Orientation.signs box27688_5_gram35_run0 0 0 1 7 (-77427599344694) true = box27688_5_gram35_right := by decide +kernel

private def box27688_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram35_left.bind (run row27688Orientation.signs 10 0x735252b6b573b27352733270b37575a353717031))).map Grid.toRows)
private def box27688_5_gram36_run0 : Option (Grid 12) := box27688_5_gram36_run0Rows.map Grid.ofRows
private theorem box27688_5_gram36_run0_eq : (box27688_5_gram35_left.bind (run row27688Orientation.signs 10 0x735252b6b573b27352733270b37575a353717031)) = box27688_5_gram36_run0 := by decide +kernel

private theorem box27688_5_gram36_run : box27688_5_gram35_left.bind (run row27688Orientation.signs 10 0x735252b6b573b27352733270b37575a353717031) = box27688_5_gram36_run0 :=
  box27688_5_gram36_run0_eq

def box27688_5_gram36 : Tree 12 := .close 10 0x735252b6b573b27352733270b37575a353717031
private theorem box27688_5_gram36_checked : box27688_5_gram36.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box27688_5_gram36_run (by decide +kernel)

private def box27688_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram35_right.bind (run row27688Orientation.signs 7 0x52b6b573b27352733270b3757031))).map Grid.toRows)
private def box27688_5_gram37_run0 : Option (Grid 12) := box27688_5_gram37_run0Rows.map Grid.ofRows
private theorem box27688_5_gram37_run0_eq : (box27688_5_gram35_right.bind (run row27688Orientation.signs 7 0x52b6b573b27352733270b3757031)) = box27688_5_gram37_run0 := by decide +kernel

private theorem box27688_5_gram37_run : box27688_5_gram35_right.bind (run row27688Orientation.signs 7 0x52b6b573b27352733270b3757031) = box27688_5_gram37_run0 :=
  box27688_5_gram37_run0_eq

def box27688_5_gram37 : Tree 12 := .close 7 0x52b6b573b27352733270b3757031
private theorem box27688_5_gram37_checked : box27688_5_gram37.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box27688_5_gram37_run (by decide +kernel)

def box27688_5_gram35 : Tree 12 := .split 4 0xb3a975a3a973a387 1 7 (-77427599344694) box27688_5_gram36 box27688_5_gram37
private theorem box27688_5_gram35_checked : box27688_5_gram35.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box27688_5_gram35_run box27688_5_gram35_left_eq box27688_5_gram35_right_eq box27688_5_gram36_checked box27688_5_gram37_checked

def box27688_5_gram27 : Tree 12 := .split 0 0x0 3 7 (38431886238789) box27688_5_gram28 box27688_5_gram35
private theorem box27688_5_gram27_checked : box27688_5_gram27.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box27688_5_gram27_run box27688_5_gram27_left_eq box27688_5_gram27_right_eq box27688_5_gram28_checked box27688_5_gram35_checked

def box27688_5_gram17 : Tree 12 := .split 0 0x0 1 7 (-89116408366095) box27688_5_gram18 box27688_5_gram27
private theorem box27688_5_gram17_checked : box27688_5_gram17.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box27688_5_gram17_run box27688_5_gram17_left_eq box27688_5_gram17_right_eq box27688_5_gram18_checked box27688_5_gram27_checked

private def box27688_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram16_right.bind (run row27688Orientation.signs 25 0x5372325132702150538752b6b27676b5b7a57385b5a352a375837083b5738573805370515031b3a7a3875387738575a3a387))).map Grid.toRows)
private def box27688_5_gram38_run0 : Option (Grid 12) := box27688_5_gram38_run0Rows.map Grid.ofRows
private theorem box27688_5_gram38_run0_eq : (box27688_5_gram16_right.bind (run row27688Orientation.signs 25 0x5372325132702150538752b6b27676b5b7a57385b5a352a375837083b5738573805370515031b3a7a3875387738575a3a387)) = box27688_5_gram38_run0 := by decide +kernel

private theorem box27688_5_gram38_run : box27688_5_gram16_right.bind (run row27688Orientation.signs 25 0x5372325132702150538752b6b27676b5b7a57385b5a352a375837083b5738573805370515031b3a7a3875387738575a3a387) = box27688_5_gram38_run0 :=
  box27688_5_gram38_run0_eq

def box27688_5_gram38 : Tree 12 := .close 25 0x5372325132702150538752b6b27676b5b7a57385b5a352a375837083b5738573805370515031b3a7a3875387738575a3a387
private theorem box27688_5_gram38_checked : box27688_5_gram38.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box27688_5_gram38_run (by decide +kernel)

def box27688_5_gram16 : Tree 12 := .split 0 0x0 3 7 (57880218239892) box27688_5_gram17 box27688_5_gram38
private theorem box27688_5_gram16_checked : box27688_5_gram16.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box27688_5_gram16_run box27688_5_gram16_left_eq box27688_5_gram16_right_eq box27688_5_gram17_checked box27688_5_gram38_checked

private def box27688_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram15_right.bind (run row27688Orientation.signs 14 0x73858571537170517031327073857185508385717051718575817541))).map Grid.toRows)
private def box27688_5_gram39_run0 : Option (Grid 12) := box27688_5_gram39_run0Rows.map Grid.ofRows
private theorem box27688_5_gram39_run0_eq : (box27688_5_gram15_right.bind (run row27688Orientation.signs 14 0x73858571537170517031327073857185508385717051718575817541)) = box27688_5_gram39_run0 := by decide +kernel

private theorem box27688_5_gram39_run : box27688_5_gram15_right.bind (run row27688Orientation.signs 14 0x73858571537170517031327073857185508385717051718575817541) = box27688_5_gram39_run0 :=
  box27688_5_gram39_run0_eq

private def box27688_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram39_run0 0 0 3 7 (43866306281293) false).map Grid.toRows)
private def box27688_5_gram39_left : Option (Grid 12) := box27688_5_gram39_leftRows.map Grid.ofRows
private theorem box27688_5_gram39_left_eq : splitChild? row27688Orientation.signs box27688_5_gram39_run0 0 0 3 7 (43866306281293) false = box27688_5_gram39_left := by decide +kernel

private def box27688_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_5_gram39_run0 0 0 3 7 (43866306281293) true).map Grid.toRows)
private def box27688_5_gram39_right : Option (Grid 12) := box27688_5_gram39_rightRows.map Grid.ofRows
private theorem box27688_5_gram39_right_eq : splitChild? row27688Orientation.signs box27688_5_gram39_run0 0 0 3 7 (43866306281293) true = box27688_5_gram39_right := by decide +kernel

private def box27688_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram39_left.bind (run row27688Orientation.signs 32 0x71a5753253713210a18752b67185a175b27321737532321052b6b2735273217321303210b375b573217321303210b3752173327021303210217370325371703132702130))).map Grid.toRows)
private def box27688_5_gram40_run0 : Option (Grid 12) := box27688_5_gram40_run0Rows.map Grid.ofRows
private theorem box27688_5_gram40_run0_eq : (box27688_5_gram39_left.bind (run row27688Orientation.signs 32 0x71a5753253713210a18752b67185a175b27321737532321052b6b2735273217321303210b375b573217321303210b3752173327021303210217370325371703132702130)) = box27688_5_gram40_run0 := by decide +kernel

private def box27688_5_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram40_run0.bind (run row27688Orientation.signs 2 0x71a57532))).map Grid.toRows)
private def box27688_5_gram40_run32 : Option (Grid 12) := box27688_5_gram40_run32Rows.map Grid.ofRows
private theorem box27688_5_gram40_run32_eq : (box27688_5_gram40_run0.bind (run row27688Orientation.signs 2 0x71a57532)) = box27688_5_gram40_run32 := by decide +kernel

private theorem box27688_5_gram40_run : box27688_5_gram39_left.bind (run row27688Orientation.signs 34 0x71a5753253713210a18752b67185a175b27321737532321052b6b2735273217321303210b375b573217321303210b3752173327021303210217370325371703132702130) = box27688_5_gram40_run32 :=
  run_from_eq row27688Orientation.signs 32 2 0x71a5753253713210a18752b67185a175b27321737532321052b6b2735273217321303210b375b573217321303210b3752173327021303210217370325371703132702130 box27688_5_gram40_run0_eq (box27688_5_gram40_run32_eq)

def box27688_5_gram40 : Tree 12 := .close 34 0x71a5753253713210a18752b67185a175b27321737532321052b6b2735273217321303210b375b573217321303210b3752173327021303210217370325371703132702130
private theorem box27688_5_gram40_checked : box27688_5_gram40.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram39_left = true :=
  Tree.checkToFrom_close_eq box27688_5_gram40_run (by decide +kernel)

private def box27688_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram39_right.bind (run row27688Orientation.signs 32 0x2175758371532153537273527532537132a0215021b7a38752b673857185b26575a3b5738573b273a2735273b173a0735371a0517031503132a0b3a9a3875387a187a08752b673857185b375b17575a3a973b5738573a2735371a05170518031703150313270b3a9a3875387a18773857185b375817575a3a97385735371705170315031a38753877385718575a385735371a38753877385718575a35371a387538773855371))).map Grid.toRows)
private def box27688_5_gram41_run0 : Option (Grid 12) := box27688_5_gram41_run0Rows.map Grid.ofRows
private theorem box27688_5_gram41_run0_eq : (box27688_5_gram39_right.bind (run row27688Orientation.signs 32 0x2175758371532153537273527532537132a0215021b7a38752b673857185b26575a3b5738573b273a2735273b173a0735371a0517031503132a0b3a9a3875387a187a08752b673857185b375b17575a3a973b5738573a2735371a05170518031703150313270b3a9a3875387a18773857185b375817575a3a97385735371705170315031a38753877385718575a385735371a38753877385718575a35371a387538773855371)) = box27688_5_gram41_run0 := by decide +kernel

private def box27688_5_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram41_run0.bind (run row27688Orientation.signs 32 0x2175758371532153537273527532537132a0215021b7a38752b673857185b26575a3b5738573b273a2735273b173a0735371a0517031503132a0b3a9a3875387a187a08752b673857185b375b17575a3a973b5738573a2735371a05170518031703150313270))).map Grid.toRows)
private def box27688_5_gram41_run32 : Option (Grid 12) := box27688_5_gram41_run32Rows.map Grid.ofRows
private theorem box27688_5_gram41_run32_eq : (box27688_5_gram41_run0.bind (run row27688Orientation.signs 32 0x2175758371532153537273527532537132a0215021b7a38752b673857185b26575a3b5738573b273a2735273b173a0735371a0517031503132a0b3a9a3875387a187a08752b673857185b375b17575a3a973b5738573a2735371a05170518031703150313270)) = box27688_5_gram41_run32 := by decide +kernel

private def box27688_5_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram41_run32.bind (run row27688Orientation.signs 19 0x2175758371532153537273527532537132a0215021b7a38752b673857185b26575a3b5738573))).map Grid.toRows)
private def box27688_5_gram41_run64 : Option (Grid 12) := box27688_5_gram41_run64Rows.map Grid.ofRows
private theorem box27688_5_gram41_run64_eq : (box27688_5_gram41_run32.bind (run row27688Orientation.signs 19 0x2175758371532153537273527532537132a0215021b7a38752b673857185b26575a3b5738573)) = box27688_5_gram41_run64 := by decide +kernel

private theorem box27688_5_gram41_run : box27688_5_gram39_right.bind (run row27688Orientation.signs 83 0x2175758371532153537273527532537132a0215021b7a38752b673857185b26575a3b5738573b273a2735273b173a0735371a0517031503132a0b3a9a3875387a187a08752b673857185b375b17575a3a973b5738573a2735371a05170518031703150313270b3a9a3875387a18773857185b375817575a3a97385735371705170315031a38753877385718575a385735371a38753877385718575a35371a387538773855371) = box27688_5_gram41_run64 :=
  run_from_eq row27688Orientation.signs 32 51 0x2175758371532153537273527532537132a0215021b7a38752b673857185b26575a3b5738573b273a2735273b173a0735371a0517031503132a0b3a9a3875387a187a08752b673857185b375b17575a3a973b5738573a2735371a05170518031703150313270b3a9a3875387a18773857185b375817575a3a97385735371705170315031a38753877385718575a385735371a38753877385718575a35371a387538773855371 box27688_5_gram41_run0_eq (run_from_eq row27688Orientation.signs 32 19 0x2175758371532153537273527532537132a0215021b7a38752b673857185b26575a3b5738573b273a2735273b173a0735371a0517031503132a0b3a9a3875387a187a08752b673857185b375b17575a3a973b5738573a2735371a05170518031703150313270 box27688_5_gram41_run32_eq (box27688_5_gram41_run64_eq))

def box27688_5_gram41 : Tree 12 := .close 83 0x2175758371532153537273527532537132a0215021b7a38752b673857185b26575a3b5738573b273a2735273b173a0735371a0517031503132a0b3a9a3875387a187a08752b673857185b375b17575a3a973b5738573a2735371a05170518031703150313270b3a9a3875387a18773857185b375817575a3a97385735371705170315031a38753877385718575a385735371a38753877385718575a35371a387538773855371
private theorem box27688_5_gram41_checked : box27688_5_gram41.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram39_right = true :=
  Tree.checkToFrom_close_eq box27688_5_gram41_run (by decide +kernel)

def box27688_5_gram39 : Tree 12 := .split 14 0x73858571537170517031327073857185508385717051718575817541 3 7 (43866306281293) box27688_5_gram40 box27688_5_gram41
private theorem box27688_5_gram39_checked : box27688_5_gram39.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box27688_5_gram39_run box27688_5_gram39_left_eq box27688_5_gram39_right_eq box27688_5_gram40_checked box27688_5_gram41_checked

def box27688_5_gram15 : Tree 12 := .split 0 0x0 1 7 (-65738790323292) box27688_5_gram16 box27688_5_gram39
private theorem box27688_5_gram15_checked : box27688_5_gram15.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box27688_5_gram15_run box27688_5_gram15_left_eq box27688_5_gram15_right_eq box27688_5_gram16_checked box27688_5_gram39_checked

private def box27688_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_5_gram14_right.bind (run row27688Orientation.signs 7 0x85737541713073a8a38775837083))).map Grid.toRows)
private def box27688_5_gram42_run0 : Option (Grid 12) := box27688_5_gram42_run0Rows.map Grid.ofRows
private theorem box27688_5_gram42_run0_eq : (box27688_5_gram14_right.bind (run row27688Orientation.signs 7 0x85737541713073a8a38775837083)) = box27688_5_gram42_run0 := by decide +kernel

private theorem box27688_5_gram42_run : box27688_5_gram14_right.bind (run row27688Orientation.signs 7 0x85737541713073a8a38775837083) = box27688_5_gram42_run0 :=
  box27688_5_gram42_run0_eq

def box27688_5_gram42 : Tree 12 := .close 7 0x85737541713073a8a38775837083
private theorem box27688_5_gram42_checked : box27688_5_gram42.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box27688_5_gram42_run (by decide +kernel)

def box27688_5_gram14 : Tree 12 := .split 1 0x7541 3 7 (96776882242099) box27688_5_gram15 box27688_5_gram42
private theorem box27688_5_gram14_checked : box27688_5_gram14.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27688_5_gram14_run box27688_5_gram14_left_eq box27688_5_gram14_right_eq box27688_5_gram15_checked box27688_5_gram42_checked

def box27688_5_gram0 : Tree 12 := .split 11 0x8051b276508376b28051508373a8438597b480545481 1 7 (-112494026408898) box27688_5_gram1 box27688_5_gram14
private theorem box27688_5_gram0_checked : box27688_5_gram0.checkToFrom row27688Orientation.signs (fun _ => false) box27688_5_start = true :=
  Tree.checkToFrom_split_eq box27688_5_gram0_run box27688_5_gram0_left_eq box27688_5_gram0_right_eq box27688_5_gram1_checked box27688_5_gram14_checked

def box27688_5 : CoherenceTree 12 := .box box27688_5_gram0

theorem box27688_5_checked : box27688_5.withAngles row27688Pattern row27688Orientation.signs row27688Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27688Pattern) (s := row27688Orientation.signs) (cuts := row27688Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27688_5_gram0)
    box27688_5_start_eq box27688_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
