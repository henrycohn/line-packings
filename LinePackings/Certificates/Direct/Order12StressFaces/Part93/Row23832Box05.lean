module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23832 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23832_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23832Pattern row23832Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box23832_5_start : Option (Grid 12) := box23832_5_startRows.map Grid.ofRows
private theorem box23832_5_start_eq : (some (angleStart row23832Pattern row23832Cuts (206373934487043, 206743370393976))) = box23832_5_start := by decide +kernel

private def box23832_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_5_start.bind (run row23832Orientation.signs 18 0xb2532153321021303210b0832153805150212130321021532130321085b3b09395832153))).map Grid.toRows)
private def box23832_5_gram0_run0 : Option (Grid 12) := box23832_5_gram0_run0Rows.map Grid.ofRows
private theorem box23832_5_gram0_run0_eq : (box23832_5_start.bind (run row23832Orientation.signs 18 0xb2532153321021303210b0832153805150212130321021532130321085b3b09395832153)) = box23832_5_gram0_run0 := by decide +kernel

private theorem box23832_5_gram0_run : box23832_5_start.bind (run row23832Orientation.signs 18 0xb2532153321021303210b0832153805150212130321021532130321085b3b09395832153) = box23832_5_gram0_run0 :=
  box23832_5_gram0_run0_eq

private def box23832_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_5_gram0_run0 0 0 1 11 (122586791915131) false).map Grid.toRows)
private def box23832_5_gram0_left : Option (Grid 12) := box23832_5_gram0_leftRows.map Grid.ofRows
private theorem box23832_5_gram0_left_eq : splitChild? row23832Orientation.signs box23832_5_gram0_run0 0 0 1 11 (122586791915131) false = box23832_5_gram0_left := by decide +kernel

private def box23832_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_5_gram0_run0 0 0 1 11 (122586791915131) true).map Grid.toRows)
private def box23832_5_gram0_right : Option (Grid 12) := box23832_5_gram0_rightRows.map Grid.ofRows
private theorem box23832_5_gram0_right_eq : splitChild? row23832Orientation.signs box23832_5_gram0_run0 0 0 1 11 (122586791915131) true = box23832_5_gram0_right := by decide +kernel

private def box23832_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_5_gram0_left.bind (run row23832Orientation.signs 14 0x10b3b083b152b03232b1b23180312130321021b581b3b13221303210))).map Grid.toRows)
private def box23832_5_gram1_run0 : Option (Grid 12) := box23832_5_gram1_run0Rows.map Grid.ofRows
private theorem box23832_5_gram1_run0_eq : (box23832_5_gram0_left.bind (run row23832Orientation.signs 14 0x10b3b083b152b03232b1b23180312130321021b581b3b13221303210)) = box23832_5_gram1_run0 := by decide +kernel

private theorem box23832_5_gram1_run : box23832_5_gram0_left.bind (run row23832Orientation.signs 14 0x10b3b083b152b03232b1b23180312130321021b581b3b13221303210) = box23832_5_gram1_run0 :=
  box23832_5_gram1_run0_eq

def box23832_5_gram1 : Tree 12 := .close 14 0x10b3b083b152b03232b1b23180312130321021b581b3b13221303210
private theorem box23832_5_gram1_checked : box23832_5_gram1.checkToFrom row23832Orientation.signs (fun _ => false) box23832_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box23832_5_gram1_run (by decide +kernel)

private theorem box23832_5_gram2_run : box23832_5_gram0_right.bind (run row23832Orientation.signs 0 0x0) = box23832_5_gram0_right :=
  run_from_zero row23832Orientation.signs 0 box23832_5_gram0_right

private def box23832_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_5_gram0_right 0 0 1 11 (145782293289649) false).map Grid.toRows)
private def box23832_5_gram2_left : Option (Grid 12) := box23832_5_gram2_leftRows.map Grid.ofRows
private theorem box23832_5_gram2_left_eq : splitChild? row23832Orientation.signs box23832_5_gram0_right 0 0 1 11 (145782293289649) false = box23832_5_gram2_left := by decide +kernel

private def box23832_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_5_gram0_right 0 0 1 11 (145782293289649) true).map Grid.toRows)
private def box23832_5_gram2_right : Option (Grid 12) := box23832_5_gram2_rightRows.map Grid.ofRows
private theorem box23832_5_gram2_right_eq : splitChild? row23832Orientation.signs box23832_5_gram0_right 0 0 1 11 (145782293289649) true = box23832_5_gram2_right := by decide +kernel

private def box23832_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_5_gram2_left.bind (run row23832Orientation.signs 32 0x73b860b2b73273b8b732b69073b860b2b732b690749073b860b2b73284914051502194b032b0b690213073b891b5b25360b2b732405132b0b69073b8b73221b573859083b25332b080b354b150b1b051))).map Grid.toRows)
private def box23832_5_gram3_run0 : Option (Grid 12) := box23832_5_gram3_run0Rows.map Grid.ofRows
private theorem box23832_5_gram3_run0_eq : (box23832_5_gram2_left.bind (run row23832Orientation.signs 32 0x73b860b2b73273b8b732b69073b860b2b732b690749073b860b2b73284914051502194b032b0b690213073b891b5b25360b2b732405132b0b69073b8b73221b573859083b25332b080b354b150b1b051)) = box23832_5_gram3_run0 := by decide +kernel

private def box23832_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_5_gram3_run0.bind (run row23832Orientation.signs 8 0x73b860b2b73273b8b732b69073b860b2))).map Grid.toRows)
private def box23832_5_gram3_run32 : Option (Grid 12) := box23832_5_gram3_run32Rows.map Grid.ofRows
private theorem box23832_5_gram3_run32_eq : (box23832_5_gram3_run0.bind (run row23832Orientation.signs 8 0x73b860b2b73273b8b732b69073b860b2)) = box23832_5_gram3_run32 := by decide +kernel

private theorem box23832_5_gram3_run : box23832_5_gram2_left.bind (run row23832Orientation.signs 40 0x73b860b2b73273b8b732b69073b860b2b732b690749073b860b2b73284914051502194b032b0b690213073b891b5b25360b2b732405132b0b69073b8b73221b573859083b25332b080b354b150b1b051) = box23832_5_gram3_run32 :=
  run_from_eq row23832Orientation.signs 32 8 0x73b860b2b73273b8b732b69073b860b2b732b690749073b860b2b73284914051502194b032b0b690213073b891b5b25360b2b732405132b0b69073b8b73221b573859083b25332b080b354b150b1b051 box23832_5_gram3_run0_eq (box23832_5_gram3_run32_eq)

private def box23832_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_5_gram3_run32 0 0 1 11 (134184542602390) false).map Grid.toRows)
private def box23832_5_gram3_left : Option (Grid 12) := box23832_5_gram3_leftRows.map Grid.ofRows
private theorem box23832_5_gram3_left_eq : splitChild? row23832Orientation.signs box23832_5_gram3_run32 0 0 1 11 (134184542602390) false = box23832_5_gram3_left := by decide +kernel

private def box23832_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_5_gram3_run32 0 0 1 11 (134184542602390) true).map Grid.toRows)
private def box23832_5_gram3_right : Option (Grid 12) := box23832_5_gram3_rightRows.map Grid.ofRows
private theorem box23832_5_gram3_right_eq : splitChild? row23832Orientation.signs box23832_5_gram3_run32 0 0 1 11 (134184542602390) true = box23832_5_gram3_right := by decide +kernel

private def box23832_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_5_gram3_left.bind (run row23832Orientation.signs 32 0x8076867576a460a465947094a0646592a07270426042753242b16490924097b876b873b864a7428774a6a27676a492b382b360b2b732b690749064902130321097b876b873b864a774a621b576a47094b25360b2b732849194b0b690749064902130321085b953b976b873b891b521b57385709495b384b39083b25360b2b7324351425140519541534194b0b6902130321073b821b580b360b2b73254b143b150b1b051b690))).map Grid.toRows)
private def box23832_5_gram4_run0 : Option (Grid 12) := box23832_5_gram4_run0Rows.map Grid.ofRows
private theorem box23832_5_gram4_run0_eq : (box23832_5_gram3_left.bind (run row23832Orientation.signs 32 0x8076867576a460a465947094a0646592a07270426042753242b16490924097b876b873b864a7428774a6a27676a492b382b360b2b732b690749064902130321097b876b873b864a774a621b576a47094b25360b2b732849194b0b690749064902130321085b953b976b873b891b521b57385709495b384b39083b25360b2b7324351425140519541534194b0b6902130321073b821b580b360b2b73254b143b150b1b051b690)) = box23832_5_gram4_run0 := by decide +kernel

private def box23832_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_5_gram4_run0.bind (run row23832Orientation.signs 32 0x8076867576a460a465947094a0646592a07270426042753242b16490924097b876b873b864a7428774a6a27676a492b382b360b2b732b690749064902130321097b876b873b864a774a621b576a47094b25360b2b732849194b0b690749064902130321085b9))).map Grid.toRows)
private def box23832_5_gram4_run32 : Option (Grid 12) := box23832_5_gram4_run32Rows.map Grid.ofRows
private theorem box23832_5_gram4_run32_eq : (box23832_5_gram4_run0.bind (run row23832Orientation.signs 32 0x8076867576a460a465947094a0646592a07270426042753242b16490924097b876b873b864a7428774a6a27676a492b382b360b2b732b690749064902130321097b876b873b864a774a621b576a47094b25360b2b732849194b0b690749064902130321085b9)) = box23832_5_gram4_run32 := by decide +kernel

private def box23832_5_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_5_gram4_run32.bind (run row23832Orientation.signs 19 0x8076867576a460a465947094a0646592a07270426042753242b16490924097b876b873b864a7))).map Grid.toRows)
private def box23832_5_gram4_run64 : Option (Grid 12) := box23832_5_gram4_run64Rows.map Grid.ofRows
private theorem box23832_5_gram4_run64_eq : (box23832_5_gram4_run32.bind (run row23832Orientation.signs 19 0x8076867576a460a465947094a0646592a07270426042753242b16490924097b876b873b864a7)) = box23832_5_gram4_run64 := by decide +kernel

private theorem box23832_5_gram4_run : box23832_5_gram3_left.bind (run row23832Orientation.signs 83 0x8076867576a460a465947094a0646592a07270426042753242b16490924097b876b873b864a7428774a6a27676a492b382b360b2b732b690749064902130321097b876b873b864a774a621b576a47094b25360b2b732849194b0b690749064902130321085b953b976b873b891b521b57385709495b384b39083b25360b2b7324351425140519541534194b0b6902130321073b821b580b360b2b73254b143b150b1b051b690) = box23832_5_gram4_run64 :=
  run_from_eq row23832Orientation.signs 32 51 0x8076867576a460a465947094a0646592a07270426042753242b16490924097b876b873b864a7428774a6a27676a492b382b360b2b732b690749064902130321097b876b873b864a774a621b576a47094b25360b2b732849194b0b690749064902130321085b953b976b873b891b521b57385709495b384b39083b25360b2b7324351425140519541534194b0b6902130321073b821b580b360b2b73254b143b150b1b051b690 box23832_5_gram4_run0_eq (run_from_eq row23832Orientation.signs 32 19 0x8076867576a460a465947094a0646592a07270426042753242b16490924097b876b873b864a7428774a6a27676a492b382b360b2b732b690749064902130321097b876b873b864a774a621b576a47094b25360b2b732849194b0b690749064902130321085b9 box23832_5_gram4_run32_eq (box23832_5_gram4_run64_eq))

def box23832_5_gram4 : Tree 12 := .close 83 0x8076867576a460a465947094a0646592a07270426042753242b16490924097b876b873b864a7428774a6a27676a492b382b360b2b732b690749064902130321097b876b873b864a774a621b576a47094b25360b2b732849194b0b690749064902130321085b953b976b873b891b521b57385709495b384b39083b25360b2b7324351425140519541534194b0b6902130321073b821b580b360b2b73254b143b150b1b051b690
private theorem box23832_5_gram4_checked : box23832_5_gram4.checkToFrom row23832Orientation.signs (fun _ => false) box23832_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box23832_5_gram4_run (by decide +kernel)

private def box23832_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_5_gram3_right.bind (run row23832Orientation.signs 25 0x428774a676a484b382b37453425375324351534164b032b0b69076906490709490b37453b25360b254b153b143b1b051b031))).map Grid.toRows)
private def box23832_5_gram5_run0 : Option (Grid 12) := box23832_5_gram5_run0Rows.map Grid.ofRows
private theorem box23832_5_gram5_run0_eq : (box23832_5_gram3_right.bind (run row23832Orientation.signs 25 0x428774a676a484b382b37453425375324351534164b032b0b69076906490709490b37453b25360b254b153b143b1b051b031)) = box23832_5_gram5_run0 := by decide +kernel

private theorem box23832_5_gram5_run : box23832_5_gram3_right.bind (run row23832Orientation.signs 25 0x428774a676a484b382b37453425375324351534164b032b0b69076906490709490b37453b25360b254b153b143b1b051b031) = box23832_5_gram5_run0 :=
  box23832_5_gram5_run0_eq

def box23832_5_gram5 : Tree 12 := .close 25 0x428774a676a484b382b37453425375324351534164b032b0b69076906490709490b37453b25360b254b153b143b1b051b031
private theorem box23832_5_gram5_checked : box23832_5_gram5.checkToFrom row23832Orientation.signs (fun _ => false) box23832_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box23832_5_gram5_run (by decide +kernel)

def box23832_5_gram3 : Tree 12 := .split 40 0x73b860b2b73273b8b732b69073b860b2b732b690749073b860b2b73284914051502194b032b0b690213073b891b5b25360b2b732405132b0b69073b8b73221b573859083b25332b080b354b150b1b051 1 11 (134184542602390) box23832_5_gram4 box23832_5_gram5
private theorem box23832_5_gram3_checked : box23832_5_gram3.checkToFrom row23832Orientation.signs (fun _ => false) box23832_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box23832_5_gram3_run box23832_5_gram3_left_eq box23832_5_gram3_right_eq box23832_5_gram4_checked box23832_5_gram5_checked

private def box23832_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_5_gram2_right.bind (run row23832Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23832_5_gram6_run0 : Option (Grid 12) := box23832_5_gram6_run0Rows.map Grid.ofRows
private theorem box23832_5_gram6_run0_eq : (box23832_5_gram2_right.bind (run row23832Orientation.signs 1 0xb031)) = box23832_5_gram6_run0 := by decide +kernel

private theorem box23832_5_gram6_run : box23832_5_gram2_right.bind (run row23832Orientation.signs 1 0xb031) = box23832_5_gram6_run0 :=
  box23832_5_gram6_run0_eq

def box23832_5_gram6 : Tree 12 := .close 1 0xb031
private theorem box23832_5_gram6_checked : box23832_5_gram6.checkToFrom row23832Orientation.signs (fun _ => false) box23832_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box23832_5_gram6_run (by decide +kernel)

def box23832_5_gram2 : Tree 12 := .split 0 0x0 1 11 (145782293289649) box23832_5_gram3 box23832_5_gram6
private theorem box23832_5_gram2_checked : box23832_5_gram2.checkToFrom row23832Orientation.signs (fun _ => false) box23832_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box23832_5_gram2_run box23832_5_gram2_left_eq box23832_5_gram2_right_eq box23832_5_gram3_checked box23832_5_gram6_checked

def box23832_5_gram0 : Tree 12 := .split 18 0xb2532153321021303210b0832153805150212130321021532130321085b3b09395832153 1 11 (122586791915131) box23832_5_gram1 box23832_5_gram2
private theorem box23832_5_gram0_checked : box23832_5_gram0.checkToFrom row23832Orientation.signs (fun _ => false) box23832_5_start = true :=
  Tree.checkToFrom_split_eq box23832_5_gram0_run box23832_5_gram0_left_eq box23832_5_gram0_right_eq box23832_5_gram1_checked box23832_5_gram2_checked

def box23832_5 : CoherenceTree 12 := .box box23832_5_gram0

theorem box23832_5_checked : box23832_5.withAngles row23832Pattern row23832Orientation.signs row23832Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23832Pattern) (s := row23832Orientation.signs) (cuts := row23832Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box23832_5_gram0)
    box23832_5_start_eq box23832_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
