module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27923 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27923_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27923Pattern row27923Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27923_0_start : Option (Grid 12) := box27923_0_startRows.map Grid.ofRows
private theorem box27923_0_start_eq : (some (angleStart row27923Pattern row27923Cuts (203787883138514, 204157319045446))) = box27923_0_start := by decide +kernel

private def box27923_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_start.bind (run row27923Orientation.signs 4 0xb052321050212150))).map Grid.toRows)
private def box27923_0_gram0_run0 : Option (Grid 12) := box27923_0_gram0_run0Rows.map Grid.ofRows
private theorem box27923_0_gram0_run0_eq : (box27923_0_start.bind (run row27923Orientation.signs 4 0xb052321050212150)) = box27923_0_gram0_run0 := by decide +kernel

private theorem box27923_0_gram0_run : box27923_0_start.bind (run row27923Orientation.signs 4 0xb052321050212150) = box27923_0_gram0_run0 :=
  box27923_0_gram0_run0_eq

private def box27923_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram0_run0 0 0 1 7 (-108883598559678) false).map Grid.toRows)
private def box27923_0_gram0_left : Option (Grid 12) := box27923_0_gram0_leftRows.map Grid.ofRows
private theorem box27923_0_gram0_left_eq : splitChild? row27923Orientation.signs box27923_0_gram0_run0 0 0 1 7 (-108883598559678) false = box27923_0_gram0_left := by decide +kernel

private def box27923_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram0_run0 0 0 1 7 (-108883598559678) true).map Grid.toRows)
private def box27923_0_gram0_right : Option (Grid 12) := box27923_0_gram0_rightRows.map Grid.ofRows
private theorem box27923_0_gram0_right_eq : splitChild? row27923Orientation.signs box27923_0_gram0_run0 0 0 1 7 (-108883598559678) true = box27923_0_gram0_right := by decide +kernel

private theorem box27923_0_gram1_run : box27923_0_gram0_left.bind (run row27923Orientation.signs 0 0x0) = box27923_0_gram0_left :=
  run_from_zero row27923Orientation.signs 0 box27923_0_gram0_left

private def box27923_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram0_left 0 0 3 7 (84656324290586) false).map Grid.toRows)
private def box27923_0_gram1_left : Option (Grid 12) := box27923_0_gram1_leftRows.map Grid.ofRows
private theorem box27923_0_gram1_left_eq : splitChild? row27923Orientation.signs box27923_0_gram0_left 0 0 3 7 (84656324290586) false = box27923_0_gram1_left := by decide +kernel

private def box27923_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram0_left 0 0 3 7 (84656324290586) true).map Grid.toRows)
private def box27923_0_gram1_right : Option (Grid 12) := box27923_0_gram1_rightRows.map Grid.ofRows
private theorem box27923_0_gram1_right_eq : splitChild? row27923Orientation.signs box27923_0_gram0_left 0 0 3 7 (84656324290586) true = box27923_0_gram1_right := by decide +kernel

private def box27923_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram1_left.bind (run row27923Orientation.signs 17 0x10b3b152b051b231b03150213210b398b1757193b78373b821b5b175b783b973b753))).map Grid.toRows)
private def box27923_0_gram2_run0 : Option (Grid 12) := box27923_0_gram2_run0Rows.map Grid.ofRows
private theorem box27923_0_gram2_run0_eq : (box27923_0_gram1_left.bind (run row27923Orientation.signs 17 0x10b3b152b051b231b03150213210b398b1757193b78373b821b5b175b783b973b753)) = box27923_0_gram2_run0 := by decide +kernel

private theorem box27923_0_gram2_run : box27923_0_gram1_left.bind (run row27923Orientation.signs 17 0x10b3b152b051b231b03150213210b398b1757193b78373b821b5b175b783b973b753) = box27923_0_gram2_run0 :=
  box27923_0_gram2_run0_eq

def box27923_0_gram2 : Tree 12 := .close 17 0x10b3b152b051b231b03150213210b398b1757193b78373b821b5b175b783b973b753
private theorem box27923_0_gram2_checked : box27923_0_gram2.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27923_0_gram2_run (by decide +kernel)

private def box27923_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram1_right.bind (run row27923Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27923_0_gram3_run0 : Option (Grid 12) := box27923_0_gram3_run0Rows.map Grid.ofRows
private theorem box27923_0_gram3_run0_eq : (box27923_0_gram1_right.bind (run row27923Orientation.signs 2 0x31203271)) = box27923_0_gram3_run0 := by decide +kernel

private theorem box27923_0_gram3_run : box27923_0_gram1_right.bind (run row27923Orientation.signs 2 0x31203271) = box27923_0_gram3_run0 :=
  box27923_0_gram3_run0_eq

def box27923_0_gram3 : Tree 12 := .close 2 0x31203271
private theorem box27923_0_gram3_checked : box27923_0_gram3.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27923_0_gram3_run (by decide +kernel)

def box27923_0_gram1 : Tree 12 := .split 0 0x0 3 7 (84656324290586) box27923_0_gram2 box27923_0_gram3
private theorem box27923_0_gram1_checked : box27923_0_gram1.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27923_0_gram1_run box27923_0_gram1_left_eq box27923_0_gram1_right_eq box27923_0_gram2_checked box27923_0_gram3_checked

private theorem box27923_0_gram4_run : box27923_0_gram0_right.bind (run row27923Orientation.signs 0 0x0) = box27923_0_gram0_right :=
  run_from_zero row27923Orientation.signs 0 box27923_0_gram0_right

private def box27923_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram0_right 0 0 3 7 (111320701832466) false).map Grid.toRows)
private def box27923_0_gram4_left : Option (Grid 12) := box27923_0_gram4_leftRows.map Grid.ofRows
private theorem box27923_0_gram4_left_eq : splitChild? row27923Orientation.signs box27923_0_gram0_right 0 0 3 7 (111320701832466) false = box27923_0_gram4_left := by decide +kernel

private def box27923_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram0_right 0 0 3 7 (111320701832466) true).map Grid.toRows)
private def box27923_0_gram4_right : Option (Grid 12) := box27923_0_gram4_rightRows.map Grid.ofRows
private theorem box27923_0_gram4_right_eq : splitChild? row27923Orientation.signs box27923_0_gram0_right 0 0 3 7 (111320701832466) true = box27923_0_gram4_right := by decide +kernel

private def box27923_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram4_left.bind (run row27923Orientation.signs 3 0x73b8b783b753))).map Grid.toRows)
private def box27923_0_gram5_run0 : Option (Grid 12) := box27923_0_gram5_run0Rows.map Grid.ofRows
private theorem box27923_0_gram5_run0_eq : (box27923_0_gram4_left.bind (run row27923Orientation.signs 3 0x73b8b783b753)) = box27923_0_gram5_run0 := by decide +kernel

private theorem box27923_0_gram5_run : box27923_0_gram4_left.bind (run row27923Orientation.signs 3 0x73b8b783b753) = box27923_0_gram5_run0 :=
  box27923_0_gram5_run0_eq

private def box27923_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram5_run0 0 0 1 7 (-61246738316794) false).map Grid.toRows)
private def box27923_0_gram5_left : Option (Grid 12) := box27923_0_gram5_leftRows.map Grid.ofRows
private theorem box27923_0_gram5_left_eq : splitChild? row27923Orientation.signs box27923_0_gram5_run0 0 0 1 7 (-61246738316794) false = box27923_0_gram5_left := by decide +kernel

private def box27923_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram5_run0 0 0 1 7 (-61246738316794) true).map Grid.toRows)
private def box27923_0_gram5_right : Option (Grid 12) := box27923_0_gram5_rightRows.map Grid.ofRows
private theorem box27923_0_gram5_right_eq : splitChild? row27923Orientation.signs box27923_0_gram5_run0 0 0 1 7 (-61246738316794) true = box27923_0_gram5_right := by decide +kernel

private def box27923_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram5_left.bind (run row27923Orientation.signs 3 0x854154718271))).map Grid.toRows)
private def box27923_0_gram6_run0 : Option (Grid 12) := box27923_0_gram6_run0Rows.map Grid.ofRows
private theorem box27923_0_gram6_run0_eq : (box27923_0_gram5_left.bind (run row27923Orientation.signs 3 0x854154718271)) = box27923_0_gram6_run0 := by decide +kernel

private theorem box27923_0_gram6_run : box27923_0_gram5_left.bind (run row27923Orientation.signs 3 0x854154718271) = box27923_0_gram6_run0 :=
  box27923_0_gram6_run0_eq

private def box27923_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram6_run0 0 0 3 7 (77431070250671) false).map Grid.toRows)
private def box27923_0_gram6_left : Option (Grid 12) := box27923_0_gram6_leftRows.map Grid.ofRows
private theorem box27923_0_gram6_left_eq : splitChild? row27923Orientation.signs box27923_0_gram6_run0 0 0 3 7 (77431070250671) false = box27923_0_gram6_left := by decide +kernel

private def box27923_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram6_run0 0 0 3 7 (77431070250671) true).map Grid.toRows)
private def box27923_0_gram6_right : Option (Grid 12) := box27923_0_gram6_rightRows.map Grid.ofRows
private theorem box27923_0_gram6_right_eq : splitChild? row27923Orientation.signs box27923_0_gram6_run0 0 0 3 7 (77431070250671) true = box27923_0_gram6_right := by decide +kernel

private def box27923_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram6_left.bind (run row27923Orientation.signs 12 0xb051b031503153b7b09773b5b175b7839783b173b7537031))).map Grid.toRows)
private def box27923_0_gram7_run0 : Option (Grid 12) := box27923_0_gram7_run0Rows.map Grid.ofRows
private theorem box27923_0_gram7_run0_eq : (box27923_0_gram6_left.bind (run row27923Orientation.signs 12 0xb051b031503153b7b09773b5b175b7839783b173b7537031)) = box27923_0_gram7_run0 := by decide +kernel

private theorem box27923_0_gram7_run : box27923_0_gram6_left.bind (run row27923Orientation.signs 12 0xb051b031503153b7b09773b5b175b7839783b173b7537031) = box27923_0_gram7_run0 :=
  box27923_0_gram7_run0_eq

def box27923_0_gram7 : Tree 12 := .close 12 0xb051b031503153b7b09773b5b175b7839783b173b7537031
private theorem box27923_0_gram7_checked : box27923_0_gram7.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box27923_0_gram7_run (by decide +kernel)

private def box27923_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram6_right.bind (run row27923Orientation.signs 3 0x9283b9738273))).map Grid.toRows)
private def box27923_0_gram8_run0 : Option (Grid 12) := box27923_0_gram8_run0Rows.map Grid.ofRows
private theorem box27923_0_gram8_run0_eq : (box27923_0_gram6_right.bind (run row27923Orientation.signs 3 0x9283b9738273)) = box27923_0_gram8_run0 := by decide +kernel

private theorem box27923_0_gram8_run : box27923_0_gram6_right.bind (run row27923Orientation.signs 3 0x9283b9738273) = box27923_0_gram8_run0 :=
  box27923_0_gram8_run0_eq

private def box27923_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram8_run0 0 0 1 7 (-85065168438236) false).map Grid.toRows)
private def box27923_0_gram8_left : Option (Grid 12) := box27923_0_gram8_leftRows.map Grid.ofRows
private theorem box27923_0_gram8_left_eq : splitChild? row27923Orientation.signs box27923_0_gram8_run0 0 0 1 7 (-85065168438236) false = box27923_0_gram8_left := by decide +kernel

private def box27923_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram8_run0 0 0 1 7 (-85065168438236) true).map Grid.toRows)
private def box27923_0_gram8_right : Option (Grid 12) := box27923_0_gram8_rightRows.map Grid.ofRows
private theorem box27923_0_gram8_right_eq : splitChild? row27923Orientation.signs box27923_0_gram8_run0 0 0 1 7 (-85065168438236) true = box27923_0_gram8_right := by decide +kernel

private def box27923_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram8_left.bind (run row27923Orientation.signs 8 0x53212130321021303210213095b83271))).map Grid.toRows)
private def box27923_0_gram9_run0 : Option (Grid 12) := box27923_0_gram9_run0Rows.map Grid.ofRows
private theorem box27923_0_gram9_run0_eq : (box27923_0_gram8_left.bind (run row27923Orientation.signs 8 0x53212130321021303210213095b83271)) = box27923_0_gram9_run0 := by decide +kernel

private theorem box27923_0_gram9_run : box27923_0_gram8_left.bind (run row27923Orientation.signs 8 0x53212130321021303210213095b83271) = box27923_0_gram9_run0 :=
  box27923_0_gram9_run0_eq

private def box27923_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram9_run0 0 0 3 7 (94375886041568) false).map Grid.toRows)
private def box27923_0_gram9_left : Option (Grid 12) := box27923_0_gram9_leftRows.map Grid.ofRows
private theorem box27923_0_gram9_left_eq : splitChild? row27923Orientation.signs box27923_0_gram9_run0 0 0 3 7 (94375886041568) false = box27923_0_gram9_left := by decide +kernel

private def box27923_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram9_run0 0 0 3 7 (94375886041568) true).map Grid.toRows)
private def box27923_0_gram9_right : Option (Grid 12) := box27923_0_gram9_rightRows.map Grid.ofRows
private theorem box27923_0_gram9_right_eq : splitChild? row27923Orientation.signs box27923_0_gram9_run0 0 0 3 7 (94375886041568) true = box27923_0_gram9_right := by decide +kernel

private def box27923_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram9_left.bind (run row27923Orientation.signs 32 0x3120329792b6b9739650609565b39073b75365b260b26352703232b1b2315321213063203210b39895b7b175b783b9739573b273b75360b2b152605232b1b231532121303210b398b175b783b973b273b753b15232b150b1b051b2315321502121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b15232b1b231b398b175b783b973b273b398b783b973b398b7839783b973b073b7537031))).map Grid.toRows)
private def box27923_0_gram10_run0 : Option (Grid 12) := box27923_0_gram10_run0Rows.map Grid.ofRows
private theorem box27923_0_gram10_run0_eq : (box27923_0_gram9_left.bind (run row27923Orientation.signs 32 0x3120329792b6b9739650609565b39073b75365b260b26352703232b1b2315321213063203210b39895b7b175b783b9739573b273b75360b2b152605232b1b231532121303210b398b175b783b973b273b753b15232b150b1b051b2315321502121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b15232b1b231b398b175b783b973b273b398b783b973b398b7839783b973b073b7537031)) = box27923_0_gram10_run0 := by decide +kernel

private def box27923_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram10_run0.bind (run row27923Orientation.signs 32 0x3120329792b6b9739650609565b39073b75365b260b26352703232b1b2315321213063203210b39895b7b175b783b9739573b273b75360b2b152605232b1b231532121303210b398b175b783b973b273b753b15232b150b1b051b2315321502121303210b398b175b783))).map Grid.toRows)
private def box27923_0_gram10_run32 : Option (Grid 12) := box27923_0_gram10_run32Rows.map Grid.ofRows
private theorem box27923_0_gram10_run32_eq : (box27923_0_gram10_run0.bind (run row27923Orientation.signs 32 0x3120329792b6b9739650609565b39073b75365b260b26352703232b1b2315321213063203210b39895b7b175b783b9739573b273b75360b2b152605232b1b231532121303210b398b175b783b973b273b753b15232b150b1b051b2315321502121303210b398b175b783)) = box27923_0_gram10_run32 := by decide +kernel

private def box27923_0_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram10_run32.bind (run row27923Orientation.signs 21 0x3120329792b6b9739650609565b39073b75365b260b26352703232b1b2315321213063203210b39895b7))).map Grid.toRows)
private def box27923_0_gram10_run64 : Option (Grid 12) := box27923_0_gram10_run64Rows.map Grid.ofRows
private theorem box27923_0_gram10_run64_eq : (box27923_0_gram10_run32.bind (run row27923Orientation.signs 21 0x3120329792b6b9739650609565b39073b75365b260b26352703232b1b2315321213063203210b39895b7)) = box27923_0_gram10_run64 := by decide +kernel

private theorem box27923_0_gram10_run : box27923_0_gram9_left.bind (run row27923Orientation.signs 85 0x3120329792b6b9739650609565b39073b75365b260b26352703232b1b2315321213063203210b39895b7b175b783b9739573b273b75360b2b152605232b1b231532121303210b398b175b783b973b273b753b15232b150b1b051b2315321502121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b15232b1b231b398b175b783b973b273b398b783b973b398b7839783b973b073b7537031) = box27923_0_gram10_run64 :=
  run_from_eq row27923Orientation.signs 32 53 0x3120329792b6b9739650609565b39073b75365b260b26352703232b1b2315321213063203210b39895b7b175b783b9739573b273b75360b2b152605232b1b231532121303210b398b175b783b973b273b753b15232b150b1b051b2315321502121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b15232b1b231b398b175b783b973b273b398b783b973b398b7839783b973b073b7537031 box27923_0_gram10_run0_eq (run_from_eq row27923Orientation.signs 32 21 0x3120329792b6b9739650609565b39073b75365b260b26352703232b1b2315321213063203210b39895b7b175b783b9739573b273b75360b2b152605232b1b231532121303210b398b175b783b973b273b753b15232b150b1b051b2315321502121303210b398b175b783 box27923_0_gram10_run32_eq (box27923_0_gram10_run64_eq))

def box27923_0_gram10 : Tree 12 := .close 85 0x3120329792b6b9739650609565b39073b75365b260b26352703232b1b2315321213063203210b39895b7b175b783b9739573b273b75360b2b152605232b1b231532121303210b398b175b783b973b273b753b15232b150b1b051b2315321502121303210b398b175b783b973b273b753b15232b1b231532121303210b398b175b783b973b273b15232b1b231b398b175b783b973b273b398b783b973b398b7839783b973b073b7537031
private theorem box27923_0_gram10_checked : box27923_0_gram10.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box27923_0_gram10_run (by decide +kernel)

private def box27923_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram9_right.bind (run row27923Orientation.signs 32 0x926565b392839573827396526352965065b3907365b26352532163203210b253605270325271532121303210b3985097b97395739273b75353212130978332717031))).map Grid.toRows)
private def box27923_0_gram11_run0 : Option (Grid 12) := box27923_0_gram11_run0Rows.map Grid.ofRows
private theorem box27923_0_gram11_run0_eq : (box27923_0_gram9_right.bind (run row27923Orientation.signs 32 0x926565b392839573827396526352965065b3907365b26352532163203210b253605270325271532121303210b3985097b97395739273b75353212130978332717031)) = box27923_0_gram11_run0 := by decide +kernel

private def box27923_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram11_run0.bind (run row27923Orientation.signs 1 0x9265))).map Grid.toRows)
private def box27923_0_gram11_run32 : Option (Grid 12) := box27923_0_gram11_run32Rows.map Grid.ofRows
private theorem box27923_0_gram11_run32_eq : (box27923_0_gram11_run0.bind (run row27923Orientation.signs 1 0x9265)) = box27923_0_gram11_run32 := by decide +kernel

private theorem box27923_0_gram11_run : box27923_0_gram9_right.bind (run row27923Orientation.signs 33 0x926565b392839573827396526352965065b3907365b26352532163203210b253605270325271532121303210b3985097b97395739273b75353212130978332717031) = box27923_0_gram11_run32 :=
  run_from_eq row27923Orientation.signs 32 1 0x926565b392839573827396526352965065b3907365b26352532163203210b253605270325271532121303210b3985097b97395739273b75353212130978332717031 box27923_0_gram11_run0_eq (box27923_0_gram11_run32_eq)

def box27923_0_gram11 : Tree 12 := .close 33 0x926565b392839573827396526352965065b3907365b26352532163203210b253605270325271532121303210b3985097b97395739273b75353212130978332717031
private theorem box27923_0_gram11_checked : box27923_0_gram11.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box27923_0_gram11_run (by decide +kernel)

def box27923_0_gram9 : Tree 12 := .split 8 0x53212130321021303210213095b83271 3 7 (94375886041568) box27923_0_gram10 box27923_0_gram11
private theorem box27923_0_gram9_checked : box27923_0_gram9.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box27923_0_gram9_run box27923_0_gram9_left_eq box27923_0_gram9_right_eq box27923_0_gram10_checked box27923_0_gram11_checked

private def box27923_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram8_right.bind (run row27923Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27923_0_gram12_run0 : Option (Grid 12) := box27923_0_gram12_run0Rows.map Grid.ofRows
private theorem box27923_0_gram12_run0_eq : (box27923_0_gram8_right.bind (run row27923Orientation.signs 1 0x5471)) = box27923_0_gram12_run0 := by decide +kernel

private theorem box27923_0_gram12_run : box27923_0_gram8_right.bind (run row27923Orientation.signs 1 0x5471) = box27923_0_gram12_run0 :=
  box27923_0_gram12_run0_eq

private def box27923_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram12_run0 0 0 3 7 (94375886041568) false).map Grid.toRows)
private def box27923_0_gram12_left : Option (Grid 12) := box27923_0_gram12_leftRows.map Grid.ofRows
private theorem box27923_0_gram12_left_eq : splitChild? row27923Orientation.signs box27923_0_gram12_run0 0 0 3 7 (94375886041568) false = box27923_0_gram12_left := by decide +kernel

private def box27923_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram12_run0 0 0 3 7 (94375886041568) true).map Grid.toRows)
private def box27923_0_gram12_right : Option (Grid 12) := box27923_0_gram12_rightRows.map Grid.ofRows
private theorem box27923_0_gram12_right_eq : splitChild? row27923Orientation.signs box27923_0_gram12_run0 0 0 3 7 (94375886041568) true = box27923_0_gram12_right := by decide +kernel

private def box27923_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram12_left.bind (run row27923Orientation.signs 32 0xa2b6a295ba84a574a253ba43a891a791a391b48192b6b475a574a1748193b7839573b2739273b173a79143719271321096b873b895b791b7a897b387b175a174b783b973b173b753a79153412180b39891b7b175a194b783b9738273957194714371327094b8b19891b7b387b4754375b175b7839783b973917381738073b75353717031))).map Grid.toRows)
private def box27923_0_gram13_run0 : Option (Grid 12) := box27923_0_gram13_run0Rows.map Grid.ofRows
private theorem box27923_0_gram13_run0_eq : (box27923_0_gram12_left.bind (run row27923Orientation.signs 32 0xa2b6a295ba84a574a253ba43a891a791a391b48192b6b475a574a1748193b7839573b2739273b173a79143719271321096b873b895b791b7a897b387b175a174b783b973b173b753a79153412180b39891b7b175a194b783b9738273957194714371327094b8b19891b7b387b4754375b175b7839783b973917381738073b75353717031)) = box27923_0_gram13_run0 := by decide +kernel

private def box27923_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram13_run0.bind (run row27923Orientation.signs 32 0xa2b6a295ba84a574a253ba43a891a791a391b48192b6b475a574a1748193b7839573b2739273b173a79143719271321096b873b895b791b7a897b387b175a174b783b973))).map Grid.toRows)
private def box27923_0_gram13_run32 : Option (Grid 12) := box27923_0_gram13_run32Rows.map Grid.ofRows
private theorem box27923_0_gram13_run32_eq : (box27923_0_gram13_run0.bind (run row27923Orientation.signs 32 0xa2b6a295ba84a574a253ba43a891a791a391b48192b6b475a574a1748193b7839573b2739273b173a79143719271321096b873b895b791b7a897b387b175a174b783b973)) = box27923_0_gram13_run32 := by decide +kernel

private def box27923_0_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram13_run32.bind (run row27923Orientation.signs 2 0xa2b6a295))).map Grid.toRows)
private def box27923_0_gram13_run64 : Option (Grid 12) := box27923_0_gram13_run64Rows.map Grid.ofRows
private theorem box27923_0_gram13_run64_eq : (box27923_0_gram13_run32.bind (run row27923Orientation.signs 2 0xa2b6a295)) = box27923_0_gram13_run64 := by decide +kernel

private theorem box27923_0_gram13_run : box27923_0_gram12_left.bind (run row27923Orientation.signs 66 0xa2b6a295ba84a574a253ba43a891a791a391b48192b6b475a574a1748193b7839573b2739273b173a79143719271321096b873b895b791b7a897b387b175a174b783b973b173b753a79153412180b39891b7b175a194b783b9738273957194714371327094b8b19891b7b387b4754375b175b7839783b973917381738073b75353717031) = box27923_0_gram13_run64 :=
  run_from_eq row27923Orientation.signs 32 34 0xa2b6a295ba84a574a253ba43a891a791a391b48192b6b475a574a1748193b7839573b2739273b173a79143719271321096b873b895b791b7a897b387b175a174b783b973b173b753a79153412180b39891b7b175a194b783b9738273957194714371327094b8b19891b7b387b4754375b175b7839783b973917381738073b75353717031 box27923_0_gram13_run0_eq (run_from_eq row27923Orientation.signs 32 2 0xa2b6a295ba84a574a253ba43a891a791a391b48192b6b475a574a1748193b7839573b2739273b173a79143719271321096b873b895b791b7a897b387b175a174b783b973 box27923_0_gram13_run32_eq (box27923_0_gram13_run64_eq))

def box27923_0_gram13 : Tree 12 := .close 66 0xa2b6a295ba84a574a253ba43a891a791a391b48192b6b475a574a1748193b7839573b2739273b173a79143719271321096b873b895b791b7a897b387b175a174b783b973b173b753a79153412180b39891b7b175a194b783b9738273957194714371327094b8b19891b7b387b4754375b175b7839783b973917381738073b75353717031
private theorem box27923_0_gram13_checked : box27923_0_gram13.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box27923_0_gram13_run (by decide +kernel)

private def box27923_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram12_right.bind (run row27923Orientation.signs 16 0x21808273428121303210b39821809783b973827381738073b753537132717031))).map Grid.toRows)
private def box27923_0_gram14_run0 : Option (Grid 12) := box27923_0_gram14_run0Rows.map Grid.ofRows
private theorem box27923_0_gram14_run0_eq : (box27923_0_gram12_right.bind (run row27923Orientation.signs 16 0x21808273428121303210b39821809783b973827381738073b753537132717031)) = box27923_0_gram14_run0 := by decide +kernel

private theorem box27923_0_gram14_run : box27923_0_gram12_right.bind (run row27923Orientation.signs 16 0x21808273428121303210b39821809783b973827381738073b753537132717031) = box27923_0_gram14_run0 :=
  box27923_0_gram14_run0_eq

private def box27923_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram14_run0 0 0 1 7 (-73155953377515) false).map Grid.toRows)
private def box27923_0_gram14_left : Option (Grid 12) := box27923_0_gram14_leftRows.map Grid.ofRows
private theorem box27923_0_gram14_left_eq : splitChild? row27923Orientation.signs box27923_0_gram14_run0 0 0 1 7 (-73155953377515) false = box27923_0_gram14_left := by decide +kernel

private def box27923_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram14_run0 0 0 1 7 (-73155953377515) true).map Grid.toRows)
private def box27923_0_gram14_right : Option (Grid 12) := box27923_0_gram14_rightRows.map Grid.ofRows
private theorem box27923_0_gram14_right_eq : splitChild? row27923Orientation.signs box27923_0_gram14_run0 0 0 1 7 (-73155953377515) true = box27923_0_gram14_right := by decide +kernel

private def box27923_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram14_left.bind (run row27923Orientation.signs 32 0x21a8a2b68273ba53b253a352a891a3915271a82121303210b398a897a574a174b9738273a79121303210b398a174a79182712130a194b973947191738173b753547153713271))).map Grid.toRows)
private def box27923_0_gram15_run0 : Option (Grid 12) := box27923_0_gram15_run0Rows.map Grid.ofRows
private theorem box27923_0_gram15_run0_eq : (box27923_0_gram14_left.bind (run row27923Orientation.signs 32 0x21a8a2b68273ba53b253a352a891a3915271a82121303210b398a897a574a174b9738273a79121303210b398a174a79182712130a194b973947191738173b753547153713271)) = box27923_0_gram15_run0 := by decide +kernel

private def box27923_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram15_run0.bind (run row27923Orientation.signs 3 0x21a8a2b68273))).map Grid.toRows)
private def box27923_0_gram15_run32 : Option (Grid 12) := box27923_0_gram15_run32Rows.map Grid.ofRows
private theorem box27923_0_gram15_run32_eq : (box27923_0_gram15_run0.bind (run row27923Orientation.signs 3 0x21a8a2b68273)) = box27923_0_gram15_run32 := by decide +kernel

private theorem box27923_0_gram15_run : box27923_0_gram14_left.bind (run row27923Orientation.signs 35 0x21a8a2b68273ba53b253a352a891a3915271a82121303210b398a897a574a174b9738273a79121303210b398a174a79182712130a194b973947191738173b753547153713271) = box27923_0_gram15_run32 :=
  run_from_eq row27923Orientation.signs 32 3 0x21a8a2b68273ba53b253a352a891a3915271a82121303210b398a897a574a174b9738273a79121303210b398a174a79182712130a194b973947191738173b753547153713271 box27923_0_gram15_run0_eq (box27923_0_gram15_run32_eq)

def box27923_0_gram15 : Tree 12 := .close 35 0x21a8a2b68273ba53b253a352a891a3915271a82121303210b398a897a574a174b9738273a79121303210b398a174a79182712130a194b973947191738173b753547153713271
private theorem box27923_0_gram15_checked : box27923_0_gram15.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box27923_0_gram15_run (by decide +kernel)

private def box27923_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram14_right.bind (run row27923Orientation.signs 32 0x21a9a2b692a592a4a574a274a1749273b253ba43a352a791a39142712180321095b8a2b6a194a574a274b973b253ba43a791857194714371827142712180b398b47543758193b783b973827391738073b7535471537170313210))).map Grid.toRows)
private def box27923_0_gram16_run0 : Option (Grid 12) := box27923_0_gram16_run0Rows.map Grid.ofRows
private theorem box27923_0_gram16_run0_eq : (box27923_0_gram14_right.bind (run row27923Orientation.signs 32 0x21a9a2b692a592a4a574a274a1749273b253ba43a352a791a39142712180321095b8a2b6a194a574a274b973b253ba43a791857194714371827142712180b398b47543758193b783b973827391738073b7535471537170313210)) = box27923_0_gram16_run0 := by decide +kernel

private def box27923_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram16_run0.bind (run row27923Orientation.signs 13 0x21a9a2b692a592a4a574a274a1749273b253ba43a352a791a391))).map Grid.toRows)
private def box27923_0_gram16_run32 : Option (Grid 12) := box27923_0_gram16_run32Rows.map Grid.ofRows
private theorem box27923_0_gram16_run32_eq : (box27923_0_gram16_run0.bind (run row27923Orientation.signs 13 0x21a9a2b692a592a4a574a274a1749273b253ba43a352a791a391)) = box27923_0_gram16_run32 := by decide +kernel

private theorem box27923_0_gram16_run : box27923_0_gram14_right.bind (run row27923Orientation.signs 45 0x21a9a2b692a592a4a574a274a1749273b253ba43a352a791a39142712180321095b8a2b6a194a574a274b973b253ba43a791857194714371827142712180b398b47543758193b783b973827391738073b7535471537170313210) = box27923_0_gram16_run32 :=
  run_from_eq row27923Orientation.signs 32 13 0x21a9a2b692a592a4a574a274a1749273b253ba43a352a791a39142712180321095b8a2b6a194a574a274b973b253ba43a791857194714371827142712180b398b47543758193b783b973827391738073b7535471537170313210 box27923_0_gram16_run0_eq (box27923_0_gram16_run32_eq)

def box27923_0_gram16 : Tree 12 := .close 45 0x21a9a2b692a592a4a574a274a1749273b253ba43a352a791a39142712180321095b8a2b6a194a574a274b973b253ba43a791857194714371827142712180b398b47543758193b783b973827391738073b7535471537170313210
private theorem box27923_0_gram16_checked : box27923_0_gram16.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box27923_0_gram16_run (by decide +kernel)

def box27923_0_gram14 : Tree 12 := .split 16 0x21808273428121303210b39821809783b973827381738073b753537132717031 1 7 (-73155953377515) box27923_0_gram15 box27923_0_gram16
private theorem box27923_0_gram14_checked : box27923_0_gram14.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box27923_0_gram14_run box27923_0_gram14_left_eq box27923_0_gram14_right_eq box27923_0_gram15_checked box27923_0_gram16_checked

def box27923_0_gram12 : Tree 12 := .split 1 0x5471 3 7 (94375886041568) box27923_0_gram13 box27923_0_gram14
private theorem box27923_0_gram12_checked : box27923_0_gram12.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box27923_0_gram12_run box27923_0_gram12_left_eq box27923_0_gram12_right_eq box27923_0_gram13_checked box27923_0_gram14_checked

def box27923_0_gram8 : Tree 12 := .split 3 0x9283b9738273 1 7 (-85065168438236) box27923_0_gram9 box27923_0_gram12
private theorem box27923_0_gram8_checked : box27923_0_gram8.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box27923_0_gram8_run box27923_0_gram8_left_eq box27923_0_gram8_right_eq box27923_0_gram9_checked box27923_0_gram12_checked

def box27923_0_gram6 : Tree 12 := .split 3 0x854154718271 3 7 (77431070250671) box27923_0_gram7 box27923_0_gram8
private theorem box27923_0_gram6_checked : box27923_0_gram6.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box27923_0_gram6_run box27923_0_gram6_left_eq box27923_0_gram6_right_eq box27923_0_gram7_checked box27923_0_gram8_checked

private def box27923_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram5_right.bind (run row27923Orientation.signs 32 0x95b894b8b4757154b783b973b75385715471537173b843757154b7535471537173b87154b7535471537173b8b753537173b87154b7535471537173b87154b7535471537171545471715454717154547171545471854171545471))).map Grid.toRows)
private def box27923_0_gram17_run0 : Option (Grid 12) := box27923_0_gram17_run0Rows.map Grid.ofRows
private theorem box27923_0_gram17_run0_eq : (box27923_0_gram5_right.bind (run row27923Orientation.signs 32 0x95b894b8b4757154b783b973b75385715471537173b843757154b7535471537173b87154b7535471537173b8b753537173b87154b7535471537173b87154b7535471537171545471715454717154547171545471854171545471)) = box27923_0_gram17_run0 := by decide +kernel

private def box27923_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram17_run0.bind (run row27923Orientation.signs 13 0x95b894b8b4757154b783b973b75385715471537173b843757154))).map Grid.toRows)
private def box27923_0_gram17_run32 : Option (Grid 12) := box27923_0_gram17_run32Rows.map Grid.ofRows
private theorem box27923_0_gram17_run32_eq : (box27923_0_gram17_run0.bind (run row27923Orientation.signs 13 0x95b894b8b4757154b783b973b75385715471537173b843757154)) = box27923_0_gram17_run32 := by decide +kernel

private theorem box27923_0_gram17_run : box27923_0_gram5_right.bind (run row27923Orientation.signs 45 0x95b894b8b4757154b783b973b75385715471537173b843757154b7535471537173b87154b7535471537173b8b753537173b87154b7535471537173b87154b7535471537171545471715454717154547171545471854171545471) = box27923_0_gram17_run32 :=
  run_from_eq row27923Orientation.signs 32 13 0x95b894b8b4757154b783b973b75385715471537173b843757154b7535471537173b87154b7535471537173b8b753537173b87154b7535471537173b87154b7535471537171545471715454717154547171545471854171545471 box27923_0_gram17_run0_eq (box27923_0_gram17_run32_eq)

private def box27923_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram17_run32 0 0 3 7 (80224674479429) false).map Grid.toRows)
private def box27923_0_gram17_left : Option (Grid 12) := box27923_0_gram17_leftRows.map Grid.ofRows
private theorem box27923_0_gram17_left_eq : splitChild? row27923Orientation.signs box27923_0_gram17_run32 0 0 3 7 (80224674479429) false = box27923_0_gram17_left := by decide +kernel

private def box27923_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram17_run32 0 0 3 7 (80224674479429) true).map Grid.toRows)
private def box27923_0_gram17_right : Option (Grid 12) := box27923_0_gram17_rightRows.map Grid.ofRows
private theorem box27923_0_gram17_right_eq : splitChild? row27923Orientation.signs box27923_0_gram17_run32 0 0 3 7 (80224674479429) true = box27923_0_gram17_right := by decide +kernel

private def box27923_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram17_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371))).map Grid.toRows)
private def box27923_0_gram18_run0 : Option (Grid 12) := box27923_0_gram18_run0Rows.map Grid.ofRows
private theorem box27923_0_gram18_run0_eq : (box27923_0_gram17_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371)) = box27923_0_gram18_run0 := by decide +kernel

private theorem box27923_0_gram18_run : box27923_0_gram17_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371) = box27923_0_gram18_run0 :=
  box27923_0_gram18_run0_eq

def box27923_0_gram18 : Tree 12 := .close 5 0xb38773b5b783b7535371
private theorem box27923_0_gram18_checked : box27923_0_gram18.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box27923_0_gram18_run (by decide +kernel)

private def box27923_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram17_right.bind (run row27923Orientation.signs 32 0xa274a754a5934253a543a352a79195b8a2b6a394a194a574b253ba43a7918571947153413270b398b4759175a1947154b7839783b973957391738173b7535471537143717031))).map Grid.toRows)
private def box27923_0_gram19_run0 : Option (Grid 12) := box27923_0_gram19_run0Rows.map Grid.ofRows
private theorem box27923_0_gram19_run0_eq : (box27923_0_gram17_right.bind (run row27923Orientation.signs 32 0xa274a754a5934253a543a352a79195b8a2b6a394a194a574b253ba43a7918571947153413270b398b4759175a1947154b7839783b973957391738173b7535471537143717031)) = box27923_0_gram19_run0 := by decide +kernel

private def box27923_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram19_run0.bind (run row27923Orientation.signs 3 0xa274a754a593))).map Grid.toRows)
private def box27923_0_gram19_run32 : Option (Grid 12) := box27923_0_gram19_run32Rows.map Grid.ofRows
private theorem box27923_0_gram19_run32_eq : (box27923_0_gram19_run0.bind (run row27923Orientation.signs 3 0xa274a754a593)) = box27923_0_gram19_run32 := by decide +kernel

private theorem box27923_0_gram19_run : box27923_0_gram17_right.bind (run row27923Orientation.signs 35 0xa274a754a5934253a543a352a79195b8a2b6a394a194a574b253ba43a7918571947153413270b398b4759175a1947154b7839783b973957391738173b7535471537143717031) = box27923_0_gram19_run32 :=
  run_from_eq row27923Orientation.signs 32 3 0xa274a754a5934253a543a352a79195b8a2b6a394a194a574b253ba43a7918571947153413270b398b4759175a1947154b7839783b973957391738173b7535471537143717031 box27923_0_gram19_run0_eq (box27923_0_gram19_run32_eq)

def box27923_0_gram19 : Tree 12 := .close 35 0xa274a754a5934253a543a352a79195b8a2b6a394a194a574b253ba43a7918571947153413270b398b4759175a1947154b7839783b973957391738173b7535471537143717031
private theorem box27923_0_gram19_checked : box27923_0_gram19.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box27923_0_gram19_run (by decide +kernel)

def box27923_0_gram17 : Tree 12 := .split 45 0x95b894b8b4757154b783b973b75385715471537173b843757154b7535471537173b87154b7535471537173b8b753537173b87154b7535471537173b87154b7535471537171545471715454717154547171545471854171545471 3 7 (80224674479429) box27923_0_gram18 box27923_0_gram19
private theorem box27923_0_gram17_checked : box27923_0_gram17.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box27923_0_gram17_run box27923_0_gram17_left_eq box27923_0_gram17_right_eq box27923_0_gram18_checked box27923_0_gram19_checked

def box27923_0_gram5 : Tree 12 := .split 3 0x73b8b783b753 1 7 (-61246738316794) box27923_0_gram6 box27923_0_gram17
private theorem box27923_0_gram5_checked : box27923_0_gram5.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box27923_0_gram5_run box27923_0_gram5_left_eq box27923_0_gram5_right_eq box27923_0_gram6_checked box27923_0_gram17_checked

private theorem box27923_0_gram20_run : box27923_0_gram4_right.bind (run row27923Orientation.signs 0 0x0) = box27923_0_gram4_right :=
  run_from_zero row27923Orientation.signs 0 box27923_0_gram4_right

private def box27923_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram4_right 0 0 1 7 (-61246738316794) false).map Grid.toRows)
private def box27923_0_gram20_left : Option (Grid 12) := box27923_0_gram20_leftRows.map Grid.ofRows
private theorem box27923_0_gram20_left_eq : splitChild? row27923Orientation.signs box27923_0_gram4_right 0 0 1 7 (-61246738316794) false = box27923_0_gram20_left := by decide +kernel

private def box27923_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram4_right 0 0 1 7 (-61246738316794) true).map Grid.toRows)
private def box27923_0_gram20_right : Option (Grid 12) := box27923_0_gram20_rightRows.map Grid.ofRows
private theorem box27923_0_gram20_right_eq : splitChild? row27923Orientation.signs box27923_0_gram4_right 0 0 1 7 (-61246738316794) true = box27923_0_gram20_right := by decide +kernel

private def box27923_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram20_left.bind (run row27923Orientation.signs 17 0x53215021213032102130321082737032428173212130321021303210213082713271))).map Grid.toRows)
private def box27923_0_gram21_run0 : Option (Grid 12) := box27923_0_gram21_run0Rows.map Grid.ofRows
private theorem box27923_0_gram21_run0_eq : (box27923_0_gram20_left.bind (run row27923Orientation.signs 17 0x53215021213032102130321082737032428173212130321021303210213082713271)) = box27923_0_gram21_run0 := by decide +kernel

private theorem box27923_0_gram21_run : box27923_0_gram20_left.bind (run row27923Orientation.signs 17 0x53215021213032102130321082737032428173212130321021303210213082713271) = box27923_0_gram21_run0 :=
  box27923_0_gram21_run0_eq

private def box27923_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram21_run0 0 0 1 7 (-84915534732548) false).map Grid.toRows)
private def box27923_0_gram21_left : Option (Grid 12) := box27923_0_gram21_leftRows.map Grid.ofRows
private theorem box27923_0_gram21_left_eq : splitChild? row27923Orientation.signs box27923_0_gram21_run0 0 0 1 7 (-84915534732548) false = box27923_0_gram21_left := by decide +kernel

private def box27923_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram21_run0 0 0 1 7 (-84915534732548) true).map Grid.toRows)
private def box27923_0_gram21_right : Option (Grid 12) := box27923_0_gram21_rightRows.map Grid.ofRows
private theorem box27923_0_gram21_right_eq : splitChild? row27923Orientation.signs box27923_0_gram21_run0 0 0 1 7 (-84915534732548) true = box27923_0_gram21_right := by decide +kernel

private def box27923_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram21_left.bind (run row27923Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27923_0_gram22_run0 : Option (Grid 12) := box27923_0_gram22_run0Rows.map Grid.ofRows
private theorem box27923_0_gram22_run0_eq : (box27923_0_gram21_left.bind (run row27923Orientation.signs 1 0x3271)) = box27923_0_gram22_run0 := by decide +kernel

private theorem box27923_0_gram22_run : box27923_0_gram21_left.bind (run row27923Orientation.signs 1 0x3271) = box27923_0_gram22_run0 :=
  box27923_0_gram22_run0_eq

def box27923_0_gram22 : Tree 12 := .close 1 0x3271
private theorem box27923_0_gram22_checked : box27923_0_gram22.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box27923_0_gram22_run (by decide +kernel)

private def box27923_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram21_right.bind (run row27923Orientation.signs 11 0x95405043948095838073857154714371703185217321))).map Grid.toRows)
private def box27923_0_gram23_run0 : Option (Grid 12) := box27923_0_gram23_run0Rows.map Grid.ofRows
private theorem box27923_0_gram23_run0_eq : (box27923_0_gram21_right.bind (run row27923Orientation.signs 11 0x95405043948095838073857154714371703185217321)) = box27923_0_gram23_run0 := by decide +kernel

private theorem box27923_0_gram23_run : box27923_0_gram21_right.bind (run row27923Orientation.signs 11 0x95405043948095838073857154714371703185217321) = box27923_0_gram23_run0 :=
  box27923_0_gram23_run0_eq

private def box27923_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram23_run0 0 0 3 7 (133622610611166) false).map Grid.toRows)
private def box27923_0_gram23_left : Option (Grid 12) := box27923_0_gram23_leftRows.map Grid.ofRows
private theorem box27923_0_gram23_left_eq : splitChild? row27923Orientation.signs box27923_0_gram23_run0 0 0 3 7 (133622610611166) false = box27923_0_gram23_left := by decide +kernel

private def box27923_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram23_run0 0 0 3 7 (133622610611166) true).map Grid.toRows)
private def box27923_0_gram23_right : Option (Grid 12) := box27923_0_gram23_rightRows.map Grid.ofRows
private theorem box27923_0_gram23_right_eq : splitChild? row27923Orientation.signs box27923_0_gram23_run0 0 0 3 7 (133622610611166) true = box27923_0_gram23_right := by decide +kernel

private def box27923_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram23_left.bind (run row27923Orientation.signs 3 0x957397838273))).map Grid.toRows)
private def box27923_0_gram24_run0 : Option (Grid 12) := box27923_0_gram24_run0Rows.map Grid.ofRows
private theorem box27923_0_gram24_run0_eq : (box27923_0_gram23_left.bind (run row27923Orientation.signs 3 0x957397838273)) = box27923_0_gram24_run0 := by decide +kernel

private theorem box27923_0_gram24_run : box27923_0_gram23_left.bind (run row27923Orientation.signs 3 0x957397838273) = box27923_0_gram24_run0 :=
  box27923_0_gram24_run0_eq

private def box27923_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram24_run0 0 0 1 7 (-73081136524671) false).map Grid.toRows)
private def box27923_0_gram24_left : Option (Grid 12) := box27923_0_gram24_leftRows.map Grid.ofRows
private theorem box27923_0_gram24_left_eq : splitChild? row27923Orientation.signs box27923_0_gram24_run0 0 0 1 7 (-73081136524671) false = box27923_0_gram24_left := by decide +kernel

private def box27923_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram24_run0 0 0 1 7 (-73081136524671) true).map Grid.toRows)
private def box27923_0_gram24_right : Option (Grid 12) := box27923_0_gram24_rightRows.map Grid.ofRows
private theorem box27923_0_gram24_right_eq : splitChild? row27923Orientation.signs box27923_0_gram24_run0 0 0 1 7 (-73081136524671) true = box27923_0_gram24_right := by decide +kernel

private def box27923_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram24_left.bind (run row27923Orientation.signs 32 0x65b36593957395629652635252717321532196502130321065b365b26592957152715321213063209283918382739173b2536352605281325032827152713271))).map Grid.toRows)
private def box27923_0_gram25_run0 : Option (Grid 12) := box27923_0_gram25_run0Rows.map Grid.ofRows
private theorem box27923_0_gram25_run0_eq : (box27923_0_gram24_left.bind (run row27923Orientation.signs 32 0x65b36593957395629652635252717321532196502130321065b365b26592957152715321213063209283918382739173b2536352605281325032827152713271)) = box27923_0_gram25_run0 := by decide +kernel

private theorem box27923_0_gram25_run : box27923_0_gram24_left.bind (run row27923Orientation.signs 32 0x65b36593957395629652635252717321532196502130321065b365b26592957152715321213063209283918382739173b2536352605281325032827152713271) = box27923_0_gram25_run0 :=
  box27923_0_gram25_run0_eq

def box27923_0_gram25 : Tree 12 := .close 32 0x65b36593957395629652635252717321532196502130321065b365b26592957152715321213063209283918382739173b2536352605281325032827152713271
private theorem box27923_0_gram25_checked : box27923_0_gram25.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box27923_0_gram25_run (by decide +kernel)

private def box27923_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram24_right.bind (run row27923Orientation.signs 9 0x6320605250434350b4755043547143715271))).map Grid.toRows)
private def box27923_0_gram26_run0 : Option (Grid 12) := box27923_0_gram26_run0Rows.map Grid.ofRows
private theorem box27923_0_gram26_run0_eq : (box27923_0_gram24_right.bind (run row27923Orientation.signs 9 0x6320605250434350b4755043547143715271)) = box27923_0_gram26_run0 := by decide +kernel

private theorem box27923_0_gram26_run : box27923_0_gram24_right.bind (run row27923Orientation.signs 9 0x6320605250434350b4755043547143715271) = box27923_0_gram26_run0 :=
  box27923_0_gram26_run0_eq

private def box27923_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram26_run0 0 0 3 7 (122471656221816) false).map Grid.toRows)
private def box27923_0_gram26_left : Option (Grid 12) := box27923_0_gram26_leftRows.map Grid.ofRows
private theorem box27923_0_gram26_left_eq : splitChild? row27923Orientation.signs box27923_0_gram26_run0 0 0 3 7 (122471656221816) false = box27923_0_gram26_left := by decide +kernel

private def box27923_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram26_run0 0 0 3 7 (122471656221816) true).map Grid.toRows)
private def box27923_0_gram26_right : Option (Grid 12) := box27923_0_gram26_rightRows.map Grid.ofRows
private theorem box27923_0_gram26_right_eq : splitChild? row27923Orientation.signs box27923_0_gram26_run0 0 0 3 7 (122471656221816) true = box27923_0_gram26_right := by decide +kernel

private def box27923_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram26_left.bind (run row27923Orientation.signs 29 0xa395a574a354a593a352a7913210a2b6a574a274a1749573b253ba43a7914371527142712180b475437581939783827391738073b75353717031))).map Grid.toRows)
private def box27923_0_gram27_run0 : Option (Grid 12) := box27923_0_gram27_run0Rows.map Grid.ofRows
private theorem box27923_0_gram27_run0_eq : (box27923_0_gram26_left.bind (run row27923Orientation.signs 29 0xa395a574a354a593a352a7913210a2b6a574a274a1749573b253ba43a7914371527142712180b475437581939783827391738073b75353717031)) = box27923_0_gram27_run0 := by decide +kernel

private theorem box27923_0_gram27_run : box27923_0_gram26_left.bind (run row27923Orientation.signs 29 0xa395a574a354a593a352a7913210a2b6a574a274a1749573b253ba43a7914371527142712180b475437581939783827391738073b75353717031) = box27923_0_gram27_run0 :=
  box27923_0_gram27_run0_eq

def box27923_0_gram27 : Tree 12 := .close 29 0xa395a574a354a593a352a7913210a2b6a574a274a1749573b253ba43a7914371527142712180b475437581939783827391738073b75353717031
private theorem box27923_0_gram27_checked : box27923_0_gram27.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box27923_0_gram27_run (by decide +kernel)

private def box27923_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram26_right.bind (run row27923Orientation.signs 32 0x32b66395b26596a465b364b39573b453b2534372635265325271427153219480967021306320321060975273764252714271405153215021213064b39783527390738073b453504363527032437132717031))).map Grid.toRows)
private def box27923_0_gram28_run0 : Option (Grid 12) := box27923_0_gram28_run0Rows.map Grid.ofRows
private theorem box27923_0_gram28_run0_eq : (box27923_0_gram26_right.bind (run row27923Orientation.signs 32 0x32b66395b26596a465b364b39573b453b2534372635265325271427153219480967021306320321060975273764252714271405153215021213064b39783527390738073b453504363527032437132717031)) = box27923_0_gram28_run0 := by decide +kernel

private def box27923_0_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram28_run0.bind (run row27923Orientation.signs 9 0x32b66395b26596a465b364b39573b453b253))).map Grid.toRows)
private def box27923_0_gram28_run32 : Option (Grid 12) := box27923_0_gram28_run32Rows.map Grid.ofRows
private theorem box27923_0_gram28_run32_eq : (box27923_0_gram28_run0.bind (run row27923Orientation.signs 9 0x32b66395b26596a465b364b39573b453b253)) = box27923_0_gram28_run32 := by decide +kernel

private theorem box27923_0_gram28_run : box27923_0_gram26_right.bind (run row27923Orientation.signs 41 0x32b66395b26596a465b364b39573b453b2534372635265325271427153219480967021306320321060975273764252714271405153215021213064b39783527390738073b453504363527032437132717031) = box27923_0_gram28_run32 :=
  run_from_eq row27923Orientation.signs 32 9 0x32b66395b26596a465b364b39573b453b2534372635265325271427153219480967021306320321060975273764252714271405153215021213064b39783527390738073b453504363527032437132717031 box27923_0_gram28_run0_eq (box27923_0_gram28_run32_eq)

def box27923_0_gram28 : Tree 12 := .close 41 0x32b66395b26596a465b364b39573b453b2534372635265325271427153219480967021306320321060975273764252714271405153215021213064b39783527390738073b453504363527032437132717031
private theorem box27923_0_gram28_checked : box27923_0_gram28.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box27923_0_gram28_run (by decide +kernel)

def box27923_0_gram26 : Tree 12 := .split 9 0x6320605250434350b4755043547143715271 3 7 (122471656221816) box27923_0_gram27 box27923_0_gram28
private theorem box27923_0_gram26_checked : box27923_0_gram26.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box27923_0_gram26_run box27923_0_gram26_left_eq box27923_0_gram26_right_eq box27923_0_gram27_checked box27923_0_gram28_checked

def box27923_0_gram24 : Tree 12 := .split 3 0x957397838273 1 7 (-73081136524671) box27923_0_gram25 box27923_0_gram26
private theorem box27923_0_gram24_checked : box27923_0_gram24.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram23_left = true :=
  Tree.checkToFrom_split_eq box27923_0_gram24_run box27923_0_gram24_left_eq box27923_0_gram24_right_eq box27923_0_gram25_checked box27923_0_gram26_checked

private def box27923_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram23_right.bind (run row27923Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27923_0_gram29_run0 : Option (Grid 12) := box27923_0_gram29_run0Rows.map Grid.ofRows
private theorem box27923_0_gram29_run0_eq : (box27923_0_gram23_right.bind (run row27923Orientation.signs 3 0x321021733271)) = box27923_0_gram29_run0 := by decide +kernel

private theorem box27923_0_gram29_run : box27923_0_gram23_right.bind (run row27923Orientation.signs 3 0x321021733271) = box27923_0_gram29_run0 :=
  box27923_0_gram29_run0_eq

def box27923_0_gram29 : Tree 12 := .close 3 0x321021733271
private theorem box27923_0_gram29_checked : box27923_0_gram29.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box27923_0_gram29_run (by decide +kernel)

def box27923_0_gram23 : Tree 12 := .split 11 0x95405043948095838073857154714371703185217321 3 7 (133622610611166) box27923_0_gram24 box27923_0_gram29
private theorem box27923_0_gram23_checked : box27923_0_gram23.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box27923_0_gram23_run box27923_0_gram23_left_eq box27923_0_gram23_right_eq box27923_0_gram24_checked box27923_0_gram29_checked

def box27923_0_gram21 : Tree 12 := .split 17 0x53215021213032102130321082737032428173212130321021303210213082713271 1 7 (-84915534732548) box27923_0_gram22 box27923_0_gram23
private theorem box27923_0_gram21_checked : box27923_0_gram21.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box27923_0_gram21_run box27923_0_gram21_left_eq box27923_0_gram21_right_eq box27923_0_gram22_checked box27923_0_gram23_checked

private def box27923_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram20_right.bind (run row27923Orientation.signs 21 0x21303210327121303210b785715485715471327121307154547132717154425354714371854171545471))).map Grid.toRows)
private def box27923_0_gram30_run0 : Option (Grid 12) := box27923_0_gram30_run0Rows.map Grid.ofRows
private theorem box27923_0_gram30_run0_eq : (box27923_0_gram20_right.bind (run row27923Orientation.signs 21 0x21303210327121303210b785715485715471327121307154547132717154425354714371854171545471)) = box27923_0_gram30_run0 := by decide +kernel

private theorem box27923_0_gram30_run : box27923_0_gram20_right.bind (run row27923Orientation.signs 21 0x21303210327121303210b785715485715471327121307154547132717154425354714371854171545471) = box27923_0_gram30_run0 :=
  box27923_0_gram30_run0_eq

private def box27923_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram30_run0 0 0 3 7 (138643493987329) false).map Grid.toRows)
private def box27923_0_gram30_left : Option (Grid 12) := box27923_0_gram30_leftRows.map Grid.ofRows
private theorem box27923_0_gram30_left_eq : splitChild? row27923Orientation.signs box27923_0_gram30_run0 0 0 3 7 (138643493987329) false = box27923_0_gram30_left := by decide +kernel

private def box27923_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram30_run0 0 0 3 7 (138643493987329) true).map Grid.toRows)
private def box27923_0_gram30_right : Option (Grid 12) := box27923_0_gram30_rightRows.map Grid.ofRows
private theorem box27923_0_gram30_right_eq : splitChild? row27923Orientation.signs box27923_0_gram30_run0 0 0 3 7 (138643493987329) true = box27923_0_gram30_right := by decide +kernel

private def box27923_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram30_left.bind (run row27923Orientation.signs 24 0xb4535371827143506320a5747154605254717154547171545043547195b871549783b973547143715321502121303210))).map Grid.toRows)
private def box27923_0_gram31_run0 : Option (Grid 12) := box27923_0_gram31_run0Rows.map Grid.ofRows
private theorem box27923_0_gram31_run0_eq : (box27923_0_gram30_left.bind (run row27923Orientation.signs 24 0xb4535371827143506320a5747154605254717154547171545043547195b871549783b973547143715321502121303210)) = box27923_0_gram31_run0 := by decide +kernel

private theorem box27923_0_gram31_run : box27923_0_gram30_left.bind (run row27923Orientation.signs 24 0xb4535371827143506320a5747154605254717154547171545043547195b871549783b973547143715321502121303210) = box27923_0_gram31_run0 :=
  box27923_0_gram31_run0_eq

private def box27923_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram31_run0 0 0 3 7 (124982097909897) false).map Grid.toRows)
private def box27923_0_gram31_left : Option (Grid 12) := box27923_0_gram31_leftRows.map Grid.ofRows
private theorem box27923_0_gram31_left_eq : splitChild? row27923Orientation.signs box27923_0_gram31_run0 0 0 3 7 (124982097909897) false = box27923_0_gram31_left := by decide +kernel

private def box27923_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_0_gram31_run0 0 0 3 7 (124982097909897) true).map Grid.toRows)
private def box27923_0_gram31_right : Option (Grid 12) := box27923_0_gram31_rightRows.map Grid.ofRows
private theorem box27923_0_gram31_right_eq : splitChild? row27923Orientation.signs box27923_0_gram31_run0 0 0 3 7 (124982097909897) true = box27923_0_gram31_right := by decide +kernel

private def box27923_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram31_left.bind (run row27923Orientation.signs 26 0xa154a5939573a172a352a742a791a28182714271a8212180a897a2b6a194819397839483827391738073b253ba43537143717031))).map Grid.toRows)
private def box27923_0_gram32_run0 : Option (Grid 12) := box27923_0_gram32_run0Rows.map Grid.ofRows
private theorem box27923_0_gram32_run0_eq : (box27923_0_gram31_left.bind (run row27923Orientation.signs 26 0xa154a5939573a172a352a742a791a28182714271a8212180a897a2b6a194819397839483827391738073b253ba43537143717031)) = box27923_0_gram32_run0 := by decide +kernel

private theorem box27923_0_gram32_run : box27923_0_gram31_left.bind (run row27923Orientation.signs 26 0xa154a5939573a172a352a742a791a28182714271a8212180a897a2b6a194819397839483827391738073b253ba43537143717031) = box27923_0_gram32_run0 :=
  box27923_0_gram32_run0_eq

def box27923_0_gram32 : Tree 12 := .close 26 0xa154a5939573a172a352a742a791a28182714271a8212180a897a2b6a194819397839483827391738073b253ba43537143717031
private theorem box27923_0_gram32_checked : box27923_0_gram32.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram31_left = true :=
  Tree.checkToFrom_close_eq box27923_0_gram32_run (by decide +kernel)

private def box27923_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram31_right.bind (run row27923Orientation.signs 32 0x96a464b39653b453956263529571437152719480965043502130321065b392839573917363726352764265328471827152714271405150212130632064b3819397835273917390738073b453504363525371437132717031))).map Grid.toRows)
private def box27923_0_gram33_run0 : Option (Grid 12) := box27923_0_gram33_run0Rows.map Grid.ofRows
private theorem box27923_0_gram33_run0_eq : (box27923_0_gram31_right.bind (run row27923Orientation.signs 32 0x96a464b39653b453956263529571437152719480965043502130321065b392839573917363726352764265328471827152714271405150212130632064b3819397835273917390738073b453504363525371437132717031)) = box27923_0_gram33_run0 := by decide +kernel

private def box27923_0_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram33_run0.bind (run row27923Orientation.signs 12 0x96a464b39653b45395626352957143715271948096504350))).map Grid.toRows)
private def box27923_0_gram33_run32 : Option (Grid 12) := box27923_0_gram33_run32Rows.map Grid.ofRows
private theorem box27923_0_gram33_run32_eq : (box27923_0_gram33_run0.bind (run row27923Orientation.signs 12 0x96a464b39653b45395626352957143715271948096504350)) = box27923_0_gram33_run32 := by decide +kernel

private theorem box27923_0_gram33_run : box27923_0_gram31_right.bind (run row27923Orientation.signs 44 0x96a464b39653b453956263529571437152719480965043502130321065b392839573917363726352764265328471827152714271405150212130632064b3819397835273917390738073b453504363525371437132717031) = box27923_0_gram33_run32 :=
  run_from_eq row27923Orientation.signs 32 12 0x96a464b39653b453956263529571437152719480965043502130321065b392839573917363726352764265328471827152714271405150212130632064b3819397835273917390738073b453504363525371437132717031 box27923_0_gram33_run0_eq (box27923_0_gram33_run32_eq)

def box27923_0_gram33 : Tree 12 := .close 44 0x96a464b39653b453956263529571437152719480965043502130321065b392839573917363726352764265328471827152714271405150212130632064b3819397835273917390738073b453504363525371437132717031
private theorem box27923_0_gram33_checked : box27923_0_gram33.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box27923_0_gram33_run (by decide +kernel)

def box27923_0_gram31 : Tree 12 := .split 24 0xb4535371827143506320a5747154605254717154547171545043547195b871549783b973547143715321502121303210 3 7 (124982097909897) box27923_0_gram32 box27923_0_gram33
private theorem box27923_0_gram31_checked : box27923_0_gram31.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram30_left = true :=
  Tree.checkToFrom_split_eq box27923_0_gram31_run box27923_0_gram31_left_eq box27923_0_gram31_right_eq box27923_0_gram32_checked box27923_0_gram33_checked

private def box27923_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_0_gram30_right.bind (run row27923Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27923_0_gram34_run0 : Option (Grid 12) := box27923_0_gram34_run0Rows.map Grid.ofRows
private theorem box27923_0_gram34_run0_eq : (box27923_0_gram30_right.bind (run row27923Orientation.signs 3 0x321021733271)) = box27923_0_gram34_run0 := by decide +kernel

private theorem box27923_0_gram34_run : box27923_0_gram30_right.bind (run row27923Orientation.signs 3 0x321021733271) = box27923_0_gram34_run0 :=
  box27923_0_gram34_run0_eq

def box27923_0_gram34 : Tree 12 := .close 3 0x321021733271
private theorem box27923_0_gram34_checked : box27923_0_gram34.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box27923_0_gram34_run (by decide +kernel)

def box27923_0_gram30 : Tree 12 := .split 21 0x21303210327121303210b785715485715471327121307154547132717154425354714371854171545471 3 7 (138643493987329) box27923_0_gram31 box27923_0_gram34
private theorem box27923_0_gram30_checked : box27923_0_gram30.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box27923_0_gram30_run box27923_0_gram30_left_eq box27923_0_gram30_right_eq box27923_0_gram31_checked box27923_0_gram34_checked

def box27923_0_gram20 : Tree 12 := .split 0 0x0 1 7 (-61246738316794) box27923_0_gram21 box27923_0_gram30
private theorem box27923_0_gram20_checked : box27923_0_gram20.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27923_0_gram20_run box27923_0_gram20_left_eq box27923_0_gram20_right_eq box27923_0_gram21_checked box27923_0_gram30_checked

def box27923_0_gram4 : Tree 12 := .split 0 0x0 3 7 (111320701832466) box27923_0_gram5 box27923_0_gram20
private theorem box27923_0_gram4_checked : box27923_0_gram4.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27923_0_gram4_run box27923_0_gram4_left_eq box27923_0_gram4_right_eq box27923_0_gram5_checked box27923_0_gram20_checked

def box27923_0_gram0 : Tree 12 := .split 4 0xb052321050212150 1 7 (-108883598559678) box27923_0_gram1 box27923_0_gram4
private theorem box27923_0_gram0_checked : box27923_0_gram0.checkToFrom row27923Orientation.signs (fun _ => false) box27923_0_start = true :=
  Tree.checkToFrom_split_eq box27923_0_gram0_run box27923_0_gram0_left_eq box27923_0_gram0_right_eq box27923_0_gram1_checked box27923_0_gram4_checked

def box27923_0 : CoherenceTree 12 := .box box27923_0_gram0

theorem box27923_0_checked : box27923_0.withAngles row27923Pattern row27923Orientation.signs row27923Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27923Pattern) (s := row27923Orientation.signs) (cuts := row27923Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27923_0_gram0)
    box27923_0_start_eq box27923_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
