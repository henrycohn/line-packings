module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27689 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27689_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27689Pattern row27689Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27689_0_start : Option (Grid 12) := box27689_0_startRows.map Grid.ofRows
private theorem box27689_0_start_eq : (some (angleStart row27689Pattern row27689Cuts (203787883138514, 204157319045446))) = box27689_0_start := by decide +kernel

private def box27689_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_start.bind (run row27689Orientation.signs 6 0x75a252a32130321021303210))).map Grid.toRows)
private def box27689_0_gram0_run0 : Option (Grid 12) := box27689_0_gram0_run0Rows.map Grid.ofRows
private theorem box27689_0_gram0_run0_eq : (box27689_0_start.bind (run row27689Orientation.signs 6 0x75a252a32130321021303210)) = box27689_0_gram0_run0 := by decide +kernel

private theorem box27689_0_gram0_run : box27689_0_start.bind (run row27689Orientation.signs 6 0x75a252a32130321021303210) = box27689_0_gram0_run0 :=
  box27689_0_gram0_run0_eq

private def box27689_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram0_run0 0 0 1 7 (-108883598559678) false).map Grid.toRows)
private def box27689_0_gram0_left : Option (Grid 12) := box27689_0_gram0_leftRows.map Grid.ofRows
private theorem box27689_0_gram0_left_eq : splitChild? row27689Orientation.signs box27689_0_gram0_run0 0 0 1 7 (-108883598559678) false = box27689_0_gram0_left := by decide +kernel

private def box27689_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram0_run0 0 0 1 7 (-108883598559678) true).map Grid.toRows)
private def box27689_0_gram0_right : Option (Grid 12) := box27689_0_gram0_rightRows.map Grid.ofRows
private theorem box27689_0_gram0_right_eq : splitChild? row27689Orientation.signs box27689_0_gram0_run0 0 0 1 7 (-108883598559678) true = box27689_0_gram0_right := by decide +kernel

private def box27689_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram0_left.bind (run row27689Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27689_0_gram1_run0 : Option (Grid 12) := box27689_0_gram1_run0Rows.map Grid.ofRows
private theorem box27689_0_gram1_run0_eq : (box27689_0_gram0_left.bind (run row27689Orientation.signs 1 0x7531)) = box27689_0_gram1_run0 := by decide +kernel

private theorem box27689_0_gram1_run : box27689_0_gram0_left.bind (run row27689Orientation.signs 1 0x7531) = box27689_0_gram1_run0 :=
  box27689_0_gram1_run0_eq

private def box27689_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram1_run0 0 0 3 7 (87470711993498) false).map Grid.toRows)
private def box27689_0_gram1_left : Option (Grid 12) := box27689_0_gram1_leftRows.map Grid.ofRows
private theorem box27689_0_gram1_left_eq : splitChild? row27689Orientation.signs box27689_0_gram1_run0 0 0 3 7 (87470711993498) false = box27689_0_gram1_left := by decide +kernel

private def box27689_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram1_run0 0 0 3 7 (87470711993498) true).map Grid.toRows)
private def box27689_0_gram1_right : Option (Grid 12) := box27689_0_gram1_rightRows.map Grid.ofRows
private theorem box27689_0_gram1_right_eq : splitChild? row27689Orientation.signs box27689_0_gram1_run0 0 0 3 7 (87470711993498) true = box27689_0_gram1_right := by decide +kernel

private def box27689_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram1_left.bind (run row27689Orientation.signs 15 0x43b9b387b4754375b493b57354717351b375437575a371535471735175a3))).map Grid.toRows)
private def box27689_0_gram2_run0 : Option (Grid 12) := box27689_0_gram2_run0Rows.map Grid.ofRows
private theorem box27689_0_gram2_run0_eq : (box27689_0_gram1_left.bind (run row27689Orientation.signs 15 0x43b9b387b4754375b493b57354717351b375437575a371535471735175a3)) = box27689_0_gram2_run0 := by decide +kernel

private theorem box27689_0_gram2_run : box27689_0_gram1_left.bind (run row27689Orientation.signs 15 0x43b9b387b4754375b493b57354717351b375437575a371535471735175a3) = box27689_0_gram2_run0 :=
  box27689_0_gram2_run0_eq

def box27689_0_gram2 : Tree 12 := .close 15 0x43b9b387b4754375b493b57354717351b375437575a371535471735175a3
private theorem box27689_0_gram2_checked : box27689_0_gram2.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27689_0_gram2_run (by decide +kernel)

private def box27689_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram1_right.bind (run row27689Orientation.signs 2 0x70527531))).map Grid.toRows)
private def box27689_0_gram3_run0 : Option (Grid 12) := box27689_0_gram3_run0Rows.map Grid.ofRows
private theorem box27689_0_gram3_run0_eq : (box27689_0_gram1_right.bind (run row27689Orientation.signs 2 0x70527531)) = box27689_0_gram3_run0 := by decide +kernel

private theorem box27689_0_gram3_run : box27689_0_gram1_right.bind (run row27689Orientation.signs 2 0x70527531) = box27689_0_gram3_run0 :=
  box27689_0_gram3_run0_eq

def box27689_0_gram3 : Tree 12 := .close 2 0x70527531
private theorem box27689_0_gram3_checked : box27689_0_gram3.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27689_0_gram3_run (by decide +kernel)

def box27689_0_gram1 : Tree 12 := .split 1 0x7531 3 7 (87470711993498) box27689_0_gram2 box27689_0_gram3
private theorem box27689_0_gram1_checked : box27689_0_gram1.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27689_0_gram1_run box27689_0_gram1_left_eq box27689_0_gram1_right_eq box27689_0_gram2_checked box27689_0_gram3_checked

private theorem box27689_0_gram4_run : box27689_0_gram0_right.bind (run row27689Orientation.signs 0 0x0) = box27689_0_gram0_right :=
  run_from_zero row27689Orientation.signs 0 box27689_0_gram0_right

private def box27689_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram0_right 0 0 3 7 (111320701832466) false).map Grid.toRows)
private def box27689_0_gram4_left : Option (Grid 12) := box27689_0_gram4_leftRows.map Grid.ofRows
private theorem box27689_0_gram4_left_eq : splitChild? row27689Orientation.signs box27689_0_gram0_right 0 0 3 7 (111320701832466) false = box27689_0_gram4_left := by decide +kernel

private def box27689_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram0_right 0 0 3 7 (111320701832466) true).map Grid.toRows)
private def box27689_0_gram4_right : Option (Grid 12) := box27689_0_gram4_rightRows.map Grid.ofRows
private theorem box27689_0_gram4_right_eq : splitChild? row27689Orientation.signs box27689_0_gram0_right 0 0 3 7 (111320701832466) true = box27689_0_gram4_right := by decide +kernel

private theorem box27689_0_gram5_run : box27689_0_gram4_left.bind (run row27689Orientation.signs 0 0x0) = box27689_0_gram4_left :=
  run_from_zero row27689Orientation.signs 0 box27689_0_gram4_left

private def box27689_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram4_left 0 0 1 7 (-61246738316794) false).map Grid.toRows)
private def box27689_0_gram5_left : Option (Grid 12) := box27689_0_gram5_leftRows.map Grid.ofRows
private theorem box27689_0_gram5_left_eq : splitChild? row27689Orientation.signs box27689_0_gram4_left 0 0 1 7 (-61246738316794) false = box27689_0_gram5_left := by decide +kernel

private def box27689_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram4_left 0 0 1 7 (-61246738316794) true).map Grid.toRows)
private def box27689_0_gram5_right : Option (Grid 12) := box27689_0_gram5_rightRows.map Grid.ofRows
private theorem box27689_0_gram5_right_eq : splitChild? row27689Orientation.signs box27689_0_gram4_left 0 0 1 7 (-61246738316794) true = box27689_0_gram5_right := by decide +kernel

private theorem box27689_0_gram6_run : box27689_0_gram5_left.bind (run row27689Orientation.signs 0 0x0) = box27689_0_gram5_left :=
  run_from_zero row27689Orientation.signs 0 box27689_0_gram5_left

private def box27689_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram5_left 0 0 3 7 (64902393225976) false).map Grid.toRows)
private def box27689_0_gram6_left : Option (Grid 12) := box27689_0_gram6_leftRows.map Grid.ofRows
private theorem box27689_0_gram6_left_eq : splitChild? row27689Orientation.signs box27689_0_gram5_left 0 0 3 7 (64902393225976) false = box27689_0_gram6_left := by decide +kernel

private def box27689_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram5_left 0 0 3 7 (64902393225976) true).map Grid.toRows)
private def box27689_0_gram6_right : Option (Grid 12) := box27689_0_gram6_rightRows.map Grid.ofRows
private theorem box27689_0_gram6_right_eq : splitChild? row27689Orientation.signs box27689_0_gram5_left 0 0 3 7 (64902393225976) true = box27689_0_gram6_right := by decide +kernel

private def box27689_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram6_left.bind (run row27689Orientation.signs 6 0xb3754375b5735471b37575a3))).map Grid.toRows)
private def box27689_0_gram7_run0 : Option (Grid 12) := box27689_0_gram7_run0Rows.map Grid.ofRows
private theorem box27689_0_gram7_run0_eq : (box27689_0_gram6_left.bind (run row27689Orientation.signs 6 0xb3754375b5735471b37575a3)) = box27689_0_gram7_run0 := by decide +kernel

private theorem box27689_0_gram7_run : box27689_0_gram6_left.bind (run row27689Orientation.signs 6 0xb3754375b5735471b37575a3) = box27689_0_gram7_run0 :=
  box27689_0_gram7_run0_eq

private def box27689_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram7_run0 0 0 1 7 (-85065168438236) false).map Grid.toRows)
private def box27689_0_gram7_left : Option (Grid 12) := box27689_0_gram7_leftRows.map Grid.ofRows
private theorem box27689_0_gram7_left_eq : splitChild? row27689Orientation.signs box27689_0_gram7_run0 0 0 1 7 (-85065168438236) false = box27689_0_gram7_left := by decide +kernel

private def box27689_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram7_run0 0 0 1 7 (-85065168438236) true).map Grid.toRows)
private def box27689_0_gram7_right : Option (Grid 12) := box27689_0_gram7_rightRows.map Grid.ofRows
private theorem box27689_0_gram7_right_eq : splitChild? row27689Orientation.signs box27689_0_gram7_run0 0 0 1 7 (-85065168438236) true = box27689_0_gram7_right := by decide +kernel

private def box27689_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram7_left.bind (run row27689Orientation.signs 32 0x547375435341543143b9b475b375b39475a3b493b5735471754173415341543143b9b475b375437575a3b573547173415341543143b9b475b37575a3b573547173415341543143b9b475b37575a3547153714371))).map Grid.toRows)
private def box27689_0_gram8_run0 : Option (Grid 12) := box27689_0_gram8_run0Rows.map Grid.ofRows
private theorem box27689_0_gram8_run0_eq : (box27689_0_gram7_left.bind (run row27689Orientation.signs 32 0x547375435341543143b9b475b375b39475a3b493b5735471754173415341543143b9b475b375437575a3b573547173415341543143b9b475b37575a3b573547173415341543143b9b475b37575a3547153714371)) = box27689_0_gram8_run0 := by decide +kernel

private def box27689_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram8_run0.bind (run row27689Orientation.signs 10 0x547375435341543143b9b475b375b39475a3b493))).map Grid.toRows)
private def box27689_0_gram8_run32 : Option (Grid 12) := box27689_0_gram8_run32Rows.map Grid.ofRows
private theorem box27689_0_gram8_run32_eq : (box27689_0_gram8_run0.bind (run row27689Orientation.signs 10 0x547375435341543143b9b475b375b39475a3b493)) = box27689_0_gram8_run32 := by decide +kernel

private theorem box27689_0_gram8_run : box27689_0_gram7_left.bind (run row27689Orientation.signs 42 0x547375435341543143b9b475b375b39475a3b493b5735471754173415341543143b9b475b375437575a3b573547173415341543143b9b475b37575a3b573547173415341543143b9b475b37575a3547153714371) = box27689_0_gram8_run32 :=
  run_from_eq row27689Orientation.signs 32 10 0x547375435341543143b9b475b375b39475a3b493b5735471754173415341543143b9b475b375437575a3b573547173415341543143b9b475b37575a3b573547173415341543143b9b475b37575a3547153714371 box27689_0_gram8_run0_eq (box27689_0_gram8_run32_eq)

def box27689_0_gram8 : Tree 12 := .close 42 0x547375435341543143b9b475b375b39475a3b493b5735471754173415341543143b9b475b375437575a3b573547173415341543143b9b475b37575a3b573547173415341543143b9b475b37575a3547153714371
private theorem box27689_0_gram8_checked : box27689_0_gram8.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box27689_0_gram8_run (by decide +kernel)

private def box27689_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram7_right.bind (run row27689Orientation.signs 4 0xa471a175b4934371))).map Grid.toRows)
private def box27689_0_gram9_run0 : Option (Grid 12) := box27689_0_gram9_run0Rows.map Grid.ofRows
private theorem box27689_0_gram9_run0_eq : (box27689_0_gram7_right.bind (run row27689Orientation.signs 4 0xa471a175b4934371)) = box27689_0_gram9_run0 := by decide +kernel

private theorem box27689_0_gram9_run : box27689_0_gram7_right.bind (run row27689Orientation.signs 4 0xa471a175b4934371) = box27689_0_gram9_run0 :=
  box27689_0_gram9_run0_eq

private def box27689_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram9_run0 0 0 3 7 (41693238922731) false).map Grid.toRows)
private def box27689_0_gram9_left : Option (Grid 12) := box27689_0_gram9_leftRows.map Grid.ofRows
private theorem box27689_0_gram9_left_eq : splitChild? row27689Orientation.signs box27689_0_gram9_run0 0 0 3 7 (41693238922731) false = box27689_0_gram9_left := by decide +kernel

private def box27689_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram9_run0 0 0 3 7 (41693238922731) true).map Grid.toRows)
private def box27689_0_gram9_right : Option (Grid 12) := box27689_0_gram9_rightRows.map Grid.ofRows
private theorem box27689_0_gram9_right_eq : splitChild? row27689Orientation.signs box27689_0_gram9_run0 0 0 3 7 (41693238922731) true = box27689_0_gram9_right := by decide +kernel

private def box27689_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram9_left.bind (run row27689Orientation.signs 5 0x7143734143b9b3874371))).map Grid.toRows)
private def box27689_0_gram10_run0 : Option (Grid 12) := box27689_0_gram10_run0Rows.map Grid.ofRows
private theorem box27689_0_gram10_run0_eq : (box27689_0_gram9_left.bind (run row27689Orientation.signs 5 0x7143734143b9b3874371)) = box27689_0_gram10_run0 := by decide +kernel

private theorem box27689_0_gram10_run : box27689_0_gram9_left.bind (run row27689Orientation.signs 5 0x7143734143b9b3874371) = box27689_0_gram10_run0 :=
  box27689_0_gram10_run0_eq

def box27689_0_gram10 : Tree 12 := .close 5 0x7143734143b9b3874371
private theorem box27689_0_gram10_checked : box27689_0_gram10.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box27689_0_gram10_run (by decide +kernel)

private def box27689_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram9_right.bind (run row27689Orientation.signs 32 0x52b6b265b574b2735273b490321021b7b175b265b574b1745273b0725471b49052b6b26575a3b5735273b073b0725371213052b6b375b26575a352a3b083b573a27353714031327043a7a38752b6b37575a3b573807353717031))).map Grid.toRows)
private def box27689_0_gram11_run0 : Option (Grid 12) := box27689_0_gram11_run0Rows.map Grid.ofRows
private theorem box27689_0_gram11_run0_eq : (box27689_0_gram9_right.bind (run row27689Orientation.signs 32 0x52b6b265b574b2735273b490321021b7b175b265b574b1745273b0725471b49052b6b26575a3b5735273b073b0725371213052b6b375b26575a352a3b083b573a27353714031327043a7a38752b6b37575a3b573807353717031)) = box27689_0_gram11_run0 := by decide +kernel

private def box27689_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram11_run0.bind (run row27689Orientation.signs 13 0x52b6b265b574b2735273b490321021b7b175b265b574b1745273))).map Grid.toRows)
private def box27689_0_gram11_run32 : Option (Grid 12) := box27689_0_gram11_run32Rows.map Grid.ofRows
private theorem box27689_0_gram11_run32_eq : (box27689_0_gram11_run0.bind (run row27689Orientation.signs 13 0x52b6b265b574b2735273b490321021b7b175b265b574b1745273)) = box27689_0_gram11_run32 := by decide +kernel

private theorem box27689_0_gram11_run : box27689_0_gram9_right.bind (run row27689Orientation.signs 45 0x52b6b265b574b2735273b490321021b7b175b265b574b1745273b0725471b49052b6b26575a3b5735273b073b0725371213052b6b375b26575a352a3b083b573a27353714031327043a7a38752b6b37575a3b573807353717031) = box27689_0_gram11_run32 :=
  run_from_eq row27689Orientation.signs 32 13 0x52b6b265b574b2735273b490321021b7b175b265b574b1745273b0725471b49052b6b26575a3b5735273b073b0725371213052b6b375b26575a352a3b083b573a27353714031327043a7a38752b6b37575a3b573807353717031 box27689_0_gram11_run0_eq (box27689_0_gram11_run32_eq)

def box27689_0_gram11 : Tree 12 := .close 45 0x52b6b265b574b2735273b490321021b7b175b265b574b1745273b0725471b49052b6b26575a3b5735273b073b0725371213052b6b375b26575a352a3b083b573a27353714031327043a7a38752b6b37575a3b573807353717031
private theorem box27689_0_gram11_checked : box27689_0_gram11.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box27689_0_gram11_run (by decide +kernel)

def box27689_0_gram9 : Tree 12 := .split 4 0xa471a175b4934371 3 7 (41693238922731) box27689_0_gram10 box27689_0_gram11
private theorem box27689_0_gram9_checked : box27689_0_gram9.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box27689_0_gram9_run box27689_0_gram9_left_eq box27689_0_gram9_right_eq box27689_0_gram10_checked box27689_0_gram11_checked

def box27689_0_gram7 : Tree 12 := .split 6 0xb3754375b5735471b37575a3 1 7 (-85065168438236) box27689_0_gram8 box27689_0_gram9
private theorem box27689_0_gram7_checked : box27689_0_gram7.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box27689_0_gram7_run box27689_0_gram7_left_eq box27689_0_gram7_right_eq box27689_0_gram8_checked box27689_0_gram9_checked

private def box27689_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram6_right.bind (run row27689Orientation.signs 2 0x75a3a387))).map Grid.toRows)
private def box27689_0_gram12_run0 : Option (Grid 12) := box27689_0_gram12_run0Rows.map Grid.ofRows
private theorem box27689_0_gram12_run0_eq : (box27689_0_gram6_right.bind (run row27689Orientation.signs 2 0x75a3a387)) = box27689_0_gram12_run0 := by decide +kernel

private theorem box27689_0_gram12_run : box27689_0_gram6_right.bind (run row27689Orientation.signs 2 0x75a3a387) = box27689_0_gram12_run0 :=
  box27689_0_gram12_run0_eq

private def box27689_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram12_run0 0 0 1 7 (-85065168438236) false).map Grid.toRows)
private def box27689_0_gram12_left : Option (Grid 12) := box27689_0_gram12_leftRows.map Grid.ofRows
private theorem box27689_0_gram12_left_eq : splitChild? row27689Orientation.signs box27689_0_gram12_run0 0 0 1 7 (-85065168438236) false = box27689_0_gram12_left := by decide +kernel

private def box27689_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram12_run0 0 0 1 7 (-85065168438236) true).map Grid.toRows)
private def box27689_0_gram12_right : Option (Grid 12) := box27689_0_gram12_rightRows.map Grid.ofRows
private theorem box27689_0_gram12_right_eq : splitChild? row27689Orientation.signs box27689_0_gram12_run0 0 0 1 7 (-85065168438236) true = box27689_0_gram12_right := by decide +kernel

private def box27689_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram12_left.bind (run row27689Orientation.signs 3 0xa37573517531))).map Grid.toRows)
private def box27689_0_gram13_run0 : Option (Grid 12) := box27689_0_gram13_run0Rows.map Grid.ofRows
private theorem box27689_0_gram13_run0_eq : (box27689_0_gram12_left.bind (run row27689Orientation.signs 3 0xa37573517531)) = box27689_0_gram13_run0 := by decide +kernel

private theorem box27689_0_gram13_run : box27689_0_gram12_left.bind (run row27689Orientation.signs 3 0xa37573517531) = box27689_0_gram13_run0 :=
  box27689_0_gram13_run0_eq

def box27689_0_gram13 : Tree 12 := .close 3 0xa37573517531
private theorem box27689_0_gram13_checked : box27689_0_gram13.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box27689_0_gram13_run (by decide +kernel)

private def box27689_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram12_right.bind (run row27689Orientation.signs 6 0x7051503175a3507353717051))).map Grid.toRows)
private def box27689_0_gram14_run0 : Option (Grid 12) := box27689_0_gram14_run0Rows.map Grid.ofRows
private theorem box27689_0_gram14_run0_eq : (box27689_0_gram12_right.bind (run row27689Orientation.signs 6 0x7051503175a3507353717051)) = box27689_0_gram14_run0 := by decide +kernel

private theorem box27689_0_gram14_run : box27689_0_gram12_right.bind (run row27689Orientation.signs 6 0x7051503175a3507353717051) = box27689_0_gram14_run0 :=
  box27689_0_gram14_run0_eq

private def box27689_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram14_run0 0 0 3 7 (88111547529221) false).map Grid.toRows)
private def box27689_0_gram14_left : Option (Grid 12) := box27689_0_gram14_leftRows.map Grid.ofRows
private theorem box27689_0_gram14_left_eq : splitChild? row27689Orientation.signs box27689_0_gram14_run0 0 0 3 7 (88111547529221) false = box27689_0_gram14_left := by decide +kernel

private def box27689_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram14_run0 0 0 3 7 (88111547529221) true).map Grid.toRows)
private def box27689_0_gram14_right : Option (Grid 12) := box27689_0_gram14_rightRows.map Grid.ofRows
private theorem box27689_0_gram14_right_eq : splitChild? row27689Orientation.signs box27689_0_gram14_run0 0 0 3 7 (88111547529221) true = box27689_0_gram14_right := by decide +kernel

private def box27689_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram14_left.bind (run row27689Orientation.signs 32 0x542142b0b240524021305420321042b732b721b752b6b265b084b574b174b2735273b07254715031403132a0b490215052b6b175b265b17475a3b083b573b273a273b07253714351a051705150314031327052b6b3754375a175b26575a3b57352738073a1535471537170515431503132a052b675a3b573a2735371a0513270a387a187b375a17575a38173537143717031))).map Grid.toRows)
private def box27689_0_gram15_run0 : Option (Grid 12) := box27689_0_gram15_run0Rows.map Grid.ofRows
private theorem box27689_0_gram15_run0_eq : (box27689_0_gram14_left.bind (run row27689Orientation.signs 32 0x542142b0b240524021305420321042b732b721b752b6b265b084b574b174b2735273b07254715031403132a0b490215052b6b175b265b17475a3b083b573b273a273b07253714351a051705150314031327052b6b3754375a175b26575a3b57352738073a1535471537170515431503132a052b675a3b573a2735371a0513270a387a187b375a17575a38173537143717031)) = box27689_0_gram15_run0 := by decide +kernel

private def box27689_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram15_run0.bind (run row27689Orientation.signs 32 0x542142b0b240524021305420321042b732b721b752b6b265b084b574b174b2735273b07254715031403132a0b490215052b6b175b265b17475a3b083b573b273a273b07253714351a0517051503140313270))).map Grid.toRows)
private def box27689_0_gram15_run32 : Option (Grid 12) := box27689_0_gram15_run32Rows.map Grid.ofRows
private theorem box27689_0_gram15_run32_eq : (box27689_0_gram15_run0.bind (run row27689Orientation.signs 32 0x542142b0b240524021305420321042b732b721b752b6b265b084b574b174b2735273b07254715031403132a0b490215052b6b175b265b17475a3b083b573b273a273b07253714351a0517051503140313270)) = box27689_0_gram15_run32 := by decide +kernel

private def box27689_0_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram15_run32.bind (run row27689Orientation.signs 9 0x542142b0b240524021305420321042b732b7))).map Grid.toRows)
private def box27689_0_gram15_run64 : Option (Grid 12) := box27689_0_gram15_run64Rows.map Grid.ofRows
private theorem box27689_0_gram15_run64_eq : (box27689_0_gram15_run32.bind (run row27689Orientation.signs 9 0x542142b0b240524021305420321042b732b7)) = box27689_0_gram15_run64 := by decide +kernel

private theorem box27689_0_gram15_run : box27689_0_gram14_left.bind (run row27689Orientation.signs 73 0x542142b0b240524021305420321042b732b721b752b6b265b084b574b174b2735273b07254715031403132a0b490215052b6b175b265b17475a3b083b573b273a273b07253714351a051705150314031327052b6b3754375a175b26575a3b57352738073a1535471537170515431503132a052b675a3b573a2735371a0513270a387a187b375a17575a38173537143717031) = box27689_0_gram15_run64 :=
  run_from_eq row27689Orientation.signs 32 41 0x542142b0b240524021305420321042b732b721b752b6b265b084b574b174b2735273b07254715031403132a0b490215052b6b175b265b17475a3b083b573b273a273b07253714351a051705150314031327052b6b3754375a175b26575a3b57352738073a1535471537170515431503132a052b675a3b573a2735371a0513270a387a187b375a17575a38173537143717031 box27689_0_gram15_run0_eq (run_from_eq row27689Orientation.signs 32 9 0x542142b0b240524021305420321042b732b721b752b6b265b084b574b174b2735273b07254715031403132a0b490215052b6b175b265b17475a3b083b573b273a273b07253714351a0517051503140313270 box27689_0_gram15_run32_eq (box27689_0_gram15_run64_eq))

def box27689_0_gram15 : Tree 12 := .close 73 0x542142b0b240524021305420321042b732b721b752b6b265b084b574b174b2735273b07254715031403132a0b490215052b6b175b265b17475a3b083b573b273a273b07253714351a051705150314031327052b6b3754375a175b26575a3b57352738073a1535471537170515431503132a052b675a3b573a2735371a0513270a387a187b375a17575a38173537143717031
private theorem box27689_0_gram15_checked : box27689_0_gram15.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box27689_0_gram15_run (by decide +kernel)

private def box27689_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram14_right.bind (run row27689Orientation.signs 4 0x87a5857353717531))).map Grid.toRows)
private def box27689_0_gram16_run0 : Option (Grid 12) := box27689_0_gram16_run0Rows.map Grid.ofRows
private theorem box27689_0_gram16_run0_eq : (box27689_0_gram14_right.bind (run row27689Orientation.signs 4 0x87a5857353717531)) = box27689_0_gram16_run0 := by decide +kernel

private theorem box27689_0_gram16_run : box27689_0_gram14_right.bind (run row27689Orientation.signs 4 0x87a5857353717531) = box27689_0_gram16_run0 :=
  box27689_0_gram16_run0_eq

def box27689_0_gram16 : Tree 12 := .close 4 0x87a5857353717531
private theorem box27689_0_gram16_checked : box27689_0_gram16.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box27689_0_gram16_run (by decide +kernel)

def box27689_0_gram14 : Tree 12 := .split 6 0x7051503175a3507353717051 3 7 (88111547529221) box27689_0_gram15 box27689_0_gram16
private theorem box27689_0_gram14_checked : box27689_0_gram14.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box27689_0_gram14_run box27689_0_gram14_left_eq box27689_0_gram14_right_eq box27689_0_gram15_checked box27689_0_gram16_checked

def box27689_0_gram12 : Tree 12 := .split 2 0x75a3a387 1 7 (-85065168438236) box27689_0_gram13 box27689_0_gram14
private theorem box27689_0_gram12_checked : box27689_0_gram12.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box27689_0_gram12_run box27689_0_gram12_left_eq box27689_0_gram12_right_eq box27689_0_gram13_checked box27689_0_gram14_checked

def box27689_0_gram6 : Tree 12 := .split 0 0x0 3 7 (64902393225976) box27689_0_gram7 box27689_0_gram12
private theorem box27689_0_gram6_checked : box27689_0_gram6.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box27689_0_gram6_run box27689_0_gram6_left_eq box27689_0_gram6_right_eq box27689_0_gram7_checked box27689_0_gram12_checked

private def box27689_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram5_right.bind (run row27689Orientation.signs 2 0xa471a187))).map Grid.toRows)
private def box27689_0_gram17_run0 : Option (Grid 12) := box27689_0_gram17_run0Rows.map Grid.ofRows
private theorem box27689_0_gram17_run0_eq : (box27689_0_gram5_right.bind (run row27689Orientation.signs 2 0xa471a187)) = box27689_0_gram17_run0 := by decide +kernel

private theorem box27689_0_gram17_run : box27689_0_gram5_right.bind (run row27689Orientation.signs 2 0xa471a187) = box27689_0_gram17_run0 :=
  box27689_0_gram17_run0_eq

private def box27689_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram17_run0 0 0 3 7 (64902393225976) false).map Grid.toRows)
private def box27689_0_gram17_left : Option (Grid 12) := box27689_0_gram17_leftRows.map Grid.ofRows
private theorem box27689_0_gram17_left_eq : splitChild? row27689Orientation.signs box27689_0_gram17_run0 0 0 3 7 (64902393225976) false = box27689_0_gram17_left := by decide +kernel

private def box27689_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram17_run0 0 0 3 7 (64902393225976) true).map Grid.toRows)
private def box27689_0_gram17_right : Option (Grid 12) := box27689_0_gram17_rightRows.map Grid.ofRows
private theorem box27689_0_gram17_right_eq : splitChild? row27689Orientation.signs box27689_0_gram17_run0 0 0 3 7 (64902393225976) true = box27689_0_gram17_right := by decide +kernel

private def box27689_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram17_left.bind (run row27689Orientation.signs 11 0xb173b17575a3b573b1735371327043a7b37575a37031))).map Grid.toRows)
private def box27689_0_gram18_run0 : Option (Grid 12) := box27689_0_gram18_run0Rows.map Grid.ofRows
private theorem box27689_0_gram18_run0_eq : (box27689_0_gram17_left.bind (run row27689Orientation.signs 11 0xb173b17575a3b573b1735371327043a7b37575a37031)) = box27689_0_gram18_run0 := by decide +kernel

private theorem box27689_0_gram18_run : box27689_0_gram17_left.bind (run row27689Orientation.signs 11 0xb173b17575a3b573b1735371327043a7b37575a37031) = box27689_0_gram18_run0 :=
  box27689_0_gram18_run0_eq

private def box27689_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram18_run0 0 0 1 7 (-37428308195352) false).map Grid.toRows)
private def box27689_0_gram18_left : Option (Grid 12) := box27689_0_gram18_leftRows.map Grid.ofRows
private theorem box27689_0_gram18_left_eq : splitChild? row27689Orientation.signs box27689_0_gram18_run0 0 0 1 7 (-37428308195352) false = box27689_0_gram18_left := by decide +kernel

private def box27689_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram18_run0 0 0 1 7 (-37428308195352) true).map Grid.toRows)
private def box27689_0_gram18_right : Option (Grid 12) := box27689_0_gram18_rightRows.map Grid.ofRows
private theorem box27689_0_gram18_right_eq : splitChild? row27689Orientation.signs box27689_0_gram18_run0 0 0 1 7 (-37428308195352) true = box27689_0_gram18_right := by decide +kernel

private def box27689_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram18_left.bind (run row27689Orientation.signs 32 0x715275322130321021b752b6b265b184b2735273b571b4902130321021b752b6b265b1845273b072b571b4902130321052b6b265b1842173b072b571b49021303210b265b18452732173b072b49021303210b265b08352732173b07221303210b26552732173b57132702130b173705150414031327043b952b6b37575a38073b5715471537143717031))).map Grid.toRows)
private def box27689_0_gram19_run0 : Option (Grid 12) := box27689_0_gram19_run0Rows.map Grid.ofRows
private theorem box27689_0_gram19_run0_eq : (box27689_0_gram18_left.bind (run row27689Orientation.signs 32 0x715275322130321021b752b6b265b184b2735273b571b4902130321021b752b6b265b1845273b072b571b4902130321052b6b265b1842173b072b571b49021303210b265b18452732173b072b49021303210b265b08352732173b07221303210b26552732173b57132702130b173705150414031327043b952b6b37575a38073b5715471537143717031)) = box27689_0_gram19_run0 := by decide +kernel

private def box27689_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram19_run0.bind (run row27689Orientation.signs 32 0x715275322130321021b752b6b265b184b2735273b571b4902130321021b752b6b265b1845273b072b571b4902130321052b6b265b1842173b072b571b49021303210b265b18452732173))).map Grid.toRows)
private def box27689_0_gram19_run32 : Option (Grid 12) := box27689_0_gram19_run32Rows.map Grid.ofRows
private theorem box27689_0_gram19_run32_eq : (box27689_0_gram19_run0.bind (run row27689Orientation.signs 32 0x715275322130321021b752b6b265b184b2735273b571b4902130321021b752b6b265b1845273b072b571b4902130321052b6b265b1842173b072b571b49021303210b265b18452732173)) = box27689_0_gram19_run32 := by decide +kernel

private def box27689_0_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram19_run32.bind (run row27689Orientation.signs 5 0x715275322130321021b7))).map Grid.toRows)
private def box27689_0_gram19_run64 : Option (Grid 12) := box27689_0_gram19_run64Rows.map Grid.ofRows
private theorem box27689_0_gram19_run64_eq : (box27689_0_gram19_run32.bind (run row27689Orientation.signs 5 0x715275322130321021b7)) = box27689_0_gram19_run64 := by decide +kernel

private theorem box27689_0_gram19_run : box27689_0_gram18_left.bind (run row27689Orientation.signs 69 0x715275322130321021b752b6b265b184b2735273b571b4902130321021b752b6b265b1845273b072b571b4902130321052b6b265b1842173b072b571b49021303210b265b18452732173b072b49021303210b265b08352732173b07221303210b26552732173b57132702130b173705150414031327043b952b6b37575a38073b5715471537143717031) = box27689_0_gram19_run64 :=
  run_from_eq row27689Orientation.signs 32 37 0x715275322130321021b752b6b265b184b2735273b571b4902130321021b752b6b265b1845273b072b571b4902130321052b6b265b1842173b072b571b49021303210b265b18452732173b072b49021303210b265b08352732173b07221303210b26552732173b57132702130b173705150414031327043b952b6b37575a38073b5715471537143717031 box27689_0_gram19_run0_eq (run_from_eq row27689Orientation.signs 32 5 0x715275322130321021b752b6b265b184b2735273b571b4902130321021b752b6b265b1845273b072b571b4902130321052b6b265b1842173b072b571b49021303210b265b18452732173 box27689_0_gram19_run32_eq (box27689_0_gram19_run64_eq))

def box27689_0_gram19 : Tree 12 := .close 69 0x715275322130321021b752b6b265b184b2735273b571b4902130321021b752b6b265b1845273b072b571b4902130321052b6b265b1842173b072b571b49021303210b265b18452732173b072b49021303210b265b08352732173b07221303210b26552732173b57132702130b173705150414031327043b952b6b37575a38073b5715471537143717031
private theorem box27689_0_gram19_checked : box27689_0_gram19.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box27689_0_gram19_run (by decide +kernel)

private def box27689_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram18_right.bind (run row27689Orientation.signs 9 0x52b6b2655273b5715371b271213032102173))).map Grid.toRows)
private def box27689_0_gram20_run0 : Option (Grid 12) := box27689_0_gram20_run0Rows.map Grid.ofRows
private theorem box27689_0_gram20_run0_eq : (box27689_0_gram18_right.bind (run row27689Orientation.signs 9 0x52b6b2655273b5715371b271213032102173)) = box27689_0_gram20_run0 := by decide +kernel

private theorem box27689_0_gram20_run : box27689_0_gram18_right.bind (run row27689Orientation.signs 9 0x52b6b2655273b5715371b271213032102173) = box27689_0_gram20_run0 :=
  box27689_0_gram20_run0_eq

def box27689_0_gram20 : Tree 12 := .close 9 0x52b6b2655273b5715371b271213032102173
private theorem box27689_0_gram20_checked : box27689_0_gram20.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box27689_0_gram20_run (by decide +kernel)

def box27689_0_gram18 : Tree 12 := .split 11 0xb173b17575a3b573b1735371327043a7b37575a37031 1 7 (-37428308195352) box27689_0_gram19 box27689_0_gram20
private theorem box27689_0_gram18_checked : box27689_0_gram18.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box27689_0_gram18_run box27689_0_gram18_left_eq box27689_0_gram18_right_eq box27689_0_gram19_checked box27689_0_gram20_checked

private def box27689_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram17_right.bind (run row27689Orientation.signs 2 0x75a3a387))).map Grid.toRows)
private def box27689_0_gram21_run0 : Option (Grid 12) := box27689_0_gram21_run0Rows.map Grid.ofRows
private theorem box27689_0_gram21_run0_eq : (box27689_0_gram17_right.bind (run row27689Orientation.signs 2 0x75a3a387)) = box27689_0_gram21_run0 := by decide +kernel

private theorem box27689_0_gram21_run : box27689_0_gram17_right.bind (run row27689Orientation.signs 2 0x75a3a387) = box27689_0_gram21_run0 :=
  box27689_0_gram21_run0_eq

private def box27689_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram21_run0 0 0 1 7 (-37428308195352) false).map Grid.toRows)
private def box27689_0_gram21_left : Option (Grid 12) := box27689_0_gram21_leftRows.map Grid.ofRows
private theorem box27689_0_gram21_left_eq : splitChild? row27689Orientation.signs box27689_0_gram21_run0 0 0 1 7 (-37428308195352) false = box27689_0_gram21_left := by decide +kernel

private def box27689_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram21_run0 0 0 1 7 (-37428308195352) true).map Grid.toRows)
private def box27689_0_gram21_right : Option (Grid 12) := box27689_0_gram21_rightRows.map Grid.ofRows
private theorem box27689_0_gram21_right_eq : splitChild? row27689Orientation.signs box27689_0_gram21_run0 0 0 1 7 (-37428308195352) true = box27689_0_gram21_right := by decide +kernel

private def box27689_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram21_left.bind (run row27689Orientation.signs 1 0x97b4))).map Grid.toRows)
private def box27689_0_gram22_run0 : Option (Grid 12) := box27689_0_gram22_run0Rows.map Grid.ofRows
private theorem box27689_0_gram22_run0_eq : (box27689_0_gram21_left.bind (run row27689Orientation.signs 1 0x97b4)) = box27689_0_gram22_run0 := by decide +kernel

private theorem box27689_0_gram22_run : box27689_0_gram21_left.bind (run row27689Orientation.signs 1 0x97b4) = box27689_0_gram22_run0 :=
  box27689_0_gram22_run0_eq

private def box27689_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram22_run0 0 0 3 7 (88111547529221) false).map Grid.toRows)
private def box27689_0_gram22_left : Option (Grid 12) := box27689_0_gram22_leftRows.map Grid.ofRows
private theorem box27689_0_gram22_left_eq : splitChild? row27689Orientation.signs box27689_0_gram22_run0 0 0 3 7 (88111547529221) false = box27689_0_gram22_left := by decide +kernel

private def box27689_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram22_run0 0 0 3 7 (88111547529221) true).map Grid.toRows)
private def box27689_0_gram22_right : Option (Grid 12) := box27689_0_gram22_rightRows.map Grid.ofRows
private theorem box27689_0_gram22_right_eq : splitChild? row27689Orientation.signs box27689_0_gram22_run0 0 0 3 7 (88111547529221) true = box27689_0_gram22_right := by decide +kernel

private def box27689_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram22_left.bind (run row27689Orientation.signs 21 0x52b652a3b573b273a273537132a0b37575a3b573a273a073a0513270a387a187a17575a3817350737031))).map Grid.toRows)
private def box27689_0_gram23_run0 : Option (Grid 12) := box27689_0_gram23_run0Rows.map Grid.ofRows
private theorem box27689_0_gram23_run0_eq : (box27689_0_gram22_left.bind (run row27689Orientation.signs 21 0x52b652a3b573b273a273537132a0b37575a3b573a273a073a0513270a387a187a17575a3817350737031)) = box27689_0_gram23_run0 := by decide +kernel

private theorem box27689_0_gram23_run : box27689_0_gram22_left.bind (run row27689Orientation.signs 21 0x52b652a3b573b273a273537132a0b37575a3b573a273a073a0513270a387a187a17575a3817350737031) = box27689_0_gram23_run0 :=
  box27689_0_gram23_run0_eq

def box27689_0_gram23 : Tree 12 := .close 21 0x52b652a3b573b273a273537132a0b37575a3b573a273a073a0513270a387a187a17575a3817350737031
private theorem box27689_0_gram23_checked : box27689_0_gram23.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box27689_0_gram23_run (by decide +kernel)

private def box27689_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram22_right.bind (run row27689Orientation.signs 20 0x52b652a3b573b2a8ba93827332a0a940b37575a3a973a073a051a387a187a175a974817350737031))).map Grid.toRows)
private def box27689_0_gram24_run0 : Option (Grid 12) := box27689_0_gram24_run0Rows.map Grid.ofRows
private theorem box27689_0_gram24_run0_eq : (box27689_0_gram22_right.bind (run row27689Orientation.signs 20 0x52b652a3b573b2a8ba93827332a0a940b37575a3a973a073a051a387a187a175a974817350737031)) = box27689_0_gram24_run0 := by decide +kernel

private theorem box27689_0_gram24_run : box27689_0_gram22_right.bind (run row27689Orientation.signs 20 0x52b652a3b573b2a8ba93827332a0a940b37575a3a973a073a051a387a187a175a974817350737031) = box27689_0_gram24_run0 :=
  box27689_0_gram24_run0_eq

def box27689_0_gram24 : Tree 12 := .close 20 0x52b652a3b573b2a8ba93827332a0a940b37575a3a973a073a051a387a187a175a974817350737031
private theorem box27689_0_gram24_checked : box27689_0_gram24.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box27689_0_gram24_run (by decide +kernel)

def box27689_0_gram22 : Tree 12 := .split 1 0x97b4 3 7 (88111547529221) box27689_0_gram23 box27689_0_gram24
private theorem box27689_0_gram22_checked : box27689_0_gram22.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram21_left = true :=
  Tree.checkToFrom_split_eq box27689_0_gram22_run box27689_0_gram22_left_eq box27689_0_gram22_right_eq box27689_0_gram23_checked box27689_0_gram24_checked

private def box27689_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram21_right.bind (run row27689Orientation.signs 2 0x81747031))).map Grid.toRows)
private def box27689_0_gram25_run0 : Option (Grid 12) := box27689_0_gram25_run0Rows.map Grid.ofRows
private theorem box27689_0_gram25_run0_eq : (box27689_0_gram21_right.bind (run row27689Orientation.signs 2 0x81747031)) = box27689_0_gram25_run0 := by decide +kernel

private theorem box27689_0_gram25_run : box27689_0_gram21_right.bind (run row27689Orientation.signs 2 0x81747031) = box27689_0_gram25_run0 :=
  box27689_0_gram25_run0_eq

private def box27689_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram25_run0 0 0 3 7 (87457208856032) false).map Grid.toRows)
private def box27689_0_gram25_left : Option (Grid 12) := box27689_0_gram25_leftRows.map Grid.ofRows
private theorem box27689_0_gram25_left_eq : splitChild? row27689Orientation.signs box27689_0_gram25_run0 0 0 3 7 (87457208856032) false = box27689_0_gram25_left := by decide +kernel

private def box27689_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram25_run0 0 0 3 7 (87457208856032) true).map Grid.toRows)
private def box27689_0_gram25_right : Option (Grid 12) := box27689_0_gram25_rightRows.map Grid.ofRows
private theorem box27689_0_gram25_right_eq : splitChild? row27689Orientation.signs box27689_0_gram25_run0 0 0 3 7 (87457208856032) true = box27689_0_gram25_right := by decide +kernel

private def box27689_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram25_left.bind (run row27689Orientation.signs 12 0x52b652a3b273a2733210a387b37575a3b573217353713270))).map Grid.toRows)
private def box27689_0_gram26_run0 : Option (Grid 12) := box27689_0_gram26_run0Rows.map Grid.ofRows
private theorem box27689_0_gram26_run0_eq : (box27689_0_gram25_left.bind (run row27689Orientation.signs 12 0x52b652a3b273a2733210a387b37575a3b573217353713270)) = box27689_0_gram26_run0 := by decide +kernel

private theorem box27689_0_gram26_run : box27689_0_gram25_left.bind (run row27689Orientation.signs 12 0x52b652a3b273a2733210a387b37575a3b573217353713270) = box27689_0_gram26_run0 :=
  box27689_0_gram26_run0_eq

def box27689_0_gram26 : Tree 12 := .close 12 0x52b652a3b273a2733210a387b37575a3b573217353713270
private theorem box27689_0_gram26_checked : box27689_0_gram26.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box27689_0_gram26_run (by decide +kernel)

private def box27689_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram25_right.bind (run row27689Orientation.signs 2 0x81747183))).map Grid.toRows)
private def box27689_0_gram27_run0 : Option (Grid 12) := box27689_0_gram27_run0Rows.map Grid.ofRows
private theorem box27689_0_gram27_run0_eq : (box27689_0_gram25_right.bind (run row27689Orientation.signs 2 0x81747183)) = box27689_0_gram27_run0 := by decide +kernel

private theorem box27689_0_gram27_run : box27689_0_gram25_right.bind (run row27689Orientation.signs 2 0x81747183) = box27689_0_gram27_run0 :=
  box27689_0_gram27_run0_eq

def box27689_0_gram27 : Tree 12 := .close 2 0x81747183
private theorem box27689_0_gram27_checked : box27689_0_gram27.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box27689_0_gram27_run (by decide +kernel)

def box27689_0_gram25 : Tree 12 := .split 2 0x81747031 3 7 (87457208856032) box27689_0_gram26 box27689_0_gram27
private theorem box27689_0_gram25_checked : box27689_0_gram25.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box27689_0_gram25_run box27689_0_gram25_left_eq box27689_0_gram25_right_eq box27689_0_gram26_checked box27689_0_gram27_checked

def box27689_0_gram21 : Tree 12 := .split 2 0x75a3a387 1 7 (-37428308195352) box27689_0_gram22 box27689_0_gram25
private theorem box27689_0_gram21_checked : box27689_0_gram21.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box27689_0_gram21_run box27689_0_gram21_left_eq box27689_0_gram21_right_eq box27689_0_gram22_checked box27689_0_gram25_checked

def box27689_0_gram17 : Tree 12 := .split 2 0xa471a187 3 7 (64902393225976) box27689_0_gram18 box27689_0_gram21
private theorem box27689_0_gram17_checked : box27689_0_gram17.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box27689_0_gram17_run box27689_0_gram17_left_eq box27689_0_gram17_right_eq box27689_0_gram18_checked box27689_0_gram21_checked

def box27689_0_gram5 : Tree 12 := .split 0 0x0 1 7 (-61246738316794) box27689_0_gram6 box27689_0_gram17
private theorem box27689_0_gram5_checked : box27689_0_gram5.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box27689_0_gram5_run box27689_0_gram5_left_eq box27689_0_gram5_right_eq box27689_0_gram6_checked box27689_0_gram17_checked

private theorem box27689_0_gram28_run : box27689_0_gram4_right.bind (run row27689Orientation.signs 0 0x0) = box27689_0_gram4_right :=
  run_from_zero row27689Orientation.signs 0 box27689_0_gram4_right

private def box27689_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram4_right 0 0 1 7 (-61246738316794) false).map Grid.toRows)
private def box27689_0_gram28_left : Option (Grid 12) := box27689_0_gram28_leftRows.map Grid.ofRows
private theorem box27689_0_gram28_left_eq : splitChild? row27689Orientation.signs box27689_0_gram4_right 0 0 1 7 (-61246738316794) false = box27689_0_gram28_left := by decide +kernel

private def box27689_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram4_right 0 0 1 7 (-61246738316794) true).map Grid.toRows)
private def box27689_0_gram28_right : Option (Grid 12) := box27689_0_gram28_rightRows.map Grid.ofRows
private theorem box27689_0_gram28_right_eq : splitChild? row27689Orientation.signs box27689_0_gram4_right 0 0 1 7 (-61246738316794) true = box27689_0_gram28_right := by decide +kernel

private def box27689_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram28_left.bind (run row27689Orientation.signs 12 0x207575a3758373212130321085a7213075a885a732717531))).map Grid.toRows)
private def box27689_0_gram29_run0 : Option (Grid 12) := box27689_0_gram29_run0Rows.map Grid.ofRows
private theorem box27689_0_gram29_run0_eq : (box27689_0_gram28_left.bind (run row27689Orientation.signs 12 0x207575a3758373212130321085a7213075a885a732717531)) = box27689_0_gram29_run0 := by decide +kernel

private theorem box27689_0_gram29_run : box27689_0_gram28_left.bind (run row27689Orientation.signs 12 0x207575a3758373212130321085a7213075a885a732717531) = box27689_0_gram29_run0 :=
  box27689_0_gram29_run0_eq

def box27689_0_gram29 : Tree 12 := .close 12 0x207575a3758373212130321085a7213075a885a732717531
private theorem box27689_0_gram29_checked : box27689_0_gram29.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box27689_0_gram29_run (by decide +kernel)

private def box27689_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram28_right.bind (run row27689Orientation.signs 1 0xa187))).map Grid.toRows)
private def box27689_0_gram30_run0 : Option (Grid 12) := box27689_0_gram30_run0Rows.map Grid.ofRows
private theorem box27689_0_gram30_run0_eq : (box27689_0_gram28_right.bind (run row27689Orientation.signs 1 0xa187)) = box27689_0_gram30_run0 := by decide +kernel

private theorem box27689_0_gram30_run : box27689_0_gram28_right.bind (run row27689Orientation.signs 1 0xa187) = box27689_0_gram30_run0 :=
  box27689_0_gram30_run0_eq

private def box27689_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram30_run0 0 0 3 7 (157739010438956) false).map Grid.toRows)
private def box27689_0_gram30_left : Option (Grid 12) := box27689_0_gram30_leftRows.map Grid.ofRows
private theorem box27689_0_gram30_left_eq : splitChild? row27689Orientation.signs box27689_0_gram30_run0 0 0 3 7 (157739010438956) false = box27689_0_gram30_left := by decide +kernel

private def box27689_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram30_run0 0 0 3 7 (157739010438956) true).map Grid.toRows)
private def box27689_0_gram30_right : Option (Grid 12) := box27689_0_gram30_rightRows.map Grid.ofRows
private theorem box27689_0_gram30_right_eq : splitChild? row27689Orientation.signs box27689_0_gram30_run0 0 0 3 7 (157739010438956) true = box27689_0_gram30_right := by decide +kernel

private def box27689_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram30_left.bind (run row27689Orientation.signs 2 0x82738073))).map Grid.toRows)
private def box27689_0_gram31_run0 : Option (Grid 12) := box27689_0_gram31_run0Rows.map Grid.ofRows
private theorem box27689_0_gram31_run0_eq : (box27689_0_gram30_left.bind (run row27689Orientation.signs 2 0x82738073)) = box27689_0_gram31_run0 := by decide +kernel

private theorem box27689_0_gram31_run : box27689_0_gram30_left.bind (run row27689Orientation.signs 2 0x82738073) = box27689_0_gram31_run0 :=
  box27689_0_gram31_run0_eq

private def box27689_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram31_run0 0 0 1 7 (-37428308195352) false).map Grid.toRows)
private def box27689_0_gram31_left : Option (Grid 12) := box27689_0_gram31_leftRows.map Grid.ofRows
private theorem box27689_0_gram31_left_eq : splitChild? row27689Orientation.signs box27689_0_gram31_run0 0 0 1 7 (-37428308195352) false = box27689_0_gram31_left := by decide +kernel

private def box27689_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram31_run0 0 0 1 7 (-37428308195352) true).map Grid.toRows)
private def box27689_0_gram31_right : Option (Grid 12) := box27689_0_gram31_rightRows.map Grid.ofRows
private theorem box27689_0_gram31_right_eq : splitChild? row27689Orientation.signs box27689_0_gram31_run0 0 0 1 7 (-37428308195352) true = box27689_0_gram31_right := by decide +kernel

private def box27689_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram31_left.bind (run row27689Orientation.signs 13 0x50435471a175a97475a375a195415431a1879143437132719731))).map Grid.toRows)
private def box27689_0_gram32_run0 : Option (Grid 12) := box27689_0_gram32_run0Rows.map Grid.ofRows
private theorem box27689_0_gram32_run0_eq : (box27689_0_gram31_left.bind (run row27689Orientation.signs 13 0x50435471a175a97475a375a195415431a1879143437132719731)) = box27689_0_gram32_run0 := by decide +kernel

private theorem box27689_0_gram32_run : box27689_0_gram31_left.bind (run row27689Orientation.signs 13 0x50435471a175a97475a375a195415431a1879143437132719731) = box27689_0_gram32_run0 :=
  box27689_0_gram32_run0_eq

private def box27689_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram32_run0 0 0 3 7 (134529856135711) false).map Grid.toRows)
private def box27689_0_gram32_left : Option (Grid 12) := box27689_0_gram32_leftRows.map Grid.ofRows
private theorem box27689_0_gram32_left_eq : splitChild? row27689Orientation.signs box27689_0_gram32_run0 0 0 3 7 (134529856135711) false = box27689_0_gram32_left := by decide +kernel

private def box27689_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_0_gram32_run0 0 0 3 7 (134529856135711) true).map Grid.toRows)
private def box27689_0_gram32_right : Option (Grid 12) := box27689_0_gram32_rightRows.map Grid.ofRows
private theorem box27689_0_gram32_right_eq : splitChild? row27689Orientation.signs box27689_0_gram32_run0 0 0 3 7 (134529856135711) true = box27689_0_gram32_right := by decide +kernel

private def box27689_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram32_left.bind (run row27689Orientation.signs 28 0x52b652a3b28153712180b597b197b17597a395a375a3b193a973b573827332a0a940a387b37575a3a0738073a45395718271a05170517031))).map Grid.toRows)
private def box27689_0_gram33_run0 : Option (Grid 12) := box27689_0_gram33_run0Rows.map Grid.ofRows
private theorem box27689_0_gram33_run0_eq : (box27689_0_gram32_left.bind (run row27689Orientation.signs 28 0x52b652a3b28153712180b597b197b17597a395a375a3b193a973b573827332a0a940a387b37575a3a0738073a45395718271a05170517031)) = box27689_0_gram33_run0 := by decide +kernel

private theorem box27689_0_gram33_run : box27689_0_gram32_left.bind (run row27689Orientation.signs 28 0x52b652a3b28153712180b597b197b17597a395a375a3b193a973b573827332a0a940a387b37575a3a0738073a45395718271a05170517031) = box27689_0_gram33_run0 :=
  box27689_0_gram33_run0_eq

def box27689_0_gram33 : Tree 12 := .close 28 0x52b652a3b28153712180b597b197b17597a395a375a3b193a973b573827332a0a940a387b37575a3a0738073a45395718271a05170517031
private theorem box27689_0_gram33_checked : box27689_0_gram33.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box27689_0_gram33_run (by decide +kernel)

private def box27689_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram32_right.bind (run row27689Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27689_0_gram34_run0 : Option (Grid 12) := box27689_0_gram34_run0Rows.map Grid.ofRows
private theorem box27689_0_gram34_run0_eq : (box27689_0_gram32_right.bind (run row27689Orientation.signs 2 0xa1757531)) = box27689_0_gram34_run0 := by decide +kernel

private theorem box27689_0_gram34_run : box27689_0_gram32_right.bind (run row27689Orientation.signs 2 0xa1757531) = box27689_0_gram34_run0 :=
  box27689_0_gram34_run0_eq

def box27689_0_gram34 : Tree 12 := .close 2 0xa1757531
private theorem box27689_0_gram34_checked : box27689_0_gram34.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box27689_0_gram34_run (by decide +kernel)

def box27689_0_gram32 : Tree 12 := .split 13 0x50435471a175a97475a375a195415431a1879143437132719731 3 7 (134529856135711) box27689_0_gram33 box27689_0_gram34
private theorem box27689_0_gram32_checked : box27689_0_gram32.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram31_left = true :=
  Tree.checkToFrom_split_eq box27689_0_gram32_run box27689_0_gram32_left_eq box27689_0_gram32_right_eq box27689_0_gram33_checked box27689_0_gram34_checked

private def box27689_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram31_right.bind (run row27689Orientation.signs 23 0x108380a28271a0512180a17550a35043a08275a154a1a0818271a05180312180a187a17481748043504343718271))).map Grid.toRows)
private def box27689_0_gram35_run0 : Option (Grid 12) := box27689_0_gram35_run0Rows.map Grid.ofRows
private theorem box27689_0_gram35_run0_eq : (box27689_0_gram31_right.bind (run row27689Orientation.signs 23 0x108380a28271a0512180a17550a35043a08275a154a1a0818271a05180312180a187a17481748043504343718271)) = box27689_0_gram35_run0 := by decide +kernel

private theorem box27689_0_gram35_run : box27689_0_gram31_right.bind (run row27689Orientation.signs 23 0x108380a28271a0512180a17550a35043a08275a154a1a0818271a05180312180a187a17481748043504343718271) = box27689_0_gram35_run0 :=
  box27689_0_gram35_run0_eq

def box27689_0_gram35 : Tree 12 := .close 23 0x108380a28271a0512180a17550a35043a08275a154a1a0818271a05180312180a187a17481748043504343718271
private theorem box27689_0_gram35_checked : box27689_0_gram35.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box27689_0_gram35_run (by decide +kernel)

def box27689_0_gram31 : Tree 12 := .split 2 0x82738073 1 7 (-37428308195352) box27689_0_gram32 box27689_0_gram35
private theorem box27689_0_gram31_checked : box27689_0_gram31.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram30_left = true :=
  Tree.checkToFrom_split_eq box27689_0_gram31_run box27689_0_gram31_left_eq box27689_0_gram31_right_eq box27689_0_gram32_checked box27689_0_gram35_checked

private def box27689_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_0_gram30_right.bind (run row27689Orientation.signs 6 0x713071a5a175709375317031))).map Grid.toRows)
private def box27689_0_gram36_run0 : Option (Grid 12) := box27689_0_gram36_run0Rows.map Grid.ofRows
private theorem box27689_0_gram36_run0_eq : (box27689_0_gram30_right.bind (run row27689Orientation.signs 6 0x713071a5a175709375317031)) = box27689_0_gram36_run0 := by decide +kernel

private theorem box27689_0_gram36_run : box27689_0_gram30_right.bind (run row27689Orientation.signs 6 0x713071a5a175709375317031) = box27689_0_gram36_run0 :=
  box27689_0_gram36_run0_eq

def box27689_0_gram36 : Tree 12 := .close 6 0x713071a5a175709375317031
private theorem box27689_0_gram36_checked : box27689_0_gram36.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box27689_0_gram36_run (by decide +kernel)

def box27689_0_gram30 : Tree 12 := .split 1 0xa187 3 7 (157739010438956) box27689_0_gram31 box27689_0_gram36
private theorem box27689_0_gram30_checked : box27689_0_gram30.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram28_right = true :=
  Tree.checkToFrom_split_eq box27689_0_gram30_run box27689_0_gram30_left_eq box27689_0_gram30_right_eq box27689_0_gram31_checked box27689_0_gram36_checked

def box27689_0_gram28 : Tree 12 := .split 0 0x0 1 7 (-61246738316794) box27689_0_gram29 box27689_0_gram30
private theorem box27689_0_gram28_checked : box27689_0_gram28.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27689_0_gram28_run box27689_0_gram28_left_eq box27689_0_gram28_right_eq box27689_0_gram29_checked box27689_0_gram30_checked

def box27689_0_gram4 : Tree 12 := .split 0 0x0 3 7 (111320701832466) box27689_0_gram5 box27689_0_gram28
private theorem box27689_0_gram4_checked : box27689_0_gram4.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27689_0_gram4_run box27689_0_gram4_left_eq box27689_0_gram4_right_eq box27689_0_gram5_checked box27689_0_gram28_checked

def box27689_0_gram0 : Tree 12 := .split 6 0x75a252a32130321021303210 1 7 (-108883598559678) box27689_0_gram1 box27689_0_gram4
private theorem box27689_0_gram0_checked : box27689_0_gram0.checkToFrom row27689Orientation.signs (fun _ => false) box27689_0_start = true :=
  Tree.checkToFrom_split_eq box27689_0_gram0_run box27689_0_gram0_left_eq box27689_0_gram0_right_eq box27689_0_gram1_checked box27689_0_gram4_checked

def box27689_0 : CoherenceTree 12 := .box box27689_0_gram0

theorem box27689_0_checked : box27689_0.withAngles row27689Pattern row27689Orientation.signs row27689Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27689Pattern) (s := row27689Orientation.signs) (cuts := row27689Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27689_0_gram0)
    box27689_0_start_eq box27689_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
