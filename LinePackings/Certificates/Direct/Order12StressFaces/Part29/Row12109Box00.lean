module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12109 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12109_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12109Pattern row12109Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12109_0_start : Option (Grid 12) := box12109_0_startRows.map Grid.ofRows
private theorem box12109_0_start_eq : (some (angleStart row12109Pattern row12109Cuts (203787883138514, 204157319045446))) = box12109_0_start := by decide +kernel

private def box12109_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_0_start.bind (run row12109Orientation.signs 10 0x32102130321021303210213032105194917475a3))).map Grid.toRows)
private def box12109_0_gram0_run0 : Option (Grid 12) := box12109_0_gram0_run0Rows.map Grid.ofRows
private theorem box12109_0_gram0_run0_eq : (box12109_0_start.bind (run row12109Orientation.signs 10 0x32102130321021303210213032105194917475a3)) = box12109_0_gram0_run0 := by decide +kernel

private theorem box12109_0_gram0_run : box12109_0_start.bind (run row12109Orientation.signs 10 0x32102130321021303210213032105194917475a3) = box12109_0_gram0_run0 :=
  box12109_0_gram0_run0_eq

private def box12109_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_0_gram0_run0 0 0 2 8 (-108883598559678) false).map Grid.toRows)
private def box12109_0_gram0_left : Option (Grid 12) := box12109_0_gram0_leftRows.map Grid.ofRows
private theorem box12109_0_gram0_left_eq : splitChild? row12109Orientation.signs box12109_0_gram0_run0 0 0 2 8 (-108883598559678) false = box12109_0_gram0_left := by decide +kernel

private def box12109_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_0_gram0_run0 0 0 2 8 (-108883598559678) true).map Grid.toRows)
private def box12109_0_gram0_right : Option (Grid 12) := box12109_0_gram0_rightRows.map Grid.ofRows
private theorem box12109_0_gram0_right_eq : splitChild? row12109Orientation.signs box12109_0_gram0_run0 0 0 2 8 (-108883598559678) true = box12109_0_gram0_right := by decide +kernel

private def box12109_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_0_gram0_left.bind (run row12109Orientation.signs 3 0x92b672b6b285))).map Grid.toRows)
private def box12109_0_gram1_run0 : Option (Grid 12) := box12109_0_gram1_run0Rows.map Grid.ofRows
private theorem box12109_0_gram1_run0_eq : (box12109_0_gram0_left.bind (run row12109Orientation.signs 3 0x92b672b6b285)) = box12109_0_gram1_run0 := by decide +kernel

private theorem box12109_0_gram1_run : box12109_0_gram0_left.bind (run row12109Orientation.signs 3 0x92b672b6b285) = box12109_0_gram1_run0 :=
  box12109_0_gram1_run0_eq

private def box12109_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_0_gram1_run0 0 0 2 3 (77580387341304) false).map Grid.toRows)
private def box12109_0_gram1_left : Option (Grid 12) := box12109_0_gram1_leftRows.map Grid.ofRows
private theorem box12109_0_gram1_left_eq : splitChild? row12109Orientation.signs box12109_0_gram1_run0 0 0 2 3 (77580387341304) false = box12109_0_gram1_left := by decide +kernel

private def box12109_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_0_gram1_run0 0 0 2 3 (77580387341304) true).map Grid.toRows)
private def box12109_0_gram1_right : Option (Grid 12) := box12109_0_gram1_rightRows.map Grid.ofRows
private theorem box12109_0_gram1_right_eq : splitChild? row12109Orientation.signs box12109_0_gram1_run0 0 0 2 3 (77580387341304) true = box12109_0_gram1_right := by decide +kernel

private def box12109_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_0_gram1_left.bind (run row12109Orientation.signs 4 0xb296927172832130))).map Grid.toRows)
private def box12109_0_gram2_run0 : Option (Grid 12) := box12109_0_gram2_run0Rows.map Grid.ofRows
private theorem box12109_0_gram2_run0_eq : (box12109_0_gram1_left.bind (run row12109Orientation.signs 4 0xb296927172832130)) = box12109_0_gram2_run0 := by decide +kernel

private theorem box12109_0_gram2_run : box12109_0_gram1_left.bind (run row12109Orientation.signs 4 0xb296927172832130) = box12109_0_gram2_run0 :=
  box12109_0_gram2_run0_eq

private def box12109_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_0_gram2_run0 0 0 2 8 (-156520458802562) false).map Grid.toRows)
private def box12109_0_gram2_left : Option (Grid 12) := box12109_0_gram2_leftRows.map Grid.ofRows
private theorem box12109_0_gram2_left_eq : splitChild? row12109Orientation.signs box12109_0_gram2_run0 0 0 2 8 (-156520458802562) false = box12109_0_gram2_left := by decide +kernel

private def box12109_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_0_gram2_run0 0 0 2 8 (-156520458802562) true).map Grid.toRows)
private def box12109_0_gram2_right : Option (Grid 12) := box12109_0_gram2_rightRows.map Grid.ofRows
private theorem box12109_0_gram2_right_eq : splitChild? row12109Orientation.signs box12109_0_gram2_run0 0 0 2 8 (-156520458802562) true = box12109_0_gram2_right := by decide +kernel

private def box12109_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_0_gram2_left.bind (run row12109Orientation.signs 31 0x81b991b881b7b197b1a491a4a194b4a29172b962a13292714271b1203210a9b742972197b2967283a253b9629271213032102197b2967283b08292717280))).map Grid.toRows)
private def box12109_0_gram3_run0 : Option (Grid 12) := box12109_0_gram3_run0Rows.map Grid.ofRows
private theorem box12109_0_gram3_run0_eq : (box12109_0_gram2_left.bind (run row12109Orientation.signs 31 0x81b991b881b7b197b1a491a4a194b4a29172b962a13292714271b1203210a9b742972197b2967283a253b9629271213032102197b2967283b08292717280)) = box12109_0_gram3_run0 := by decide +kernel

private theorem box12109_0_gram3_run : box12109_0_gram2_left.bind (run row12109Orientation.signs 31 0x81b991b881b7b197b1a491a4a194b4a29172b962a13292714271b1203210a9b742972197b2967283a253b9629271213032102197b2967283b08292717280) = box12109_0_gram3_run0 :=
  box12109_0_gram3_run0_eq

def box12109_0_gram3 : Tree 12 := .close 31 0x81b991b881b7b197b1a491a4a194b4a29172b962a13292714271b1203210a9b742972197b2967283a253b9629271213032102197b2967283b08292717280
private theorem box12109_0_gram3_checked : box12109_0_gram3.checkToFrom row12109Orientation.signs (fun _ => false) box12109_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box12109_0_gram3_run (by decide +kernel)

private def box12109_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_0_gram2_right.bind (run row12109Orientation.signs 19 0xb296b9a4b4a29271427121303210a9b742972197728575b995b89582b962729192b672b6b285))).map Grid.toRows)
private def box12109_0_gram4_run0 : Option (Grid 12) := box12109_0_gram4_run0Rows.map Grid.ofRows
private theorem box12109_0_gram4_run0_eq : (box12109_0_gram2_right.bind (run row12109Orientation.signs 19 0xb296b9a4b4a29271427121303210a9b742972197728575b995b89582b962729192b672b6b285)) = box12109_0_gram4_run0 := by decide +kernel

private theorem box12109_0_gram4_run : box12109_0_gram2_right.bind (run row12109Orientation.signs 19 0xb296b9a4b4a29271427121303210a9b742972197728575b995b89582b962729192b672b6b285) = box12109_0_gram4_run0 :=
  box12109_0_gram4_run0_eq

def box12109_0_gram4 : Tree 12 := .close 19 0xb296b9a4b4a29271427121303210a9b742972197728575b995b89582b962729192b672b6b285
private theorem box12109_0_gram4_checked : box12109_0_gram4.checkToFrom row12109Orientation.signs (fun _ => false) box12109_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box12109_0_gram4_run (by decide +kernel)

def box12109_0_gram2 : Tree 12 := .split 4 0xb296927172832130 2 8 (-156520458802562) box12109_0_gram3 box12109_0_gram4
private theorem box12109_0_gram2_checked : box12109_0_gram2.checkToFrom row12109Orientation.signs (fun _ => false) box12109_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box12109_0_gram2_run box12109_0_gram2_left_eq box12109_0_gram2_right_eq box12109_0_gram3_checked box12109_0_gram4_checked

private def box12109_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_0_gram1_right.bind (run row12109Orientation.signs 3 0x738272912130))).map Grid.toRows)
private def box12109_0_gram5_run0 : Option (Grid 12) := box12109_0_gram5_run0Rows.map Grid.ofRows
private theorem box12109_0_gram5_run0_eq : (box12109_0_gram1_right.bind (run row12109Orientation.signs 3 0x738272912130)) = box12109_0_gram5_run0 := by decide +kernel

private theorem box12109_0_gram5_run : box12109_0_gram1_right.bind (run row12109Orientation.signs 3 0x738272912130) = box12109_0_gram5_run0 :=
  box12109_0_gram5_run0_eq

def box12109_0_gram5 : Tree 12 := .close 3 0x738272912130
private theorem box12109_0_gram5_checked : box12109_0_gram5.checkToFrom row12109Orientation.signs (fun _ => false) box12109_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box12109_0_gram5_run (by decide +kernel)

def box12109_0_gram1 : Tree 12 := .split 3 0x92b672b6b285 2 3 (77580387341304) box12109_0_gram2 box12109_0_gram5
private theorem box12109_0_gram1_checked : box12109_0_gram1.checkToFrom row12109Orientation.signs (fun _ => false) box12109_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12109_0_gram1_run box12109_0_gram1_left_eq box12109_0_gram1_right_eq box12109_0_gram2_checked box12109_0_gram5_checked

private def box12109_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_0_gram0_right.bind (run row12109Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12109_0_gram6_run0 : Option (Grid 12) := box12109_0_gram6_run0Rows.map Grid.ofRows
private theorem box12109_0_gram6_run0_eq : (box12109_0_gram0_right.bind (run row12109Orientation.signs 1 0x4285)) = box12109_0_gram6_run0 := by decide +kernel

private theorem box12109_0_gram6_run : box12109_0_gram0_right.bind (run row12109Orientation.signs 1 0x4285) = box12109_0_gram6_run0 :=
  box12109_0_gram6_run0_eq

private def box12109_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_0_gram6_run0 0 0 2 3 (81041264451234) false).map Grid.toRows)
private def box12109_0_gram6_left : Option (Grid 12) := box12109_0_gram6_leftRows.map Grid.ofRows
private theorem box12109_0_gram6_left_eq : splitChild? row12109Orientation.signs box12109_0_gram6_run0 0 0 2 3 (81041264451234) false = box12109_0_gram6_left := by decide +kernel

private def box12109_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_0_gram6_run0 0 0 2 3 (81041264451234) true).map Grid.toRows)
private def box12109_0_gram6_right : Option (Grid 12) := box12109_0_gram6_rightRows.map Grid.ofRows
private theorem box12109_0_gram6_right_eq : splitChild? row12109Orientation.signs box12109_0_gram6_run0 0 0 2 3 (81041264451234) true = box12109_0_gram6_right := by decide +kernel

private def box12109_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_0_gram6_left.bind (run row12109Orientation.signs 7 0xa132927172a572a3b253a2532130))).map Grid.toRows)
private def box12109_0_gram7_run0 : Option (Grid 12) := box12109_0_gram7_run0Rows.map Grid.ofRows
private theorem box12109_0_gram7_run0_eq : (box12109_0_gram6_left.bind (run row12109Orientation.signs 7 0xa132927172a572a3b253a2532130)) = box12109_0_gram7_run0 := by decide +kernel

private theorem box12109_0_gram7_run : box12109_0_gram6_left.bind (run row12109Orientation.signs 7 0xa132927172a572a3b253a2532130) = box12109_0_gram7_run0 :=
  box12109_0_gram7_run0_eq

private def box12109_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_0_gram7_run0 0 0 2 8 (-61246738316794) false).map Grid.toRows)
private def box12109_0_gram7_left : Option (Grid 12) := box12109_0_gram7_leftRows.map Grid.ofRows
private theorem box12109_0_gram7_left_eq : splitChild? row12109Orientation.signs box12109_0_gram7_run0 0 0 2 8 (-61246738316794) false = box12109_0_gram7_left := by decide +kernel

private def box12109_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_0_gram7_run0 0 0 2 8 (-61246738316794) true).map Grid.toRows)
private def box12109_0_gram7_right : Option (Grid 12) := box12109_0_gram7_rightRows.map Grid.ofRows
private theorem box12109_0_gram7_right_eq : splitChild? row12109Orientation.signs box12109_0_gram7_run0 0 0 2 8 (-61246738316794) true = box12109_0_gram7_right := by decide +kernel

private def box12109_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_0_gram7_left.bind (run row12109Orientation.signs 2 0xb2857285))).map Grid.toRows)
private def box12109_0_gram8_run0 : Option (Grid 12) := box12109_0_gram8_run0Rows.map Grid.ofRows
private theorem box12109_0_gram8_run0_eq : (box12109_0_gram7_left.bind (run row12109Orientation.signs 2 0xb2857285)) = box12109_0_gram8_run0 := by decide +kernel

private theorem box12109_0_gram8_run : box12109_0_gram7_left.bind (run row12109Orientation.signs 2 0xb2857285) = box12109_0_gram8_run0 :=
  box12109_0_gram8_run0_eq

private def box12109_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_0_gram8_run0 0 0 2 3 (47325571262572) false).map Grid.toRows)
private def box12109_0_gram8_left : Option (Grid 12) := box12109_0_gram8_leftRows.map Grid.ofRows
private theorem box12109_0_gram8_left_eq : splitChild? row12109Orientation.signs box12109_0_gram8_run0 0 0 2 3 (47325571262572) false = box12109_0_gram8_left := by decide +kernel

private def box12109_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_0_gram8_run0 0 0 2 3 (47325571262572) true).map Grid.toRows)
private def box12109_0_gram8_right : Option (Grid 12) := box12109_0_gram8_rightRows.map Grid.ofRows
private theorem box12109_0_gram8_right_eq : splitChild? row12109Orientation.signs box12109_0_gram8_run0 0 0 2 3 (47325571262572) true = box12109_0_gram8_right := by decide +kernel

private def box12109_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_0_gram8_left.bind (run row12109Orientation.signs 16 0x32baa2b732b7a387b296a253b3729271b9a7a987b29672a37283a83292712130))).map Grid.toRows)
private def box12109_0_gram9_run0 : Option (Grid 12) := box12109_0_gram9_run0Rows.map Grid.ofRows
private theorem box12109_0_gram9_run0_eq : (box12109_0_gram8_left.bind (run row12109Orientation.signs 16 0x32baa2b732b7a387b296a253b3729271b9a7a987b29672a37283a83292712130)) = box12109_0_gram9_run0 := by decide +kernel

private theorem box12109_0_gram9_run : box12109_0_gram8_left.bind (run row12109Orientation.signs 16 0x32baa2b732b7a387b296a253b3729271b9a7a987b29672a37283a83292712130) = box12109_0_gram9_run0 :=
  box12109_0_gram9_run0_eq

def box12109_0_gram9 : Tree 12 := .close 16 0x32baa2b732b7a387b296a253b3729271b9a7a987b29672a37283a83292712130
private theorem box12109_0_gram9_checked : box12109_0_gram9.checkToFrom row12109Orientation.signs (fun _ => false) box12109_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box12109_0_gram9_run (by decide +kernel)

private def box12109_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_0_gram8_right.bind (run row12109Orientation.signs 6 0x427142a74297729192712130))).map Grid.toRows)
private def box12109_0_gram10_run0 : Option (Grid 12) := box12109_0_gram10_run0Rows.map Grid.ofRows
private theorem box12109_0_gram10_run0_eq : (box12109_0_gram8_right.bind (run row12109Orientation.signs 6 0x427142a74297729192712130)) = box12109_0_gram10_run0 := by decide +kernel

private theorem box12109_0_gram10_run : box12109_0_gram8_right.bind (run row12109Orientation.signs 6 0x427142a74297729192712130) = box12109_0_gram10_run0 :=
  box12109_0_gram10_run0_eq

def box12109_0_gram10 : Tree 12 := .close 6 0x427142a74297729192712130
private theorem box12109_0_gram10_checked : box12109_0_gram10.checkToFrom row12109Orientation.signs (fun _ => false) box12109_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box12109_0_gram10_run (by decide +kernel)

def box12109_0_gram8 : Tree 12 := .split 2 0xb2857285 2 3 (47325571262572) box12109_0_gram9 box12109_0_gram10
private theorem box12109_0_gram8_checked : box12109_0_gram8.checkToFrom row12109Orientation.signs (fun _ => false) box12109_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box12109_0_gram8_run box12109_0_gram8_left_eq box12109_0_gram8_right_eq box12109_0_gram9_checked box12109_0_gram10_checked

private def box12109_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_0_gram7_right.bind (run row12109Orientation.signs 18 0xba87a8b3b8a3b382a832321021a9b8a7a387a18792b6b296b985a985819484a29582a832))).map Grid.toRows)
private def box12109_0_gram11_run0 : Option (Grid 12) := box12109_0_gram11_run0Rows.map Grid.ofRows
private theorem box12109_0_gram11_run0_eq : (box12109_0_gram7_right.bind (run row12109Orientation.signs 18 0xba87a8b3b8a3b382a832321021a9b8a7a387a18792b6b296b985a985819484a29582a832)) = box12109_0_gram11_run0 := by decide +kernel

private theorem box12109_0_gram11_run : box12109_0_gram7_right.bind (run row12109Orientation.signs 18 0xba87a8b3b8a3b382a832321021a9b8a7a387a18792b6b296b985a985819484a29582a832) = box12109_0_gram11_run0 :=
  box12109_0_gram11_run0_eq

def box12109_0_gram11 : Tree 12 := .close 18 0xba87a8b3b8a3b382a832321021a9b8a7a387a18792b6b296b985a985819484a29582a832
private theorem box12109_0_gram11_checked : box12109_0_gram11.checkToFrom row12109Orientation.signs (fun _ => false) box12109_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box12109_0_gram11_run (by decide +kernel)

def box12109_0_gram7 : Tree 12 := .split 7 0xa132927172a572a3b253a2532130 2 8 (-61246738316794) box12109_0_gram8 box12109_0_gram11
private theorem box12109_0_gram7_checked : box12109_0_gram7.checkToFrom row12109Orientation.signs (fun _ => false) box12109_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box12109_0_gram7_run box12109_0_gram7_left_eq box12109_0_gram7_right_eq box12109_0_gram8_checked box12109_0_gram11_checked

private def box12109_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_0_gram6_right.bind (run row12109Orientation.signs 31 0x92519541952154212130321042a74297519792b6b98551a472a3b2737532a132513295719271724175212130321042a7a297429751327291927172302130))).map Grid.toRows)
private def box12109_0_gram12_run0 : Option (Grid 12) := box12109_0_gram12_run0Rows.map Grid.ofRows
private theorem box12109_0_gram12_run0_eq : (box12109_0_gram6_right.bind (run row12109Orientation.signs 31 0x92519541952154212130321042a74297519792b6b98551a472a3b2737532a132513295719271724175212130321042a7a297429751327291927172302130)) = box12109_0_gram12_run0 := by decide +kernel

private theorem box12109_0_gram12_run : box12109_0_gram6_right.bind (run row12109Orientation.signs 31 0x92519541952154212130321042a74297519792b6b98551a472a3b2737532a132513295719271724175212130321042a7a297429751327291927172302130) = box12109_0_gram12_run0 :=
  box12109_0_gram12_run0_eq

def box12109_0_gram12 : Tree 12 := .close 31 0x92519541952154212130321042a74297519792b6b98551a472a3b2737532a132513295719271724175212130321042a7a297429751327291927172302130
private theorem box12109_0_gram12_checked : box12109_0_gram12.checkToFrom row12109Orientation.signs (fun _ => false) box12109_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box12109_0_gram12_run (by decide +kernel)

def box12109_0_gram6 : Tree 12 := .split 1 0x4285 2 3 (81041264451234) box12109_0_gram7 box12109_0_gram12
private theorem box12109_0_gram6_checked : box12109_0_gram6.checkToFrom row12109Orientation.signs (fun _ => false) box12109_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12109_0_gram6_run box12109_0_gram6_left_eq box12109_0_gram6_right_eq box12109_0_gram7_checked box12109_0_gram12_checked

def box12109_0_gram0 : Tree 12 := .split 10 0x32102130321021303210213032105194917475a3 2 8 (-108883598559678) box12109_0_gram1 box12109_0_gram6
private theorem box12109_0_gram0_checked : box12109_0_gram0.checkToFrom row12109Orientation.signs (fun _ => false) box12109_0_start = true :=
  Tree.checkToFrom_split_eq box12109_0_gram0_run box12109_0_gram0_left_eq box12109_0_gram0_right_eq box12109_0_gram1_checked box12109_0_gram6_checked

def box12109_0 : CoherenceTree 12 := .box box12109_0_gram0

theorem box12109_0_checked : box12109_0.withAngles row12109Pattern row12109Orientation.signs row12109Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12109Pattern) (s := row12109Orientation.signs) (cuts := row12109Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12109_0_gram0)
    box12109_0_start_eq box12109_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
