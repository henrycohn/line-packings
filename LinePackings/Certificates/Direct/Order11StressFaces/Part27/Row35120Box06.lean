module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part27.Row35120Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part27.Row35120Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35120 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35120_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35120Pattern row35120Cuts (196796924326324, 197226789392319)))).map Grid.toRows)
private def box35120_6_start : Option (Grid 11) := box35120_6_startRows.map Grid.ofRows
private theorem box35120_6_start_eq : (some (angleStart row35120Pattern row35120Cuts (196796924326324, 197226789392319))) = box35120_6_start := by decide +kernel

private def box35120_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_start.bind (run row35120Orientation.signs 8 0x9283825332102130321073856185958391834351803150312130))).map Grid.toRows)
private def box35120_6_gram0_run0 : Option (Grid 11) := box35120_6_gram0_run0Rows.map Grid.ofRows
private theorem box35120_6_gram0_run0_eq : (box35120_6_start.bind (run row35120Orientation.signs 8 0x9283825332102130321073856185958391834351803150312130)) = box35120_6_gram0_run0 := by decide +kernel

private def box35120_6_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram0_run0.bind (run row35120Orientation.signs 5 0x92838253321021303210))).map Grid.toRows)
private def box35120_6_gram0_run8 : Option (Grid 11) := box35120_6_gram0_run8Rows.map Grid.ofRows
private theorem box35120_6_gram0_run8_eq : (box35120_6_gram0_run0.bind (run row35120Orientation.signs 5 0x92838253321021303210)) = box35120_6_gram0_run8 := by decide +kernel

private theorem box35120_6_gram0_run : box35120_6_start.bind (run row35120Orientation.signs 13 0x9283825332102130321073856185958391834351803150312130) = box35120_6_gram0_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x9283825332102130321073856185958391834351803150312130 box35120_6_gram0_run0_eq (box35120_6_gram0_run8_eq)

private def box35120_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram0_run8 0 0 0 7 (95469058943211) false).map Grid.toRows)
private def box35120_6_gram0_left : Option (Grid 11) := box35120_6_gram0_leftRows.map Grid.ofRows
private theorem box35120_6_gram0_left_eq : splitChild? row35120Orientation.signs box35120_6_gram0_run8 0 0 0 7 (95469058943211) false = box35120_6_gram0_left := by decide +kernel

private def box35120_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram0_run8 0 0 0 7 (95469058943211) true).map Grid.toRows)
private def box35120_6_gram0_right : Option (Grid 11) := box35120_6_gram0_rightRows.map Grid.ofRows
private theorem box35120_6_gram0_right_eq : splitChild? row35120Orientation.signs box35120_6_gram0_run8 0 0 0 7 (95469058943211) true = box35120_6_gram0_right := by decide +kernel

private def box35120_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram0_left.bind (run row35120Orientation.signs 4 0x7381849071909470))).map Grid.toRows)
private def box35120_6_gram1_run0 : Option (Grid 11) := box35120_6_gram1_run0Rows.map Grid.ofRows
private theorem box35120_6_gram1_run0_eq : (box35120_6_gram0_left.bind (run row35120Orientation.signs 4 0x7381849071909470)) = box35120_6_gram1_run0 := by decide +kernel

private theorem box35120_6_gram1_run : box35120_6_gram0_left.bind (run row35120Orientation.signs 4 0x7381849071909470) = box35120_6_gram1_run0 :=
  box35120_6_gram1_run0_eq

private def box35120_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram1_run0 0 0 3 7 (87686136849584) false).map Grid.toRows)
private def box35120_6_gram1_left : Option (Grid 11) := box35120_6_gram1_leftRows.map Grid.ofRows
private theorem box35120_6_gram1_left_eq : splitChild? row35120Orientation.signs box35120_6_gram1_run0 0 0 3 7 (87686136849584) false = box35120_6_gram1_left := by decide +kernel

private def box35120_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram1_run0 0 0 3 7 (87686136849584) true).map Grid.toRows)
private def box35120_6_gram1_right : Option (Grid 11) := box35120_6_gram1_rightRows.map Grid.ofRows
private theorem box35120_6_gram1_right_eq : splitChild? row35120Orientation.signs box35120_6_gram1_run0 0 0 3 7 (87686136849584) true = box35120_6_gram1_right := by decide +kernel

private def box35120_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram1_left.bind (run row35120Orientation.signs 5 0x63209283325052737581))).map Grid.toRows)
private def box35120_6_gram2_run0 : Option (Grid 11) := box35120_6_gram2_run0Rows.map Grid.ofRows
private theorem box35120_6_gram2_run0_eq : (box35120_6_gram1_left.bind (run row35120Orientation.signs 5 0x63209283325052737581)) = box35120_6_gram2_run0 := by decide +kernel

private theorem box35120_6_gram2_run : box35120_6_gram1_left.bind (run row35120Orientation.signs 5 0x63209283325052737581) = box35120_6_gram2_run0 :=
  box35120_6_gram2_run0_eq

private def box35120_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram2_run0 0 0 0 7 (47181520557012) false).map Grid.toRows)
private def box35120_6_gram2_left : Option (Grid 11) := box35120_6_gram2_leftRows.map Grid.ofRows
private theorem box35120_6_gram2_left_eq : splitChild? row35120Orientation.signs box35120_6_gram2_run0 0 0 0 7 (47181520557012) false = box35120_6_gram2_left := by decide +kernel

private def box35120_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram2_run0 0 0 0 7 (47181520557012) true).map Grid.toRows)
private def box35120_6_gram2_right : Option (Grid 11) := box35120_6_gram2_rightRows.map Grid.ofRows
private theorem box35120_6_gram2_right_eq : splitChild? row35120Orientation.signs box35120_6_gram2_run0 0 0 0 7 (47181520557012) true = box35120_6_gram2_right := by decide +kernel

private def box35120_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram2_left.bind (run row35120Orientation.signs 8 0x90a4a062a291a28121306097a1947653925382539470927032707530))).map Grid.toRows)
private def box35120_6_gram3_run0 : Option (Grid 11) := box35120_6_gram3_run0Rows.map Grid.ofRows
private theorem box35120_6_gram3_run0_eq : (box35120_6_gram2_left.bind (run row35120Orientation.signs 8 0x90a4a062a291a28121306097a1947653925382539470927032707530)) = box35120_6_gram3_run0 := by decide +kernel

private def box35120_6_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram3_run0.bind (run row35120Orientation.signs 6 0x90a4a062a291a28121306097))).map Grid.toRows)
private def box35120_6_gram3_run8 : Option (Grid 11) := box35120_6_gram3_run8Rows.map Grid.ofRows
private theorem box35120_6_gram3_run8_eq : (box35120_6_gram3_run0.bind (run row35120Orientation.signs 6 0x90a4a062a291a28121306097)) = box35120_6_gram3_run8 := by decide +kernel

private theorem box35120_6_gram3_run : box35120_6_gram2_left.bind (run row35120Orientation.signs 14 0x90a4a062a291a28121306097a1947653925382539470927032707530) = box35120_6_gram3_run8 :=
  run_from_eq row35120Orientation.signs 8 6 0x90a4a062a291a28121306097a1947653925382539470927032707530 box35120_6_gram3_run0_eq (box35120_6_gram3_run8_eq)

def box35120_6_gram3 : Tree 11 := .close 14 0x90a4a062a291a28121306097a1947653925382539470927032707530
private theorem box35120_6_gram3_checked : box35120_6_gram3.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box35120_6_gram3_run (by decide +kernel)

private def box35120_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram2_right.bind (run row35120Orientation.signs 8 0x109390729152913252902130329792a696a4a2539253967094706470325064a96097a5969573527376539670637060979073765375817130))).map Grid.toRows)
private def box35120_6_gram4_run0 : Option (Grid 11) := box35120_6_gram4_run0Rows.map Grid.ofRows
private theorem box35120_6_gram4_run0_eq : (box35120_6_gram2_right.bind (run row35120Orientation.signs 8 0x109390729152913252902130329792a696a4a2539253967094706470325064a96097a5969573527376539670637060979073765375817130)) = box35120_6_gram4_run0 := by decide +kernel

private def box35120_6_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram4_run0.bind (run row35120Orientation.signs 8 0x109390729152913252902130329792a696a4a2539253967094706470325064a96097a59695735273))).map Grid.toRows)
private def box35120_6_gram4_run8 : Option (Grid 11) := box35120_6_gram4_run8Rows.map Grid.ofRows
private theorem box35120_6_gram4_run8_eq : (box35120_6_gram4_run0.bind (run row35120Orientation.signs 8 0x109390729152913252902130329792a696a4a2539253967094706470325064a96097a59695735273)) = box35120_6_gram4_run8 := by decide +kernel

private def box35120_6_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram4_run8.bind (run row35120Orientation.signs 8 0x109390729152913252902130329792a696a4a25392539670))).map Grid.toRows)
private def box35120_6_gram4_run16 : Option (Grid 11) := box35120_6_gram4_run16Rows.map Grid.ofRows
private theorem box35120_6_gram4_run16_eq : (box35120_6_gram4_run8.bind (run row35120Orientation.signs 8 0x109390729152913252902130329792a696a4a25392539670)) = box35120_6_gram4_run16 := by decide +kernel

private def box35120_6_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram4_run16.bind (run row35120Orientation.signs 4 0x1093907291529132))).map Grid.toRows)
private def box35120_6_gram4_run24 : Option (Grid 11) := box35120_6_gram4_run24Rows.map Grid.ofRows
private theorem box35120_6_gram4_run24_eq : (box35120_6_gram4_run16.bind (run row35120Orientation.signs 4 0x1093907291529132)) = box35120_6_gram4_run24 := by decide +kernel

private theorem box35120_6_gram4_run : box35120_6_gram2_right.bind (run row35120Orientation.signs 28 0x109390729152913252902130329792a696a4a2539253967094706470325064a96097a5969573527376539670637060979073765375817130) = box35120_6_gram4_run24 :=
  run_from_eq row35120Orientation.signs 8 20 0x109390729152913252902130329792a696a4a2539253967094706470325064a96097a5969573527376539670637060979073765375817130 box35120_6_gram4_run0_eq (run_from_eq row35120Orientation.signs 8 12 0x109390729152913252902130329792a696a4a2539253967094706470325064a96097a59695735273 box35120_6_gram4_run8_eq (run_from_eq row35120Orientation.signs 8 4 0x109390729152913252902130329792a696a4a25392539670 box35120_6_gram4_run16_eq (box35120_6_gram4_run24_eq)))

def box35120_6_gram4 : Tree 11 := .close 28 0x109390729152913252902130329792a696a4a2539253967094706470325064a96097a5969573527376539670637060979073765375817130
private theorem box35120_6_gram4_checked : box35120_6_gram4.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box35120_6_gram4_run (by decide +kernel)

def box35120_6_gram2 : Tree 11 := .split 5 0x63209283325052737581 0 7 (47181520557012) box35120_6_gram3 box35120_6_gram4
private theorem box35120_6_gram2_checked : box35120_6_gram2.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box35120_6_gram2_run box35120_6_gram2_left_eq box35120_6_gram2_right_eq box35120_6_gram3_checked box35120_6_gram4_checked

private def box35120_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram1_right.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a041609792a4a194a274807376539253a7917581738192814281408182719180718094708470213063203210a19471938073408152316021847032702130708380733270))).map Grid.toRows)
private def box35120_6_gram5_run0 : Option (Grid 11) := box35120_6_gram5_run0Rows.map Grid.ofRows
private theorem box35120_6_gram5_run0_eq : (box35120_6_gram1_right.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a041609792a4a194a274807376539253a7917581738192814281408182719180718094708470213063203210a19471938073408152316021847032702130708380733270)) = box35120_6_gram5_run0 := by decide +kernel

private def box35120_6_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram5_run0.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a041609792a4a194a274807376539253a7917581738192814281408182719180718094708470213063203210a194719380734081))).map Grid.toRows)
private def box35120_6_gram5_run8 : Option (Grid 11) := box35120_6_gram5_run8Rows.map Grid.ofRows
private theorem box35120_6_gram5_run8_eq : (box35120_6_gram5_run0.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a041609792a4a194a274807376539253a7917581738192814281408182719180718094708470213063203210a194719380734081)) = box35120_6_gram5_run8 := by decide +kernel

private def box35120_6_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram5_run8.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a041609792a4a194a274807376539253a791758173819281428140818271918071809470))).map Grid.toRows)
private def box35120_6_gram5_run16 : Option (Grid 11) := box35120_6_gram5_run16Rows.map Grid.ofRows
private theorem box35120_6_gram5_run16_eq : (box35120_6_gram5_run8.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a041609792a4a194a274807376539253a791758173819281428140818271918071809470)) = box35120_6_gram5_run16 := by decide +kernel

private def box35120_6_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram5_run16.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a041609792a4a194a274807376539253a7917581))).map Grid.toRows)
private def box35120_6_gram5_run24 : Option (Grid 11) := box35120_6_gram5_run24Rows.map Grid.ofRows
private theorem box35120_6_gram5_run24_eq : (box35120_6_gram5_run16.bind (run row35120Orientation.signs 8 0x90a4a062a2914081a041609792a4a194a274807376539253a7917581)) = box35120_6_gram5_run24 := by decide +kernel

private def box35120_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram5_run24.bind (run row35120Orientation.signs 6 0x90a4a062a2914081a0416097))).map Grid.toRows)
private def box35120_6_gram5_run32 : Option (Grid 11) := box35120_6_gram5_run32Rows.map Grid.ofRows
private theorem box35120_6_gram5_run32_eq : (box35120_6_gram5_run24.bind (run row35120Orientation.signs 6 0x90a4a062a2914081a0416097)) = box35120_6_gram5_run32 := by decide +kernel

private theorem box35120_6_gram5_run : box35120_6_gram1_right.bind (run row35120Orientation.signs 38 0x90a4a062a2914081a041609792a4a194a274807376539253a7917581738192814281408182719180718094708470213063203210a19471938073408152316021847032702130708380733270) = box35120_6_gram5_run32 :=
  run_from_eq row35120Orientation.signs 8 30 0x90a4a062a2914081a041609792a4a194a274807376539253a7917581738192814281408182719180718094708470213063203210a19471938073408152316021847032702130708380733270 box35120_6_gram5_run0_eq (run_from_eq row35120Orientation.signs 8 22 0x90a4a062a2914081a041609792a4a194a274807376539253a7917581738192814281408182719180718094708470213063203210a194719380734081 box35120_6_gram5_run8_eq (run_from_eq row35120Orientation.signs 8 14 0x90a4a062a2914081a041609792a4a194a274807376539253a791758173819281428140818271918071809470 box35120_6_gram5_run16_eq (run_from_eq row35120Orientation.signs 8 6 0x90a4a062a2914081a041609792a4a194a274807376539253a7917581 box35120_6_gram5_run24_eq (box35120_6_gram5_run32_eq))))

def box35120_6_gram5 : Tree 11 := .close 38 0x90a4a062a2914081a041609792a4a194a274807376539253a7917581738192814281408182719180718094708470213063203210a19471938073408152316021847032702130708380733270
private theorem box35120_6_gram5_checked : box35120_6_gram5.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box35120_6_gram5_run (by decide +kernel)

def box35120_6_gram1 : Tree 11 := .split 4 0x7381849071909470 3 7 (87686136849584) box35120_6_gram2 box35120_6_gram5
private theorem box35120_6_gram1_checked : box35120_6_gram1.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box35120_6_gram1_run box35120_6_gram1_left_eq box35120_6_gram1_right_eq box35120_6_gram2_checked box35120_6_gram5_checked

private def box35120_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram0_right.bind (run row35120Orientation.signs 1 0x6072))).map Grid.toRows)
private def box35120_6_gram6_run0 : Option (Grid 11) := box35120_6_gram6_run0Rows.map Grid.ofRows
private theorem box35120_6_gram6_run0_eq : (box35120_6_gram0_right.bind (run row35120Orientation.signs 1 0x6072)) = box35120_6_gram6_run0 := by decide +kernel

private theorem box35120_6_gram6_run : box35120_6_gram0_right.bind (run row35120Orientation.signs 1 0x6072) = box35120_6_gram6_run0 :=
  box35120_6_gram6_run0_eq

private def box35120_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram6_run0 0 0 3 7 (102704072179307) false).map Grid.toRows)
private def box35120_6_gram6_left : Option (Grid 11) := box35120_6_gram6_leftRows.map Grid.ofRows
private theorem box35120_6_gram6_left_eq : splitChild? row35120Orientation.signs box35120_6_gram6_run0 0 0 3 7 (102704072179307) false = box35120_6_gram6_left := by decide +kernel

private def box35120_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram6_run0 0 0 3 7 (102704072179307) true).map Grid.toRows)
private def box35120_6_gram6_right : Option (Grid 11) := box35120_6_gram6_rightRows.map Grid.ofRows
private theorem box35120_6_gram6_right_eq : splitChild? row35120Orientation.signs box35120_6_gram6_run0 0 0 3 7 (102704072179307) true = box35120_6_gram6_right := by decide +kernel

private def box35120_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram6_left.bind (run row35120Orientation.signs 4 0x9283325052737583))).map Grid.toRows)
private def box35120_6_gram7_run0 : Option (Grid 11) := box35120_6_gram7_run0Rows.map Grid.ofRows
private theorem box35120_6_gram7_run0_eq : (box35120_6_gram6_left.bind (run row35120Orientation.signs 4 0x9283325052737583)) = box35120_6_gram7_run0 := by decide +kernel

private theorem box35120_6_gram7_run : box35120_6_gram6_left.bind (run row35120Orientation.signs 4 0x9283325052737583) = box35120_6_gram7_run0 :=
  box35120_6_gram7_run0_eq

private def box35120_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram7_run0 0 0 0 7 (146347924167765) false).map Grid.toRows)
private def box35120_6_gram7_left : Option (Grid 11) := box35120_6_gram7_leftRows.map Grid.ofRows
private theorem box35120_6_gram7_left_eq : splitChild? row35120Orientation.signs box35120_6_gram7_run0 0 0 0 7 (146347924167765) false = box35120_6_gram7_left := by decide +kernel

private def box35120_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram7_run0 0 0 0 7 (146347924167765) true).map Grid.toRows)
private def box35120_6_gram7_right : Option (Grid 11) := box35120_6_gram7_rightRows.map Grid.ofRows
private theorem box35120_6_gram7_right_eq : splitChild? row35120Orientation.signs box35120_6_gram7_run0 0 0 0 7 (146347924167765) true = box35120_6_gram7_right := by decide +kernel

private theorem box35120_6_gram8_run : box35120_6_gram7_left.bind (run row35120Orientation.signs 0 0x0) = box35120_6_gram7_left :=
  run_from_zero row35120Orientation.signs 0 box35120_6_gram7_left

private def box35120_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram7_left 0 0 3 7 (58912850497842) false).map Grid.toRows)
private def box35120_6_gram8_left : Option (Grid 11) := box35120_6_gram8_leftRows.map Grid.ofRows
private theorem box35120_6_gram8_left_eq : splitChild? row35120Orientation.signs box35120_6_gram7_left 0 0 3 7 (58912850497842) false = box35120_6_gram8_left := by decide +kernel

private def box35120_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram7_left 0 0 3 7 (58912850497842) true).map Grid.toRows)
private def box35120_6_gram8_right : Option (Grid 11) := box35120_6_gram8_rightRows.map Grid.ofRows
private theorem box35120_6_gram8_right_eq : splitChild? row35120Orientation.signs box35120_6_gram7_left 0 0 3 7 (58912850497842) true = box35120_6_gram8_right := by decide +kernel

private def box35120_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram8_left.bind (run row35120Orientation.signs 8 0x32a5a395a5935263a3526397a59663859573527396707620609790838073765363723270))).map Grid.toRows)
private def box35120_6_gram9_run0 : Option (Grid 11) := box35120_6_gram9_run0Rows.map Grid.ofRows
private theorem box35120_6_gram9_run0_eq : (box35120_6_gram8_left.bind (run row35120Orientation.signs 8 0x32a5a395a5935263a3526397a59663859573527396707620609790838073765363723270)) = box35120_6_gram9_run0 := by decide +kernel

private def box35120_6_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram9_run0.bind (run row35120Orientation.signs 8 0x32a5a395a5935263a3526397a596638595735273))).map Grid.toRows)
private def box35120_6_gram9_run8 : Option (Grid 11) := box35120_6_gram9_run8Rows.map Grid.ofRows
private theorem box35120_6_gram9_run8_eq : (box35120_6_gram9_run0.bind (run row35120Orientation.signs 8 0x32a5a395a5935263a3526397a596638595735273)) = box35120_6_gram9_run8 := by decide +kernel

private def box35120_6_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram9_run8.bind (run row35120Orientation.signs 2 0x32a5a395))).map Grid.toRows)
private def box35120_6_gram9_run16 : Option (Grid 11) := box35120_6_gram9_run16Rows.map Grid.ofRows
private theorem box35120_6_gram9_run16_eq : (box35120_6_gram9_run8.bind (run row35120Orientation.signs 2 0x32a5a395)) = box35120_6_gram9_run16 := by decide +kernel

private theorem box35120_6_gram9_run : box35120_6_gram8_left.bind (run row35120Orientation.signs 18 0x32a5a395a5935263a3526397a59663859573527396707620609790838073765363723270) = box35120_6_gram9_run16 :=
  run_from_eq row35120Orientation.signs 8 10 0x32a5a395a5935263a3526397a59663859573527396707620609790838073765363723270 box35120_6_gram9_run0_eq (run_from_eq row35120Orientation.signs 8 2 0x32a5a395a5935263a3526397a596638595735273 box35120_6_gram9_run8_eq (box35120_6_gram9_run16_eq))

def box35120_6_gram9 : Tree 11 := .close 18 0x32a5a395a5935263a3526397a59663859573527396707620609790838073765363723270
private theorem box35120_6_gram9_checked : box35120_6_gram9.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box35120_6_gram9_run (by decide +kernel)

private def box35120_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram8_right.bind (run row35120Orientation.signs 8 0x7320329792a6a253a59696709270762060979783957376536372758132707130))).map Grid.toRows)
private def box35120_6_gram10_run0 : Option (Grid 11) := box35120_6_gram10_run0Rows.map Grid.ofRows
private theorem box35120_6_gram10_run0_eq : (box35120_6_gram8_right.bind (run row35120Orientation.signs 8 0x7320329792a6a253a59696709270762060979783957376536372758132707130)) = box35120_6_gram10_run0 := by decide +kernel

private def box35120_6_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram10_run0.bind (run row35120Orientation.signs 8 0x7320329792a6a253a596967092707620))).map Grid.toRows)
private def box35120_6_gram10_run8 : Option (Grid 11) := box35120_6_gram10_run8Rows.map Grid.ofRows
private theorem box35120_6_gram10_run8_eq : (box35120_6_gram10_run0.bind (run row35120Orientation.signs 8 0x7320329792a6a253a596967092707620)) = box35120_6_gram10_run8 := by decide +kernel

private theorem box35120_6_gram10_run : box35120_6_gram8_right.bind (run row35120Orientation.signs 16 0x7320329792a6a253a59696709270762060979783957376536372758132707130) = box35120_6_gram10_run8 :=
  run_from_eq row35120Orientation.signs 8 8 0x7320329792a6a253a59696709270762060979783957376536372758132707130 box35120_6_gram10_run0_eq (box35120_6_gram10_run8_eq)

def box35120_6_gram10 : Tree 11 := .close 16 0x7320329792a6a253a59696709270762060979783957376536372758132707130
private theorem box35120_6_gram10_checked : box35120_6_gram10.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box35120_6_gram10_run (by decide +kernel)

def box35120_6_gram8 : Tree 11 := .split 0 0x0 3 7 (58912850497842) box35120_6_gram9 box35120_6_gram10
private theorem box35120_6_gram8_checked : box35120_6_gram8.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box35120_6_gram8_run box35120_6_gram8_left_eq box35120_6_gram8_right_eq box35120_6_gram9_checked box35120_6_gram10_checked

private def box35120_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram7_right.bind (run row35120Orientation.signs 8 0x607296709083807386537653607263207653607232706320765363726072738171903270))).map Grid.toRows)
private def box35120_6_gram11_run0 : Option (Grid 11) := box35120_6_gram11_run0Rows.map Grid.ofRows
private theorem box35120_6_gram11_run0_eq : (box35120_6_gram7_right.bind (run row35120Orientation.signs 8 0x607296709083807386537653607263207653607232706320765363726072738171903270)) = box35120_6_gram11_run0 := by decide +kernel

private def box35120_6_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram11_run0.bind (run row35120Orientation.signs 8 0x6072967090838073865376536072632076536072))).map Grid.toRows)
private def box35120_6_gram11_run8 : Option (Grid 11) := box35120_6_gram11_run8Rows.map Grid.ofRows
private theorem box35120_6_gram11_run8_eq : (box35120_6_gram11_run0.bind (run row35120Orientation.signs 8 0x6072967090838073865376536072632076536072)) = box35120_6_gram11_run8 := by decide +kernel

private def box35120_6_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram11_run8.bind (run row35120Orientation.signs 2 0x60729670))).map Grid.toRows)
private def box35120_6_gram11_run16 : Option (Grid 11) := box35120_6_gram11_run16Rows.map Grid.ofRows
private theorem box35120_6_gram11_run16_eq : (box35120_6_gram11_run8.bind (run row35120Orientation.signs 2 0x60729670)) = box35120_6_gram11_run16 := by decide +kernel

private theorem box35120_6_gram11_run : box35120_6_gram7_right.bind (run row35120Orientation.signs 18 0x607296709083807386537653607263207653607232706320765363726072738171903270) = box35120_6_gram11_run16 :=
  run_from_eq row35120Orientation.signs 8 10 0x607296709083807386537653607263207653607232706320765363726072738171903270 box35120_6_gram11_run0_eq (run_from_eq row35120Orientation.signs 8 2 0x6072967090838073865376536072632076536072 box35120_6_gram11_run8_eq (box35120_6_gram11_run16_eq))

private def box35120_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram11_run16 0 0 3 7 (66917237141717) false).map Grid.toRows)
private def box35120_6_gram11_left : Option (Grid 11) := box35120_6_gram11_leftRows.map Grid.ofRows
private theorem box35120_6_gram11_left_eq : splitChild? row35120Orientation.signs box35120_6_gram11_run16 0 0 3 7 (66917237141717) false = box35120_6_gram11_left := by decide +kernel

private def box35120_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram11_run16 0 0 3 7 (66917237141717) true).map Grid.toRows)
private def box35120_6_gram11_right : Option (Grid 11) := box35120_6_gram11_rightRows.map Grid.ofRows
private theorem box35120_6_gram11_right_eq : splitChild? row35120Orientation.signs box35120_6_gram11_run16 0 0 3 7 (66917237141717) true = box35120_6_gram11_right := by decide +kernel

private def box35120_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram11_left.bind (run row35120Orientation.signs 8 0x95609650609776859783758390837083508395738073))).map Grid.toRows)
private def box35120_6_gram12_run0 : Option (Grid 11) := box35120_6_gram12_run0Rows.map Grid.ofRows
private theorem box35120_6_gram12_run0_eq : (box35120_6_gram11_left.bind (run row35120Orientation.signs 8 0x95609650609776859783758390837083508395738073)) = box35120_6_gram12_run0 := by decide +kernel

private def box35120_6_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram12_run0.bind (run row35120Orientation.signs 3 0x956096506097))).map Grid.toRows)
private def box35120_6_gram12_run8 : Option (Grid 11) := box35120_6_gram12_run8Rows.map Grid.ofRows
private theorem box35120_6_gram12_run8_eq : (box35120_6_gram12_run0.bind (run row35120Orientation.signs 3 0x956096506097)) = box35120_6_gram12_run8 := by decide +kernel

private theorem box35120_6_gram12_run : box35120_6_gram11_left.bind (run row35120Orientation.signs 11 0x95609650609776859783758390837083508395738073) = box35120_6_gram12_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x95609650609776859783758390837083508395738073 box35120_6_gram12_run0_eq (box35120_6_gram12_run8_eq)

def box35120_6_gram12 : Tree 11 := .close 11 0x95609650609776859783758390837083508395738073
private theorem box35120_6_gram12_checked : box35120_6_gram12.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box35120_6_gram12_run (by decide +kernel)

private def box35120_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram11_right.bind (run row35120Orientation.signs 8 0x92a6765363726072965050819783908395738073765363723270))).map Grid.toRows)
private def box35120_6_gram13_run0 : Option (Grid 11) := box35120_6_gram13_run0Rows.map Grid.ofRows
private theorem box35120_6_gram13_run0_eq : (box35120_6_gram11_right.bind (run row35120Orientation.signs 8 0x92a6765363726072965050819783908395738073765363723270)) = box35120_6_gram13_run0 := by decide +kernel

private def box35120_6_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram13_run0.bind (run row35120Orientation.signs 5 0x92a67653637260729650))).map Grid.toRows)
private def box35120_6_gram13_run8 : Option (Grid 11) := box35120_6_gram13_run8Rows.map Grid.ofRows
private theorem box35120_6_gram13_run8_eq : (box35120_6_gram13_run0.bind (run row35120Orientation.signs 5 0x92a67653637260729650)) = box35120_6_gram13_run8 := by decide +kernel

private theorem box35120_6_gram13_run : box35120_6_gram11_right.bind (run row35120Orientation.signs 13 0x92a6765363726072965050819783908395738073765363723270) = box35120_6_gram13_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x92a6765363726072965050819783908395738073765363723270 box35120_6_gram13_run0_eq (box35120_6_gram13_run8_eq)

private def box35120_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram13_run8 0 0 0 7 (171787356780042) false).map Grid.toRows)
private def box35120_6_gram13_left : Option (Grid 11) := box35120_6_gram13_leftRows.map Grid.ofRows
private theorem box35120_6_gram13_left_eq : splitChild? row35120Orientation.signs box35120_6_gram13_run8 0 0 0 7 (171787356780042) false = box35120_6_gram13_left := by decide +kernel

private def box35120_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram13_run8 0 0 0 7 (171787356780042) true).map Grid.toRows)
private def box35120_6_gram13_right : Option (Grid 11) := box35120_6_gram13_rightRows.map Grid.ofRows
private theorem box35120_6_gram13_right_eq : splitChild? row35120Orientation.signs box35120_6_gram13_run8 0 0 0 7 (171787356780042) true = box35120_6_gram13_right := by decide +kernel

private def box35120_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram13_left.bind (run row35120Orientation.signs 8 0x32a5a395a593a352a59652965273967092703270))).map Grid.toRows)
private def box35120_6_gram14_run0 : Option (Grid 11) := box35120_6_gram14_run0Rows.map Grid.ofRows
private theorem box35120_6_gram14_run0_eq : (box35120_6_gram13_left.bind (run row35120Orientation.signs 8 0x32a5a395a593a352a59652965273967092703270)) = box35120_6_gram14_run0 := by decide +kernel

private def box35120_6_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram14_run0.bind (run row35120Orientation.signs 2 0x32a5a395))).map Grid.toRows)
private def box35120_6_gram14_run8 : Option (Grid 11) := box35120_6_gram14_run8Rows.map Grid.ofRows
private theorem box35120_6_gram14_run8_eq : (box35120_6_gram14_run0.bind (run row35120Orientation.signs 2 0x32a5a395)) = box35120_6_gram14_run8 := by decide +kernel

private theorem box35120_6_gram14_run : box35120_6_gram13_left.bind (run row35120Orientation.signs 10 0x32a5a395a593a352a59652965273967092703270) = box35120_6_gram14_run8 :=
  run_from_eq row35120Orientation.signs 8 2 0x32a5a395a593a352a59652965273967092703270 box35120_6_gram14_run0_eq (box35120_6_gram14_run8_eq)

def box35120_6_gram14 : Tree 11 := .close 10 0x32a5a395a593a352a59652965273967092703270
private theorem box35120_6_gram14_checked : box35120_6_gram14.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box35120_6_gram14_run (by decide +kernel)

private def box35120_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram13_right.bind (run row35120Orientation.signs 6 0x92a6a253a596527396709270))).map Grid.toRows)
private def box35120_6_gram15_run0 : Option (Grid 11) := box35120_6_gram15_run0Rows.map Grid.ofRows
private theorem box35120_6_gram15_run0_eq : (box35120_6_gram13_right.bind (run row35120Orientation.signs 6 0x92a6a253a596527396709270)) = box35120_6_gram15_run0 := by decide +kernel

private theorem box35120_6_gram15_run : box35120_6_gram13_right.bind (run row35120Orientation.signs 6 0x92a6a253a596527396709270) = box35120_6_gram15_run0 :=
  box35120_6_gram15_run0_eq

def box35120_6_gram15 : Tree 11 := .close 6 0x92a6a253a596527396709270
private theorem box35120_6_gram15_checked : box35120_6_gram15.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box35120_6_gram15_run (by decide +kernel)

def box35120_6_gram13 : Tree 11 := .split 13 0x92a6765363726072965050819783908395738073765363723270 0 7 (171787356780042) box35120_6_gram14 box35120_6_gram15
private theorem box35120_6_gram13_checked : box35120_6_gram13.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box35120_6_gram13_run box35120_6_gram13_left_eq box35120_6_gram13_right_eq box35120_6_gram14_checked box35120_6_gram15_checked

def box35120_6_gram11 : Tree 11 := .split 18 0x607296709083807386537653607263207653607232706320765363726072738171903270 3 7 (66917237141717) box35120_6_gram12 box35120_6_gram13
private theorem box35120_6_gram11_checked : box35120_6_gram11.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box35120_6_gram11_run box35120_6_gram11_left_eq box35120_6_gram11_right_eq box35120_6_gram12_checked box35120_6_gram13_checked

def box35120_6_gram7 : Tree 11 := .split 4 0x9283325052737583 0 7 (146347924167765) box35120_6_gram8 box35120_6_gram11
private theorem box35120_6_gram7_checked : box35120_6_gram7.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box35120_6_gram7_run box35120_6_gram7_left_eq box35120_6_gram7_right_eq box35120_6_gram8_checked box35120_6_gram11_checked

private theorem box35120_6_gram16_run : box35120_6_gram6_right.bind (run row35120Orientation.signs 0 0x0) = box35120_6_gram6_right :=
  run_from_zero row35120Orientation.signs 0 box35120_6_gram6_right

private def box35120_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram6_right 0 0 0 7 (146347924167765) false).map Grid.toRows)
private def box35120_6_gram16_left : Option (Grid 11) := box35120_6_gram16_leftRows.map Grid.ofRows
private theorem box35120_6_gram16_left_eq : splitChild? row35120Orientation.signs box35120_6_gram6_right 0 0 0 7 (146347924167765) false = box35120_6_gram16_left := by decide +kernel

private def box35120_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram6_right 0 0 0 7 (146347924167765) true).map Grid.toRows)
private def box35120_6_gram16_right : Option (Grid 11) := box35120_6_gram16_rightRows.map Grid.ofRows
private theorem box35120_6_gram16_right_eq : splitChild? row35120Orientation.signs box35120_6_gram6_right 0 0 0 7 (146347924167765) true = box35120_6_gram16_right := by decide +kernel

private theorem box35120_6_gram17_run : box35120_6_gram16_left.bind (run row35120Orientation.signs 0 0x0) = box35120_6_gram16_left :=
  run_from_zero row35120Orientation.signs 0 box35120_6_gram16_left

private def box35120_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram16_left 0 0 3 7 (146186731023933) false).map Grid.toRows)
private def box35120_6_gram17_left : Option (Grid 11) := box35120_6_gram17_leftRows.map Grid.ofRows
private theorem box35120_6_gram17_left_eq : splitChild? row35120Orientation.signs box35120_6_gram16_left 0 0 3 7 (146186731023933) false = box35120_6_gram17_left := by decide +kernel

private def box35120_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram16_left 0 0 3 7 (146186731023933) true).map Grid.toRows)
private def box35120_6_gram17_right : Option (Grid 11) := box35120_6_gram17_rightRows.map Grid.ofRows
private theorem box35120_6_gram17_right_eq : splitChild? row35120Orientation.signs box35120_6_gram16_left 0 0 3 7 (146186731023933) true = box35120_6_gram17_right := by decide +kernel

private def box35120_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram17_left.bind (run row35120Orientation.signs 8 0x765363727653637260212180325076535281827121808270632097838073758132707130))).map Grid.toRows)
private def box35120_6_gram18_run0 : Option (Grid 11) := box35120_6_gram18_run0Rows.map Grid.ofRows
private theorem box35120_6_gram18_run0_eq : (box35120_6_gram17_left.bind (run row35120Orientation.signs 8 0x765363727653637260212180325076535281827121808270632097838073758132707130)) = box35120_6_gram18_run0 := by decide +kernel

private def box35120_6_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram18_run0.bind (run row35120Orientation.signs 8 0x7653637276536372602121803250765352818271))).map Grid.toRows)
private def box35120_6_gram18_run8 : Option (Grid 11) := box35120_6_gram18_run8Rows.map Grid.ofRows
private theorem box35120_6_gram18_run8_eq : (box35120_6_gram18_run0.bind (run row35120Orientation.signs 8 0x7653637276536372602121803250765352818271)) = box35120_6_gram18_run8 := by decide +kernel

private def box35120_6_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram18_run8.bind (run row35120Orientation.signs 2 0x76536372))).map Grid.toRows)
private def box35120_6_gram18_run16 : Option (Grid 11) := box35120_6_gram18_run16Rows.map Grid.ofRows
private theorem box35120_6_gram18_run16_eq : (box35120_6_gram18_run8.bind (run row35120Orientation.signs 2 0x76536372)) = box35120_6_gram18_run16 := by decide +kernel

private theorem box35120_6_gram18_run : box35120_6_gram17_left.bind (run row35120Orientation.signs 18 0x765363727653637260212180325076535281827121808270632097838073758132707130) = box35120_6_gram18_run16 :=
  run_from_eq row35120Orientation.signs 8 10 0x765363727653637260212180325076535281827121808270632097838073758132707130 box35120_6_gram18_run0_eq (run_from_eq row35120Orientation.signs 8 2 0x7653637276536372602121803250765352818271 box35120_6_gram18_run8_eq (box35120_6_gram18_run16_eq))

private def box35120_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram18_run16 0 0 0 7 (120908491555488) false).map Grid.toRows)
private def box35120_6_gram18_left : Option (Grid 11) := box35120_6_gram18_leftRows.map Grid.ofRows
private theorem box35120_6_gram18_left_eq : splitChild? row35120Orientation.signs box35120_6_gram18_run16 0 0 0 7 (120908491555488) false = box35120_6_gram18_left := by decide +kernel

private def box35120_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram18_run16 0 0 0 7 (120908491555488) true).map Grid.toRows)
private def box35120_6_gram18_right : Option (Grid 11) := box35120_6_gram18_rightRows.map Grid.ofRows
private theorem box35120_6_gram18_right_eq : splitChild? row35120Orientation.signs box35120_6_gram18_run16 0 0 0 7 (120908491555488) true = box35120_6_gram18_right := by decide +kernel

private def box35120_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram18_left.bind (run row35120Orientation.signs 8 0x92a6a274a7914281218096708470a19490838073765363727581947092707130))).map Grid.toRows)
private def box35120_6_gram19_run0 : Option (Grid 11) := box35120_6_gram19_run0Rows.map Grid.ofRows
private theorem box35120_6_gram19_run0_eq : (box35120_6_gram18_left.bind (run row35120Orientation.signs 8 0x92a6a274a7914281218096708470a19490838073765363727581947092707130)) = box35120_6_gram19_run0 := by decide +kernel

private def box35120_6_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram19_run0.bind (run row35120Orientation.signs 8 0x92a6a274a7914281218096708470a194))).map Grid.toRows)
private def box35120_6_gram19_run8 : Option (Grid 11) := box35120_6_gram19_run8Rows.map Grid.ofRows
private theorem box35120_6_gram19_run8_eq : (box35120_6_gram19_run0.bind (run row35120Orientation.signs 8 0x92a6a274a7914281218096708470a194)) = box35120_6_gram19_run8 := by decide +kernel

private theorem box35120_6_gram19_run : box35120_6_gram18_left.bind (run row35120Orientation.signs 16 0x92a6a274a7914281218096708470a19490838073765363727581947092707130) = box35120_6_gram19_run8 :=
  run_from_eq row35120Orientation.signs 8 8 0x92a6a274a7914281218096708470a19490838073765363727581947092707130 box35120_6_gram19_run0_eq (box35120_6_gram19_run8_eq)

def box35120_6_gram19 : Tree 11 := .close 16 0x92a6a274a7914281218096708470a19490838073765363727581947092707130
private theorem box35120_6_gram19_checked : box35120_6_gram19.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box35120_6_gram19_run (by decide +kernel)

private def box35120_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram18_right.bind (run row35120Orientation.signs 8 0x92a6a253a5969670762060979283765363726072758132707130))).map Grid.toRows)
private def box35120_6_gram20_run0 : Option (Grid 11) := box35120_6_gram20_run0Rows.map Grid.ofRows
private theorem box35120_6_gram20_run0_eq : (box35120_6_gram18_right.bind (run row35120Orientation.signs 8 0x92a6a253a5969670762060979283765363726072758132707130)) = box35120_6_gram20_run0 := by decide +kernel

private def box35120_6_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram20_run0.bind (run row35120Orientation.signs 5 0x92a6a253a59696707620))).map Grid.toRows)
private def box35120_6_gram20_run8 : Option (Grid 11) := box35120_6_gram20_run8Rows.map Grid.ofRows
private theorem box35120_6_gram20_run8_eq : (box35120_6_gram20_run0.bind (run row35120Orientation.signs 5 0x92a6a253a59696707620)) = box35120_6_gram20_run8 := by decide +kernel

private theorem box35120_6_gram20_run : box35120_6_gram18_right.bind (run row35120Orientation.signs 13 0x92a6a253a5969670762060979283765363726072758132707130) = box35120_6_gram20_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x92a6a253a5969670762060979283765363726072758132707130 box35120_6_gram20_run0_eq (box35120_6_gram20_run8_eq)

def box35120_6_gram20 : Tree 11 := .close 13 0x92a6a253a5969670762060979283765363726072758132707130
private theorem box35120_6_gram20_checked : box35120_6_gram20.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box35120_6_gram20_run (by decide +kernel)

def box35120_6_gram18 : Tree 11 := .split 18 0x765363727653637260212180325076535281827121808270632097838073758132707130 0 7 (120908491555488) box35120_6_gram19 box35120_6_gram20
private theorem box35120_6_gram18_checked : box35120_6_gram18.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box35120_6_gram18_run box35120_6_gram18_left_eq box35120_6_gram18_right_eq box35120_6_gram19_checked box35120_6_gram20_checked

private def box35120_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram17_right.bind (run row35120Orientation.signs 8 0x92a6a274a791928142818271918096708470762060212180827071838073738184717130))).map Grid.toRows)
private def box35120_6_gram21_run0 : Option (Grid 11) := box35120_6_gram21_run0Rows.map Grid.ofRows
private theorem box35120_6_gram21_run0_eq : (box35120_6_gram17_right.bind (run row35120Orientation.signs 8 0x92a6a274a791928142818271918096708470762060212180827071838073738184717130)) = box35120_6_gram21_run0 := by decide +kernel

private def box35120_6_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram21_run0.bind (run row35120Orientation.signs 8 0x92a6a274a7919281428182719180967084707620))).map Grid.toRows)
private def box35120_6_gram21_run8 : Option (Grid 11) := box35120_6_gram21_run8Rows.map Grid.ofRows
private theorem box35120_6_gram21_run8_eq : (box35120_6_gram21_run0.bind (run row35120Orientation.signs 8 0x92a6a274a7919281428182719180967084707620)) = box35120_6_gram21_run8 := by decide +kernel

private def box35120_6_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram21_run8.bind (run row35120Orientation.signs 2 0x92a6a274))).map Grid.toRows)
private def box35120_6_gram21_run16 : Option (Grid 11) := box35120_6_gram21_run16Rows.map Grid.ofRows
private theorem box35120_6_gram21_run16_eq : (box35120_6_gram21_run8.bind (run row35120Orientation.signs 2 0x92a6a274)) = box35120_6_gram21_run16 := by decide +kernel

private theorem box35120_6_gram21_run : box35120_6_gram17_right.bind (run row35120Orientation.signs 18 0x92a6a274a791928142818271918096708470762060212180827071838073738184717130) = box35120_6_gram21_run16 :=
  run_from_eq row35120Orientation.signs 8 10 0x92a6a274a791928142818271918096708470762060212180827071838073738184717130 box35120_6_gram21_run0_eq (run_from_eq row35120Orientation.signs 8 2 0x92a6a274a7919281428182719180967084707620 box35120_6_gram21_run8_eq (box35120_6_gram21_run16_eq))

def box35120_6_gram21 : Tree 11 := .close 18 0x92a6a274a791928142818271918096708470762060212180827071838073738184717130
private theorem box35120_6_gram21_checked : box35120_6_gram21.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box35120_6_gram21_run (by decide +kernel)

def box35120_6_gram17 : Tree 11 := .split 0 0x0 3 7 (146186731023933) box35120_6_gram18 box35120_6_gram21
private theorem box35120_6_gram17_checked : box35120_6_gram17.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box35120_6_gram17_run box35120_6_gram17_left_eq box35120_6_gram17_right_eq box35120_6_gram18_checked box35120_6_gram21_checked

private def box35120_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram16_right.bind (run row35120Orientation.signs 1 0x7581))).map Grid.toRows)
private def box35120_6_gram22_run0 : Option (Grid 11) := box35120_6_gram22_run0Rows.map Grid.ofRows
private theorem box35120_6_gram22_run0_eq : (box35120_6_gram16_right.bind (run row35120Orientation.signs 1 0x7581)) = box35120_6_gram22_run0 := by decide +kernel

private theorem box35120_6_gram22_run : box35120_6_gram16_right.bind (run row35120Orientation.signs 1 0x7581) = box35120_6_gram22_run0 :=
  box35120_6_gram22_run0_eq

private def box35120_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram22_run0 0 0 3 7 (145907156585458) false).map Grid.toRows)
private def box35120_6_gram22_left : Option (Grid 11) := box35120_6_gram22_leftRows.map Grid.ofRows
private theorem box35120_6_gram22_left_eq : splitChild? row35120Orientation.signs box35120_6_gram22_run0 0 0 3 7 (145907156585458) false = box35120_6_gram22_left := by decide +kernel

private def box35120_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram22_run0 0 0 3 7 (145907156585458) true).map Grid.toRows)
private def box35120_6_gram22_right : Option (Grid 11) := box35120_6_gram22_rightRows.map Grid.ofRows
private theorem box35120_6_gram22_right_eq : splitChild? row35120Orientation.signs box35120_6_gram22_run0 0 0 3 7 (145907156585458) true = box35120_6_gram22_right := by decide +kernel

private def box35120_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram22_left.bind (run row35120Orientation.signs 8 0x76536072632076536072632076536072632097833270))).map Grid.toRows)
private def box35120_6_gram23_run0 : Option (Grid 11) := box35120_6_gram23_run0Rows.map Grid.ofRows
private theorem box35120_6_gram23_run0_eq : (box35120_6_gram22_left.bind (run row35120Orientation.signs 8 0x76536072632076536072632076536072632097833270)) = box35120_6_gram23_run0 := by decide +kernel

private def box35120_6_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram23_run0.bind (run row35120Orientation.signs 3 0x765360726320))).map Grid.toRows)
private def box35120_6_gram23_run8 : Option (Grid 11) := box35120_6_gram23_run8Rows.map Grid.ofRows
private theorem box35120_6_gram23_run8_eq : (box35120_6_gram23_run0.bind (run row35120Orientation.signs 3 0x765360726320)) = box35120_6_gram23_run8 := by decide +kernel

private theorem box35120_6_gram23_run : box35120_6_gram22_left.bind (run row35120Orientation.signs 11 0x76536072632076536072632076536072632097833270) = box35120_6_gram23_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x76536072632076536072632076536072632097833270 box35120_6_gram23_run0_eq (box35120_6_gram23_run8_eq)

private def box35120_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram23_run8 0 0 0 7 (171787356780042) false).map Grid.toRows)
private def box35120_6_gram23_left : Option (Grid 11) := box35120_6_gram23_leftRows.map Grid.ofRows
private theorem box35120_6_gram23_left_eq : splitChild? row35120Orientation.signs box35120_6_gram23_run8 0 0 0 7 (171787356780042) false = box35120_6_gram23_left := by decide +kernel

private def box35120_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram23_run8 0 0 0 7 (171787356780042) true).map Grid.toRows)
private def box35120_6_gram23_right : Option (Grid 11) := box35120_6_gram23_rightRows.map Grid.ofRows
private theorem box35120_6_gram23_right_eq : splitChild? row35120Orientation.signs box35120_6_gram23_run8 0 0 0 7 (171787356780042) true = box35120_6_gram23_right := by decide +kernel

private def box35120_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram23_left.bind (run row35120Orientation.signs 8 0x92a6a2539670a596607296707653607263709283765360725281827121806370632080737653637260727581827132707130))).map Grid.toRows)
private def box35120_6_gram24_run0 : Option (Grid 11) := box35120_6_gram24_run0Rows.map Grid.ofRows
private theorem box35120_6_gram24_run0_eq : (box35120_6_gram23_left.bind (run row35120Orientation.signs 8 0x92a6a2539670a596607296707653607263709283765360725281827121806370632080737653637260727581827132707130)) = box35120_6_gram24_run0 := by decide +kernel

private def box35120_6_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram24_run0.bind (run row35120Orientation.signs 8 0x92a6a2539670a5966072967076536072637092837653607252818271218063706320))).map Grid.toRows)
private def box35120_6_gram24_run8 : Option (Grid 11) := box35120_6_gram24_run8Rows.map Grid.ofRows
private theorem box35120_6_gram24_run8_eq : (box35120_6_gram24_run0.bind (run row35120Orientation.signs 8 0x92a6a2539670a5966072967076536072637092837653607252818271218063706320)) = box35120_6_gram24_run8 := by decide +kernel

private def box35120_6_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram24_run8.bind (run row35120Orientation.signs 8 0x92a6a2539670a59660729670765360726370))).map Grid.toRows)
private def box35120_6_gram24_run16 : Option (Grid 11) := box35120_6_gram24_run16Rows.map Grid.ofRows
private theorem box35120_6_gram24_run16_eq : (box35120_6_gram24_run8.bind (run row35120Orientation.signs 8 0x92a6a2539670a59660729670765360726370)) = box35120_6_gram24_run16 := by decide +kernel

private def box35120_6_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram24_run16.bind (run row35120Orientation.signs 1 0x92a6))).map Grid.toRows)
private def box35120_6_gram24_run24 : Option (Grid 11) := box35120_6_gram24_run24Rows.map Grid.ofRows
private theorem box35120_6_gram24_run24_eq : (box35120_6_gram24_run16.bind (run row35120Orientation.signs 1 0x92a6)) = box35120_6_gram24_run24 := by decide +kernel

private theorem box35120_6_gram24_run : box35120_6_gram23_left.bind (run row35120Orientation.signs 25 0x92a6a2539670a596607296707653607263709283765360725281827121806370632080737653637260727581827132707130) = box35120_6_gram24_run24 :=
  run_from_eq row35120Orientation.signs 8 17 0x92a6a2539670a596607296707653607263709283765360725281827121806370632080737653637260727581827132707130 box35120_6_gram24_run0_eq (run_from_eq row35120Orientation.signs 8 9 0x92a6a2539670a5966072967076536072637092837653607252818271218063706320 box35120_6_gram24_run8_eq (run_from_eq row35120Orientation.signs 8 1 0x92a6a2539670a59660729670765360726370 box35120_6_gram24_run16_eq (box35120_6_gram24_run24_eq)))

def box35120_6_gram24 : Tree 11 := .close 25 0x92a6a2539670a596607296707653607263709283765360725281827121806370632080737653637260727581827132707130
private theorem box35120_6_gram24_checked : box35120_6_gram24.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box35120_6_gram24_run (by decide +kernel)

private def box35120_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram23_right.bind (run row35120Orientation.signs 8 0x76536320648586536372758154818471967032707130))).map Grid.toRows)
private def box35120_6_gram25_run0 : Option (Grid 11) := box35120_6_gram25_run0Rows.map Grid.ofRows
private theorem box35120_6_gram25_run0_eq : (box35120_6_gram23_right.bind (run row35120Orientation.signs 8 0x76536320648586536372758154818471967032707130)) = box35120_6_gram25_run0 := by decide +kernel

private def box35120_6_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram25_run0.bind (run row35120Orientation.signs 3 0x765363206485))).map Grid.toRows)
private def box35120_6_gram25_run8 : Option (Grid 11) := box35120_6_gram25_run8Rows.map Grid.ofRows
private theorem box35120_6_gram25_run8_eq : (box35120_6_gram25_run0.bind (run row35120Orientation.signs 3 0x765363206485)) = box35120_6_gram25_run8 := by decide +kernel

private theorem box35120_6_gram25_run : box35120_6_gram23_right.bind (run row35120Orientation.signs 11 0x76536320648586536372758154818471967032707130) = box35120_6_gram25_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x76536320648586536372758154818471967032707130 box35120_6_gram25_run0_eq (box35120_6_gram25_run8_eq)

private def box35120_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram25_run8 0 0 3 7 (124305614382382) false).map Grid.toRows)
private def box35120_6_gram25_left : Option (Grid 11) := box35120_6_gram25_leftRows.map Grid.ofRows
private theorem box35120_6_gram25_left_eq : splitChild? row35120Orientation.signs box35120_6_gram25_run8 0 0 3 7 (124305614382382) false = box35120_6_gram25_left := by decide +kernel

private def box35120_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram25_run8 0 0 3 7 (124305614382382) true).map Grid.toRows)
private def box35120_6_gram25_right : Option (Grid 11) := box35120_6_gram25_rightRows.map Grid.ofRows
private theorem box35120_6_gram25_right_eq : splitChild? row35120Orientation.signs box35120_6_gram25_run8 0 0 3 7 (124305614382382) true = box35120_6_gram25_right := by decide +kernel

private def box35120_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram25_left.bind (run row35120Orientation.signs 8 0x92a6a253a59692838271964090839573527380736072))).map Grid.toRows)
private def box35120_6_gram26_run0 : Option (Grid 11) := box35120_6_gram26_run0Rows.map Grid.ofRows
private theorem box35120_6_gram26_run0_eq : (box35120_6_gram25_left.bind (run row35120Orientation.signs 8 0x92a6a253a59692838271964090839573527380736072)) = box35120_6_gram26_run0 := by decide +kernel

private def box35120_6_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram26_run0.bind (run row35120Orientation.signs 3 0x92a6a253a596))).map Grid.toRows)
private def box35120_6_gram26_run8 : Option (Grid 11) := box35120_6_gram26_run8Rows.map Grid.ofRows
private theorem box35120_6_gram26_run8_eq : (box35120_6_gram26_run0.bind (run row35120Orientation.signs 3 0x92a6a253a596)) = box35120_6_gram26_run8 := by decide +kernel

private theorem box35120_6_gram26_run : box35120_6_gram25_left.bind (run row35120Orientation.signs 11 0x92a6a253a59692838271964090839573527380736072) = box35120_6_gram26_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x92a6a253a59692838271964090839573527380736072 box35120_6_gram26_run0_eq (box35120_6_gram26_run8_eq)

def box35120_6_gram26 : Tree 11 := .close 11 0x92a6a253a59692838271964090839573527380736072
private theorem box35120_6_gram26_checked : box35120_6_gram26.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box35120_6_gram26_run (by decide +kernel)

private def box35120_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram25_right.bind (run row35120Orientation.signs 8 0x92a69283a25352812180964064858073a54354818471437182717130))).map Grid.toRows)
private def box35120_6_gram27_run0 : Option (Grid 11) := box35120_6_gram27_run0Rows.map Grid.ofRows
private theorem box35120_6_gram27_run0_eq : (box35120_6_gram25_right.bind (run row35120Orientation.signs 8 0x92a69283a25352812180964064858073a54354818471437182717130)) = box35120_6_gram27_run0 := by decide +kernel

private def box35120_6_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram27_run0.bind (run row35120Orientation.signs 6 0x92a69283a253528121809640))).map Grid.toRows)
private def box35120_6_gram27_run8 : Option (Grid 11) := box35120_6_gram27_run8Rows.map Grid.ofRows
private theorem box35120_6_gram27_run8_eq : (box35120_6_gram27_run0.bind (run row35120Orientation.signs 6 0x92a69283a253528121809640)) = box35120_6_gram27_run8 := by decide +kernel

private theorem box35120_6_gram27_run : box35120_6_gram25_right.bind (run row35120Orientation.signs 14 0x92a69283a25352812180964064858073a54354818471437182717130) = box35120_6_gram27_run8 :=
  run_from_eq row35120Orientation.signs 8 6 0x92a69283a25352812180964064858073a54354818471437182717130 box35120_6_gram27_run0_eq (box35120_6_gram27_run8_eq)

def box35120_6_gram27 : Tree 11 := .close 14 0x92a69283a25352812180964064858073a54354818471437182717130
private theorem box35120_6_gram27_checked : box35120_6_gram27.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box35120_6_gram27_run (by decide +kernel)

def box35120_6_gram25 : Tree 11 := .split 11 0x76536320648586536372758154818471967032707130 3 7 (124305614382382) box35120_6_gram26 box35120_6_gram27
private theorem box35120_6_gram25_checked : box35120_6_gram25.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box35120_6_gram25_run box35120_6_gram25_left_eq box35120_6_gram25_right_eq box35120_6_gram26_checked box35120_6_gram27_checked

def box35120_6_gram23 : Tree 11 := .split 11 0x76536072632076536072632076536072632097833270 0 7 (171787356780042) box35120_6_gram24 box35120_6_gram25
private theorem box35120_6_gram23_checked : box35120_6_gram23.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box35120_6_gram23_run box35120_6_gram23_left_eq box35120_6_gram23_right_eq box35120_6_gram24_checked box35120_6_gram25_checked

private def box35120_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram22_right.bind (run row35120Orientation.signs 8 0x607276536320607276536371632060725281765321803250632032105281827121808073607275817381827176517130))).map Grid.toRows)
private def box35120_6_gram28_run0 : Option (Grid 11) := box35120_6_gram28_run0Rows.map Grid.ofRows
private theorem box35120_6_gram28_run0_eq : (box35120_6_gram22_right.bind (run row35120Orientation.signs 8 0x607276536320607276536371632060725281765321803250632032105281827121808073607275817381827176517130)) = box35120_6_gram28_run0 := by decide +kernel

private def box35120_6_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram28_run0.bind (run row35120Orientation.signs 8 0x6072765363206072765363716320607252817653218032506320321052818271))).map Grid.toRows)
private def box35120_6_gram28_run8 : Option (Grid 11) := box35120_6_gram28_run8Rows.map Grid.ofRows
private theorem box35120_6_gram28_run8_eq : (box35120_6_gram28_run0.bind (run row35120Orientation.signs 8 0x6072765363206072765363716320607252817653218032506320321052818271)) = box35120_6_gram28_run8 := by decide +kernel

private def box35120_6_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram28_run8.bind (run row35120Orientation.signs 8 0x60727653632060727653637163206072))).map Grid.toRows)
private def box35120_6_gram28_run16 : Option (Grid 11) := box35120_6_gram28_run16Rows.map Grid.ofRows
private theorem box35120_6_gram28_run16_eq : (box35120_6_gram28_run8.bind (run row35120Orientation.signs 8 0x60727653632060727653637163206072)) = box35120_6_gram28_run16 := by decide +kernel

private theorem box35120_6_gram28_run : box35120_6_gram22_right.bind (run row35120Orientation.signs 24 0x607276536320607276536371632060725281765321803250632032105281827121808073607275817381827176517130) = box35120_6_gram28_run16 :=
  run_from_eq row35120Orientation.signs 8 16 0x607276536320607276536371632060725281765321803250632032105281827121808073607275817381827176517130 box35120_6_gram28_run0_eq (run_from_eq row35120Orientation.signs 8 8 0x6072765363206072765363716320607252817653218032506320321052818271 box35120_6_gram28_run8_eq (box35120_6_gram28_run16_eq))

private def box35120_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram28_run16 0 0 0 7 (171787356780042) false).map Grid.toRows)
private def box35120_6_gram28_left : Option (Grid 11) := box35120_6_gram28_leftRows.map Grid.ofRows
private theorem box35120_6_gram28_left_eq : splitChild? row35120Orientation.signs box35120_6_gram28_run16 0 0 0 7 (171787356780042) false = box35120_6_gram28_left := by decide +kernel

private def box35120_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_6_gram28_run16 0 0 0 7 (171787356780042) true).map Grid.toRows)
private def box35120_6_gram28_right : Option (Grid 11) := box35120_6_gram28_rightRows.map Grid.ofRows
private theorem box35120_6_gram28_right_eq : splitChild? row35120Orientation.signs box35120_6_gram28_run16 0 0 0 7 (171787356780042) true = box35120_6_gram28_right := by decide +kernel

private def box35120_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram28_left.bind (run row35120Orientation.signs 8 0x32103298219892a6a25352818271327096402130329892a664858653a253a5436072548173818471637143718271967032707130))).map Grid.toRows)
private def box35120_6_gram29_run0 : Option (Grid 11) := box35120_6_gram29_run0Rows.map Grid.ofRows
private theorem box35120_6_gram29_run0_eq : (box35120_6_gram28_left.bind (run row35120Orientation.signs 8 0x32103298219892a6a25352818271327096402130329892a664858653a253a5436072548173818471637143718271967032707130)) = box35120_6_gram29_run0 := by decide +kernel

private def box35120_6_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram29_run0.bind (run row35120Orientation.signs 8 0x32103298219892a6a25352818271327096402130329892a664858653a253a54360725481))).map Grid.toRows)
private def box35120_6_gram29_run8 : Option (Grid 11) := box35120_6_gram29_run8Rows.map Grid.ofRows
private theorem box35120_6_gram29_run8_eq : (box35120_6_gram29_run0.bind (run row35120Orientation.signs 8 0x32103298219892a6a25352818271327096402130329892a664858653a253a54360725481)) = box35120_6_gram29_run8 := by decide +kernel

private def box35120_6_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram29_run8.bind (run row35120Orientation.signs 8 0x32103298219892a6a25352818271327096402130))).map Grid.toRows)
private def box35120_6_gram29_run16 : Option (Grid 11) := box35120_6_gram29_run16Rows.map Grid.ofRows
private theorem box35120_6_gram29_run16_eq : (box35120_6_gram29_run8.bind (run row35120Orientation.signs 8 0x32103298219892a6a25352818271327096402130)) = box35120_6_gram29_run16 := by decide +kernel

private def box35120_6_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram29_run16.bind (run row35120Orientation.signs 2 0x32103298))).map Grid.toRows)
private def box35120_6_gram29_run24 : Option (Grid 11) := box35120_6_gram29_run24Rows.map Grid.ofRows
private theorem box35120_6_gram29_run24_eq : (box35120_6_gram29_run16.bind (run row35120Orientation.signs 2 0x32103298)) = box35120_6_gram29_run24 := by decide +kernel

private theorem box35120_6_gram29_run : box35120_6_gram28_left.bind (run row35120Orientation.signs 26 0x32103298219892a6a25352818271327096402130329892a664858653a253a5436072548173818471637143718271967032707130) = box35120_6_gram29_run24 :=
  run_from_eq row35120Orientation.signs 8 18 0x32103298219892a6a25352818271327096402130329892a664858653a253a5436072548173818471637143718271967032707130 box35120_6_gram29_run0_eq (run_from_eq row35120Orientation.signs 8 10 0x32103298219892a6a25352818271327096402130329892a664858653a253a54360725481 box35120_6_gram29_run8_eq (run_from_eq row35120Orientation.signs 8 2 0x32103298219892a6a25352818271327096402130 box35120_6_gram29_run16_eq (box35120_6_gram29_run24_eq)))

def box35120_6_gram29 : Tree 11 := .close 26 0x32103298219892a6a25352818271327096402130329892a664858653a253a5436072548173818471637143718271967032707130
private theorem box35120_6_gram29_checked : box35120_6_gram29.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box35120_6_gram29_run (by decide +kernel)

private def box35120_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram28_right.bind (run row35120Orientation.signs 8 0x92a6a253964064859283a543548194718471437132707130))).map Grid.toRows)
private def box35120_6_gram30_run0 : Option (Grid 11) := box35120_6_gram30_run0Rows.map Grid.ofRows
private theorem box35120_6_gram30_run0_eq : (box35120_6_gram28_right.bind (run row35120Orientation.signs 8 0x92a6a253964064859283a543548194718471437132707130)) = box35120_6_gram30_run0 := by decide +kernel

private def box35120_6_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_6_gram30_run0.bind (run row35120Orientation.signs 4 0x92a6a25396406485))).map Grid.toRows)
private def box35120_6_gram30_run8 : Option (Grid 11) := box35120_6_gram30_run8Rows.map Grid.ofRows
private theorem box35120_6_gram30_run8_eq : (box35120_6_gram30_run0.bind (run row35120Orientation.signs 4 0x92a6a25396406485)) = box35120_6_gram30_run8 := by decide +kernel

private theorem box35120_6_gram30_run : box35120_6_gram28_right.bind (run row35120Orientation.signs 12 0x92a6a253964064859283a543548194718471437132707130) = box35120_6_gram30_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x92a6a253964064859283a543548194718471437132707130 box35120_6_gram30_run0_eq (box35120_6_gram30_run8_eq)

def box35120_6_gram30 : Tree 11 := .close 12 0x92a6a253964064859283a543548194718471437132707130
private theorem box35120_6_gram30_checked : box35120_6_gram30.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box35120_6_gram30_run (by decide +kernel)

def box35120_6_gram28 : Tree 11 := .split 24 0x607276536320607276536371632060725281765321803250632032105281827121808073607275817381827176517130 0 7 (171787356780042) box35120_6_gram29 box35120_6_gram30
private theorem box35120_6_gram28_checked : box35120_6_gram28.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box35120_6_gram28_run box35120_6_gram28_left_eq box35120_6_gram28_right_eq box35120_6_gram29_checked box35120_6_gram30_checked

def box35120_6_gram22 : Tree 11 := .split 1 0x7581 3 7 (145907156585458) box35120_6_gram23 box35120_6_gram28
private theorem box35120_6_gram22_checked : box35120_6_gram22.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box35120_6_gram22_run box35120_6_gram22_left_eq box35120_6_gram22_right_eq box35120_6_gram23_checked box35120_6_gram28_checked

def box35120_6_gram16 : Tree 11 := .split 0 0x0 0 7 (146347924167765) box35120_6_gram17 box35120_6_gram22
private theorem box35120_6_gram16_checked : box35120_6_gram16.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box35120_6_gram16_run box35120_6_gram16_left_eq box35120_6_gram16_right_eq box35120_6_gram17_checked box35120_6_gram22_checked

def box35120_6_gram6 : Tree 11 := .split 1 0x6072 3 7 (102704072179307) box35120_6_gram7 box35120_6_gram16
private theorem box35120_6_gram6_checked : box35120_6_gram6.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box35120_6_gram6_run box35120_6_gram6_left_eq box35120_6_gram6_right_eq box35120_6_gram7_checked box35120_6_gram16_checked

def box35120_6_gram0 : Tree 11 := .split 13 0x9283825332102130321073856185958391834351803150312130 0 7 (95469058943211) box35120_6_gram1 box35120_6_gram6
private theorem box35120_6_gram0_checked : box35120_6_gram0.checkToFrom row35120Orientation.signs (fun _ => false) box35120_6_start = true :=
  Tree.checkToFrom_split_eq box35120_6_gram0_run box35120_6_gram0_left_eq box35120_6_gram0_right_eq box35120_6_gram1_checked box35120_6_gram6_checked

def box35120_6 : CoherenceTree 11 := .box box35120_6_gram0

theorem box35120_6_checked : box35120_6.withAngles row35120Pattern row35120Orientation.signs row35120Cuts
    (fun _ _ => false) (196796924326324, 197226789392319) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35120Pattern) (s := row35120Orientation.signs) (cuts := row35120Cuts)
    (finish := (fun _ _ => false)) (b := (196796924326324, 197226789392319)) (t := box35120_6_gram0)
    box35120_6_start_eq box35120_6_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
