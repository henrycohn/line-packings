module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box11.Bounds

/-! # Gram checks for row 10541 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram0_left.bind (run row10541Orientation.signs 12 0x403143804310403143804310403143804310403143804031))).map Grid.toRows)
private def box10541_11_gram1_run0 : Option (Grid 12) := box10541_11_gram1_run0Rows.map Grid.ofRows
private theorem box10541_11_gram1_run0_eq : (box10541_11_gram0_left.bind (run row10541Orientation.signs 12 0x403143804310403143804310403143804310403143804031)) = box10541_11_gram1_run0 := by decide +kernel

private theorem box10541_11_gram1_run : box10541_11_gram0_left.bind (run row10541Orientation.signs 12 0x403143804310403143804310403143804310403143804031) = box10541_11_gram1_run0 :=
  box10541_11_gram1_run0_eq

private def box10541_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram1_run0 0 0 4 6 (-116858542213403) false).map Grid.toRows)
private def box10541_11_gram1_left : Option (Grid 12) := box10541_11_gram1_leftRows.map Grid.ofRows
private theorem box10541_11_gram1_left_eq : splitChild? row10541Orientation.signs box10541_11_gram1_run0 0 0 4 6 (-116858542213403) false = box10541_11_gram1_left := by decide +kernel

private def box10541_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram1_run0 0 0 4 6 (-116858542213403) true).map Grid.toRows)
private def box10541_11_gram1_right : Option (Grid 12) := box10541_11_gram1_rightRows.map Grid.ofRows
private theorem box10541_11_gram1_right_eq : splitChild? row10541Orientation.signs box10541_11_gram1_run0 0 0 4 6 (-116858542213403) true = box10541_11_gram1_right := by decide +kernel

private theorem box10541_11_gram2_run : box10541_11_gram1_left.bind (run row10541Orientation.signs 0 0x0) = box10541_11_gram1_left :=
  run_from_zero row10541Orientation.signs 0 box10541_11_gram1_left

private def box10541_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram1_left 0 0 3 4 (97285269099407) false).map Grid.toRows)
private def box10541_11_gram2_left : Option (Grid 12) := box10541_11_gram2_leftRows.map Grid.ofRows
private theorem box10541_11_gram2_left_eq : splitChild? row10541Orientation.signs box10541_11_gram1_left 0 0 3 4 (97285269099407) false = box10541_11_gram2_left := by decide +kernel

private def box10541_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram1_left 0 0 3 4 (97285269099407) true).map Grid.toRows)
private def box10541_11_gram2_right : Option (Grid 12) := box10541_11_gram2_rightRows.map Grid.ofRows
private theorem box10541_11_gram2_right_eq : splitChild? row10541Orientation.signs box10541_11_gram1_left 0 0 3 4 (97285269099407) true = box10541_11_gram2_right := by decide +kernel

private def box10541_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram2_left.bind (run row10541Orientation.signs 7 0x4031438040314380934190414031))).map Grid.toRows)
private def box10541_11_gram3_run0 : Option (Grid 12) := box10541_11_gram3_run0Rows.map Grid.ofRows
private theorem box10541_11_gram3_run0_eq : (box10541_11_gram2_left.bind (run row10541Orientation.signs 7 0x4031438040314380934190414031)) = box10541_11_gram3_run0 := by decide +kernel

private theorem box10541_11_gram3_run : box10541_11_gram2_left.bind (run row10541Orientation.signs 7 0x4031438040314380934190414031) = box10541_11_gram3_run0 :=
  box10541_11_gram3_run0_eq

private def box10541_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram3_run0 0 0 3 6 (71177256309250) false).map Grid.toRows)
private def box10541_11_gram3_left : Option (Grid 12) := box10541_11_gram3_leftRows.map Grid.ofRows
private theorem box10541_11_gram3_left_eq : splitChild? row10541Orientation.signs box10541_11_gram3_run0 0 0 3 6 (71177256309250) false = box10541_11_gram3_left := by decide +kernel

private def box10541_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram3_run0 0 0 3 6 (71177256309250) true).map Grid.toRows)
private def box10541_11_gram3_right : Option (Grid 12) := box10541_11_gram3_rightRows.map Grid.ofRows
private theorem box10541_11_gram3_right_eq : splitChild? row10541Orientation.signs box10541_11_gram3_run0 0 0 3 6 (71177256309250) true = box10541_11_gram3_right := by decide +kernel

private def box10541_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram3_left.bind (run row10541Orientation.signs 1 0x6173))).map Grid.toRows)
private def box10541_11_gram4_run0 : Option (Grid 12) := box10541_11_gram4_run0Rows.map Grid.ofRows
private theorem box10541_11_gram4_run0_eq : (box10541_11_gram3_left.bind (run row10541Orientation.signs 1 0x6173)) = box10541_11_gram4_run0 := by decide +kernel

private theorem box10541_11_gram4_run : box10541_11_gram3_left.bind (run row10541Orientation.signs 1 0x6173) = box10541_11_gram4_run0 :=
  box10541_11_gram4_run0_eq

private def box10541_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram4_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box10541_11_gram4_left : Option (Grid 12) := box10541_11_gram4_leftRows.map Grid.ofRows
private theorem box10541_11_gram4_left_eq : splitChild? row10541Orientation.signs box10541_11_gram4_run0 0 0 4 6 (-162539828117555) false = box10541_11_gram4_left := by decide +kernel

private def box10541_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram4_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box10541_11_gram4_right : Option (Grid 12) := box10541_11_gram4_rightRows.map Grid.ofRows
private theorem box10541_11_gram4_right_eq : splitChild? row10541Orientation.signs box10541_11_gram4_run0 0 0 4 6 (-162539828117555) true = box10541_11_gram4_right := by decide +kernel

private def box10541_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694))).map Grid.toRows)
private def box10541_11_gram5_run0 : Option (Grid 12) := box10541_11_gram5_run0Rows.map Grid.ofRows
private theorem box10541_11_gram5_run0_eq : (box10541_11_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694)) = box10541_11_gram5_run0 := by decide +kernel

private theorem box10541_11_gram5_run : box10541_11_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694) = box10541_11_gram5_run0 :=
  box10541_11_gram5_run0_eq

private def box10541_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram5_run0 0 0 3 4 (73812364361793) false).map Grid.toRows)
private def box10541_11_gram5_left : Option (Grid 12) := box10541_11_gram5_leftRows.map Grid.ofRows
private theorem box10541_11_gram5_left_eq : splitChild? row10541Orientation.signs box10541_11_gram5_run0 0 0 3 4 (73812364361793) false = box10541_11_gram5_left := by decide +kernel

private def box10541_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram5_run0 0 0 3 4 (73812364361793) true).map Grid.toRows)
private def box10541_11_gram5_right : Option (Grid 12) := box10541_11_gram5_rightRows.map Grid.ofRows
private theorem box10541_11_gram5_right_eq : splitChild? row10541Orientation.signs box10541_11_gram5_run0 0 0 3 4 (73812364361793) true = box10541_11_gram5_right := by decide +kernel

private def box10541_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram5_left.bind (run row10541Orientation.signs 17 0x93a797a693a6a3969376a694a3949764a94343807430936440837063804360439341))).map Grid.toRows)
private def box10541_11_gram6_run0 : Option (Grid 12) := box10541_11_gram6_run0Rows.map Grid.ofRows
private theorem box10541_11_gram6_run0_eq : (box10541_11_gram5_left.bind (run row10541Orientation.signs 17 0x93a797a693a6a3969376a694a3949764a94343807430936440837063804360439341)) = box10541_11_gram6_run0 := by decide +kernel

private theorem box10541_11_gram6_run : box10541_11_gram5_left.bind (run row10541Orientation.signs 17 0x93a797a693a6a3969376a694a3949764a94343807430936440837063804360439341) = box10541_11_gram6_run0 :=
  box10541_11_gram6_run0_eq

def box10541_11_gram6 : Tree 12 := .close 17 0x93a797a693a6a3969376a694a3949764a94343807430936440837063804360439341
private theorem box10541_11_gram6_checked : box10541_11_gram6.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram6_run (by decide +kernel)

private def box10541_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram5_right.bind (run row10541Orientation.signs 3 0x814360434031))).map Grid.toRows)
private def box10541_11_gram7_run0 : Option (Grid 12) := box10541_11_gram7_run0Rows.map Grid.ofRows
private theorem box10541_11_gram7_run0_eq : (box10541_11_gram5_right.bind (run row10541Orientation.signs 3 0x814360434031)) = box10541_11_gram7_run0 := by decide +kernel

private theorem box10541_11_gram7_run : box10541_11_gram5_right.bind (run row10541Orientation.signs 3 0x814360434031) = box10541_11_gram7_run0 :=
  box10541_11_gram7_run0_eq

private def box10541_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram7_run0 0 0 3 6 (48336613357174) false).map Grid.toRows)
private def box10541_11_gram7_left : Option (Grid 12) := box10541_11_gram7_leftRows.map Grid.ofRows
private theorem box10541_11_gram7_left_eq : splitChild? row10541Orientation.signs box10541_11_gram7_run0 0 0 3 6 (48336613357174) false = box10541_11_gram7_left := by decide +kernel

private def box10541_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram7_run0 0 0 3 6 (48336613357174) true).map Grid.toRows)
private def box10541_11_gram7_right : Option (Grid 12) := box10541_11_gram7_rightRows.map Grid.ofRows
private theorem box10541_11_gram7_right_eq : splitChild? row10541Orientation.signs box10541_11_gram7_run0 0 0 3 6 (48336613357174) true = box10541_11_gram7_right := by decide +kernel

private def box10541_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram7_left.bind (run row10541Orientation.signs 24 0x816464936183816381438631613043969376869493849764618398618631603174306130618386737063604360323260))).map Grid.toRows)
private def box10541_11_gram8_run0 : Option (Grid 12) := box10541_11_gram8_run0Rows.map Grid.ofRows
private theorem box10541_11_gram8_run0_eq : (box10541_11_gram7_left.bind (run row10541Orientation.signs 24 0x816464936183816381438631613043969376869493849764618398618631603174306130618386737063604360323260)) = box10541_11_gram8_run0 := by decide +kernel

private theorem box10541_11_gram8_run : box10541_11_gram7_left.bind (run row10541Orientation.signs 24 0x816464936183816381438631613043969376869493849764618398618631603174306130618386737063604360323260) = box10541_11_gram8_run0 :=
  box10541_11_gram8_run0_eq

def box10541_11_gram8 : Tree 12 := .close 24 0x816464936183816381438631613043969376869493849764618398618631603174306130618386737063604360323260
private theorem box10541_11_gram8_checked : box10541_11_gram8.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram8_run (by decide +kernel)

private def box10541_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram7_right.bind (run row10541Orientation.signs 7 0x7263326060323260743070636043))).map Grid.toRows)
private def box10541_11_gram9_run0 : Option (Grid 12) := box10541_11_gram9_run0Rows.map Grid.ofRows
private theorem box10541_11_gram9_run0_eq : (box10541_11_gram7_right.bind (run row10541Orientation.signs 7 0x7263326060323260743070636043)) = box10541_11_gram9_run0 := by decide +kernel

private theorem box10541_11_gram9_run : box10541_11_gram7_right.bind (run row10541Orientation.signs 7 0x7263326060323260743070636043) = box10541_11_gram9_run0 :=
  box10541_11_gram9_run0_eq

private def box10541_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram9_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box10541_11_gram9_left : Option (Grid 12) := box10541_11_gram9_leftRows.map Grid.ofRows
private theorem box10541_11_gram9_left_eq : splitChild? row10541Orientation.signs box10541_11_gram9_run0 0 0 4 6 (-185380471069631) false = box10541_11_gram9_left := by decide +kernel

private def box10541_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram9_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box10541_11_gram9_right : Option (Grid 12) := box10541_11_gram9_rightRows.map Grid.ofRows
private theorem box10541_11_gram9_right_eq : splitChild? row10541Orientation.signs box10541_11_gram9_run0 0 0 4 6 (-185380471069631) true = box10541_11_gram9_right := by decide +kernel

private def box10541_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram9_left.bind (run row10541Orientation.signs 14 0x90626032923132404296937690849764927198317496937697642130))).map Grid.toRows)
private def box10541_11_gram10_run0 : Option (Grid 12) := box10541_11_gram10_run0Rows.map Grid.ofRows
private theorem box10541_11_gram10_run0_eq : (box10541_11_gram9_left.bind (run row10541Orientation.signs 14 0x90626032923132404296937690849764927198317496937697642130)) = box10541_11_gram10_run0 := by decide +kernel

private theorem box10541_11_gram10_run : box10541_11_gram9_left.bind (run row10541Orientation.signs 14 0x90626032923132404296937690849764927198317496937697642130) = box10541_11_gram10_run0 :=
  box10541_11_gram10_run0_eq

def box10541_11_gram10 : Tree 12 := .close 14 0x90626032923132404296937690849764927198317496937697642130
private theorem box10541_11_gram10_checked : box10541_11_gram10.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram10_run (by decide +kernel)

private def box10541_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram9_right.bind (run row10541Orientation.signs 3 0x937697649364))).map Grid.toRows)
private def box10541_11_gram11_run0 : Option (Grid 12) := box10541_11_gram11_run0Rows.map Grid.ofRows
private theorem box10541_11_gram11_run0_eq : (box10541_11_gram9_right.bind (run row10541Orientation.signs 3 0x937697649364)) = box10541_11_gram11_run0 := by decide +kernel

private theorem box10541_11_gram11_run : box10541_11_gram9_right.bind (run row10541Orientation.signs 3 0x937697649364) = box10541_11_gram11_run0 :=
  box10541_11_gram11_run0_eq

def box10541_11_gram11 : Tree 12 := .close 3 0x937697649364
private theorem box10541_11_gram11_checked : box10541_11_gram11.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram11_run (by decide +kernel)

def box10541_11_gram9 : Tree 12 := .split 7 0x7263326060323260743070636043 4 6 (-185380471069631) box10541_11_gram10 box10541_11_gram11
private theorem box10541_11_gram9_checked : box10541_11_gram9.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram9_run box10541_11_gram9_left_eq box10541_11_gram9_right_eq box10541_11_gram10_checked box10541_11_gram11_checked

def box10541_11_gram7 : Tree 12 := .split 3 0x814360434031 3 6 (48336613357174) box10541_11_gram8 box10541_11_gram9
private theorem box10541_11_gram7_checked : box10541_11_gram7.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram7_run box10541_11_gram7_left_eq box10541_11_gram7_right_eq box10541_11_gram8_checked box10541_11_gram9_checked

def box10541_11_gram5 : Tree 12 := .split 4 0x869498a4a964a694 3 4 (73812364361793) box10541_11_gram6 box10541_11_gram7
private theorem box10541_11_gram5_checked : box10541_11_gram5.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram5_run box10541_11_gram5_left_eq box10541_11_gram5_right_eq box10541_11_gram6_checked box10541_11_gram7_checked

private def box10541_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram4_right.bind (run row10541Orientation.signs 5 0x72636032326070636043))).map Grid.toRows)
private def box10541_11_gram12_run0 : Option (Grid 12) := box10541_11_gram12_run0Rows.map Grid.ofRows
private theorem box10541_11_gram12_run0_eq : (box10541_11_gram4_right.bind (run row10541Orientation.signs 5 0x72636032326070636043)) = box10541_11_gram12_run0 := by decide +kernel

private theorem box10541_11_gram12_run : box10541_11_gram4_right.bind (run row10541Orientation.signs 5 0x72636032326070636043) = box10541_11_gram12_run0 :=
  box10541_11_gram12_run0_eq

private def box10541_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram12_run0 0 0 3 4 (73812364361793) false).map Grid.toRows)
private def box10541_11_gram12_left : Option (Grid 12) := box10541_11_gram12_leftRows.map Grid.ofRows
private theorem box10541_11_gram12_left_eq : splitChild? row10541Orientation.signs box10541_11_gram12_run0 0 0 3 4 (73812364361793) false = box10541_11_gram12_left := by decide +kernel

private def box10541_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram12_run0 0 0 3 4 (73812364361793) true).map Grid.toRows)
private def box10541_11_gram12_right : Option (Grid 12) := box10541_11_gram12_rightRows.map Grid.ofRows
private theorem box10541_11_gram12_right_eq : splitChild? row10541Orientation.signs box10541_11_gram12_run0 0 0 3 4 (73812364361793) true = box10541_11_gram12_right := by decide +kernel

private def box10541_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram12_left.bind (run row10541Orientation.signs 15 0x936292719761324061404210427697649364408360439341403174302130))).map Grid.toRows)
private def box10541_11_gram13_run0 : Option (Grid 12) := box10541_11_gram13_run0Rows.map Grid.ofRows
private theorem box10541_11_gram13_run0_eq : (box10541_11_gram12_left.bind (run row10541Orientation.signs 15 0x936292719761324061404210427697649364408360439341403174302130)) = box10541_11_gram13_run0 := by decide +kernel

private theorem box10541_11_gram13_run : box10541_11_gram12_left.bind (run row10541Orientation.signs 15 0x936292719761324061404210427697649364408360439341403174302130) = box10541_11_gram13_run0 :=
  box10541_11_gram13_run0_eq

def box10541_11_gram13 : Tree 12 := .close 15 0x936292719761324061404210427697649364408360439341403174302130
private theorem box10541_11_gram13_checked : box10541_11_gram13.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram13_run (by decide +kernel)

private def box10541_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram12_right.bind (run row10541Orientation.signs 11 0x43969376938498719761614097648143604340317430))).map Grid.toRows)
private def box10541_11_gram14_run0 : Option (Grid 12) := box10541_11_gram14_run0Rows.map Grid.ofRows
private theorem box10541_11_gram14_run0_eq : (box10541_11_gram12_right.bind (run row10541Orientation.signs 11 0x43969376938498719761614097648143604340317430)) = box10541_11_gram14_run0 := by decide +kernel

private theorem box10541_11_gram14_run : box10541_11_gram12_right.bind (run row10541Orientation.signs 11 0x43969376938498719761614097648143604340317430) = box10541_11_gram14_run0 :=
  box10541_11_gram14_run0_eq

def box10541_11_gram14 : Tree 12 := .close 11 0x43969376938498719761614097648143604340317430
private theorem box10541_11_gram14_checked : box10541_11_gram14.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram14_run (by decide +kernel)

def box10541_11_gram12 : Tree 12 := .split 5 0x72636032326070636043 3 4 (73812364361793) box10541_11_gram13 box10541_11_gram14
private theorem box10541_11_gram12_checked : box10541_11_gram12.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram12_run box10541_11_gram12_left_eq box10541_11_gram12_right_eq box10541_11_gram13_checked box10541_11_gram14_checked

def box10541_11_gram4 : Tree 12 := .split 1 0x6173 4 6 (-162539828117555) box10541_11_gram5 box10541_11_gram12
private theorem box10541_11_gram4_checked : box10541_11_gram4.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram4_run box10541_11_gram4_left_eq box10541_11_gram4_right_eq box10541_11_gram5_checked box10541_11_gram12_checked

private theorem box10541_11_gram15_run : box10541_11_gram3_right.bind (run row10541Orientation.signs 0 0x0) = box10541_11_gram3_right :=
  run_from_zero row10541Orientation.signs 0 box10541_11_gram3_right

private def box10541_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram3_right 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box10541_11_gram15_left : Option (Grid 12) := box10541_11_gram15_leftRows.map Grid.ofRows
private theorem box10541_11_gram15_left_eq : splitChild? row10541Orientation.signs box10541_11_gram3_right 0 0 4 6 (-162539828117555) false = box10541_11_gram15_left := by decide +kernel

private def box10541_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram3_right 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box10541_11_gram15_right : Option (Grid 12) := box10541_11_gram15_rightRows.map Grid.ofRows
private theorem box10541_11_gram15_right_eq : splitChild? row10541Orientation.signs box10541_11_gram3_right 0 0 4 6 (-162539828117555) true = box10541_11_gram15_right := by decide +kernel

private def box10541_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram15_left.bind (run row10541Orientation.signs 2 0x7496a694))).map Grid.toRows)
private def box10541_11_gram16_run0 : Option (Grid 12) := box10541_11_gram16_run0Rows.map Grid.ofRows
private theorem box10541_11_gram16_run0_eq : (box10541_11_gram15_left.bind (run row10541Orientation.signs 2 0x7496a694)) = box10541_11_gram16_run0 := by decide +kernel

private theorem box10541_11_gram16_run : box10541_11_gram15_left.bind (run row10541Orientation.signs 2 0x7496a694) = box10541_11_gram16_run0 :=
  box10541_11_gram16_run0_eq

private def box10541_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram16_run0 0 0 3 4 (73812364361793) false).map Grid.toRows)
private def box10541_11_gram16_left : Option (Grid 12) := box10541_11_gram16_leftRows.map Grid.ofRows
private theorem box10541_11_gram16_left_eq : splitChild? row10541Orientation.signs box10541_11_gram16_run0 0 0 3 4 (73812364361793) false = box10541_11_gram16_left := by decide +kernel

private def box10541_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram16_run0 0 0 3 4 (73812364361793) true).map Grid.toRows)
private def box10541_11_gram16_right : Option (Grid 12) := box10541_11_gram16_rightRows.map Grid.ofRows
private theorem box10541_11_gram16_right_eq : splitChild? row10541Orientation.signs box10541_11_gram16_run0 0 0 3 4 (73812364361793) true = box10541_11_gram16_right := by decide +kernel

private def box10541_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram16_left.bind (run row10541Orientation.signs 4 0x8031408381439341))).map Grid.toRows)
private def box10541_11_gram17_run0 : Option (Grid 12) := box10541_11_gram17_run0Rows.map Grid.ofRows
private theorem box10541_11_gram17_run0_eq : (box10541_11_gram16_left.bind (run row10541Orientation.signs 4 0x8031408381439341)) = box10541_11_gram17_run0 := by decide +kernel

private theorem box10541_11_gram17_run : box10541_11_gram16_left.bind (run row10541Orientation.signs 4 0x8031408381439341) = box10541_11_gram17_run0 :=
  box10541_11_gram17_run0_eq

private def box10541_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram17_run0 0 0 3 6 (94017899261326) false).map Grid.toRows)
private def box10541_11_gram17_left : Option (Grid 12) := box10541_11_gram17_leftRows.map Grid.ofRows
private theorem box10541_11_gram17_left_eq : splitChild? row10541Orientation.signs box10541_11_gram17_run0 0 0 3 6 (94017899261326) false = box10541_11_gram17_left := by decide +kernel

private def box10541_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram17_run0 0 0 3 6 (94017899261326) true).map Grid.toRows)
private def box10541_11_gram17_right : Option (Grid 12) := box10541_11_gram17_rightRows.map Grid.ofRows
private theorem box10541_11_gram17_right_eq : splitChild? row10541Orientation.signs box10541_11_gram17_run0 0 0 3 6 (94017899261326) true = box10541_11_gram17_right := by decide +kernel

private def box10541_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram17_left.bind (run row10541Orientation.signs 14 0x93646493936292719761213097647263326074306130706360434380))).map Grid.toRows)
private def box10541_11_gram18_run0 : Option (Grid 12) := box10541_11_gram18_run0Rows.map Grid.ofRows
private theorem box10541_11_gram18_run0_eq : (box10541_11_gram17_left.bind (run row10541Orientation.signs 14 0x93646493936292719761213097647263326074306130706360434380)) = box10541_11_gram18_run0 := by decide +kernel

private theorem box10541_11_gram18_run : box10541_11_gram17_left.bind (run row10541Orientation.signs 14 0x93646493936292719761213097647263326074306130706360434380) = box10541_11_gram18_run0 :=
  box10541_11_gram18_run0_eq

def box10541_11_gram18 : Tree 12 := .close 14 0x93646493936292719761213097647263326074306130706360434380
private theorem box10541_11_gram18_checked : box10541_11_gram18.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram18_run (by decide +kernel)

private def box10541_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram17_right.bind (run row10541Orientation.signs 7 0x7430438080317263706381434380))).map Grid.toRows)
private def box10541_11_gram19_run0 : Option (Grid 12) := box10541_11_gram19_run0Rows.map Grid.ofRows
private theorem box10541_11_gram19_run0_eq : (box10541_11_gram17_right.bind (run row10541Orientation.signs 7 0x7430438080317263706381434380)) = box10541_11_gram19_run0 := by decide +kernel

private theorem box10541_11_gram19_run : box10541_11_gram17_right.bind (run row10541Orientation.signs 7 0x7430438080317263706381434380) = box10541_11_gram19_run0 :=
  box10541_11_gram19_run0_eq

private def box10541_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram19_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box10541_11_gram19_left : Option (Grid 12) := box10541_11_gram19_leftRows.map Grid.ofRows
private theorem box10541_11_gram19_left_eq : splitChild? row10541Orientation.signs box10541_11_gram19_run0 0 0 4 6 (-185380471069631) false = box10541_11_gram19_left := by decide +kernel

private def box10541_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram19_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box10541_11_gram19_right : Option (Grid 12) := box10541_11_gram19_rightRows.map Grid.ofRows
private theorem box10541_11_gram19_right_eq : splitChild? row10541Orientation.signs box10541_11_gram19_run0 0 0 4 6 (-185380471069631) true = box10541_11_gram19_right := by decide +kernel

private def box10541_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram19_left.bind (run row10541Orientation.signs 22 0x9062603292319340213032969084924393629062603292713240429698a4a96497649271749642769764a643))).map Grid.toRows)
private def box10541_11_gram20_run0 : Option (Grid 12) := box10541_11_gram20_run0Rows.map Grid.ofRows
private theorem box10541_11_gram20_run0_eq : (box10541_11_gram19_left.bind (run row10541Orientation.signs 22 0x9062603292319340213032969084924393629062603292713240429698a4a96497649271749642769764a643)) = box10541_11_gram20_run0 := by decide +kernel

private theorem box10541_11_gram20_run : box10541_11_gram19_left.bind (run row10541Orientation.signs 22 0x9062603292319340213032969084924393629062603292713240429698a4a96497649271749642769764a643) = box10541_11_gram20_run0 :=
  box10541_11_gram20_run0_eq

def box10541_11_gram20 : Tree 12 := .close 22 0x9062603292319340213032969084924393629062603292713240429698a4a96497649271749642769764a643
private theorem box10541_11_gram20_checked : box10541_11_gram20.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram20_run (by decide +kernel)

private def box10541_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram19_right.bind (run row10541Orientation.signs 4 0x9376976493647463))).map Grid.toRows)
private def box10541_11_gram21_run0 : Option (Grid 12) := box10541_11_gram21_run0Rows.map Grid.ofRows
private theorem box10541_11_gram21_run0_eq : (box10541_11_gram19_right.bind (run row10541Orientation.signs 4 0x9376976493647463)) = box10541_11_gram21_run0 := by decide +kernel

private theorem box10541_11_gram21_run : box10541_11_gram19_right.bind (run row10541Orientation.signs 4 0x9376976493647463) = box10541_11_gram21_run0 :=
  box10541_11_gram21_run0_eq

def box10541_11_gram21 : Tree 12 := .close 4 0x9376976493647463
private theorem box10541_11_gram21_checked : box10541_11_gram21.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram21_run (by decide +kernel)

def box10541_11_gram19 : Tree 12 := .split 7 0x7430438080317263706381434380 4 6 (-185380471069631) box10541_11_gram20 box10541_11_gram21
private theorem box10541_11_gram19_checked : box10541_11_gram19.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram19_run box10541_11_gram19_left_eq box10541_11_gram19_right_eq box10541_11_gram20_checked box10541_11_gram21_checked

def box10541_11_gram17 : Tree 12 := .split 4 0x8031408381439341 3 6 (94017899261326) box10541_11_gram18 box10541_11_gram19
private theorem box10541_11_gram17_checked : box10541_11_gram17.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram17_run box10541_11_gram17_left_eq box10541_11_gram17_right_eq box10541_11_gram18_checked box10541_11_gram19_checked

private def box10541_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram16_right.bind (run row10541Orientation.signs 2 0x74304031))).map Grid.toRows)
private def box10541_11_gram22_run0 : Option (Grid 12) := box10541_11_gram22_run0Rows.map Grid.ofRows
private theorem box10541_11_gram22_run0_eq : (box10541_11_gram16_right.bind (run row10541Orientation.signs 2 0x74304031)) = box10541_11_gram22_run0 := by decide +kernel

private theorem box10541_11_gram22_run : box10541_11_gram16_right.bind (run row10541Orientation.signs 2 0x74304031) = box10541_11_gram22_run0 :=
  box10541_11_gram22_run0_eq

private def box10541_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram22_run0 0 0 3 6 (94017899261326) false).map Grid.toRows)
private def box10541_11_gram22_left : Option (Grid 12) := box10541_11_gram22_leftRows.map Grid.ofRows
private theorem box10541_11_gram22_left_eq : splitChild? row10541Orientation.signs box10541_11_gram22_run0 0 0 3 6 (94017899261326) false = box10541_11_gram22_left := by decide +kernel

private def box10541_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram22_run0 0 0 3 6 (94017899261326) true).map Grid.toRows)
private def box10541_11_gram22_right : Option (Grid 12) := box10541_11_gram22_rightRows.map Grid.ofRows
private theorem box10541_11_gram22_right_eq : splitChild? row10541Orientation.signs box10541_11_gram22_run0 0 0 3 6 (94017899261326) true = box10541_11_gram22_right := by decide +kernel

private def box10541_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram22_left.bind (run row10541Orientation.signs 1 0x7263))).map Grid.toRows)
private def box10541_11_gram23_run0 : Option (Grid 12) := box10541_11_gram23_run0Rows.map Grid.ofRows
private theorem box10541_11_gram23_run0_eq : (box10541_11_gram22_left.bind (run row10541Orientation.signs 1 0x7263)) = box10541_11_gram23_run0 := by decide +kernel

private theorem box10541_11_gram23_run : box10541_11_gram22_left.bind (run row10541Orientation.signs 1 0x7263) = box10541_11_gram23_run0 :=
  box10541_11_gram23_run0_eq

private def box10541_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram23_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box10541_11_gram23_left : Option (Grid 12) := box10541_11_gram23_leftRows.map Grid.ofRows
private theorem box10541_11_gram23_left_eq : splitChild? row10541Orientation.signs box10541_11_gram23_run0 0 0 4 6 (-185380471069631) false = box10541_11_gram23_left := by decide +kernel

private def box10541_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram23_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box10541_11_gram23_right : Option (Grid 12) := box10541_11_gram23_rightRows.map Grid.ofRows
private theorem box10541_11_gram23_right_eq : splitChild? row10541Orientation.signs box10541_11_gram23_run0 0 0 4 6 (-185380471069631) true = box10541_11_gram23_right := by decide +kernel

private def box10541_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram23_left.bind (run row10541Orientation.signs 15 0x926393629231213093763240429693849271427698a4a96497647496a694))).map Grid.toRows)
private def box10541_11_gram24_run0 : Option (Grid 12) := box10541_11_gram24_run0Rows.map Grid.ofRows
private theorem box10541_11_gram24_run0_eq : (box10541_11_gram23_left.bind (run row10541Orientation.signs 15 0x926393629231213093763240429693849271427698a4a96497647496a694)) = box10541_11_gram24_run0 := by decide +kernel

private theorem box10541_11_gram24_run : box10541_11_gram23_left.bind (run row10541Orientation.signs 15 0x926393629231213093763240429693849271427698a4a96497647496a694) = box10541_11_gram24_run0 :=
  box10541_11_gram24_run0_eq

def box10541_11_gram24 : Tree 12 := .close 15 0x926393629231213093763240429693849271427698a4a96497647496a694
private theorem box10541_11_gram24_checked : box10541_11_gram24.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram24_run (by decide +kernel)

private def box10541_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram23_right.bind (run row10541Orientation.signs 14 0x9263936292713240213072634263324042969384927198a4a9649764))).map Grid.toRows)
private def box10541_11_gram25_run0 : Option (Grid 12) := box10541_11_gram25_run0Rows.map Grid.ofRows
private theorem box10541_11_gram25_run0_eq : (box10541_11_gram23_right.bind (run row10541Orientation.signs 14 0x9263936292713240213072634263324042969384927198a4a9649764)) = box10541_11_gram25_run0 := by decide +kernel

private theorem box10541_11_gram25_run : box10541_11_gram23_right.bind (run row10541Orientation.signs 14 0x9263936292713240213072634263324042969384927198a4a9649764) = box10541_11_gram25_run0 :=
  box10541_11_gram25_run0_eq

def box10541_11_gram25 : Tree 12 := .close 14 0x9263936292713240213072634263324042969384927198a4a9649764
private theorem box10541_11_gram25_checked : box10541_11_gram25.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram25_run (by decide +kernel)

def box10541_11_gram23 : Tree 12 := .split 1 0x7263 4 6 (-185380471069631) box10541_11_gram24 box10541_11_gram25
private theorem box10541_11_gram23_checked : box10541_11_gram23.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram23_run box10541_11_gram23_left_eq box10541_11_gram23_right_eq box10541_11_gram24_checked box10541_11_gram25_checked

private def box10541_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram22_right.bind (run row10541Orientation.signs 1 0x7263))).map Grid.toRows)
private def box10541_11_gram26_run0 : Option (Grid 12) := box10541_11_gram26_run0Rows.map Grid.ofRows
private theorem box10541_11_gram26_run0_eq : (box10541_11_gram22_right.bind (run row10541Orientation.signs 1 0x7263)) = box10541_11_gram26_run0 := by decide +kernel

private theorem box10541_11_gram26_run : box10541_11_gram22_right.bind (run row10541Orientation.signs 1 0x7263) = box10541_11_gram26_run0 :=
  box10541_11_gram26_run0_eq

private def box10541_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram26_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box10541_11_gram26_left : Option (Grid 12) := box10541_11_gram26_leftRows.map Grid.ofRows
private theorem box10541_11_gram26_left_eq : splitChild? row10541Orientation.signs box10541_11_gram26_run0 0 0 4 6 (-185380471069631) false = box10541_11_gram26_left := by decide +kernel

private def box10541_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram26_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box10541_11_gram26_right : Option (Grid 12) := box10541_11_gram26_rightRows.map Grid.ofRows
private theorem box10541_11_gram26_right_eq : splitChild? row10541Orientation.signs box10541_11_gram26_run0 0 0 4 6 (-185380471069631) true = box10541_11_gram26_right := by decide +kernel

private def box10541_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram26_left.bind (run row10541Orientation.signs 16 0x906292319340213093629062603232404296927190849764749698a4a964a643))).map Grid.toRows)
private def box10541_11_gram27_run0 : Option (Grid 12) := box10541_11_gram27_run0Rows.map Grid.ofRows
private theorem box10541_11_gram27_run0_eq : (box10541_11_gram26_left.bind (run row10541Orientation.signs 16 0x906292319340213093629062603232404296927190849764749698a4a964a643)) = box10541_11_gram27_run0 := by decide +kernel

private theorem box10541_11_gram27_run : box10541_11_gram26_left.bind (run row10541Orientation.signs 16 0x906292319340213093629062603232404296927190849764749698a4a964a643) = box10541_11_gram27_run0 :=
  box10541_11_gram27_run0_eq

def box10541_11_gram27 : Tree 12 := .close 16 0x906292319340213093629062603232404296927190849764749698a4a964a643
private theorem box10541_11_gram27_checked : box10541_11_gram27.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram27_run (by decide +kernel)

private def box10541_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram26_right.bind (run row10541Orientation.signs 19 0x913093109362906292719761613021307263604360323240429693849084927198a4a9649764))).map Grid.toRows)
private def box10541_11_gram28_run0 : Option (Grid 12) := box10541_11_gram28_run0Rows.map Grid.ofRows
private theorem box10541_11_gram28_run0_eq : (box10541_11_gram26_right.bind (run row10541Orientation.signs 19 0x913093109362906292719761613021307263604360323240429693849084927198a4a9649764)) = box10541_11_gram28_run0 := by decide +kernel

private theorem box10541_11_gram28_run : box10541_11_gram26_right.bind (run row10541Orientation.signs 19 0x913093109362906292719761613021307263604360323240429693849084927198a4a9649764) = box10541_11_gram28_run0 :=
  box10541_11_gram28_run0_eq

def box10541_11_gram28 : Tree 12 := .close 19 0x913093109362906292719761613021307263604360323240429693849084927198a4a9649764
private theorem box10541_11_gram28_checked : box10541_11_gram28.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram28_run (by decide +kernel)

def box10541_11_gram26 : Tree 12 := .split 1 0x7263 4 6 (-185380471069631) box10541_11_gram27 box10541_11_gram28
private theorem box10541_11_gram26_checked : box10541_11_gram26.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram26_run box10541_11_gram26_left_eq box10541_11_gram26_right_eq box10541_11_gram27_checked box10541_11_gram28_checked

def box10541_11_gram22 : Tree 12 := .split 2 0x74304031 3 6 (94017899261326) box10541_11_gram23 box10541_11_gram26
private theorem box10541_11_gram22_checked : box10541_11_gram22.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram22_run box10541_11_gram22_left_eq box10541_11_gram22_right_eq box10541_11_gram23_checked box10541_11_gram26_checked

def box10541_11_gram16 : Tree 12 := .split 2 0x7496a694 3 4 (73812364361793) box10541_11_gram17 box10541_11_gram22
private theorem box10541_11_gram16_checked : box10541_11_gram16.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram16_run box10541_11_gram16_left_eq box10541_11_gram16_right_eq box10541_11_gram17_checked box10541_11_gram22_checked

private theorem box10541_11_gram29_run : box10541_11_gram15_right.bind (run row10541Orientation.signs 0 0x0) = box10541_11_gram15_right :=
  run_from_zero row10541Orientation.signs 0 box10541_11_gram15_right

private def box10541_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram15_right 0 0 3 4 (73812364361793) false).map Grid.toRows)
private def box10541_11_gram29_left : Option (Grid 12) := box10541_11_gram29_leftRows.map Grid.ofRows
private theorem box10541_11_gram29_left_eq : splitChild? row10541Orientation.signs box10541_11_gram15_right 0 0 3 4 (73812364361793) false = box10541_11_gram29_left := by decide +kernel

private def box10541_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram15_right 0 0 3 4 (73812364361793) true).map Grid.toRows)
private def box10541_11_gram29_right : Option (Grid 12) := box10541_11_gram29_rightRows.map Grid.ofRows
private theorem box10541_11_gram29_right_eq : splitChild? row10541Orientation.signs box10541_11_gram15_right 0 0 3 4 (73812364361793) true = box10541_11_gram29_right := by decide +kernel

private def box10541_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram29_left.bind (run row10541Orientation.signs 20 0x64939362927197613260614061302130976472636043438032607430408370638043604393414031))).map Grid.toRows)
private def box10541_11_gram30_run0 : Option (Grid 12) := box10541_11_gram30_run0Rows.map Grid.ofRows
private theorem box10541_11_gram30_run0_eq : (box10541_11_gram29_left.bind (run row10541Orientation.signs 20 0x64939362927197613260614061302130976472636043438032607430408370638043604393414031)) = box10541_11_gram30_run0 := by decide +kernel

private theorem box10541_11_gram30_run : box10541_11_gram29_left.bind (run row10541Orientation.signs 20 0x64939362927197613260614061302130976472636043438032607430408370638043604393414031) = box10541_11_gram30_run0 :=
  box10541_11_gram30_run0_eq

def box10541_11_gram30 : Tree 12 := .close 20 0x64939362927197613260614061302130976472636043438032607430408370638043604393414031
private theorem box10541_11_gram30_checked : box10541_11_gram30.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram30_run (by decide +kernel)

private def box10541_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram29_right.bind (run row10541Orientation.signs 3 0x421081434031))).map Grid.toRows)
private def box10541_11_gram31_run0 : Option (Grid 12) := box10541_11_gram31_run0Rows.map Grid.ofRows
private theorem box10541_11_gram31_run0_eq : (box10541_11_gram29_right.bind (run row10541Orientation.signs 3 0x421081434031)) = box10541_11_gram31_run0 := by decide +kernel

private theorem box10541_11_gram31_run : box10541_11_gram29_right.bind (run row10541Orientation.signs 3 0x421081434031) = box10541_11_gram31_run0 :=
  box10541_11_gram31_run0_eq

private def box10541_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram31_run0 0 0 3 6 (94017899261326) false).map Grid.toRows)
private def box10541_11_gram31_left : Option (Grid 12) := box10541_11_gram31_leftRows.map Grid.ofRows
private theorem box10541_11_gram31_left_eq : splitChild? row10541Orientation.signs box10541_11_gram31_run0 0 0 3 6 (94017899261326) false = box10541_11_gram31_left := by decide +kernel

private def box10541_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram31_run0 0 0 3 6 (94017899261326) true).map Grid.toRows)
private def box10541_11_gram31_right : Option (Grid 12) := box10541_11_gram31_rightRows.map Grid.ofRows
private theorem box10541_11_gram31_right_eq : splitChild? row10541Orientation.signs box10541_11_gram31_run0 0 0 3 6 (94017899261326) true = box10541_11_gram31_right := by decide +kernel

private def box10541_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram31_left.bind (run row10541Orientation.signs 24 0x904393629062923140319340324021304396429693769384908490629871927197617260326061309764746370636043))).map Grid.toRows)
private def box10541_11_gram32_run0 : Option (Grid 12) := box10541_11_gram32_run0Rows.map Grid.ofRows
private theorem box10541_11_gram32_run0_eq : (box10541_11_gram31_left.bind (run row10541Orientation.signs 24 0x904393629062923140319340324021304396429693769384908490629871927197617260326061309764746370636043)) = box10541_11_gram32_run0 := by decide +kernel

private theorem box10541_11_gram32_run : box10541_11_gram31_left.bind (run row10541Orientation.signs 24 0x904393629062923140319340324021304396429693769384908490629871927197617260326061309764746370636043) = box10541_11_gram32_run0 :=
  box10541_11_gram32_run0_eq

def box10541_11_gram32 : Tree 12 := .close 24 0x904393629062923140319340324021304396429693769384908490629871927197617260326061309764746370636043
private theorem box10541_11_gram32_checked : box10541_11_gram32.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram32_run (by decide +kernel)

private def box10541_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram31_right.bind (run row10541Orientation.signs 19 0x9062923121309310321021969376938490849062987192719761613097646043743060737263))).map Grid.toRows)
private def box10541_11_gram33_run0 : Option (Grid 12) := box10541_11_gram33_run0Rows.map Grid.ofRows
private theorem box10541_11_gram33_run0_eq : (box10541_11_gram31_right.bind (run row10541Orientation.signs 19 0x9062923121309310321021969376938490849062987192719761613097646043743060737263)) = box10541_11_gram33_run0 := by decide +kernel

private theorem box10541_11_gram33_run : box10541_11_gram31_right.bind (run row10541Orientation.signs 19 0x9062923121309310321021969376938490849062987192719761613097646043743060737263) = box10541_11_gram33_run0 :=
  box10541_11_gram33_run0_eq

def box10541_11_gram33 : Tree 12 := .close 19 0x9062923121309310321021969376938490849062987192719761613097646043743060737263
private theorem box10541_11_gram33_checked : box10541_11_gram33.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram33_run (by decide +kernel)

def box10541_11_gram31 : Tree 12 := .split 3 0x421081434031 3 6 (94017899261326) box10541_11_gram32 box10541_11_gram33
private theorem box10541_11_gram31_checked : box10541_11_gram31.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram31_run box10541_11_gram31_left_eq box10541_11_gram31_right_eq box10541_11_gram32_checked box10541_11_gram33_checked

def box10541_11_gram29 : Tree 12 := .split 0 0x0 3 4 (73812364361793) box10541_11_gram30 box10541_11_gram31
private theorem box10541_11_gram29_checked : box10541_11_gram29.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram29_run box10541_11_gram29_left_eq box10541_11_gram29_right_eq box10541_11_gram30_checked box10541_11_gram31_checked

def box10541_11_gram15 : Tree 12 := .split 0 0x0 4 6 (-162539828117555) box10541_11_gram16 box10541_11_gram29
private theorem box10541_11_gram15_checked : box10541_11_gram15.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram15_run box10541_11_gram15_left_eq box10541_11_gram15_right_eq box10541_11_gram16_checked box10541_11_gram29_checked

def box10541_11_gram3 : Tree 12 := .split 7 0x4031438040314380934190414031 3 6 (71177256309250) box10541_11_gram4 box10541_11_gram15
private theorem box10541_11_gram3_checked : box10541_11_gram3.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram3_run box10541_11_gram3_left_eq box10541_11_gram3_right_eq box10541_11_gram4_checked box10541_11_gram15_checked

private def box10541_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram2_right.bind (run row10541Orientation.signs 7 0x4031431040314310403143104031))).map Grid.toRows)
private def box10541_11_gram34_run0 : Option (Grid 12) := box10541_11_gram34_run0Rows.map Grid.ofRows
private theorem box10541_11_gram34_run0_eq : (box10541_11_gram2_right.bind (run row10541Orientation.signs 7 0x4031431040314310403143104031)) = box10541_11_gram34_run0 := by decide +kernel

private theorem box10541_11_gram34_run : box10541_11_gram2_right.bind (run row10541Orientation.signs 7 0x4031431040314310403143104031) = box10541_11_gram34_run0 :=
  box10541_11_gram34_run0_eq

private def box10541_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram34_run0 0 0 3 6 (71177256309250) false).map Grid.toRows)
private def box10541_11_gram34_left : Option (Grid 12) := box10541_11_gram34_leftRows.map Grid.ofRows
private theorem box10541_11_gram34_left_eq : splitChild? row10541Orientation.signs box10541_11_gram34_run0 0 0 3 6 (71177256309250) false = box10541_11_gram34_left := by decide +kernel

private def box10541_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram34_run0 0 0 3 6 (71177256309250) true).map Grid.toRows)
private def box10541_11_gram34_right : Option (Grid 12) := box10541_11_gram34_rightRows.map Grid.ofRows
private theorem box10541_11_gram34_right_eq : splitChild? row10541Orientation.signs box10541_11_gram34_run0 0 0 3 6 (71177256309250) true = box10541_11_gram34_right := by decide +kernel

private def box10541_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram34_left.bind (run row10541Orientation.signs 13 0x81434031431042109384a0439041403143108673617340314310))).map Grid.toRows)
private def box10541_11_gram35_run0 : Option (Grid 12) := box10541_11_gram35_run0Rows.map Grid.ofRows
private theorem box10541_11_gram35_run0_eq : (box10541_11_gram34_left.bind (run row10541Orientation.signs 13 0x81434031431042109384a0439041403143108673617340314310)) = box10541_11_gram35_run0 := by decide +kernel

private theorem box10541_11_gram35_run : box10541_11_gram34_left.bind (run row10541Orientation.signs 13 0x81434031431042109384a0439041403143108673617340314310) = box10541_11_gram35_run0 :=
  box10541_11_gram35_run0_eq

private def box10541_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram35_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box10541_11_gram35_left : Option (Grid 12) := box10541_11_gram35_leftRows.map Grid.ofRows
private theorem box10541_11_gram35_left_eq : splitChild? row10541Orientation.signs box10541_11_gram35_run0 0 0 4 6 (-162539828117555) false = box10541_11_gram35_left := by decide +kernel

private def box10541_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram35_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box10541_11_gram35_right : Option (Grid 12) := box10541_11_gram35_rightRows.map Grid.ofRows
private theorem box10541_11_gram35_right_eq : splitChild? row10541Orientation.signs box10541_11_gram35_run0 0 0 4 6 (-162539828117555) true = box10541_11_gram35_right := by decide +kernel

private def box10541_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram35_left.bind (run row10541Orientation.signs 32 0x90439362906292719761614072a89764618372636032863182313240614074308230213042a36183706360434231324060a88694a394938442a3a04198a4a394a194a964a694))).map Grid.toRows)
private def box10541_11_gram36_run0 : Option (Grid 12) := box10541_11_gram36_run0Rows.map Grid.ofRows
private theorem box10541_11_gram36_run0_eq : (box10541_11_gram35_left.bind (run row10541Orientation.signs 32 0x90439362906292719761614072a89764618372636032863182313240614074308230213042a36183706360434231324060a88694a394938442a3a04198a4a394a194a964a694)) = box10541_11_gram36_run0 := by decide +kernel

private def box10541_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram36_run0.bind (run row10541Orientation.signs 3 0x904393629062))).map Grid.toRows)
private def box10541_11_gram36_run32 : Option (Grid 12) := box10541_11_gram36_run32Rows.map Grid.ofRows
private theorem box10541_11_gram36_run32_eq : (box10541_11_gram36_run0.bind (run row10541Orientation.signs 3 0x904393629062)) = box10541_11_gram36_run32 := by decide +kernel

private theorem box10541_11_gram36_run : box10541_11_gram35_left.bind (run row10541Orientation.signs 35 0x90439362906292719761614072a89764618372636032863182313240614074308230213042a36183706360434231324060a88694a394938442a3a04198a4a394a194a964a694) = box10541_11_gram36_run32 :=
  run_from_eq row10541Orientation.signs 32 3 0x90439362906292719761614072a89764618372636032863182313240614074308230213042a36183706360434231324060a88694a394938442a3a04198a4a394a194a964a694 box10541_11_gram36_run0_eq (box10541_11_gram36_run32_eq)

def box10541_11_gram36 : Tree 12 := .close 35 0x90439362906292719761614072a89764618372636032863182313240614074308230213042a36183706360434231324060a88694a394938442a3a04198a4a394a194a964a694
private theorem box10541_11_gram36_checked : box10541_11_gram36.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram36_run (by decide +kernel)

private def box10541_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram35_right.bind (run row10541Orientation.signs 5 0x81636143614086946043))).map Grid.toRows)
private def box10541_11_gram37_run0 : Option (Grid 12) := box10541_11_gram37_run0Rows.map Grid.ofRows
private theorem box10541_11_gram37_run0_eq : (box10541_11_gram35_right.bind (run row10541Orientation.signs 5 0x81636143614086946043)) = box10541_11_gram37_run0 := by decide +kernel

private theorem box10541_11_gram37_run : box10541_11_gram35_right.bind (run row10541Orientation.signs 5 0x81636143614086946043) = box10541_11_gram37_run0 :=
  box10541_11_gram37_run0_eq

def box10541_11_gram37 : Tree 12 := .close 5 0x81636143614086946043
private theorem box10541_11_gram37_checked : box10541_11_gram37.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram37_run (by decide +kernel)

def box10541_11_gram35 : Tree 12 := .split 13 0x81434031431042109384a0439041403143108673617340314310 4 6 (-162539828117555) box10541_11_gram36 box10541_11_gram37
private theorem box10541_11_gram35_checked : box10541_11_gram35.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram35_run box10541_11_gram35_left_eq box10541_11_gram35_right_eq box10541_11_gram36_checked box10541_11_gram37_checked

private def box10541_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram34_right.bind (run row10541Orientation.signs 9 0x814342109384a04380439041403174304310))).map Grid.toRows)
private def box10541_11_gram38_run0 : Option (Grid 12) := box10541_11_gram38_run0Rows.map Grid.ofRows
private theorem box10541_11_gram38_run0_eq : (box10541_11_gram34_right.bind (run row10541Orientation.signs 9 0x814342109384a04380439041403174304310)) = box10541_11_gram38_run0 := by decide +kernel

private theorem box10541_11_gram38_run : box10541_11_gram34_right.bind (run row10541Orientation.signs 9 0x814342109384a04380439041403174304310) = box10541_11_gram38_run0 :=
  box10541_11_gram38_run0_eq

private def box10541_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram38_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box10541_11_gram38_left : Option (Grid 12) := box10541_11_gram38_leftRows.map Grid.ofRows
private theorem box10541_11_gram38_left_eq : splitChild? row10541Orientation.signs box10541_11_gram38_run0 0 0 4 6 (-162539828117555) false = box10541_11_gram38_left := by decide +kernel

private def box10541_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram38_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box10541_11_gram38_right : Option (Grid 12) := box10541_11_gram38_rightRows.map Grid.ofRows
private theorem box10541_11_gram38_right_eq : splitChild? row10541Orientation.signs box10541_11_gram38_run0 0 0 4 6 (-162539828117555) true = box10541_11_gram38_right := by decide +kernel

private def box10541_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram38_left.bind (run row10541Orientation.signs 32 0x9062923190319340609493849084936290626032927198a03240213042969764726374a29062a0426032927142313240213042969764726374a2927192314231324074302130976470837263423132407430213087a342a37083a94342313240a394938487a342a3749698a493a4a394a964a643))).map Grid.toRows)
private def box10541_11_gram39_run0 : Option (Grid 12) := box10541_11_gram39_run0Rows.map Grid.ofRows
private theorem box10541_11_gram39_run0_eq : (box10541_11_gram38_left.bind (run row10541Orientation.signs 32 0x9062923190319340609493849084936290626032927198a03240213042969764726374a29062a0426032927142313240213042969764726374a2927192314231324074302130976470837263423132407430213087a342a37083a94342313240a394938487a342a3749698a493a4a394a964a643)) = box10541_11_gram39_run0 := by decide +kernel

private def box10541_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram39_run0.bind (run row10541Orientation.signs 26 0x9062923190319340609493849084936290626032927198a03240213042969764726374a29062a042603292714231324021304296))).map Grid.toRows)
private def box10541_11_gram39_run32 : Option (Grid 12) := box10541_11_gram39_run32Rows.map Grid.ofRows
private theorem box10541_11_gram39_run32_eq : (box10541_11_gram39_run0.bind (run row10541Orientation.signs 26 0x9062923190319340609493849084936290626032927198a03240213042969764726374a29062a042603292714231324021304296)) = box10541_11_gram39_run32 := by decide +kernel

private theorem box10541_11_gram39_run : box10541_11_gram38_left.bind (run row10541Orientation.signs 58 0x9062923190319340609493849084936290626032927198a03240213042969764726374a29062a0426032927142313240213042969764726374a2927192314231324074302130976470837263423132407430213087a342a37083a94342313240a394938487a342a3749698a493a4a394a964a643) = box10541_11_gram39_run32 :=
  run_from_eq row10541Orientation.signs 32 26 0x9062923190319340609493849084936290626032927198a03240213042969764726374a29062a0426032927142313240213042969764726374a2927192314231324074302130976470837263423132407430213087a342a37083a94342313240a394938487a342a3749698a493a4a394a964a643 box10541_11_gram39_run0_eq (box10541_11_gram39_run32_eq)

def box10541_11_gram39 : Tree 12 := .close 58 0x9062923190319340609493849084936290626032927198a03240213042969764726374a29062a0426032927142313240213042969764726374a2927192314231324074302130976470837263423132407430213087a342a37083a94342313240a394938487a342a3749698a493a4a394a964a643
private theorem box10541_11_gram39_checked : box10541_11_gram39.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram39_run (by decide +kernel)

private def box10541_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram38_right.bind (run row10541Orientation.signs 4 0x8694938498719764))).map Grid.toRows)
private def box10541_11_gram40_run0 : Option (Grid 12) := box10541_11_gram40_run0Rows.map Grid.ofRows
private theorem box10541_11_gram40_run0_eq : (box10541_11_gram38_right.bind (run row10541Orientation.signs 4 0x8694938498719764)) = box10541_11_gram40_run0 := by decide +kernel

private theorem box10541_11_gram40_run : box10541_11_gram38_right.bind (run row10541Orientation.signs 4 0x8694938498719764) = box10541_11_gram40_run0 :=
  box10541_11_gram40_run0_eq

private def box10541_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram40_run0 0 0 3 6 (94017899261326) false).map Grid.toRows)
private def box10541_11_gram40_left : Option (Grid 12) := box10541_11_gram40_leftRows.map Grid.ofRows
private theorem box10541_11_gram40_left_eq : splitChild? row10541Orientation.signs box10541_11_gram40_run0 0 0 3 6 (94017899261326) false = box10541_11_gram40_left := by decide +kernel

private def box10541_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram40_run0 0 0 3 6 (94017899261326) true).map Grid.toRows)
private def box10541_11_gram40_right : Option (Grid 12) := box10541_11_gram40_rightRows.map Grid.ofRows
private theorem box10541_11_gram40_right_eq : splitChild? row10541Orientation.signs box10541_11_gram40_run0 0 0 3 6 (94017899261326) true = box10541_11_gram40_right := by decide +kernel

private def box10541_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram40_left.bind (run row10541Orientation.signs 16 0x8164649361939163864361439362927197618631726032606140613070636043))).map Grid.toRows)
private def box10541_11_gram41_run0 : Option (Grid 12) := box10541_11_gram41_run0Rows.map Grid.ofRows
private theorem box10541_11_gram41_run0_eq : (box10541_11_gram40_left.bind (run row10541Orientation.signs 16 0x8164649361939163864361439362927197618631726032606140613070636043)) = box10541_11_gram41_run0 := by decide +kernel

private theorem box10541_11_gram41_run : box10541_11_gram40_left.bind (run row10541Orientation.signs 16 0x8164649361939163864361439362927197618631726032606140613070636043) = box10541_11_gram41_run0 :=
  box10541_11_gram41_run0_eq

def box10541_11_gram41 : Tree 12 := .close 16 0x8164649361939163864361439362927197618631726032606140613070636043
private theorem box10541_11_gram41_checked : box10541_11_gram41.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram41_run (by decide +kernel)

private def box10541_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram40_right.bind (run row10541Orientation.signs 9 0x908490629871927197616130604360737263))).map Grid.toRows)
private def box10541_11_gram42_run0 : Option (Grid 12) := box10541_11_gram42_run0Rows.map Grid.ofRows
private theorem box10541_11_gram42_run0_eq : (box10541_11_gram40_right.bind (run row10541Orientation.signs 9 0x908490629871927197616130604360737263)) = box10541_11_gram42_run0 := by decide +kernel

private theorem box10541_11_gram42_run : box10541_11_gram40_right.bind (run row10541Orientation.signs 9 0x908490629871927197616130604360737263) = box10541_11_gram42_run0 :=
  box10541_11_gram42_run0_eq

def box10541_11_gram42 : Tree 12 := .close 9 0x908490629871927197616130604360737263
private theorem box10541_11_gram42_checked : box10541_11_gram42.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram42_run (by decide +kernel)

def box10541_11_gram40 : Tree 12 := .split 4 0x8694938498719764 3 6 (94017899261326) box10541_11_gram41 box10541_11_gram42
private theorem box10541_11_gram40_checked : box10541_11_gram40.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram40_run box10541_11_gram40_left_eq box10541_11_gram40_right_eq box10541_11_gram41_checked box10541_11_gram42_checked

def box10541_11_gram38 : Tree 12 := .split 9 0x814342109384a04380439041403174304310 4 6 (-162539828117555) box10541_11_gram39 box10541_11_gram40
private theorem box10541_11_gram38_checked : box10541_11_gram38.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram38_run box10541_11_gram38_left_eq box10541_11_gram38_right_eq box10541_11_gram39_checked box10541_11_gram40_checked

def box10541_11_gram34 : Tree 12 := .split 7 0x4031431040314310403143104031 3 6 (71177256309250) box10541_11_gram35 box10541_11_gram38
private theorem box10541_11_gram34_checked : box10541_11_gram34.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram34_run box10541_11_gram34_left_eq box10541_11_gram34_right_eq box10541_11_gram35_checked box10541_11_gram38_checked

def box10541_11_gram2 : Tree 12 := .split 0 0x0 3 4 (97285269099407) box10541_11_gram3 box10541_11_gram34
private theorem box10541_11_gram2_checked : box10541_11_gram2.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram2_run box10541_11_gram2_left_eq box10541_11_gram2_right_eq box10541_11_gram3_checked box10541_11_gram34_checked

private def box10541_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram1_right.bind (run row10541Orientation.signs 5 0x43106194403143804310))).map Grid.toRows)
private def box10541_11_gram43_run0 : Option (Grid 12) := box10541_11_gram43_run0Rows.map Grid.ofRows
private theorem box10541_11_gram43_run0_eq : (box10541_11_gram1_right.bind (run row10541Orientation.signs 5 0x43106194403143804310)) = box10541_11_gram43_run0 := by decide +kernel

private theorem box10541_11_gram43_run : box10541_11_gram1_right.bind (run row10541Orientation.signs 5 0x43106194403143804310) = box10541_11_gram43_run0 :=
  box10541_11_gram43_run0_eq

private def box10541_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram43_run0 0 0 3 4 (97285269099407) false).map Grid.toRows)
private def box10541_11_gram43_left : Option (Grid 12) := box10541_11_gram43_leftRows.map Grid.ofRows
private theorem box10541_11_gram43_left_eq : splitChild? row10541Orientation.signs box10541_11_gram43_run0 0 0 3 4 (97285269099407) false = box10541_11_gram43_left := by decide +kernel

private def box10541_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram43_run0 0 0 3 4 (97285269099407) true).map Grid.toRows)
private def box10541_11_gram43_right : Option (Grid 12) := box10541_11_gram43_rightRows.map Grid.ofRows
private theorem box10541_11_gram43_right_eq : splitChild? row10541Orientation.signs box10541_11_gram43_run0 0 0 3 4 (97285269099407) true = box10541_11_gram43_right := by decide +kernel

private def box10541_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram43_left.bind (run row10541Orientation.signs 10 0x8143604340314380403143804031438093414031))).map Grid.toRows)
private def box10541_11_gram44_run0 : Option (Grid 12) := box10541_11_gram44_run0Rows.map Grid.ofRows
private theorem box10541_11_gram44_run0_eq : (box10541_11_gram43_left.bind (run row10541Orientation.signs 10 0x8143604340314380403143804031438093414031)) = box10541_11_gram44_run0 := by decide +kernel

private theorem box10541_11_gram44_run : box10541_11_gram43_left.bind (run row10541Orientation.signs 10 0x8143604340314380403143804031438093414031) = box10541_11_gram44_run0 :=
  box10541_11_gram44_run0_eq

private def box10541_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram44_run0 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box10541_11_gram44_left : Option (Grid 12) := box10541_11_gram44_leftRows.map Grid.ofRows
private theorem box10541_11_gram44_left_eq : splitChild? row10541Orientation.signs box10541_11_gram44_run0 0 0 4 6 (-71177256309251) false = box10541_11_gram44_left := by decide +kernel

private def box10541_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram44_run0 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box10541_11_gram44_right : Option (Grid 12) := box10541_11_gram44_rightRows.map Grid.ofRows
private theorem box10541_11_gram44_right_eq : splitChild? row10541Orientation.signs box10541_11_gram44_run0 0 0 4 6 (-71177256309251) true = box10541_11_gram44_right := by decide +kernel

private def box10541_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram44_left.bind (run row10541Orientation.signs 1 0x8694))).map Grid.toRows)
private def box10541_11_gram45_run0 : Option (Grid 12) := box10541_11_gram45_run0Rows.map Grid.ofRows
private theorem box10541_11_gram45_run0_eq : (box10541_11_gram44_left.bind (run row10541Orientation.signs 1 0x8694)) = box10541_11_gram45_run0 := by decide +kernel

private theorem box10541_11_gram45_run : box10541_11_gram44_left.bind (run row10541Orientation.signs 1 0x8694) = box10541_11_gram45_run0 :=
  box10541_11_gram45_run0_eq

private def box10541_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram45_run0 0 0 3 6 (71177256309250) false).map Grid.toRows)
private def box10541_11_gram45_left : Option (Grid 12) := box10541_11_gram45_leftRows.map Grid.ofRows
private theorem box10541_11_gram45_left_eq : splitChild? row10541Orientation.signs box10541_11_gram45_run0 0 0 3 6 (71177256309250) false = box10541_11_gram45_left := by decide +kernel

private def box10541_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_11_gram45_run0 0 0 3 6 (71177256309250) true).map Grid.toRows)
private def box10541_11_gram45_right : Option (Grid 12) := box10541_11_gram45_rightRows.map Grid.ofRows
private theorem box10541_11_gram45_right_eq : splitChild? row10541Orientation.signs box10541_11_gram45_run0 0 0 3 6 (71177256309250) true = box10541_11_gram45_right := by decide +kernel

private def box10541_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram45_left.bind (run row10541Orientation.signs 5 0x86418631618486736173))).map Grid.toRows)
private def box10541_11_gram46_run0 : Option (Grid 12) := box10541_11_gram46_run0Rows.map Grid.ofRows
private theorem box10541_11_gram46_run0_eq : (box10541_11_gram45_left.bind (run row10541Orientation.signs 5 0x86418631618486736173)) = box10541_11_gram46_run0 := by decide +kernel

private theorem box10541_11_gram46_run : box10541_11_gram45_left.bind (run row10541Orientation.signs 5 0x86418631618486736173) = box10541_11_gram46_run0 :=
  box10541_11_gram46_run0_eq

def box10541_11_gram46 : Tree 12 := .close 5 0x86418631618486736173
private theorem box10541_11_gram46_checked : box10541_11_gram46.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box10541_11_gram46_run (by decide +kernel)

private def box10541_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram45_right.bind (run row10541Orientation.signs 20 0x91309310908493629062987192719761726161848631213086946184726332606430613086736043))).map Grid.toRows)
private def box10541_11_gram47_run0 : Option (Grid 12) := box10541_11_gram47_run0Rows.map Grid.ofRows
private theorem box10541_11_gram47_run0_eq : (box10541_11_gram45_right.bind (run row10541Orientation.signs 20 0x91309310908493629062987192719761726161848631213086946184726332606430613086736043)) = box10541_11_gram47_run0 := by decide +kernel

private theorem box10541_11_gram47_run : box10541_11_gram45_right.bind (run row10541Orientation.signs 20 0x91309310908493629062987192719761726161848631213086946184726332606430613086736043) = box10541_11_gram47_run0 :=
  box10541_11_gram47_run0_eq

def box10541_11_gram47 : Tree 12 := .close 20 0x91309310908493629062987192719761726161848631213086946184726332606430613086736043
private theorem box10541_11_gram47_checked : box10541_11_gram47.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram47_run (by decide +kernel)

def box10541_11_gram45 : Tree 12 := .split 1 0x8694 3 6 (71177256309250) box10541_11_gram46 box10541_11_gram47
private theorem box10541_11_gram45_checked : box10541_11_gram45.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram45_run box10541_11_gram45_left_eq box10541_11_gram45_right_eq box10541_11_gram46_checked box10541_11_gram47_checked

private def box10541_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram44_right.bind (run row10541Orientation.signs 4 0x6431619461736340))).map Grid.toRows)
private def box10541_11_gram48_run0 : Option (Grid 12) := box10541_11_gram48_run0Rows.map Grid.ofRows
private theorem box10541_11_gram48_run0_eq : (box10541_11_gram44_right.bind (run row10541Orientation.signs 4 0x6431619461736340)) = box10541_11_gram48_run0 := by decide +kernel

private theorem box10541_11_gram48_run : box10541_11_gram44_right.bind (run row10541Orientation.signs 4 0x6431619461736340) = box10541_11_gram48_run0 :=
  box10541_11_gram48_run0_eq

def box10541_11_gram48 : Tree 12 := .close 4 0x6431619461736340
private theorem box10541_11_gram48_checked : box10541_11_gram48.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram48_run (by decide +kernel)

def box10541_11_gram44 : Tree 12 := .split 10 0x8143604340314380403143804031438093414031 4 6 (-71177256309251) box10541_11_gram45 box10541_11_gram48
private theorem box10541_11_gram44_checked : box10541_11_gram44.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram44_run box10541_11_gram44_left_eq box10541_11_gram44_right_eq box10541_11_gram45_checked box10541_11_gram48_checked

private def box10541_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_11_gram43_right.bind (run row10541Orientation.signs 23 0x63216340213064203210427621766173726361436043603240313260634061407430431042106043403143104031))).map Grid.toRows)
private def box10541_11_gram49_run0 : Option (Grid 12) := box10541_11_gram49_run0Rows.map Grid.ofRows
private theorem box10541_11_gram49_run0_eq : (box10541_11_gram43_right.bind (run row10541Orientation.signs 23 0x63216340213064203210427621766173726361436043603240313260634061407430431042106043403143104031)) = box10541_11_gram49_run0 := by decide +kernel

private theorem box10541_11_gram49_run : box10541_11_gram43_right.bind (run row10541Orientation.signs 23 0x63216340213064203210427621766173726361436043603240313260634061407430431042106043403143104031) = box10541_11_gram49_run0 :=
  box10541_11_gram49_run0_eq

def box10541_11_gram49 : Tree 12 := .close 23 0x63216340213064203210427621766173726361436043603240313260634061407430431042106043403143104031
private theorem box10541_11_gram49_checked : box10541_11_gram49.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box10541_11_gram49_run (by decide +kernel)

def box10541_11_gram43 : Tree 12 := .split 5 0x43106194403143804310 3 4 (97285269099407) box10541_11_gram44 box10541_11_gram49
private theorem box10541_11_gram43_checked : box10541_11_gram43.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box10541_11_gram43_run box10541_11_gram43_left_eq box10541_11_gram43_right_eq box10541_11_gram44_checked box10541_11_gram49_checked

def box10541_11_gram1 : Tree 12 := .split 12 0x403143804310403143804310403143804310403143804031 4 6 (-116858542213403) box10541_11_gram2 box10541_11_gram43
theorem box10541_11_gram1_checked : box10541_11_gram1.checkToFrom row10541Orientation.signs (fun _ => false) box10541_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box10541_11_gram1_run box10541_11_gram1_left_eq box10541_11_gram1_right_eq box10541_11_gram2_checked box10541_11_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
