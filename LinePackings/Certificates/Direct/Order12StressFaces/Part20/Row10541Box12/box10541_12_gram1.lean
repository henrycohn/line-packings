module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box12.Bounds

/-! # Gram checks for row 10541 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram0_left.bind (run row10541Orientation.signs 17 0x40314380431040314380431040314380403143804310403143804310617340314380))).map Grid.toRows)
private def box10541_12_gram1_run0 : Option (Grid 12) := box10541_12_gram1_run0Rows.map Grid.ofRows
private theorem box10541_12_gram1_run0_eq : (box10541_12_gram0_left.bind (run row10541Orientation.signs 17 0x40314380431040314380431040314380403143804310403143804310617340314380)) = box10541_12_gram1_run0 := by decide +kernel

private theorem box10541_12_gram1_run : box10541_12_gram0_left.bind (run row10541Orientation.signs 17 0x40314380431040314380431040314380403143804310403143804310617340314380) = box10541_12_gram1_run0 :=
  box10541_12_gram1_run0_eq

private def box10541_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram1_run0 0 0 4 6 (-117589355706549) false).map Grid.toRows)
private def box10541_12_gram1_left : Option (Grid 12) := box10541_12_gram1_leftRows.map Grid.ofRows
private theorem box10541_12_gram1_left_eq : splitChild? row10541Orientation.signs box10541_12_gram1_run0 0 0 4 6 (-117589355706549) false = box10541_12_gram1_left := by decide +kernel

private def box10541_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram1_run0 0 0 4 6 (-117589355706549) true).map Grid.toRows)
private def box10541_12_gram1_right : Option (Grid 12) := box10541_12_gram1_rightRows.map Grid.ofRows
private theorem box10541_12_gram1_right_eq : splitChild? row10541Orientation.signs box10541_12_gram1_run0 0 0 4 6 (-117589355706549) true = box10541_12_gram1_right := by decide +kernel

private theorem box10541_12_gram2_run : box10541_12_gram1_left.bind (run row10541Orientation.signs 0 0x0) = box10541_12_gram1_left :=
  run_from_zero row10541Orientation.signs 0 box10541_12_gram1_left

private def box10541_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram1_left 0 0 3 4 (98204828934548) false).map Grid.toRows)
private def box10541_12_gram2_left : Option (Grid 12) := box10541_12_gram2_leftRows.map Grid.ofRows
private theorem box10541_12_gram2_left_eq : splitChild? row10541Orientation.signs box10541_12_gram1_left 0 0 3 4 (98204828934548) false = box10541_12_gram2_left := by decide +kernel

private def box10541_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram1_left 0 0 3 4 (98204828934548) true).map Grid.toRows)
private def box10541_12_gram2_right : Option (Grid 12) := box10541_12_gram2_rightRows.map Grid.ofRows
private theorem box10541_12_gram2_right_eq : splitChild? row10541Orientation.signs box10541_12_gram1_left 0 0 3 4 (98204828934548) true = box10541_12_gram2_right := by decide +kernel

private def box10541_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram2_left.bind (run row10541Orientation.signs 5 0x40314380934190414031))).map Grid.toRows)
private def box10541_12_gram3_run0 : Option (Grid 12) := box10541_12_gram3_run0Rows.map Grid.ofRows
private theorem box10541_12_gram3_run0_eq : (box10541_12_gram2_left.bind (run row10541Orientation.signs 5 0x40314380934190414031)) = box10541_12_gram3_run0 := by decide +kernel

private theorem box10541_12_gram3_run : box10541_12_gram2_left.bind (run row10541Orientation.signs 5 0x40314380934190414031) = box10541_12_gram3_run0 :=
  box10541_12_gram3_run0_eq

private def box10541_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram3_run0 0 0 3 6 (72088758595503) false).map Grid.toRows)
private def box10541_12_gram3_left : Option (Grid 12) := box10541_12_gram3_leftRows.map Grid.ofRows
private theorem box10541_12_gram3_left_eq : splitChild? row10541Orientation.signs box10541_12_gram3_run0 0 0 3 6 (72088758595503) false = box10541_12_gram3_left := by decide +kernel

private def box10541_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram3_run0 0 0 3 6 (72088758595503) true).map Grid.toRows)
private def box10541_12_gram3_right : Option (Grid 12) := box10541_12_gram3_rightRows.map Grid.ofRows
private theorem box10541_12_gram3_right_eq : splitChild? row10541Orientation.signs box10541_12_gram3_run0 0 0 3 6 (72088758595503) true = box10541_12_gram3_right := by decide +kernel

private def box10541_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram3_left.bind (run row10541Orientation.signs 2 0x86736173))).map Grid.toRows)
private def box10541_12_gram4_run0 : Option (Grid 12) := box10541_12_gram4_run0Rows.map Grid.ofRows
private theorem box10541_12_gram4_run0_eq : (box10541_12_gram3_left.bind (run row10541Orientation.signs 2 0x86736173)) = box10541_12_gram4_run0 := by decide +kernel

private theorem box10541_12_gram4_run : box10541_12_gram3_left.bind (run row10541Orientation.signs 2 0x86736173) = box10541_12_gram4_run0 :=
  box10541_12_gram4_run0_eq

private def box10541_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram4_run0 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box10541_12_gram4_left : Option (Grid 12) := box10541_12_gram4_leftRows.map Grid.ofRows
private theorem box10541_12_gram4_left_eq : splitChild? row10541Orientation.signs box10541_12_gram4_run0 0 0 4 6 (-163089952817595) false = box10541_12_gram4_left := by decide +kernel

private def box10541_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram4_run0 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box10541_12_gram4_right : Option (Grid 12) := box10541_12_gram4_rightRows.map Grid.ofRows
private theorem box10541_12_gram4_right_eq : splitChild? row10541Orientation.signs box10541_12_gram4_run0 0 0 4 6 (-163089952817595) true = box10541_12_gram4_right := by decide +kernel

private def box10541_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram4_left.bind (run row10541Orientation.signs 3 0x98a4a964a694))).map Grid.toRows)
private def box10541_12_gram5_run0 : Option (Grid 12) := box10541_12_gram5_run0Rows.map Grid.ofRows
private theorem box10541_12_gram5_run0_eq : (box10541_12_gram4_left.bind (run row10541Orientation.signs 3 0x98a4a964a694)) = box10541_12_gram5_run0 := by decide +kernel

private theorem box10541_12_gram5_run : box10541_12_gram4_left.bind (run row10541Orientation.signs 3 0x98a4a964a694) = box10541_12_gram5_run0 :=
  box10541_12_gram5_run0_eq

private def box10541_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram5_run0 0 0 3 4 (74642136876197) false).map Grid.toRows)
private def box10541_12_gram5_left : Option (Grid 12) := box10541_12_gram5_leftRows.map Grid.ofRows
private theorem box10541_12_gram5_left_eq : splitChild? row10541Orientation.signs box10541_12_gram5_run0 0 0 3 4 (74642136876197) false = box10541_12_gram5_left := by decide +kernel

private def box10541_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram5_run0 0 0 3 4 (74642136876197) true).map Grid.toRows)
private def box10541_12_gram5_right : Option (Grid 12) := box10541_12_gram5_rightRows.map Grid.ofRows
private theorem box10541_12_gram5_right_eq : splitChild? row10541Orientation.signs box10541_12_gram5_run0 0 0 3 4 (74642136876197) true = box10541_12_gram5_right := by decide +kernel

private def box10541_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram5_left.bind (run row10541Orientation.signs 17 0x93a797a693a6a3969376a694a3949764a94343807430936440837063804360439341))).map Grid.toRows)
private def box10541_12_gram6_run0 : Option (Grid 12) := box10541_12_gram6_run0Rows.map Grid.ofRows
private theorem box10541_12_gram6_run0_eq : (box10541_12_gram5_left.bind (run row10541Orientation.signs 17 0x93a797a693a6a3969376a694a3949764a94343807430936440837063804360439341)) = box10541_12_gram6_run0 := by decide +kernel

private theorem box10541_12_gram6_run : box10541_12_gram5_left.bind (run row10541Orientation.signs 17 0x93a797a693a6a3969376a694a3949764a94343807430936440837063804360439341) = box10541_12_gram6_run0 :=
  box10541_12_gram6_run0_eq

def box10541_12_gram6 : Tree 12 := .close 17 0x93a797a693a6a3969376a694a3949764a94343807430936440837063804360439341
private theorem box10541_12_gram6_checked : box10541_12_gram6.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram6_run (by decide +kernel)

private def box10541_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram5_right.bind (run row10541Orientation.signs 3 0x814340317430))).map Grid.toRows)
private def box10541_12_gram7_run0 : Option (Grid 12) := box10541_12_gram7_run0Rows.map Grid.ofRows
private theorem box10541_12_gram7_run0_eq : (box10541_12_gram5_right.bind (run row10541Orientation.signs 3 0x814340317430)) = box10541_12_gram7_run0 := by decide +kernel

private theorem box10541_12_gram7_run : box10541_12_gram5_right.bind (run row10541Orientation.signs 3 0x814340317430) = box10541_12_gram7_run0 :=
  box10541_12_gram7_run0_eq

private def box10541_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram7_run0 0 0 3 6 (49338460039980) false).map Grid.toRows)
private def box10541_12_gram7_left : Option (Grid 12) := box10541_12_gram7_leftRows.map Grid.ofRows
private theorem box10541_12_gram7_left_eq : splitChild? row10541Orientation.signs box10541_12_gram7_run0 0 0 3 6 (49338460039980) false = box10541_12_gram7_left := by decide +kernel

private def box10541_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram7_run0 0 0 3 6 (49338460039980) true).map Grid.toRows)
private def box10541_12_gram7_right : Option (Grid 12) := box10541_12_gram7_rightRows.map Grid.ofRows
private theorem box10541_12_gram7_right_eq : splitChild? row10541Orientation.signs box10541_12_gram7_run0 0 0 3 6 (49338460039980) true = box10541_12_gram7_right := by decide +kernel

private def box10541_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram7_left.bind (run row10541Orientation.signs 14 0x93646493936292313260213093769764603232607430706360436032))).map Grid.toRows)
private def box10541_12_gram8_run0 : Option (Grid 12) := box10541_12_gram8_run0Rows.map Grid.ofRows
private theorem box10541_12_gram8_run0_eq : (box10541_12_gram7_left.bind (run row10541Orientation.signs 14 0x93646493936292313260213093769764603232607430706360436032)) = box10541_12_gram8_run0 := by decide +kernel

private theorem box10541_12_gram8_run : box10541_12_gram7_left.bind (run row10541Orientation.signs 14 0x93646493936292313260213093769764603232607430706360436032) = box10541_12_gram8_run0 :=
  box10541_12_gram8_run0_eq

def box10541_12_gram8 : Tree 12 := .close 14 0x93646493936292313260213093769764603232607430706360436032
private theorem box10541_12_gram8_checked : box10541_12_gram8.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram8_run (by decide +kernel)

private theorem box10541_12_gram9_run : box10541_12_gram7_right.bind (run row10541Orientation.signs 0 0x0) = box10541_12_gram7_right :=
  run_from_zero row10541Orientation.signs 0 box10541_12_gram7_right

private def box10541_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram7_right 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box10541_12_gram9_left : Option (Grid 12) := box10541_12_gram9_leftRows.map Grid.ofRows
private theorem box10541_12_gram9_left_eq : splitChild? row10541Orientation.signs box10541_12_gram7_right 0 0 4 6 (-185840251373118) false = box10541_12_gram9_left := by decide +kernel

private def box10541_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram7_right 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box10541_12_gram9_right : Option (Grid 12) := box10541_12_gram9_rightRows.map Grid.ofRows
private theorem box10541_12_gram9_right_eq : splitChild? row10541Orientation.signs box10541_12_gram7_right 0 0 4 6 (-185840251373118) true = box10541_12_gram9_right := by decide +kernel

private def box10541_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram9_left.bind (run row10541Orientation.signs 16 0x816386438143439661a4869463949384a69398319376a194a96497647496a694))).map Grid.toRows)
private def box10541_12_gram10_run0 : Option (Grid 12) := box10541_12_gram10_run0Rows.map Grid.ofRows
private theorem box10541_12_gram10_run0_eq : (box10541_12_gram9_left.bind (run row10541Orientation.signs 16 0x816386438143439661a4869463949384a69398319376a194a96497647496a694)) = box10541_12_gram10_run0 := by decide +kernel

private theorem box10541_12_gram10_run : box10541_12_gram9_left.bind (run row10541Orientation.signs 16 0x816386438143439661a4869463949384a69398319376a194a96497647496a694) = box10541_12_gram10_run0 :=
  box10541_12_gram10_run0_eq

def box10541_12_gram10 : Tree 12 := .close 16 0x816386438143439661a4869463949384a69398319376a194a96497647496a694
private theorem box10541_12_gram10_checked : box10541_12_gram10.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram10_run (by decide +kernel)

private def box10541_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram9_right.bind (run row10541Orientation.signs 12 0x436143969376938461839761614098a48694a96497646043))).map Grid.toRows)
private def box10541_12_gram11_run0 : Option (Grid 12) := box10541_12_gram11_run0Rows.map Grid.ofRows
private theorem box10541_12_gram11_run0_eq : (box10541_12_gram9_right.bind (run row10541Orientation.signs 12 0x436143969376938461839761614098a48694a96497646043)) = box10541_12_gram11_run0 := by decide +kernel

private theorem box10541_12_gram11_run : box10541_12_gram9_right.bind (run row10541Orientation.signs 12 0x436143969376938461839761614098a48694a96497646043) = box10541_12_gram11_run0 :=
  box10541_12_gram11_run0_eq

def box10541_12_gram11 : Tree 12 := .close 12 0x436143969376938461839761614098a48694a96497646043
private theorem box10541_12_gram11_checked : box10541_12_gram11.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram11_run (by decide +kernel)

def box10541_12_gram9 : Tree 12 := .split 0 0x0 4 6 (-185840251373118) box10541_12_gram10 box10541_12_gram11
private theorem box10541_12_gram9_checked : box10541_12_gram9.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram9_run box10541_12_gram9_left_eq box10541_12_gram9_right_eq box10541_12_gram10_checked box10541_12_gram11_checked

def box10541_12_gram7 : Tree 12 := .split 3 0x814340317430 3 6 (49338460039980) box10541_12_gram8 box10541_12_gram9
private theorem box10541_12_gram7_checked : box10541_12_gram7.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram7_run box10541_12_gram7_left_eq box10541_12_gram7_right_eq box10541_12_gram8_checked box10541_12_gram9_checked

def box10541_12_gram5 : Tree 12 := .split 3 0x98a4a964a694 3 4 (74642136876197) box10541_12_gram6 box10541_12_gram7
private theorem box10541_12_gram5_checked : box10541_12_gram5.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram5_run box10541_12_gram5_left_eq box10541_12_gram5_right_eq box10541_12_gram6_checked box10541_12_gram7_checked

private def box10541_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram4_right.bind (run row10541Orientation.signs 9 0x726332606032326060323260869470636043))).map Grid.toRows)
private def box10541_12_gram12_run0 : Option (Grid 12) := box10541_12_gram12_run0Rows.map Grid.ofRows
private theorem box10541_12_gram12_run0_eq : (box10541_12_gram4_right.bind (run row10541Orientation.signs 9 0x726332606032326060323260869470636043)) = box10541_12_gram12_run0 := by decide +kernel

private theorem box10541_12_gram12_run : box10541_12_gram4_right.bind (run row10541Orientation.signs 9 0x726332606032326060323260869470636043) = box10541_12_gram12_run0 :=
  box10541_12_gram12_run0_eq

private def box10541_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram12_run0 0 0 3 4 (74642136876197) false).map Grid.toRows)
private def box10541_12_gram12_left : Option (Grid 12) := box10541_12_gram12_leftRows.map Grid.ofRows
private theorem box10541_12_gram12_left_eq : splitChild? row10541Orientation.signs box10541_12_gram12_run0 0 0 3 4 (74642136876197) false = box10541_12_gram12_left := by decide +kernel

private def box10541_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram12_run0 0 0 3 4 (74642136876197) true).map Grid.toRows)
private def box10541_12_gram12_right : Option (Grid 12) := box10541_12_gram12_rightRows.map Grid.ofRows
private theorem box10541_12_gram12_right_eq : splitChild? row10541Orientation.signs box10541_12_gram12_run0 0 0 3 4 (74642136876197) true = box10541_12_gram12_right := by decide +kernel

private def box10541_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram12_left.bind (run row10541Orientation.signs 18 0x964393629271976143803240614042104276976493644083804360439341403174302130))).map Grid.toRows)
private def box10541_12_gram13_run0 : Option (Grid 12) := box10541_12_gram13_run0Rows.map Grid.ofRows
private theorem box10541_12_gram13_run0_eq : (box10541_12_gram12_left.bind (run row10541Orientation.signs 18 0x964393629271976143803240614042104276976493644083804360439341403174302130)) = box10541_12_gram13_run0 := by decide +kernel

private theorem box10541_12_gram13_run : box10541_12_gram12_left.bind (run row10541Orientation.signs 18 0x964393629271976143803240614042104276976493644083804360439341403174302130) = box10541_12_gram13_run0 :=
  box10541_12_gram13_run0_eq

def box10541_12_gram13 : Tree 12 := .close 18 0x964393629271976143803240614042104276976493644083804360439341403174302130
private theorem box10541_12_gram13_checked : box10541_12_gram13.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram13_run (by decide +kernel)

private def box10541_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram12_right.bind (run row10541Orientation.signs 19 0x6493936292719761324021304276618497647263863132606140743042107063814360434031))).map Grid.toRows)
private def box10541_12_gram14_run0 : Option (Grid 12) := box10541_12_gram14_run0Rows.map Grid.ofRows
private theorem box10541_12_gram14_run0_eq : (box10541_12_gram12_right.bind (run row10541Orientation.signs 19 0x6493936292719761324021304276618497647263863132606140743042107063814360434031)) = box10541_12_gram14_run0 := by decide +kernel

private theorem box10541_12_gram14_run : box10541_12_gram12_right.bind (run row10541Orientation.signs 19 0x6493936292719761324021304276618497647263863132606140743042107063814360434031) = box10541_12_gram14_run0 :=
  box10541_12_gram14_run0_eq

def box10541_12_gram14 : Tree 12 := .close 19 0x6493936292719761324021304276618497647263863132606140743042107063814360434031
private theorem box10541_12_gram14_checked : box10541_12_gram14.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram14_run (by decide +kernel)

def box10541_12_gram12 : Tree 12 := .split 9 0x726332606032326060323260869470636043 3 4 (74642136876197) box10541_12_gram13 box10541_12_gram14
private theorem box10541_12_gram12_checked : box10541_12_gram12.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram12_run box10541_12_gram12_left_eq box10541_12_gram12_right_eq box10541_12_gram13_checked box10541_12_gram14_checked

def box10541_12_gram4 : Tree 12 := .split 2 0x86736173 4 6 (-163089952817595) box10541_12_gram5 box10541_12_gram12
private theorem box10541_12_gram4_checked : box10541_12_gram4.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram4_run box10541_12_gram4_left_eq box10541_12_gram4_right_eq box10541_12_gram5_checked box10541_12_gram12_checked

private theorem box10541_12_gram15_run : box10541_12_gram3_right.bind (run row10541Orientation.signs 0 0x0) = box10541_12_gram3_right :=
  run_from_zero row10541Orientation.signs 0 box10541_12_gram3_right

private def box10541_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram3_right 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box10541_12_gram15_left : Option (Grid 12) := box10541_12_gram15_leftRows.map Grid.ofRows
private theorem box10541_12_gram15_left_eq : splitChild? row10541Orientation.signs box10541_12_gram3_right 0 0 4 6 (-163089952817595) false = box10541_12_gram15_left := by decide +kernel

private def box10541_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram3_right 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box10541_12_gram15_right : Option (Grid 12) := box10541_12_gram15_rightRows.map Grid.ofRows
private theorem box10541_12_gram15_right_eq : splitChild? row10541Orientation.signs box10541_12_gram3_right 0 0 4 6 (-163089952817595) true = box10541_12_gram15_right := by decide +kernel

private def box10541_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram15_left.bind (run row10541Orientation.signs 2 0x7496a694))).map Grid.toRows)
private def box10541_12_gram16_run0 : Option (Grid 12) := box10541_12_gram16_run0Rows.map Grid.ofRows
private theorem box10541_12_gram16_run0_eq : (box10541_12_gram15_left.bind (run row10541Orientation.signs 2 0x7496a694)) = box10541_12_gram16_run0 := by decide +kernel

private theorem box10541_12_gram16_run : box10541_12_gram15_left.bind (run row10541Orientation.signs 2 0x7496a694) = box10541_12_gram16_run0 :=
  box10541_12_gram16_run0_eq

private def box10541_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram16_run0 0 0 3 4 (74642136876197) false).map Grid.toRows)
private def box10541_12_gram16_left : Option (Grid 12) := box10541_12_gram16_leftRows.map Grid.ofRows
private theorem box10541_12_gram16_left_eq : splitChild? row10541Orientation.signs box10541_12_gram16_run0 0 0 3 4 (74642136876197) false = box10541_12_gram16_left := by decide +kernel

private def box10541_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram16_run0 0 0 3 4 (74642136876197) true).map Grid.toRows)
private def box10541_12_gram16_right : Option (Grid 12) := box10541_12_gram16_rightRows.map Grid.ofRows
private theorem box10541_12_gram16_right_eq : splitChild? row10541Orientation.signs box10541_12_gram16_run0 0 0 3 4 (74642136876197) true = box10541_12_gram16_right := by decide +kernel

private def box10541_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram16_left.bind (run row10541Orientation.signs 8 0x80318143438080434380408380439341))).map Grid.toRows)
private def box10541_12_gram17_run0 : Option (Grid 12) := box10541_12_gram17_run0Rows.map Grid.ofRows
private theorem box10541_12_gram17_run0_eq : (box10541_12_gram16_left.bind (run row10541Orientation.signs 8 0x80318143438080434380408380439341)) = box10541_12_gram17_run0 := by decide +kernel

private theorem box10541_12_gram17_run : box10541_12_gram16_left.bind (run row10541Orientation.signs 8 0x80318143438080434380408380439341) = box10541_12_gram17_run0 :=
  box10541_12_gram17_run0_eq

private def box10541_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram17_run0 0 0 3 6 (94839057151026) false).map Grid.toRows)
private def box10541_12_gram17_left : Option (Grid 12) := box10541_12_gram17_leftRows.map Grid.ofRows
private theorem box10541_12_gram17_left_eq : splitChild? row10541Orientation.signs box10541_12_gram17_run0 0 0 3 6 (94839057151026) false = box10541_12_gram17_left := by decide +kernel

private def box10541_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram17_run0 0 0 3 6 (94839057151026) true).map Grid.toRows)
private def box10541_12_gram17_right : Option (Grid 12) := box10541_12_gram17_rightRows.map Grid.ofRows
private theorem box10541_12_gram17_right_eq : splitChild? row10541Orientation.signs box10541_12_gram17_run0 0 0 3 6 (94839057151026) true = box10541_12_gram17_right := by decide +kernel

private def box10541_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram17_left.bind (run row10541Orientation.signs 15 0x936464939362927197612130976472633260743061307063614360434380))).map Grid.toRows)
private def box10541_12_gram18_run0 : Option (Grid 12) := box10541_12_gram18_run0Rows.map Grid.ofRows
private theorem box10541_12_gram18_run0_eq : (box10541_12_gram17_left.bind (run row10541Orientation.signs 15 0x936464939362927197612130976472633260743061307063614360434380)) = box10541_12_gram18_run0 := by decide +kernel

private theorem box10541_12_gram18_run : box10541_12_gram17_left.bind (run row10541Orientation.signs 15 0x936464939362927197612130976472633260743061307063614360434380) = box10541_12_gram18_run0 :=
  box10541_12_gram18_run0_eq

def box10541_12_gram18 : Tree 12 := .close 15 0x936464939362927197612130976472633260743061307063614360434380
private theorem box10541_12_gram18_checked : box10541_12_gram18.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram18_run (by decide +kernel)

private def box10541_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram17_right.bind (run row10541Orientation.signs 2 0x74307263))).map Grid.toRows)
private def box10541_12_gram19_run0 : Option (Grid 12) := box10541_12_gram19_run0Rows.map Grid.ofRows
private theorem box10541_12_gram19_run0_eq : (box10541_12_gram17_right.bind (run row10541Orientation.signs 2 0x74307263)) = box10541_12_gram19_run0 := by decide +kernel

private theorem box10541_12_gram19_run : box10541_12_gram17_right.bind (run row10541Orientation.signs 2 0x74307263) = box10541_12_gram19_run0 :=
  box10541_12_gram19_run0_eq

private def box10541_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram19_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box10541_12_gram19_left : Option (Grid 12) := box10541_12_gram19_leftRows.map Grid.ofRows
private theorem box10541_12_gram19_left_eq : splitChild? row10541Orientation.signs box10541_12_gram19_run0 0 0 4 6 (-185840251373118) false = box10541_12_gram19_left := by decide +kernel

private def box10541_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram19_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box10541_12_gram19_right : Option (Grid 12) := box10541_12_gram19_rightRows.map Grid.ofRows
private theorem box10541_12_gram19_right_eq : splitChild? row10541Orientation.signs box10541_12_gram19_run0 0 0 4 6 (-185840251373118) true = box10541_12_gram19_right := by decide +kernel

private def box10541_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram19_left.bind (run row10541Orientation.signs 16 0x9062923193402130936290626032324042969084927198a4a96497647496a694))).map Grid.toRows)
private def box10541_12_gram20_run0 : Option (Grid 12) := box10541_12_gram20_run0Rows.map Grid.ofRows
private theorem box10541_12_gram20_run0_eq : (box10541_12_gram19_left.bind (run row10541Orientation.signs 16 0x9062923193402130936290626032324042969084927198a4a96497647496a694)) = box10541_12_gram20_run0 := by decide +kernel

private theorem box10541_12_gram20_run : box10541_12_gram19_left.bind (run row10541Orientation.signs 16 0x9062923193402130936290626032324042969084927198a4a96497647496a694) = box10541_12_gram20_run0 :=
  box10541_12_gram20_run0_eq

def box10541_12_gram20 : Tree 12 := .close 16 0x9062923193402130936290626032324042969084927198a4a96497647496a694
private theorem box10541_12_gram20_checked : box10541_12_gram20.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram20_run (by decide +kernel)

private def box10541_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram19_right.bind (run row10541Orientation.signs 4 0x9376976493647463))).map Grid.toRows)
private def box10541_12_gram21_run0 : Option (Grid 12) := box10541_12_gram21_run0Rows.map Grid.ofRows
private theorem box10541_12_gram21_run0_eq : (box10541_12_gram19_right.bind (run row10541Orientation.signs 4 0x9376976493647463)) = box10541_12_gram21_run0 := by decide +kernel

private theorem box10541_12_gram21_run : box10541_12_gram19_right.bind (run row10541Orientation.signs 4 0x9376976493647463) = box10541_12_gram21_run0 :=
  box10541_12_gram21_run0_eq

def box10541_12_gram21 : Tree 12 := .close 4 0x9376976493647463
private theorem box10541_12_gram21_checked : box10541_12_gram21.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram21_run (by decide +kernel)

def box10541_12_gram19 : Tree 12 := .split 2 0x74307263 4 6 (-185840251373118) box10541_12_gram20 box10541_12_gram21
private theorem box10541_12_gram19_checked : box10541_12_gram19.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram19_run box10541_12_gram19_left_eq box10541_12_gram19_right_eq box10541_12_gram20_checked box10541_12_gram21_checked

def box10541_12_gram17 : Tree 12 := .split 8 0x80318143438080434380408380439341 3 6 (94839057151026) box10541_12_gram18 box10541_12_gram19
private theorem box10541_12_gram17_checked : box10541_12_gram17.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram17_run box10541_12_gram17_left_eq box10541_12_gram17_right_eq box10541_12_gram18_checked box10541_12_gram19_checked

private def box10541_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram16_right.bind (run row10541Orientation.signs 3 0x743081434031))).map Grid.toRows)
private def box10541_12_gram22_run0 : Option (Grid 12) := box10541_12_gram22_run0Rows.map Grid.ofRows
private theorem box10541_12_gram22_run0_eq : (box10541_12_gram16_right.bind (run row10541Orientation.signs 3 0x743081434031)) = box10541_12_gram22_run0 := by decide +kernel

private theorem box10541_12_gram22_run : box10541_12_gram16_right.bind (run row10541Orientation.signs 3 0x743081434031) = box10541_12_gram22_run0 :=
  box10541_12_gram22_run0_eq

private def box10541_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram22_run0 0 0 3 6 (94839057151026) false).map Grid.toRows)
private def box10541_12_gram22_left : Option (Grid 12) := box10541_12_gram22_leftRows.map Grid.ofRows
private theorem box10541_12_gram22_left_eq : splitChild? row10541Orientation.signs box10541_12_gram22_run0 0 0 3 6 (94839057151026) false = box10541_12_gram22_left := by decide +kernel

private def box10541_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram22_run0 0 0 3 6 (94839057151026) true).map Grid.toRows)
private def box10541_12_gram22_right : Option (Grid 12) := box10541_12_gram22_rightRows.map Grid.ofRows
private theorem box10541_12_gram22_right_eq : splitChild? row10541Orientation.signs box10541_12_gram22_run0 0 0 3 6 (94839057151026) true = box10541_12_gram22_right := by decide +kernel

private def box10541_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram22_left.bind (run row10541Orientation.signs 1 0x7263))).map Grid.toRows)
private def box10541_12_gram23_run0 : Option (Grid 12) := box10541_12_gram23_run0Rows.map Grid.ofRows
private theorem box10541_12_gram23_run0_eq : (box10541_12_gram22_left.bind (run row10541Orientation.signs 1 0x7263)) = box10541_12_gram23_run0 := by decide +kernel

private theorem box10541_12_gram23_run : box10541_12_gram22_left.bind (run row10541Orientation.signs 1 0x7263) = box10541_12_gram23_run0 :=
  box10541_12_gram23_run0_eq

private def box10541_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram23_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box10541_12_gram23_left : Option (Grid 12) := box10541_12_gram23_leftRows.map Grid.ofRows
private theorem box10541_12_gram23_left_eq : splitChild? row10541Orientation.signs box10541_12_gram23_run0 0 0 4 6 (-185840251373118) false = box10541_12_gram23_left := by decide +kernel

private def box10541_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram23_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box10541_12_gram23_right : Option (Grid 12) := box10541_12_gram23_rightRows.map Grid.ofRows
private theorem box10541_12_gram23_right_eq : splitChild? row10541Orientation.signs box10541_12_gram23_run0 0 0 4 6 (-185840251373118) true = box10541_12_gram23_right := by decide +kernel

private def box10541_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram23_left.bind (run row10541Orientation.signs 16 0x9263936292713240213072634263324042969384927198a4a96497647496a694))).map Grid.toRows)
private def box10541_12_gram24_run0 : Option (Grid 12) := box10541_12_gram24_run0Rows.map Grid.ofRows
private theorem box10541_12_gram24_run0_eq : (box10541_12_gram23_left.bind (run row10541Orientation.signs 16 0x9263936292713240213072634263324042969384927198a4a96497647496a694)) = box10541_12_gram24_run0 := by decide +kernel

private theorem box10541_12_gram24_run : box10541_12_gram23_left.bind (run row10541Orientation.signs 16 0x9263936292713240213072634263324042969384927198a4a96497647496a694) = box10541_12_gram24_run0 :=
  box10541_12_gram24_run0_eq

def box10541_12_gram24 : Tree 12 := .close 16 0x9263936292713240213072634263324042969384927198a4a96497647496a694
private theorem box10541_12_gram24_checked : box10541_12_gram24.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram24_run (by decide +kernel)

private def box10541_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram23_right.bind (run row10541Orientation.signs 22 0x92639362927197617261324061302130618372634263604360323240429686949384927198a4a96497646143))).map Grid.toRows)
private def box10541_12_gram25_run0 : Option (Grid 12) := box10541_12_gram25_run0Rows.map Grid.ofRows
private theorem box10541_12_gram25_run0_eq : (box10541_12_gram23_right.bind (run row10541Orientation.signs 22 0x92639362927197617261324061302130618372634263604360323240429686949384927198a4a96497646143)) = box10541_12_gram25_run0 := by decide +kernel

private theorem box10541_12_gram25_run : box10541_12_gram23_right.bind (run row10541Orientation.signs 22 0x92639362927197617261324061302130618372634263604360323240429686949384927198a4a96497646143) = box10541_12_gram25_run0 :=
  box10541_12_gram25_run0_eq

def box10541_12_gram25 : Tree 12 := .close 22 0x92639362927197617261324061302130618372634263604360323240429686949384927198a4a96497646143
private theorem box10541_12_gram25_checked : box10541_12_gram25.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram25_run (by decide +kernel)

def box10541_12_gram23 : Tree 12 := .split 1 0x7263 4 6 (-185840251373118) box10541_12_gram24 box10541_12_gram25
private theorem box10541_12_gram23_checked : box10541_12_gram23.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram23_run box10541_12_gram23_left_eq box10541_12_gram23_right_eq box10541_12_gram24_checked box10541_12_gram25_checked

private def box10541_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram22_right.bind (run row10541Orientation.signs 3 0x743072637063))).map Grid.toRows)
private def box10541_12_gram26_run0 : Option (Grid 12) := box10541_12_gram26_run0Rows.map Grid.ofRows
private theorem box10541_12_gram26_run0_eq : (box10541_12_gram22_right.bind (run row10541Orientation.signs 3 0x743072637063)) = box10541_12_gram26_run0 := by decide +kernel

private theorem box10541_12_gram26_run : box10541_12_gram22_right.bind (run row10541Orientation.signs 3 0x743072637063) = box10541_12_gram26_run0 :=
  box10541_12_gram26_run0_eq

private def box10541_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram26_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box10541_12_gram26_left : Option (Grid 12) := box10541_12_gram26_leftRows.map Grid.ofRows
private theorem box10541_12_gram26_left_eq : splitChild? row10541Orientation.signs box10541_12_gram26_run0 0 0 4 6 (-185840251373118) false = box10541_12_gram26_left := by decide +kernel

private def box10541_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram26_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box10541_12_gram26_right : Option (Grid 12) := box10541_12_gram26_rightRows.map Grid.ofRows
private theorem box10541_12_gram26_right_eq : splitChild? row10541Orientation.signs box10541_12_gram26_run0 0 0 4 6 (-185840251373118) true = box10541_12_gram26_right := by decide +kernel

private def box10541_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram26_left.bind (run row10541Orientation.signs 22 0x629392639362923193403240213042639362906260323240429692719384908497647496427698a4a964a643))).map Grid.toRows)
private def box10541_12_gram27_run0 : Option (Grid 12) := box10541_12_gram27_run0Rows.map Grid.ofRows
private theorem box10541_12_gram27_run0_eq : (box10541_12_gram26_left.bind (run row10541Orientation.signs 22 0x629392639362923193403240213042639362906260323240429692719384908497647496427698a4a964a643)) = box10541_12_gram27_run0 := by decide +kernel

private theorem box10541_12_gram27_run : box10541_12_gram26_left.bind (run row10541Orientation.signs 22 0x629392639362923193403240213042639362906260323240429692719384908497647496427698a4a964a643) = box10541_12_gram27_run0 :=
  box10541_12_gram27_run0_eq

def box10541_12_gram27 : Tree 12 := .close 22 0x629392639362923193403240213042639362906260323240429692719384908497647496427698a4a964a643
private theorem box10541_12_gram27_checked : box10541_12_gram27.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram27_run (by decide +kernel)

private def box10541_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram26_right.bind (run row10541Orientation.signs 17 0x9840809490629271976161302130726360436032324042969084927198a4a9649764))).map Grid.toRows)
private def box10541_12_gram28_run0 : Option (Grid 12) := box10541_12_gram28_run0Rows.map Grid.ofRows
private theorem box10541_12_gram28_run0_eq : (box10541_12_gram26_right.bind (run row10541Orientation.signs 17 0x9840809490629271976161302130726360436032324042969084927198a4a9649764)) = box10541_12_gram28_run0 := by decide +kernel

private theorem box10541_12_gram28_run : box10541_12_gram26_right.bind (run row10541Orientation.signs 17 0x9840809490629271976161302130726360436032324042969084927198a4a9649764) = box10541_12_gram28_run0 :=
  box10541_12_gram28_run0_eq

def box10541_12_gram28 : Tree 12 := .close 17 0x9840809490629271976161302130726360436032324042969084927198a4a9649764
private theorem box10541_12_gram28_checked : box10541_12_gram28.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram28_run (by decide +kernel)

def box10541_12_gram26 : Tree 12 := .split 3 0x743072637063 4 6 (-185840251373118) box10541_12_gram27 box10541_12_gram28
private theorem box10541_12_gram26_checked : box10541_12_gram26.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram26_run box10541_12_gram26_left_eq box10541_12_gram26_right_eq box10541_12_gram27_checked box10541_12_gram28_checked

def box10541_12_gram22 : Tree 12 := .split 3 0x743081434031 3 6 (94839057151026) box10541_12_gram23 box10541_12_gram26
private theorem box10541_12_gram22_checked : box10541_12_gram22.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram22_run box10541_12_gram22_left_eq box10541_12_gram22_right_eq box10541_12_gram23_checked box10541_12_gram26_checked

def box10541_12_gram16 : Tree 12 := .split 2 0x7496a694 3 4 (74642136876197) box10541_12_gram17 box10541_12_gram22
private theorem box10541_12_gram16_checked : box10541_12_gram16.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram16_run box10541_12_gram16_left_eq box10541_12_gram16_right_eq box10541_12_gram17_checked box10541_12_gram22_checked

private theorem box10541_12_gram29_run : box10541_12_gram15_right.bind (run row10541Orientation.signs 0 0x0) = box10541_12_gram15_right :=
  run_from_zero row10541Orientation.signs 0 box10541_12_gram15_right

private def box10541_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram15_right 0 0 3 4 (74642136876197) false).map Grid.toRows)
private def box10541_12_gram29_left : Option (Grid 12) := box10541_12_gram29_leftRows.map Grid.ofRows
private theorem box10541_12_gram29_left_eq : splitChild? row10541Orientation.signs box10541_12_gram15_right 0 0 3 4 (74642136876197) false = box10541_12_gram29_left := by decide +kernel

private def box10541_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram15_right 0 0 3 4 (74642136876197) true).map Grid.toRows)
private def box10541_12_gram29_right : Option (Grid 12) := box10541_12_gram29_rightRows.map Grid.ofRows
private theorem box10541_12_gram29_right_eq : splitChild? row10541Orientation.signs box10541_12_gram15_right 0 0 3 4 (74642136876197) true = box10541_12_gram29_right := by decide +kernel

private def box10541_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram29_left.bind (run row10541Orientation.signs 21 0x936464939362927197613260614061302130976472636043438032607430408370638043604393414031))).map Grid.toRows)
private def box10541_12_gram30_run0 : Option (Grid 12) := box10541_12_gram30_run0Rows.map Grid.ofRows
private theorem box10541_12_gram30_run0_eq : (box10541_12_gram29_left.bind (run row10541Orientation.signs 21 0x936464939362927197613260614061302130976472636043438032607430408370638043604393414031)) = box10541_12_gram30_run0 := by decide +kernel

private theorem box10541_12_gram30_run : box10541_12_gram29_left.bind (run row10541Orientation.signs 21 0x936464939362927197613260614061302130976472636043438032607430408370638043604393414031) = box10541_12_gram30_run0 :=
  box10541_12_gram30_run0_eq

def box10541_12_gram30 : Tree 12 := .close 21 0x936464939362927197613260614061302130976472636043438032607430408370638043604393414031
private theorem box10541_12_gram30_checked : box10541_12_gram30.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram30_run (by decide +kernel)

private def box10541_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram29_right.bind (run row10541Orientation.signs 3 0x814340317430))).map Grid.toRows)
private def box10541_12_gram31_run0 : Option (Grid 12) := box10541_12_gram31_run0Rows.map Grid.ofRows
private theorem box10541_12_gram31_run0_eq : (box10541_12_gram29_right.bind (run row10541Orientation.signs 3 0x814340317430)) = box10541_12_gram31_run0 := by decide +kernel

private theorem box10541_12_gram31_run : box10541_12_gram29_right.bind (run row10541Orientation.signs 3 0x814340317430) = box10541_12_gram31_run0 :=
  box10541_12_gram31_run0_eq

private def box10541_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram31_run0 0 0 3 6 (94839057151026) false).map Grid.toRows)
private def box10541_12_gram31_left : Option (Grid 12) := box10541_12_gram31_leftRows.map Grid.ofRows
private theorem box10541_12_gram31_left_eq : splitChild? row10541Orientation.signs box10541_12_gram31_run0 0 0 3 6 (94839057151026) false = box10541_12_gram31_left := by decide +kernel

private def box10541_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram31_run0 0 0 3 6 (94839057151026) true).map Grid.toRows)
private def box10541_12_gram31_right : Option (Grid 12) := box10541_12_gram31_rightRows.map Grid.ofRows
private theorem box10541_12_gram31_right_eq : splitChild? row10541Orientation.signs box10541_12_gram31_run0 0 0 3 6 (94839057151026) true = box10541_12_gram31_right := by decide +kernel

private def box10541_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram31_left.bind (run row10541Orientation.signs 13 0x8163614343969376869493849871976161309764867374636043))).map Grid.toRows)
private def box10541_12_gram32_run0 : Option (Grid 12) := box10541_12_gram32_run0Rows.map Grid.ofRows
private theorem box10541_12_gram32_run0_eq : (box10541_12_gram31_left.bind (run row10541Orientation.signs 13 0x8163614343969376869493849871976161309764867374636043)) = box10541_12_gram32_run0 := by decide +kernel

private theorem box10541_12_gram32_run : box10541_12_gram31_left.bind (run row10541Orientation.signs 13 0x8163614343969376869493849871976161309764867374636043) = box10541_12_gram32_run0 :=
  box10541_12_gram32_run0_eq

def box10541_12_gram32 : Tree 12 := .close 13 0x8163614343969376869493849871976161309764867374636043
private theorem box10541_12_gram32_checked : box10541_12_gram32.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram32_run (by decide +kernel)

private def box10541_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram31_right.bind (run row10541Orientation.signs 19 0x9084906298319231934032404296937693849084906298719271976161309764604360737263))).map Grid.toRows)
private def box10541_12_gram33_run0 : Option (Grid 12) := box10541_12_gram33_run0Rows.map Grid.ofRows
private theorem box10541_12_gram33_run0_eq : (box10541_12_gram31_right.bind (run row10541Orientation.signs 19 0x9084906298319231934032404296937693849084906298719271976161309764604360737263)) = box10541_12_gram33_run0 := by decide +kernel

private theorem box10541_12_gram33_run : box10541_12_gram31_right.bind (run row10541Orientation.signs 19 0x9084906298319231934032404296937693849084906298719271976161309764604360737263) = box10541_12_gram33_run0 :=
  box10541_12_gram33_run0_eq

def box10541_12_gram33 : Tree 12 := .close 19 0x9084906298319231934032404296937693849084906298719271976161309764604360737263
private theorem box10541_12_gram33_checked : box10541_12_gram33.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram33_run (by decide +kernel)

def box10541_12_gram31 : Tree 12 := .split 3 0x814340317430 3 6 (94839057151026) box10541_12_gram32 box10541_12_gram33
private theorem box10541_12_gram31_checked : box10541_12_gram31.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram31_run box10541_12_gram31_left_eq box10541_12_gram31_right_eq box10541_12_gram32_checked box10541_12_gram33_checked

def box10541_12_gram29 : Tree 12 := .split 0 0x0 3 4 (74642136876197) box10541_12_gram30 box10541_12_gram31
private theorem box10541_12_gram29_checked : box10541_12_gram29.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram29_run box10541_12_gram29_left_eq box10541_12_gram29_right_eq box10541_12_gram30_checked box10541_12_gram31_checked

def box10541_12_gram15 : Tree 12 := .split 0 0x0 4 6 (-163089952817595) box10541_12_gram16 box10541_12_gram29
private theorem box10541_12_gram15_checked : box10541_12_gram15.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram15_run box10541_12_gram15_left_eq box10541_12_gram15_right_eq box10541_12_gram16_checked box10541_12_gram29_checked

def box10541_12_gram3 : Tree 12 := .split 5 0x40314380934190414031 3 6 (72088758595503) box10541_12_gram4 box10541_12_gram15
private theorem box10541_12_gram3_checked : box10541_12_gram3.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram3_run box10541_12_gram3_left_eq box10541_12_gram3_right_eq box10541_12_gram4_checked box10541_12_gram15_checked

private def box10541_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram2_right.bind (run row10541Orientation.signs 5 0x40314310403143104031))).map Grid.toRows)
private def box10541_12_gram34_run0 : Option (Grid 12) := box10541_12_gram34_run0Rows.map Grid.ofRows
private theorem box10541_12_gram34_run0_eq : (box10541_12_gram2_right.bind (run row10541Orientation.signs 5 0x40314310403143104031)) = box10541_12_gram34_run0 := by decide +kernel

private theorem box10541_12_gram34_run : box10541_12_gram2_right.bind (run row10541Orientation.signs 5 0x40314310403143104031) = box10541_12_gram34_run0 :=
  box10541_12_gram34_run0_eq

private def box10541_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram34_run0 0 0 3 6 (72088758595503) false).map Grid.toRows)
private def box10541_12_gram34_left : Option (Grid 12) := box10541_12_gram34_leftRows.map Grid.ofRows
private theorem box10541_12_gram34_left_eq : splitChild? row10541Orientation.signs box10541_12_gram34_run0 0 0 3 6 (72088758595503) false = box10541_12_gram34_left := by decide +kernel

private def box10541_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram34_run0 0 0 3 6 (72088758595503) true).map Grid.toRows)
private def box10541_12_gram34_right : Option (Grid 12) := box10541_12_gram34_rightRows.map Grid.ofRows
private theorem box10541_12_gram34_right_eq : splitChild? row10541Orientation.signs box10541_12_gram34_run0 0 0 3 6 (72088758595503) true = box10541_12_gram34_right := by decide +kernel

private def box10541_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram34_left.bind (run row10541Orientation.signs 10 0x4310867361738143a04380439341403143104210))).map Grid.toRows)
private def box10541_12_gram35_run0 : Option (Grid 12) := box10541_12_gram35_run0Rows.map Grid.ofRows
private theorem box10541_12_gram35_run0_eq : (box10541_12_gram34_left.bind (run row10541Orientation.signs 10 0x4310867361738143a04380439341403143104210)) = box10541_12_gram35_run0 := by decide +kernel

private theorem box10541_12_gram35_run : box10541_12_gram34_left.bind (run row10541Orientation.signs 10 0x4310867361738143a04380439341403143104210) = box10541_12_gram35_run0 :=
  box10541_12_gram35_run0_eq

private def box10541_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram35_run0 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box10541_12_gram35_left : Option (Grid 12) := box10541_12_gram35_leftRows.map Grid.ofRows
private theorem box10541_12_gram35_left_eq : splitChild? row10541Orientation.signs box10541_12_gram35_run0 0 0 4 6 (-163089952817595) false = box10541_12_gram35_left := by decide +kernel

private def box10541_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram35_run0 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box10541_12_gram35_right : Option (Grid 12) := box10541_12_gram35_rightRows.map Grid.ofRows
private theorem box10541_12_gram35_right_eq : splitChild? row10541Orientation.signs box10541_12_gram35_run0 0 0 4 6 (-163089952817595) true = box10541_12_gram35_right := by decide +kernel

private def box10541_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram35_left.bind (run row10541Orientation.signs 32 0x629392639243936292713240213072a89384976482314231324074308230213098a4a96442a3a6737263706360434231324060a88694a394938442a3a04198a493a4a394a194a964a694))).map Grid.toRows)
private def box10541_12_gram36_run0 : Option (Grid 12) := box10541_12_gram36_run0Rows.map Grid.ofRows
private theorem box10541_12_gram36_run0_eq : (box10541_12_gram35_left.bind (run row10541Orientation.signs 32 0x629392639243936292713240213072a89384976482314231324074308230213098a4a96442a3a6737263706360434231324060a88694a394938442a3a04198a493a4a394a194a964a694)) = box10541_12_gram36_run0 := by decide +kernel

private def box10541_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram36_run0.bind (run row10541Orientation.signs 5 0x62939263924393629271))).map Grid.toRows)
private def box10541_12_gram36_run32 : Option (Grid 12) := box10541_12_gram36_run32Rows.map Grid.ofRows
private theorem box10541_12_gram36_run32_eq : (box10541_12_gram36_run0.bind (run row10541Orientation.signs 5 0x62939263924393629271)) = box10541_12_gram36_run32 := by decide +kernel

private theorem box10541_12_gram36_run : box10541_12_gram35_left.bind (run row10541Orientation.signs 37 0x629392639243936292713240213072a89384976482314231324074308230213098a4a96442a3a6737263706360434231324060a88694a394938442a3a04198a493a4a394a194a964a694) = box10541_12_gram36_run32 :=
  run_from_eq row10541Orientation.signs 32 5 0x629392639243936292713240213072a89384976482314231324074308230213098a4a96442a3a6737263706360434231324060a88694a394938442a3a04198a493a4a394a194a964a694 box10541_12_gram36_run0_eq (box10541_12_gram36_run32_eq)

def box10541_12_gram36 : Tree 12 := .close 37 0x629392639243936292713240213072a89384976482314231324074308230213098a4a96442a3a6737263706360434231324060a88694a394938442a3a04198a493a4a394a194a964a694
private theorem box10541_12_gram36_checked : box10541_12_gram36.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram36_run (by decide +kernel)

private def box10541_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram35_right.bind (run row10541Orientation.signs 5 0x81636143614086946043))).map Grid.toRows)
private def box10541_12_gram37_run0 : Option (Grid 12) := box10541_12_gram37_run0Rows.map Grid.ofRows
private theorem box10541_12_gram37_run0_eq : (box10541_12_gram35_right.bind (run row10541Orientation.signs 5 0x81636143614086946043)) = box10541_12_gram37_run0 := by decide +kernel

private theorem box10541_12_gram37_run : box10541_12_gram35_right.bind (run row10541Orientation.signs 5 0x81636143614086946043) = box10541_12_gram37_run0 :=
  box10541_12_gram37_run0_eq

def box10541_12_gram37 : Tree 12 := .close 5 0x81636143614086946043
private theorem box10541_12_gram37_checked : box10541_12_gram37.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram37_run (by decide +kernel)

def box10541_12_gram35 : Tree 12 := .split 10 0x4310867361738143a04380439341403143104210 4 6 (-163089952817595) box10541_12_gram36 box10541_12_gram37
private theorem box10541_12_gram35_checked : box10541_12_gram35.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram35_run box10541_12_gram35_left_eq box10541_12_gram35_right_eq box10541_12_gram36_checked box10541_12_gram37_checked

private def box10541_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram34_right.bind (run row10541Orientation.signs 15 0x8143a0438043904140317430431042109384708380434031431040314310))).map Grid.toRows)
private def box10541_12_gram38_run0 : Option (Grid 12) := box10541_12_gram38_run0Rows.map Grid.ofRows
private theorem box10541_12_gram38_run0_eq : (box10541_12_gram34_right.bind (run row10541Orientation.signs 15 0x8143a0438043904140317430431042109384708380434031431040314310)) = box10541_12_gram38_run0 := by decide +kernel

private theorem box10541_12_gram38_run : box10541_12_gram34_right.bind (run row10541Orientation.signs 15 0x8143a0438043904140317430431042109384708380434031431040314310) = box10541_12_gram38_run0 :=
  box10541_12_gram38_run0_eq

private def box10541_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram38_run0 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box10541_12_gram38_left : Option (Grid 12) := box10541_12_gram38_leftRows.map Grid.ofRows
private theorem box10541_12_gram38_left_eq : splitChild? row10541Orientation.signs box10541_12_gram38_run0 0 0 4 6 (-163089952817595) false = box10541_12_gram38_left := by decide +kernel

private def box10541_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram38_run0 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box10541_12_gram38_right : Option (Grid 12) := box10541_12_gram38_rightRows.map Grid.ofRows
private theorem box10541_12_gram38_right_eq : splitChild? row10541Orientation.signs box10541_12_gram38_run0 0 0 4 6 (-163089952817595) true = box10541_12_gram38_right := by decide +kernel

private def box10541_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram38_left.bind (run row10541Orientation.signs 32 0x9432923142319321934021304296329693849184908492439362906260329271423198a03240213042969764726374a29062a0426032927142313240213042969764726374a292314231324074302130708342313240213087a342a3a94342313240a394938442a398a493a4a394a964a643))).map Grid.toRows)
private def box10541_12_gram39_run0 : Option (Grid 12) := box10541_12_gram39_run0Rows.map Grid.ofRows
private theorem box10541_12_gram39_run0_eq : (box10541_12_gram38_left.bind (run row10541Orientation.signs 32 0x9432923142319321934021304296329693849184908492439362906260329271423198a03240213042969764726374a29062a0426032927142313240213042969764726374a292314231324074302130708342313240213087a342a3a94342313240a394938442a398a493a4a394a964a643)) = box10541_12_gram39_run0 := by decide +kernel

private def box10541_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram39_run0.bind (run row10541Orientation.signs 25 0x9432923142319321934021304296329693849184908492439362906260329271423198a03240213042969764726374a29062))).map Grid.toRows)
private def box10541_12_gram39_run32 : Option (Grid 12) := box10541_12_gram39_run32Rows.map Grid.ofRows
private theorem box10541_12_gram39_run32_eq : (box10541_12_gram39_run0.bind (run row10541Orientation.signs 25 0x9432923142319321934021304296329693849184908492439362906260329271423198a03240213042969764726374a29062)) = box10541_12_gram39_run32 := by decide +kernel

private theorem box10541_12_gram39_run : box10541_12_gram38_left.bind (run row10541Orientation.signs 57 0x9432923142319321934021304296329693849184908492439362906260329271423198a03240213042969764726374a29062a0426032927142313240213042969764726374a292314231324074302130708342313240213087a342a3a94342313240a394938442a398a493a4a394a964a643) = box10541_12_gram39_run32 :=
  run_from_eq row10541Orientation.signs 32 25 0x9432923142319321934021304296329693849184908492439362906260329271423198a03240213042969764726374a29062a0426032927142313240213042969764726374a292314231324074302130708342313240213087a342a3a94342313240a394938442a398a493a4a394a964a643 box10541_12_gram39_run0_eq (box10541_12_gram39_run32_eq)

def box10541_12_gram39 : Tree 12 := .close 57 0x9432923142319321934021304296329693849184908492439362906260329271423198a03240213042969764726374a29062a0426032927142313240213042969764726374a292314231324074302130708342313240213087a342a3a94342313240a394938442a398a493a4a394a964a643
private theorem box10541_12_gram39_checked : box10541_12_gram39.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram39_run (by decide +kernel)

private def box10541_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram38_right.bind (run row10541Orientation.signs 4 0x8694938498719764))).map Grid.toRows)
private def box10541_12_gram40_run0 : Option (Grid 12) := box10541_12_gram40_run0Rows.map Grid.ofRows
private theorem box10541_12_gram40_run0_eq : (box10541_12_gram38_right.bind (run row10541Orientation.signs 4 0x8694938498719764)) = box10541_12_gram40_run0 := by decide +kernel

private theorem box10541_12_gram40_run : box10541_12_gram38_right.bind (run row10541Orientation.signs 4 0x8694938498719764) = box10541_12_gram40_run0 :=
  box10541_12_gram40_run0_eq

private def box10541_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram40_run0 0 0 3 6 (94839057151026) false).map Grid.toRows)
private def box10541_12_gram40_left : Option (Grid 12) := box10541_12_gram40_leftRows.map Grid.ofRows
private theorem box10541_12_gram40_left_eq : splitChild? row10541Orientation.signs box10541_12_gram40_run0 0 0 3 6 (94839057151026) false = box10541_12_gram40_left := by decide +kernel

private def box10541_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram40_run0 0 0 3 6 (94839057151026) true).map Grid.toRows)
private def box10541_12_gram40_right : Option (Grid 12) := box10541_12_gram40_rightRows.map Grid.ofRows
private theorem box10541_12_gram40_right_eq : splitChild? row10541Orientation.signs box10541_12_gram40_run0 0 0 3 6 (94839057151026) true = box10541_12_gram40_right := by decide +kernel

private def box10541_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram40_left.bind (run row10541Orientation.signs 17 0x81646493619391638643614393629271976186317260326061406430613070636043))).map Grid.toRows)
private def box10541_12_gram41_run0 : Option (Grid 12) := box10541_12_gram41_run0Rows.map Grid.ofRows
private theorem box10541_12_gram41_run0_eq : (box10541_12_gram40_left.bind (run row10541Orientation.signs 17 0x81646493619391638643614393629271976186317260326061406430613070636043)) = box10541_12_gram41_run0 := by decide +kernel

private theorem box10541_12_gram41_run : box10541_12_gram40_left.bind (run row10541Orientation.signs 17 0x81646493619391638643614393629271976186317260326061406430613070636043) = box10541_12_gram41_run0 :=
  box10541_12_gram41_run0_eq

def box10541_12_gram41 : Tree 12 := .close 17 0x81646493619391638643614393629271976186317260326061406430613070636043
private theorem box10541_12_gram41_checked : box10541_12_gram41.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram41_run (by decide +kernel)

private def box10541_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram40_right.bind (run row10541Orientation.signs 9 0x908490629871927197616130604360737263))).map Grid.toRows)
private def box10541_12_gram42_run0 : Option (Grid 12) := box10541_12_gram42_run0Rows.map Grid.ofRows
private theorem box10541_12_gram42_run0_eq : (box10541_12_gram40_right.bind (run row10541Orientation.signs 9 0x908490629871927197616130604360737263)) = box10541_12_gram42_run0 := by decide +kernel

private theorem box10541_12_gram42_run : box10541_12_gram40_right.bind (run row10541Orientation.signs 9 0x908490629871927197616130604360737263) = box10541_12_gram42_run0 :=
  box10541_12_gram42_run0_eq

def box10541_12_gram42 : Tree 12 := .close 9 0x908490629871927197616130604360737263
private theorem box10541_12_gram42_checked : box10541_12_gram42.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram42_run (by decide +kernel)

def box10541_12_gram40 : Tree 12 := .split 4 0x8694938498719764 3 6 (94839057151026) box10541_12_gram41 box10541_12_gram42
private theorem box10541_12_gram40_checked : box10541_12_gram40.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram40_run box10541_12_gram40_left_eq box10541_12_gram40_right_eq box10541_12_gram41_checked box10541_12_gram42_checked

def box10541_12_gram38 : Tree 12 := .split 15 0x8143a0438043904140317430431042109384708380434031431040314310 4 6 (-163089952817595) box10541_12_gram39 box10541_12_gram40
private theorem box10541_12_gram38_checked : box10541_12_gram38.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram38_run box10541_12_gram38_left_eq box10541_12_gram38_right_eq box10541_12_gram39_checked box10541_12_gram40_checked

def box10541_12_gram34 : Tree 12 := .split 5 0x40314310403143104031 3 6 (72088758595503) box10541_12_gram35 box10541_12_gram38
private theorem box10541_12_gram34_checked : box10541_12_gram34.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram34_run box10541_12_gram34_left_eq box10541_12_gram34_right_eq box10541_12_gram35_checked box10541_12_gram38_checked

def box10541_12_gram2 : Tree 12 := .split 0 0x0 3 4 (98204828934548) box10541_12_gram3 box10541_12_gram34
private theorem box10541_12_gram2_checked : box10541_12_gram2.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram2_run box10541_12_gram2_left_eq box10541_12_gram2_right_eq box10541_12_gram3_checked box10541_12_gram34_checked

private def box10541_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram1_right.bind (run row10541Orientation.signs 6 0x431040314310403143804310))).map Grid.toRows)
private def box10541_12_gram43_run0 : Option (Grid 12) := box10541_12_gram43_run0Rows.map Grid.ofRows
private theorem box10541_12_gram43_run0_eq : (box10541_12_gram1_right.bind (run row10541Orientation.signs 6 0x431040314310403143804310)) = box10541_12_gram43_run0 := by decide +kernel

private theorem box10541_12_gram43_run : box10541_12_gram1_right.bind (run row10541Orientation.signs 6 0x431040314310403143804310) = box10541_12_gram43_run0 :=
  box10541_12_gram43_run0_eq

private def box10541_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram43_run0 0 0 3 4 (98204828934548) false).map Grid.toRows)
private def box10541_12_gram43_left : Option (Grid 12) := box10541_12_gram43_leftRows.map Grid.ofRows
private theorem box10541_12_gram43_left_eq : splitChild? row10541Orientation.signs box10541_12_gram43_run0 0 0 3 4 (98204828934548) false = box10541_12_gram43_left := by decide +kernel

private def box10541_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram43_run0 0 0 3 4 (98204828934548) true).map Grid.toRows)
private def box10541_12_gram43_right : Option (Grid 12) := box10541_12_gram43_rightRows.map Grid.ofRows
private theorem box10541_12_gram43_right_eq : splitChild? row10541Orientation.signs box10541_12_gram43_run0 0 0 3 4 (98204828934548) true = box10541_12_gram43_right := by decide +kernel

private def box10541_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram43_left.bind (run row10541Orientation.signs 11 0x42108143604340314380403143804031438093414031))).map Grid.toRows)
private def box10541_12_gram44_run0 : Option (Grid 12) := box10541_12_gram44_run0Rows.map Grid.ofRows
private theorem box10541_12_gram44_run0_eq : (box10541_12_gram43_left.bind (run row10541Orientation.signs 11 0x42108143604340314380403143804031438093414031)) = box10541_12_gram44_run0 := by decide +kernel

private theorem box10541_12_gram44_run : box10541_12_gram43_left.bind (run row10541Orientation.signs 11 0x42108143604340314380403143804031438093414031) = box10541_12_gram44_run0 :=
  box10541_12_gram44_run0_eq

private def box10541_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram44_run0 0 0 3 6 (72088758595503) false).map Grid.toRows)
private def box10541_12_gram44_left : Option (Grid 12) := box10541_12_gram44_leftRows.map Grid.ofRows
private theorem box10541_12_gram44_left_eq : splitChild? row10541Orientation.signs box10541_12_gram44_run0 0 0 3 6 (72088758595503) false = box10541_12_gram44_left := by decide +kernel

private def box10541_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram44_run0 0 0 3 6 (72088758595503) true).map Grid.toRows)
private def box10541_12_gram44_right : Option (Grid 12) := box10541_12_gram44_rightRows.map Grid.ofRows
private theorem box10541_12_gram44_right_eq : splitChild? row10541Orientation.signs box10541_12_gram44_run0 0 0 3 6 (72088758595503) true = box10541_12_gram44_right := by decide +kernel

private def box10541_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram44_left.bind (run row10541Orientation.signs 22 0x4320408342634320426332406430421042767263603232402130427672633240743042767463726370636043))).map Grid.toRows)
private def box10541_12_gram45_run0 : Option (Grid 12) := box10541_12_gram45_run0Rows.map Grid.ofRows
private theorem box10541_12_gram45_run0_eq : (box10541_12_gram44_left.bind (run row10541Orientation.signs 22 0x4320408342634320426332406430421042767263603232402130427672633240743042767463726370636043)) = box10541_12_gram45_run0 := by decide +kernel

private theorem box10541_12_gram45_run : box10541_12_gram44_left.bind (run row10541Orientation.signs 22 0x4320408342634320426332406430421042767263603232402130427672633240743042767463726370636043) = box10541_12_gram45_run0 :=
  box10541_12_gram45_run0_eq

def box10541_12_gram45 : Tree 12 := .close 22 0x4320408342634320426332406430421042767263603232402130427672633240743042767463726370636043
private theorem box10541_12_gram45_checked : box10541_12_gram45.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram45_run (by decide +kernel)

private def box10541_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram44_right.bind (run row10541Orientation.signs 28 0x1093916393629062927197617261326163406130213032106184608421638631618486312130869461843260643061308694867360436430))).map Grid.toRows)
private def box10541_12_gram46_run0 : Option (Grid 12) := box10541_12_gram46_run0Rows.map Grid.ofRows
private theorem box10541_12_gram46_run0_eq : (box10541_12_gram44_right.bind (run row10541Orientation.signs 28 0x1093916393629062927197617261326163406130213032106184608421638631618486312130869461843260643061308694867360436430)) = box10541_12_gram46_run0 := by decide +kernel

private theorem box10541_12_gram46_run : box10541_12_gram44_right.bind (run row10541Orientation.signs 28 0x1093916393629062927197617261326163406130213032106184608421638631618486312130869461843260643061308694867360436430) = box10541_12_gram46_run0 :=
  box10541_12_gram46_run0_eq

def box10541_12_gram46 : Tree 12 := .close 28 0x1093916393629062927197617261326163406130213032106184608421638631618486312130869461843260643061308694867360436430
private theorem box10541_12_gram46_checked : box10541_12_gram46.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram46_run (by decide +kernel)

def box10541_12_gram44 : Tree 12 := .split 11 0x42108143604340314380403143804031438093414031 3 6 (72088758595503) box10541_12_gram45 box10541_12_gram46
private theorem box10541_12_gram44_checked : box10541_12_gram44.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram44_run box10541_12_gram44_left_eq box10541_12_gram44_right_eq box10541_12_gram45_checked box10541_12_gram46_checked

private def box10541_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram43_right.bind (run row10541Orientation.signs 11 0x64316173614364316340614043106043403143104031))).map Grid.toRows)
private def box10541_12_gram47_run0 : Option (Grid 12) := box10541_12_gram47_run0Rows.map Grid.ofRows
private theorem box10541_12_gram47_run0_eq : (box10541_12_gram43_right.bind (run row10541Orientation.signs 11 0x64316173614364316340614043106043403143104031)) = box10541_12_gram47_run0 := by decide +kernel

private theorem box10541_12_gram47_run : box10541_12_gram43_right.bind (run row10541Orientation.signs 11 0x64316173614364316340614043106043403143104031) = box10541_12_gram47_run0 :=
  box10541_12_gram47_run0_eq

def box10541_12_gram47 : Tree 12 := .close 11 0x64316173614364316340614043106043403143104031
private theorem box10541_12_gram47_checked : box10541_12_gram47.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram47_run (by decide +kernel)

def box10541_12_gram43 : Tree 12 := .split 6 0x431040314310403143804310 3 4 (98204828934548) box10541_12_gram44 box10541_12_gram47
private theorem box10541_12_gram43_checked : box10541_12_gram43.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram43_run box10541_12_gram43_left_eq box10541_12_gram43_right_eq box10541_12_gram44_checked box10541_12_gram47_checked

def box10541_12_gram1 : Tree 12 := .split 17 0x40314380431040314380431040314380403143804310403143804310617340314380 4 6 (-117589355706549) box10541_12_gram2 box10541_12_gram43
theorem box10541_12_gram1_checked : box10541_12_gram1.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram1_run box10541_12_gram1_left_eq box10541_12_gram1_right_eq box10541_12_gram2_checked box10541_12_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
