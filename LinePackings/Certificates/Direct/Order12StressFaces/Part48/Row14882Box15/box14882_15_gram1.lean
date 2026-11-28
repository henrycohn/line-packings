module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Box15.Bounds

/-! # Gram checks for row 14882 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14882_15_gram1_run : box14882_15_gram0_left.bind (run row14882Orientation.signs 0 0x0) = box14882_15_gram0_left :=
  run_from_zero row14882Orientation.signs 0 box14882_15_gram0_left

private def box14882_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram0_left 0 0 2 3 (93259581761167) false).map Grid.toRows)
private def box14882_15_gram1_left : Option (Grid 12) := box14882_15_gram1_leftRows.map Grid.ofRows
private theorem box14882_15_gram1_left_eq : splitChild? row14882Orientation.signs box14882_15_gram0_left 0 0 2 3 (93259581761167) false = box14882_15_gram1_left := by decide +kernel

private def box14882_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram0_left 0 0 2 3 (93259581761167) true).map Grid.toRows)
private def box14882_15_gram1_right : Option (Grid 12) := box14882_15_gram1_rightRows.map Grid.ofRows
private theorem box14882_15_gram1_right_eq : splitChild? row14882Orientation.signs box14882_15_gram0_left 0 0 2 3 (93259581761167) true = box14882_15_gram1_right := by decide +kernel

private def box14882_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram1_left.bind (run row14882Orientation.signs 2 0x61202130))).map Grid.toRows)
private def box14882_15_gram2_run0 : Option (Grid 12) := box14882_15_gram2_run0Rows.map Grid.ofRows
private theorem box14882_15_gram2_run0_eq : (box14882_15_gram1_left.bind (run row14882Orientation.signs 2 0x61202130)) = box14882_15_gram2_run0 := by decide +kernel

private theorem box14882_15_gram2_run : box14882_15_gram1_left.bind (run row14882Orientation.signs 2 0x61202130) = box14882_15_gram2_run0 :=
  box14882_15_gram2_run0_eq

private def box14882_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram2_run0 0 0 2 7 (72610256770087) false).map Grid.toRows)
private def box14882_15_gram2_left : Option (Grid 12) := box14882_15_gram2_leftRows.map Grid.ofRows
private theorem box14882_15_gram2_left_eq : splitChild? row14882Orientation.signs box14882_15_gram2_run0 0 0 2 7 (72610256770087) false = box14882_15_gram2_left := by decide +kernel

private def box14882_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram2_run0 0 0 2 7 (72610256770087) true).map Grid.toRows)
private def box14882_15_gram2_right : Option (Grid 12) := box14882_15_gram2_rightRows.map Grid.ofRows
private theorem box14882_15_gram2_right_eq : splitChild? row14882Orientation.signs box14882_15_gram2_run0 0 0 2 7 (72610256770087) true = box14882_15_gram2_right := by decide +kernel

private def box14882_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram2_left.bind (run row14882Orientation.signs 1 0x6582))).map Grid.toRows)
private def box14882_15_gram3_run0 : Option (Grid 12) := box14882_15_gram3_run0Rows.map Grid.ofRows
private theorem box14882_15_gram3_run0_eq : (box14882_15_gram2_left.bind (run row14882Orientation.signs 1 0x6582)) = box14882_15_gram3_run0 := by decide +kernel

private theorem box14882_15_gram3_run : box14882_15_gram2_left.bind (run row14882Orientation.signs 1 0x6582) = box14882_15_gram3_run0 :=
  box14882_15_gram3_run0_eq

private def box14882_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram3_run0 0 0 2 3 (61567976857384) false).map Grid.toRows)
private def box14882_15_gram3_left : Option (Grid 12) := box14882_15_gram3_leftRows.map Grid.ofRows
private theorem box14882_15_gram3_left_eq : splitChild? row14882Orientation.signs box14882_15_gram3_run0 0 0 2 3 (61567976857384) false = box14882_15_gram3_left := by decide +kernel

private def box14882_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram3_run0 0 0 2 3 (61567976857384) true).map Grid.toRows)
private def box14882_15_gram3_right : Option (Grid 12) := box14882_15_gram3_rightRows.map Grid.ofRows
private theorem box14882_15_gram3_right_eq : splitChild? row14882Orientation.signs box14882_15_gram3_run0 0 0 2 3 (61567976857384) true = box14882_15_gram3_right := by decide +kernel

private def box14882_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram3_left.bind (run row14882Orientation.signs 1 0x8273))).map Grid.toRows)
private def box14882_15_gram4_run0 : Option (Grid 12) := box14882_15_gram4_run0Rows.map Grid.ofRows
private theorem box14882_15_gram4_run0_eq : (box14882_15_gram3_left.bind (run row14882Orientation.signs 1 0x8273)) = box14882_15_gram4_run0 := by decide +kernel

private theorem box14882_15_gram4_run : box14882_15_gram3_left.bind (run row14882Orientation.signs 1 0x8273) = box14882_15_gram4_run0 :=
  box14882_15_gram4_run0_eq

private def box14882_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram4_run0 0 0 2 7 (51243314361844) false).map Grid.toRows)
private def box14882_15_gram4_left : Option (Grid 12) := box14882_15_gram4_leftRows.map Grid.ofRows
private theorem box14882_15_gram4_left_eq : splitChild? row14882Orientation.signs box14882_15_gram4_run0 0 0 2 7 (51243314361844) false = box14882_15_gram4_left := by decide +kernel

private def box14882_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram4_run0 0 0 2 7 (51243314361844) true).map Grid.toRows)
private def box14882_15_gram4_right : Option (Grid 12) := box14882_15_gram4_rightRows.map Grid.ofRows
private theorem box14882_15_gram4_right_eq : splitChild? row14882Orientation.signs box14882_15_gram4_run0 0 0 2 7 (51243314361844) true = box14882_15_gram4_right := by decide +kernel

private def box14882_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram4_left.bind (run row14882Orientation.signs 10 0x826565828265b253658282656582865282736072))).map Grid.toRows)
private def box14882_15_gram5_run0 : Option (Grid 12) := box14882_15_gram5_run0Rows.map Grid.ofRows
private theorem box14882_15_gram5_run0_eq : (box14882_15_gram4_left.bind (run row14882Orientation.signs 10 0x826565828265b253658282656582865282736072)) = box14882_15_gram5_run0 := by decide +kernel

private theorem box14882_15_gram5_run : box14882_15_gram4_left.bind (run row14882Orientation.signs 10 0x826565828265b253658282656582865282736072) = box14882_15_gram5_run0 :=
  box14882_15_gram5_run0_eq

private def box14882_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram5_run0 0 0 2 3 (45722174405493) false).map Grid.toRows)
private def box14882_15_gram5_left : Option (Grid 12) := box14882_15_gram5_leftRows.map Grid.ofRows
private theorem box14882_15_gram5_left_eq : splitChild? row14882Orientation.signs box14882_15_gram5_run0 0 0 2 3 (45722174405493) false = box14882_15_gram5_left := by decide +kernel

private def box14882_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram5_run0 0 0 2 3 (45722174405493) true).map Grid.toRows)
private def box14882_15_gram5_right : Option (Grid 12) := box14882_15_gram5_rightRows.map Grid.ofRows
private theorem box14882_15_gram5_right_eq : splitChild? row14882Orientation.signs box14882_15_gram5_run0 0 0 2 3 (45722174405493) true = box14882_15_gram5_right := by decide +kernel

private def box14882_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram5_left.bind (run row14882Orientation.signs 27 0x81a6a896a1b481939673ba926382b9729672637291728652b132618021307298b3879287b28592837283927382738073b872b8327032))).map Grid.toRows)
private def box14882_15_gram6_run0 : Option (Grid 12) := box14882_15_gram6_run0Rows.map Grid.ofRows
private theorem box14882_15_gram6_run0_eq : (box14882_15_gram5_left.bind (run row14882Orientation.signs 27 0x81a6a896a1b481939673ba926382b9729672637291728652b132618021307298b3879287b28592837283927382738073b872b8327032)) = box14882_15_gram6_run0 := by decide +kernel

private theorem box14882_15_gram6_run : box14882_15_gram5_left.bind (run row14882Orientation.signs 27 0x81a6a896a1b481939673ba926382b9729672637291728652b132618021307298b3879287b28592837283927382738073b872b8327032) = box14882_15_gram6_run0 :=
  box14882_15_gram6_run0_eq

def box14882_15_gram6 : Tree 12 := .close 27 0x81a6a896a1b481939673ba926382b9729672637291728652b132618021307298b3879287b28592837283927382738073b872b8327032
private theorem box14882_15_gram6_checked : box14882_15_gram6.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box14882_15_gram6_run (by decide +kernel)

private def box14882_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram5_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_15_gram7_run0 : Option (Grid 12) := box14882_15_gram7_run0Rows.map Grid.ofRows
private theorem box14882_15_gram7_run0_eq : (box14882_15_gram5_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_15_gram7_run0 := by decide +kernel

private theorem box14882_15_gram7_run : box14882_15_gram5_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_15_gram7_run0 :=
  box14882_15_gram7_run0_eq

def box14882_15_gram7 : Tree 12 := .close 1 0x7230
private theorem box14882_15_gram7_checked : box14882_15_gram7.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box14882_15_gram7_run (by decide +kernel)

def box14882_15_gram5 : Tree 12 := .split 10 0x826565828265b253658282656582865282736072 2 3 (45722174405493) box14882_15_gram6 box14882_15_gram7
private theorem box14882_15_gram5_checked : box14882_15_gram5.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box14882_15_gram5_run box14882_15_gram5_left_eq box14882_15_gram5_right_eq box14882_15_gram6_checked box14882_15_gram7_checked

private def box14882_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram4_right.bind (run row14882Orientation.signs 5 0xb897b9729273b8727032))).map Grid.toRows)
private def box14882_15_gram8_run0 : Option (Grid 12) := box14882_15_gram8_run0Rows.map Grid.ofRows
private theorem box14882_15_gram8_run0_eq : (box14882_15_gram4_right.bind (run row14882Orientation.signs 5 0xb897b9729273b8727032)) = box14882_15_gram8_run0 := by decide +kernel

private theorem box14882_15_gram8_run : box14882_15_gram4_right.bind (run row14882Orientation.signs 5 0xb897b9729273b8727032) = box14882_15_gram8_run0 :=
  box14882_15_gram8_run0_eq

private def box14882_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram8_run0 0 0 2 3 (45722174405493) false).map Grid.toRows)
private def box14882_15_gram8_left : Option (Grid 12) := box14882_15_gram8_leftRows.map Grid.ofRows
private theorem box14882_15_gram8_left_eq : splitChild? row14882Orientation.signs box14882_15_gram8_run0 0 0 2 3 (45722174405493) false = box14882_15_gram8_left := by decide +kernel

private def box14882_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram8_run0 0 0 2 3 (45722174405493) true).map Grid.toRows)
private def box14882_15_gram8_right : Option (Grid 12) := box14882_15_gram8_rightRows.map Grid.ofRows
private theorem box14882_15_gram8_right_eq : splitChild? row14882Orientation.signs box14882_15_gram8_run0 0 0 2 3 (45722174405493) true = box14882_15_gram8_right := by decide +kernel

private def box14882_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram8_left.bind (run row14882Orientation.signs 14 0xb285b8978265b972b6326532b285b897b97286529273827363722130))).map Grid.toRows)
private def box14882_15_gram9_run0 : Option (Grid 12) := box14882_15_gram9_run0Rows.map Grid.ofRows
private theorem box14882_15_gram9_run0_eq : (box14882_15_gram8_left.bind (run row14882Orientation.signs 14 0xb285b8978265b972b6326532b285b897b97286529273827363722130)) = box14882_15_gram9_run0 := by decide +kernel

private theorem box14882_15_gram9_run : box14882_15_gram8_left.bind (run row14882Orientation.signs 14 0xb285b8978265b972b6326532b285b897b97286529273827363722130) = box14882_15_gram9_run0 :=
  box14882_15_gram9_run0_eq

private def box14882_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram9_run0 0 0 2 7 (61926785565965) false).map Grid.toRows)
private def box14882_15_gram9_left : Option (Grid 12) := box14882_15_gram9_leftRows.map Grid.ofRows
private theorem box14882_15_gram9_left_eq : splitChild? row14882Orientation.signs box14882_15_gram9_run0 0 0 2 7 (61926785565965) false = box14882_15_gram9_left := by decide +kernel

private def box14882_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram9_run0 0 0 2 7 (61926785565965) true).map Grid.toRows)
private def box14882_15_gram9_right : Option (Grid 12) := box14882_15_gram9_rightRows.map Grid.ofRows
private theorem box14882_15_gram9_right_eq : splitChild? row14882Orientation.signs box14882_15_gram9_run0 0 0 2 7 (61926785565965) true = box14882_15_gram9_right := by decide +kernel

private def box14882_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram9_left.bind (run row14882Orientation.signs 30 0x81a6a896a1b4ba92b9729672b132618086b7b897b3879287a296b28582656582b972b872b67296728652b897b285927382738073b972b87260727032))).map Grid.toRows)
private def box14882_15_gram10_run0 : Option (Grid 12) := box14882_15_gram10_run0Rows.map Grid.ofRows
private theorem box14882_15_gram10_run0_eq : (box14882_15_gram9_left.bind (run row14882Orientation.signs 30 0x81a6a896a1b4ba92b9729672b132618086b7b897b3879287a296b28582656582b972b872b67296728652b897b285927382738073b972b87260727032)) = box14882_15_gram10_run0 := by decide +kernel

private theorem box14882_15_gram10_run : box14882_15_gram9_left.bind (run row14882Orientation.signs 30 0x81a6a896a1b4ba92b9729672b132618086b7b897b3879287a296b28582656582b972b872b67296728652b897b285927382738073b972b87260727032) = box14882_15_gram10_run0 :=
  box14882_15_gram10_run0_eq

def box14882_15_gram10 : Tree 12 := .close 30 0x81a6a896a1b4ba92b9729672b132618086b7b897b3879287a296b28582656582b972b872b67296728652b897b285927382738073b972b87260727032
private theorem box14882_15_gram10_checked : box14882_15_gram10.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box14882_15_gram10_run (by decide +kernel)

private def box14882_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram9_right.bind (run row14882Orientation.signs 32 0x81a6a1b4a893ba92a362b132a261a23186a961a8a39886b7b897b285a1b4ba92a892b972b672b372a172a762b132a281a861a890a180b897b2858265a1b4ba92b972b372a0626532b132a281a081b8975386b2858265a1b4ba92b972b372a0626532b132b897a896a2965386b285b972967265326132b897968392738073b972b37263726172607271327032))).map Grid.toRows)
private def box14882_15_gram11_run0 : Option (Grid 12) := box14882_15_gram11_run0Rows.map Grid.ofRows
private theorem box14882_15_gram11_run0_eq : (box14882_15_gram9_right.bind (run row14882Orientation.signs 32 0x81a6a1b4a893ba92a362b132a261a23186a961a8a39886b7b897b285a1b4ba92a892b972b672b372a172a762b132a281a861a890a180b897b2858265a1b4ba92b972b372a0626532b132a281a081b8975386b2858265a1b4ba92b972b372a0626532b132b897a896a2965386b285b972967265326132b897968392738073b972b37263726172607271327032)) = box14882_15_gram11_run0 := by decide +kernel

private def box14882_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram11_run0.bind (run row14882Orientation.signs 32 0x81a6a1b4a893ba92a362b132a261a23186a961a8a39886b7b897b285a1b4ba92a892b972b672b372a172a762b132a281a861a890a180b897b2858265a1b4ba92b972b372a0626532b132a281))).map Grid.toRows)
private def box14882_15_gram11_run32 : Option (Grid 12) := box14882_15_gram11_run32Rows.map Grid.ofRows
private theorem box14882_15_gram11_run32_eq : (box14882_15_gram11_run0.bind (run row14882Orientation.signs 32 0x81a6a1b4a893ba92a362b132a261a23186a961a8a39886b7b897b285a1b4ba92a892b972b672b372a172a762b132a281a861a890a180b897b2858265a1b4ba92b972b372a0626532b132a281)) = box14882_15_gram11_run32 := by decide +kernel

private def box14882_15_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram11_run32.bind (run row14882Orientation.signs 6 0x81a6a1b4a893ba92a362b132))).map Grid.toRows)
private def box14882_15_gram11_run64 : Option (Grid 12) := box14882_15_gram11_run64Rows.map Grid.ofRows
private theorem box14882_15_gram11_run64_eq : (box14882_15_gram11_run32.bind (run row14882Orientation.signs 6 0x81a6a1b4a893ba92a362b132)) = box14882_15_gram11_run64 := by decide +kernel

private theorem box14882_15_gram11_run : box14882_15_gram9_right.bind (run row14882Orientation.signs 70 0x81a6a1b4a893ba92a362b132a261a23186a961a8a39886b7b897b285a1b4ba92a892b972b672b372a172a762b132a281a861a890a180b897b2858265a1b4ba92b972b372a0626532b132a281a081b8975386b2858265a1b4ba92b972b372a0626532b132b897a896a2965386b285b972967265326132b897968392738073b972b37263726172607271327032) = box14882_15_gram11_run64 :=
  run_from_eq row14882Orientation.signs 32 38 0x81a6a1b4a893ba92a362b132a261a23186a961a8a39886b7b897b285a1b4ba92a892b972b672b372a172a762b132a281a861a890a180b897b2858265a1b4ba92b972b372a0626532b132a281a081b8975386b2858265a1b4ba92b972b372a0626532b132b897a896a2965386b285b972967265326132b897968392738073b972b37263726172607271327032 box14882_15_gram11_run0_eq (run_from_eq row14882Orientation.signs 32 6 0x81a6a1b4a893ba92a362b132a261a23186a961a8a39886b7b897b285a1b4ba92a892b972b672b372a172a762b132a281a861a890a180b897b2858265a1b4ba92b972b372a0626532b132a281 box14882_15_gram11_run32_eq (box14882_15_gram11_run64_eq))

def box14882_15_gram11 : Tree 12 := .close 70 0x81a6a1b4a893ba92a362b132a261a23186a961a8a39886b7b897b285a1b4ba92a892b972b672b372a172a762b132a281a861a890a180b897b2858265a1b4ba92b972b372a0626532b132a281a081b8975386b2858265a1b4ba92b972b372a0626532b132b897a896a2965386b285b972967265326132b897968392738073b972b37263726172607271327032
private theorem box14882_15_gram11_checked : box14882_15_gram11.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box14882_15_gram11_run (by decide +kernel)

def box14882_15_gram9 : Tree 12 := .split 14 0xb285b8978265b972b6326532b285b897b97286529273827363722130 2 7 (61926785565965) box14882_15_gram10 box14882_15_gram11
private theorem box14882_15_gram9_checked : box14882_15_gram9.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box14882_15_gram9_run box14882_15_gram9_left_eq box14882_15_gram9_right_eq box14882_15_gram10_checked box14882_15_gram11_checked

private def box14882_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram8_right.bind (run row14882Orientation.signs 32 0xb1a4ba92b972a172a762a261a23161a9b187a296b285a1b4ba92b9729672a362a162b897b187a296b2859273b97296726372617292718271618072309130b897a286b28592738273817321739073b97271327032603272302130))).map Grid.toRows)
private def box14882_15_gram12_run0 : Option (Grid 12) := box14882_15_gram12_run0Rows.map Grid.ofRows
private theorem box14882_15_gram12_run0_eq : (box14882_15_gram8_right.bind (run row14882Orientation.signs 32 0xb1a4ba92b972a172a762a261a23161a9b187a296b285a1b4ba92b9729672a362a162b897b187a296b2859273b97296726372617292718271618072309130b897a286b28592738273817321739073b97271327032603272302130)) = box14882_15_gram12_run0 := by decide +kernel

private def box14882_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram12_run0.bind (run row14882Orientation.signs 13 0xb1a4ba92b972a172a762a261a23161a9b187a296b285a1b4ba92))).map Grid.toRows)
private def box14882_15_gram12_run32 : Option (Grid 12) := box14882_15_gram12_run32Rows.map Grid.ofRows
private theorem box14882_15_gram12_run32_eq : (box14882_15_gram12_run0.bind (run row14882Orientation.signs 13 0xb1a4ba92b972a172a762a261a23161a9b187a296b285a1b4ba92)) = box14882_15_gram12_run32 := by decide +kernel

private theorem box14882_15_gram12_run : box14882_15_gram8_right.bind (run row14882Orientation.signs 45 0xb1a4ba92b972a172a762a261a23161a9b187a296b285a1b4ba92b9729672a362a162b897b187a296b2859273b97296726372617292718271618072309130b897a286b28592738273817321739073b97271327032603272302130) = box14882_15_gram12_run32 :=
  run_from_eq row14882Orientation.signs 32 13 0xb1a4ba92b972a172a762a261a23161a9b187a296b285a1b4ba92b9729672a362a162b897b187a296b2859273b97296726372617292718271618072309130b897a286b28592738273817321739073b97271327032603272302130 box14882_15_gram12_run0_eq (box14882_15_gram12_run32_eq)

def box14882_15_gram12 : Tree 12 := .close 45 0xb1a4ba92b972a172a762a261a23161a9b187a296b285a1b4ba92b9729672a362a162b897b187a296b2859273b97296726372617292718271618072309130b897a286b28592738273817321739073b97271327032603272302130
private theorem box14882_15_gram12_checked : box14882_15_gram12.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box14882_15_gram12_run (by decide +kernel)

def box14882_15_gram8 : Tree 12 := .split 5 0xb897b9729273b8727032 2 3 (45722174405493) box14882_15_gram9 box14882_15_gram12
private theorem box14882_15_gram8_checked : box14882_15_gram8.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box14882_15_gram8_run box14882_15_gram8_left_eq box14882_15_gram8_right_eq box14882_15_gram9_checked box14882_15_gram12_checked

def box14882_15_gram4 : Tree 12 := .split 1 0x8273 2 7 (51243314361844) box14882_15_gram5 box14882_15_gram8
private theorem box14882_15_gram4_checked : box14882_15_gram4.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box14882_15_gram4_run box14882_15_gram4_left_eq box14882_15_gram4_right_eq box14882_15_gram5_checked box14882_15_gram8_checked

private def box14882_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram3_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_15_gram13_run0 : Option (Grid 12) := box14882_15_gram13_run0Rows.map Grid.ofRows
private theorem box14882_15_gram13_run0_eq : (box14882_15_gram3_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_15_gram13_run0 := by decide +kernel

private theorem box14882_15_gram13_run : box14882_15_gram3_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_15_gram13_run0 :=
  box14882_15_gram13_run0_eq

def box14882_15_gram13 : Tree 12 := .close 1 0x7230
private theorem box14882_15_gram13_checked : box14882_15_gram13.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box14882_15_gram13_run (by decide +kernel)

def box14882_15_gram3 : Tree 12 := .split 1 0x6582 2 3 (61567976857384) box14882_15_gram4 box14882_15_gram13
private theorem box14882_15_gram3_checked : box14882_15_gram3.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box14882_15_gram3_run box14882_15_gram3_left_eq box14882_15_gram3_right_eq box14882_15_gram4_checked box14882_15_gram13_checked

private def box14882_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram2_right.bind (run row14882Orientation.signs 2 0x61806072))).map Grid.toRows)
private def box14882_15_gram14_run0 : Option (Grid 12) := box14882_15_gram14_run0Rows.map Grid.ofRows
private theorem box14882_15_gram14_run0_eq : (box14882_15_gram2_right.bind (run row14882Orientation.signs 2 0x61806072)) = box14882_15_gram14_run0 := by decide +kernel

private theorem box14882_15_gram14_run : box14882_15_gram2_right.bind (run row14882Orientation.signs 2 0x61806072) = box14882_15_gram14_run0 :=
  box14882_15_gram14_run0_eq

private def box14882_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram14_run0 0 0 2 3 (61567976857384) false).map Grid.toRows)
private def box14882_15_gram14_left : Option (Grid 12) := box14882_15_gram14_leftRows.map Grid.ofRows
private theorem box14882_15_gram14_left_eq : splitChild? row14882Orientation.signs box14882_15_gram14_run0 0 0 2 3 (61567976857384) false = box14882_15_gram14_left := by decide +kernel

private def box14882_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram14_run0 0 0 2 3 (61567976857384) true).map Grid.toRows)
private def box14882_15_gram14_right : Option (Grid 12) := box14882_15_gram14_rightRows.map Grid.ofRows
private theorem box14882_15_gram14_right_eq : splitChild? row14882Orientation.signs box14882_15_gram14_run0 0 0 2 3 (61567976857384) true = box14882_15_gram14_right := by decide +kernel

private def box14882_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram14_left.bind (run row14882Orientation.signs 3 0xb987b8728273))).map Grid.toRows)
private def box14882_15_gram15_run0 : Option (Grid 12) := box14882_15_gram15_run0Rows.map Grid.ofRows
private theorem box14882_15_gram15_run0_eq : (box14882_15_gram14_left.bind (run row14882Orientation.signs 3 0xb987b8728273)) = box14882_15_gram15_run0 := by decide +kernel

private theorem box14882_15_gram15_run : box14882_15_gram14_left.bind (run row14882Orientation.signs 3 0xb987b8728273) = box14882_15_gram15_run0 :=
  box14882_15_gram15_run0_eq

private def box14882_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram15_run0 0 0 2 7 (93977199178329) false).map Grid.toRows)
private def box14882_15_gram15_left : Option (Grid 12) := box14882_15_gram15_leftRows.map Grid.ofRows
private theorem box14882_15_gram15_left_eq : splitChild? row14882Orientation.signs box14882_15_gram15_run0 0 0 2 7 (93977199178329) false = box14882_15_gram15_left := by decide +kernel

private def box14882_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram15_run0 0 0 2 7 (93977199178329) true).map Grid.toRows)
private def box14882_15_gram15_right : Option (Grid 12) := box14882_15_gram15_rightRows.map Grid.ofRows
private theorem box14882_15_gram15_right_eq : splitChild? row14882Orientation.signs box14882_15_gram15_run0 0 0 2 7 (93977199178329) true = box14882_15_gram15_right := by decide +kernel

private theorem box14882_15_gram16_run : box14882_15_gram15_left.bind (run row14882Orientation.signs 0 0x0) = box14882_15_gram15_left :=
  run_from_zero row14882Orientation.signs 0 box14882_15_gram15_left

private def box14882_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram15_left 0 0 2 3 (45722174405493) false).map Grid.toRows)
private def box14882_15_gram16_left : Option (Grid 12) := box14882_15_gram16_leftRows.map Grid.ofRows
private theorem box14882_15_gram16_left_eq : splitChild? row14882Orientation.signs box14882_15_gram15_left 0 0 2 3 (45722174405493) false = box14882_15_gram16_left := by decide +kernel

private def box14882_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram15_left 0 0 2 3 (45722174405493) true).map Grid.toRows)
private def box14882_15_gram16_right : Option (Grid 12) := box14882_15_gram16_rightRows.map Grid.ofRows
private theorem box14882_15_gram16_right_eq : splitChild? row14882Orientation.signs box14882_15_gram15_left 0 0 2 3 (45722174405493) true = box14882_15_gram16_right := by decide +kernel

private def box14882_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram16_left.bind (run row14882Orientation.signs 7 0xb632b897b9729273b25363722130))).map Grid.toRows)
private def box14882_15_gram17_run0 : Option (Grid 12) := box14882_15_gram17_run0Rows.map Grid.ofRows
private theorem box14882_15_gram17_run0_eq : (box14882_15_gram16_left.bind (run row14882Orientation.signs 7 0xb632b897b9729273b25363722130)) = box14882_15_gram17_run0 := by decide +kernel

private theorem box14882_15_gram17_run : box14882_15_gram16_left.bind (run row14882Orientation.signs 7 0xb632b897b9729273b25363722130) = box14882_15_gram17_run0 :=
  box14882_15_gram17_run0_eq

private def box14882_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram17_run0 0 0 2 7 (83293727974208) false).map Grid.toRows)
private def box14882_15_gram17_left : Option (Grid 12) := box14882_15_gram17_leftRows.map Grid.ofRows
private theorem box14882_15_gram17_left_eq : splitChild? row14882Orientation.signs box14882_15_gram17_run0 0 0 2 7 (83293727974208) false = box14882_15_gram17_left := by decide +kernel

private def box14882_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram17_run0 0 0 2 7 (83293727974208) true).map Grid.toRows)
private def box14882_15_gram17_right : Option (Grid 12) := box14882_15_gram17_rightRows.map Grid.ofRows
private theorem box14882_15_gram17_right_eq : splitChild? row14882Orientation.signs box14882_15_gram17_run0 0 0 2 7 (83293727974208) true = box14882_15_gram17_right := by decide +kernel

private def box14882_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram17_left.bind (run row14882Orientation.signs 32 0x83a9a362a271a861a76161a8a186a1b4ba92a89086b7b672a762a062a281a081a890a1868265a1b4ba92a0626532b132a281a081a890a1805386a1b4ba92a062a281a081a890a1808265a1b4ba92a0626532a281a081a890a180a1b4ba92a062a281a0815386b2858265a1b4ba92a892a0626532b1325386a286b285826586b7b897a296b972b6729672653261326032b285968392738273807363727032))).map Grid.toRows)
private def box14882_15_gram18_run0 : Option (Grid 12) := box14882_15_gram18_run0Rows.map Grid.ofRows
private theorem box14882_15_gram18_run0_eq : (box14882_15_gram17_left.bind (run row14882Orientation.signs 32 0x83a9a362a271a861a76161a8a186a1b4ba92a89086b7b672a762a062a281a081a890a1868265a1b4ba92a0626532b132a281a081a890a1805386a1b4ba92a062a281a081a890a1808265a1b4ba92a0626532a281a081a890a180a1b4ba92a062a281a0815386b2858265a1b4ba92a892a0626532b1325386a286b285826586b7b897a296b972b6729672653261326032b285968392738273807363727032)) = box14882_15_gram18_run0 := by decide +kernel

private def box14882_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram18_run0.bind (run row14882Orientation.signs 32 0x83a9a362a271a861a76161a8a186a1b4ba92a89086b7b672a762a062a281a081a890a1868265a1b4ba92a0626532b132a281a081a890a1805386a1b4ba92a062a281a081a890a1808265a1b4ba92a0626532a281a081a890a180a1b4ba92))).map Grid.toRows)
private def box14882_15_gram18_run32 : Option (Grid 12) := box14882_15_gram18_run32Rows.map Grid.ofRows
private theorem box14882_15_gram18_run32_eq : (box14882_15_gram18_run0.bind (run row14882Orientation.signs 32 0x83a9a362a271a861a76161a8a186a1b4ba92a89086b7b672a762a062a281a081a890a1868265a1b4ba92a0626532b132a281a081a890a1805386a1b4ba92a062a281a081a890a1808265a1b4ba92a0626532a281a081a890a180a1b4ba92)) = box14882_15_gram18_run32 := by decide +kernel

private def box14882_15_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram18_run32.bind (run row14882Orientation.signs 15 0x83a9a362a271a861a76161a8a186a1b4ba92a89086b7b672a762a062a281))).map Grid.toRows)
private def box14882_15_gram18_run64 : Option (Grid 12) := box14882_15_gram18_run64Rows.map Grid.ofRows
private theorem box14882_15_gram18_run64_eq : (box14882_15_gram18_run32.bind (run row14882Orientation.signs 15 0x83a9a362a271a861a76161a8a186a1b4ba92a89086b7b672a762a062a281)) = box14882_15_gram18_run64 := by decide +kernel

private theorem box14882_15_gram18_run : box14882_15_gram17_left.bind (run row14882Orientation.signs 79 0x83a9a362a271a861a76161a8a186a1b4ba92a89086b7b672a762a062a281a081a890a1868265a1b4ba92a0626532b132a281a081a890a1805386a1b4ba92a062a281a081a890a1808265a1b4ba92a0626532a281a081a890a180a1b4ba92a062a281a0815386b2858265a1b4ba92a892a0626532b1325386a286b285826586b7b897a296b972b6729672653261326032b285968392738273807363727032) = box14882_15_gram18_run64 :=
  run_from_eq row14882Orientation.signs 32 47 0x83a9a362a271a861a76161a8a186a1b4ba92a89086b7b672a762a062a281a081a890a1868265a1b4ba92a0626532b132a281a081a890a1805386a1b4ba92a062a281a081a890a1808265a1b4ba92a0626532a281a081a890a180a1b4ba92a062a281a0815386b2858265a1b4ba92a892a0626532b1325386a286b285826586b7b897a296b972b6729672653261326032b285968392738273807363727032 box14882_15_gram18_run0_eq (run_from_eq row14882Orientation.signs 32 15 0x83a9a362a271a861a76161a8a186a1b4ba92a89086b7b672a762a062a281a081a890a1868265a1b4ba92a0626532b132a281a081a890a1805386a1b4ba92a062a281a081a890a1808265a1b4ba92a0626532a281a081a890a180a1b4ba92 box14882_15_gram18_run32_eq (box14882_15_gram18_run64_eq))

def box14882_15_gram18 : Tree 12 := .close 79 0x83a9a362a271a861a76161a8a186a1b4ba92a89086b7b672a762a062a281a081a890a1868265a1b4ba92a0626532b132a281a081a890a1805386a1b4ba92a062a281a081a890a1808265a1b4ba92a0626532a281a081a890a180a1b4ba92a062a281a0815386b2858265a1b4ba92a892a0626532b1325386a286b285826586b7b897a296b972b6729672653261326032b285968392738273807363727032
private theorem box14882_15_gram18_checked : box14882_15_gram18.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box14882_15_gram18_run (by decide +kernel)

private def box14882_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram17_right.bind (run row14882Orientation.signs 32 0xa193a362a261a23161a8a398a193a362a281a861a89086b7a1b4a193ba92a362a062b132a281a081a296b285a1b4ba92a892b672a062b13296b7b897a296a286b285b972b67296726132603296b786b7b897b28592738273b972b6726372))).map Grid.toRows)
private def box14882_15_gram19_run0 : Option (Grid 12) := box14882_15_gram19_run0Rows.map Grid.ofRows
private theorem box14882_15_gram19_run0_eq : (box14882_15_gram17_right.bind (run row14882Orientation.signs 32 0xa193a362a261a23161a8a398a193a362a281a861a89086b7a1b4a193ba92a362a062b132a281a081a296b285a1b4ba92a892b672a062b13296b7b897a296a286b285b972b67296726132603296b786b7b897b28592738273b972b6726372)) = box14882_15_gram19_run0 := by decide +kernel

private def box14882_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram19_run0.bind (run row14882Orientation.signs 15 0xa193a362a261a23161a8a398a193a362a281a861a89086b7a1b4a193ba92))).map Grid.toRows)
private def box14882_15_gram19_run32 : Option (Grid 12) := box14882_15_gram19_run32Rows.map Grid.ofRows
private theorem box14882_15_gram19_run32_eq : (box14882_15_gram19_run0.bind (run row14882Orientation.signs 15 0xa193a362a261a23161a8a398a193a362a281a861a89086b7a1b4a193ba92)) = box14882_15_gram19_run32 := by decide +kernel

private theorem box14882_15_gram19_run : box14882_15_gram17_right.bind (run row14882Orientation.signs 47 0xa193a362a261a23161a8a398a193a362a281a861a89086b7a1b4a193ba92a362a062b132a281a081a296b285a1b4ba92a892b672a062b13296b7b897a296a286b285b972b67296726132603296b786b7b897b28592738273b972b6726372) = box14882_15_gram19_run32 :=
  run_from_eq row14882Orientation.signs 32 15 0xa193a362a261a23161a8a398a193a362a281a861a89086b7a1b4a193ba92a362a062b132a281a081a296b285a1b4ba92a892b672a062b13296b7b897a296a286b285b972b67296726132603296b786b7b897b28592738273b972b6726372 box14882_15_gram19_run0_eq (box14882_15_gram19_run32_eq)

def box14882_15_gram19 : Tree 12 := .close 47 0xa193a362a261a23161a8a398a193a362a281a861a89086b7a1b4a193ba92a362a062b132a281a081a296b285a1b4ba92a892b672a062b13296b7b897a296a286b285b972b67296726132603296b786b7b897b28592738273b972b6726372
private theorem box14882_15_gram19_checked : box14882_15_gram19.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box14882_15_gram19_run (by decide +kernel)

def box14882_15_gram17 : Tree 12 := .split 7 0xb632b897b9729273b25363722130 2 7 (83293727974208) box14882_15_gram18 box14882_15_gram19
private theorem box14882_15_gram17_checked : box14882_15_gram17.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box14882_15_gram17_run box14882_15_gram17_left_eq box14882_15_gram17_right_eq box14882_15_gram18_checked box14882_15_gram19_checked

private def box14882_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram16_right.bind (run row14882Orientation.signs 21 0x42b140b142b0b132b03240b1b187b285b897b097a2868193b972927382739173907371327032b0212130))).map Grid.toRows)
private def box14882_15_gram20_run0 : Option (Grid 12) := box14882_15_gram20_run0Rows.map Grid.ofRows
private theorem box14882_15_gram20_run0_eq : (box14882_15_gram16_right.bind (run row14882Orientation.signs 21 0x42b140b142b0b132b03240b1b187b285b897b097a2868193b972927382739173907371327032b0212130)) = box14882_15_gram20_run0 := by decide +kernel

private theorem box14882_15_gram20_run : box14882_15_gram16_right.bind (run row14882Orientation.signs 21 0x42b140b142b0b132b03240b1b187b285b897b097a2868193b972927382739173907371327032b0212130) = box14882_15_gram20_run0 :=
  box14882_15_gram20_run0_eq

private def box14882_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram20_run0 0 0 2 7 (83293727974208) false).map Grid.toRows)
private def box14882_15_gram20_left : Option (Grid 12) := box14882_15_gram20_leftRows.map Grid.ofRows
private theorem box14882_15_gram20_left_eq : splitChild? row14882Orientation.signs box14882_15_gram20_run0 0 0 2 7 (83293727974208) false = box14882_15_gram20_left := by decide +kernel

private def box14882_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram20_run0 0 0 2 7 (83293727974208) true).map Grid.toRows)
private def box14882_15_gram20_right : Option (Grid 12) := box14882_15_gram20_rightRows.map Grid.ofRows
private theorem box14882_15_gram20_right_eq : splitChild? row14882Orientation.signs box14882_15_gram20_run0 0 0 2 7 (83293727974208) true = box14882_15_gram20_right := by decide +kernel

private def box14882_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram20_left.bind (run row14882Orientation.signs 27 0x81a0a890a180a1b4a0b4ba92b972a062b132b032408184b0a296a286b285968386739273827390738073967263726072843270328271))).map Grid.toRows)
private def box14882_15_gram21_run0 : Option (Grid 12) := box14882_15_gram21_run0Rows.map Grid.ofRows
private theorem box14882_15_gram21_run0_eq : (box14882_15_gram20_left.bind (run row14882Orientation.signs 27 0x81a0a890a180a1b4a0b4ba92b972a062b132b032408184b0a296a286b285968386739273827390738073967263726072843270328271)) = box14882_15_gram21_run0 := by decide +kernel

private theorem box14882_15_gram21_run : box14882_15_gram20_left.bind (run row14882Orientation.signs 27 0x81a0a890a180a1b4a0b4ba92b972a062b132b032408184b0a296a286b285968386739273827390738073967263726072843270328271) = box14882_15_gram21_run0 :=
  box14882_15_gram21_run0_eq

def box14882_15_gram21 : Tree 12 := .close 27 0x81a0a890a180a1b4a0b4ba92b972a062b132b032408184b0a296a286b285968386739273827390738073967263726072843270328271
private theorem box14882_15_gram21_checked : box14882_15_gram21.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box14882_15_gram21_run (by decide +kernel)

private def box14882_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram20_right.bind (run row14882Orientation.signs 15 0xa821a296a1b4ba92a892a182b9729672a896a29696839273827396726372))).map Grid.toRows)
private def box14882_15_gram22_run0 : Option (Grid 12) := box14882_15_gram22_run0Rows.map Grid.ofRows
private theorem box14882_15_gram22_run0_eq : (box14882_15_gram20_right.bind (run row14882Orientation.signs 15 0xa821a296a1b4ba92a892a182b9729672a896a29696839273827396726372)) = box14882_15_gram22_run0 := by decide +kernel

private theorem box14882_15_gram22_run : box14882_15_gram20_right.bind (run row14882Orientation.signs 15 0xa821a296a1b4ba92a892a182b9729672a896a29696839273827396726372) = box14882_15_gram22_run0 :=
  box14882_15_gram22_run0_eq

def box14882_15_gram22 : Tree 12 := .close 15 0xa821a296a1b4ba92a892a182b9729672a896a29696839273827396726372
private theorem box14882_15_gram22_checked : box14882_15_gram22.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box14882_15_gram22_run (by decide +kernel)

def box14882_15_gram20 : Tree 12 := .split 21 0x42b140b142b0b132b03240b1b187b285b897b097a2868193b972927382739173907371327032b0212130 2 7 (83293727974208) box14882_15_gram21 box14882_15_gram22
private theorem box14882_15_gram20_checked : box14882_15_gram20.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box14882_15_gram20_run box14882_15_gram20_left_eq box14882_15_gram20_right_eq box14882_15_gram21_checked box14882_15_gram22_checked

def box14882_15_gram16 : Tree 12 := .split 0 0x0 2 3 (45722174405493) box14882_15_gram17 box14882_15_gram20
private theorem box14882_15_gram16_checked : box14882_15_gram16.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box14882_15_gram16_run box14882_15_gram16_left_eq box14882_15_gram16_right_eq box14882_15_gram17_checked box14882_15_gram20_checked

private def box14882_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram15_right.bind (run row14882Orientation.signs 4 0xb972b27392736072))).map Grid.toRows)
private def box14882_15_gram23_run0 : Option (Grid 12) := box14882_15_gram23_run0Rows.map Grid.ofRows
private theorem box14882_15_gram23_run0_eq : (box14882_15_gram15_right.bind (run row14882Orientation.signs 4 0xb972b27392736072)) = box14882_15_gram23_run0 := by decide +kernel

private theorem box14882_15_gram23_run : box14882_15_gram15_right.bind (run row14882Orientation.signs 4 0xb972b27392736072) = box14882_15_gram23_run0 :=
  box14882_15_gram23_run0_eq

private def box14882_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram23_run0 0 0 2 3 (45722174405493) false).map Grid.toRows)
private def box14882_15_gram23_left : Option (Grid 12) := box14882_15_gram23_leftRows.map Grid.ofRows
private theorem box14882_15_gram23_left_eq : splitChild? row14882Orientation.signs box14882_15_gram23_run0 0 0 2 3 (45722174405493) false = box14882_15_gram23_left := by decide +kernel

private def box14882_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram23_run0 0 0 2 3 (45722174405493) true).map Grid.toRows)
private def box14882_15_gram23_right : Option (Grid 12) := box14882_15_gram23_rightRows.map Grid.ofRows
private theorem box14882_15_gram23_right_eq : splitChild? row14882Orientation.signs box14882_15_gram23_run0 0 0 2 3 (45722174405493) true = box14882_15_gram23_right := by decide +kernel

private def box14882_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram23_left.bind (run row14882Orientation.signs 32 0xb1a4ba93a193a362a231a398a186a1b4ba93a362a281a861a89061a8a398a186a062a281a89061a9a186a1b4a193ba92a362a062a281a081a890a180a1b4ba92a062a281a081a890a18086b7a296a1b4ba92a062a281a081a89096b7a1b4ba92a062b632b13261326032a281a081a03163b7a896a296a1b4b273ba9296b7a296a28692b3b372a362b63296b786b763b7b897b273b972b372b632b132b2739273827390738073b372637270322130))).map Grid.toRows)
private def box14882_15_gram24_run0 : Option (Grid 12) := box14882_15_gram24_run0Rows.map Grid.ofRows
private theorem box14882_15_gram24_run0_eq : (box14882_15_gram23_left.bind (run row14882Orientation.signs 32 0xb1a4ba93a193a362a231a398a186a1b4ba93a362a281a861a89061a8a398a186a062a281a89061a9a186a1b4a193ba92a362a062a281a081a890a180a1b4ba92a062a281a081a890a18086b7a296a1b4ba92a062a281a081a89096b7a1b4ba92a062b632b13261326032a281a081a03163b7a896a296a1b4b273ba9296b7a296a28692b3b372a362b63296b786b763b7b897b273b972b372b632b132b2739273827390738073b372637270322130)) = box14882_15_gram24_run0 := by decide +kernel

private def box14882_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram24_run0.bind (run row14882Orientation.signs 32 0xb1a4ba93a193a362a231a398a186a1b4ba93a362a281a861a89061a8a398a186a062a281a89061a9a186a1b4a193ba92a362a062a281a081a890a180a1b4ba92a062a281a081a890a18086b7a296a1b4ba92a062a281a081a89096b7a1b4ba92a062b632b13261326032a281a081))).map Grid.toRows)
private def box14882_15_gram24_run32 : Option (Grid 12) := box14882_15_gram24_run32Rows.map Grid.ofRows
private theorem box14882_15_gram24_run32_eq : (box14882_15_gram24_run0.bind (run row14882Orientation.signs 32 0xb1a4ba93a193a362a231a398a186a1b4ba93a362a281a861a89061a8a398a186a062a281a89061a9a186a1b4a193ba92a362a062a281a081a890a180a1b4ba92a062a281a081a890a18086b7a296a1b4ba92a062a281a081a89096b7a1b4ba92a062b632b13261326032a281a081)) = box14882_15_gram24_run32 := by decide +kernel

private def box14882_15_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram24_run32.bind (run row14882Orientation.signs 23 0xb1a4ba93a193a362a231a398a186a1b4ba93a362a281a861a89061a8a398a186a062a281a89061a9a186a1b4a193))).map Grid.toRows)
private def box14882_15_gram24_run64 : Option (Grid 12) := box14882_15_gram24_run64Rows.map Grid.ofRows
private theorem box14882_15_gram24_run64_eq : (box14882_15_gram24_run32.bind (run row14882Orientation.signs 23 0xb1a4ba93a193a362a231a398a186a1b4ba93a362a281a861a89061a8a398a186a062a281a89061a9a186a1b4a193)) = box14882_15_gram24_run64 := by decide +kernel

private theorem box14882_15_gram24_run : box14882_15_gram23_left.bind (run row14882Orientation.signs 87 0xb1a4ba93a193a362a231a398a186a1b4ba93a362a281a861a89061a8a398a186a062a281a89061a9a186a1b4a193ba92a362a062a281a081a890a180a1b4ba92a062a281a081a890a18086b7a296a1b4ba92a062a281a081a89096b7a1b4ba92a062b632b13261326032a281a081a03163b7a896a296a1b4b273ba9296b7a296a28692b3b372a362b63296b786b763b7b897b273b972b372b632b132b2739273827390738073b372637270322130) = box14882_15_gram24_run64 :=
  run_from_eq row14882Orientation.signs 32 55 0xb1a4ba93a193a362a231a398a186a1b4ba93a362a281a861a89061a8a398a186a062a281a89061a9a186a1b4a193ba92a362a062a281a081a890a180a1b4ba92a062a281a081a890a18086b7a296a1b4ba92a062a281a081a89096b7a1b4ba92a062b632b13261326032a281a081a03163b7a896a296a1b4b273ba9296b7a296a28692b3b372a362b63296b786b763b7b897b273b972b372b632b132b2739273827390738073b372637270322130 box14882_15_gram24_run0_eq (run_from_eq row14882Orientation.signs 32 23 0xb1a4ba93a193a362a231a398a186a1b4ba93a362a281a861a89061a8a398a186a062a281a89061a9a186a1b4a193ba92a362a062a281a081a890a180a1b4ba92a062a281a081a890a18086b7a296a1b4ba92a062a281a081a89096b7a1b4ba92a062b632b13261326032a281a081 box14882_15_gram24_run32_eq (box14882_15_gram24_run64_eq))

def box14882_15_gram24 : Tree 12 := .close 87 0xb1a4ba93a193a362a231a398a186a1b4ba93a362a281a861a89061a8a398a186a062a281a89061a9a186a1b4a193ba92a362a062a281a081a890a180a1b4ba92a062a281a081a890a18086b7a296a1b4ba92a062a281a081a89096b7a1b4ba92a062b632b13261326032a281a081a03163b7a896a296a1b4b273ba9296b7a296a28692b3b372a362b63296b786b763b7b897b273b972b372b632b132b2739273827390738073b372637270322130
private theorem box14882_15_gram24_checked : box14882_15_gram24.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box14882_15_gram24_run (by decide +kernel)

private def box14882_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram23_right.bind (run row14882Orientation.signs 23 0x94b096b786b7b63240b1b387b187b897b097a586a286b972b132b032b297b0979273827363727132513270322130))).map Grid.toRows)
private def box14882_15_gram25_run0 : Option (Grid 12) := box14882_15_gram25_run0Rows.map Grid.ofRows
private theorem box14882_15_gram25_run0_eq : (box14882_15_gram23_right.bind (run row14882Orientation.signs 23 0x94b096b786b7b63240b1b387b187b897b097a586a286b972b132b032b297b0979273827363727132513270322130)) = box14882_15_gram25_run0 := by decide +kernel

private theorem box14882_15_gram25_run : box14882_15_gram23_right.bind (run row14882Orientation.signs 23 0x94b096b786b7b63240b1b387b187b897b097a586a286b972b132b032b297b0979273827363727132513270322130) = box14882_15_gram25_run0 :=
  box14882_15_gram25_run0_eq

private def box14882_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram25_run0 0 0 2 7 (104660670382450) false).map Grid.toRows)
private def box14882_15_gram25_left : Option (Grid 12) := box14882_15_gram25_leftRows.map Grid.ofRows
private theorem box14882_15_gram25_left_eq : splitChild? row14882Orientation.signs box14882_15_gram25_run0 0 0 2 7 (104660670382450) false = box14882_15_gram25_left := by decide +kernel

private def box14882_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram25_run0 0 0 2 7 (104660670382450) true).map Grid.toRows)
private def box14882_15_gram25_right : Option (Grid 12) := box14882_15_gram25_rightRows.map Grid.ofRows
private theorem box14882_15_gram25_right_eq : splitChild? row14882Orientation.signs box14882_15_gram25_run0 0 0 2 7 (104660670382450) true = box14882_15_gram25_right := by decide +kernel

private def box14882_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram25_left.bind (run row14882Orientation.signs 19 0x61a996b7a1b4ba929672a172a762b632b132a296a286b2859683927382739173637261727132))).map Grid.toRows)
private def box14882_15_gram26_run0 : Option (Grid 12) := box14882_15_gram26_run0Rows.map Grid.ofRows
private theorem box14882_15_gram26_run0_eq : (box14882_15_gram25_left.bind (run row14882Orientation.signs 19 0x61a996b7a1b4ba929672a172a762b632b132a296a286b2859683927382739173637261727132)) = box14882_15_gram26_run0 := by decide +kernel

private theorem box14882_15_gram26_run : box14882_15_gram25_left.bind (run row14882Orientation.signs 19 0x61a996b7a1b4ba929672a172a762b632b132a296a286b2859683927382739173637261727132) = box14882_15_gram26_run0 :=
  box14882_15_gram26_run0_eq

def box14882_15_gram26 : Tree 12 := .close 19 0x61a996b7a1b4ba929672a172a762b632b132a296a286b2859683927382739173637261727132
private theorem box14882_15_gram26_checked : box14882_15_gram26.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box14882_15_gram26_run (by decide +kernel)

private def box14882_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram25_right.bind (run row14882Orientation.signs 32 0x21a6a296a28661a5a1b461b49683ba92a592b972a172b6326532b1326132513264a9539896b786b792b7b2979587a796a29695b375b39683b6739273b972b672b372637271327521))).map Grid.toRows)
private def box14882_15_gram27_run0 : Option (Grid 12) := box14882_15_gram27_run0Rows.map Grid.ofRows
private theorem box14882_15_gram27_run0_eq : (box14882_15_gram25_right.bind (run row14882Orientation.signs 32 0x21a6a296a28661a5a1b461b49683ba92a592b972a172b6326532b1326132513264a9539896b786b792b7b2979587a796a29695b375b39683b6739273b972b672b372637271327521)) = box14882_15_gram27_run0 := by decide +kernel

private def box14882_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram27_run0.bind (run row14882Orientation.signs 4 0x21a6a296a28661a5))).map Grid.toRows)
private def box14882_15_gram27_run32 : Option (Grid 12) := box14882_15_gram27_run32Rows.map Grid.ofRows
private theorem box14882_15_gram27_run32_eq : (box14882_15_gram27_run0.bind (run row14882Orientation.signs 4 0x21a6a296a28661a5)) = box14882_15_gram27_run32 := by decide +kernel

private theorem box14882_15_gram27_run : box14882_15_gram25_right.bind (run row14882Orientation.signs 36 0x21a6a296a28661a5a1b461b49683ba92a592b972a172b6326532b1326132513264a9539896b786b792b7b2979587a796a29695b375b39683b6739273b972b672b372637271327521) = box14882_15_gram27_run32 :=
  run_from_eq row14882Orientation.signs 32 4 0x21a6a296a28661a5a1b461b49683ba92a592b972a172b6326532b1326132513264a9539896b786b792b7b2979587a796a29695b375b39683b6739273b972b672b372637271327521 box14882_15_gram27_run0_eq (box14882_15_gram27_run32_eq)

def box14882_15_gram27 : Tree 12 := .close 36 0x21a6a296a28661a5a1b461b49683ba92a592b972a172b6326532b1326132513264a9539896b786b792b7b2979587a796a29695b375b39683b6739273b972b672b372637271327521
private theorem box14882_15_gram27_checked : box14882_15_gram27.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box14882_15_gram27_run (by decide +kernel)

def box14882_15_gram25 : Tree 12 := .split 23 0x94b096b786b7b63240b1b387b187b897b097a586a286b972b132b032b297b0979273827363727132513270322130 2 7 (104660670382450) box14882_15_gram26 box14882_15_gram27
private theorem box14882_15_gram25_checked : box14882_15_gram25.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box14882_15_gram25_run box14882_15_gram25_left_eq box14882_15_gram25_right_eq box14882_15_gram26_checked box14882_15_gram27_checked

def box14882_15_gram23 : Tree 12 := .split 4 0xb972b27392736072 2 3 (45722174405493) box14882_15_gram24 box14882_15_gram25
private theorem box14882_15_gram23_checked : box14882_15_gram23.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box14882_15_gram23_run box14882_15_gram23_left_eq box14882_15_gram23_right_eq box14882_15_gram24_checked box14882_15_gram25_checked

def box14882_15_gram15 : Tree 12 := .split 3 0xb987b8728273 2 7 (93977199178329) box14882_15_gram16 box14882_15_gram23
private theorem box14882_15_gram15_checked : box14882_15_gram15.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box14882_15_gram15_run box14882_15_gram15_left_eq box14882_15_gram15_right_eq box14882_15_gram16_checked box14882_15_gram23_checked

private def box14882_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram14_right.bind (run row14882Orientation.signs 21 0x42b040b1b187b032b897b297b09771308193b97270329271723091307130b9879073b872703272302130))).map Grid.toRows)
private def box14882_15_gram28_run0 : Option (Grid 12) := box14882_15_gram28_run0Rows.map Grid.ofRows
private theorem box14882_15_gram28_run0_eq : (box14882_15_gram14_right.bind (run row14882Orientation.signs 21 0x42b040b1b187b032b897b297b09771308193b97270329271723091307130b9879073b872703272302130)) = box14882_15_gram28_run0 := by decide +kernel

private theorem box14882_15_gram28_run : box14882_15_gram14_right.bind (run row14882Orientation.signs 21 0x42b040b1b187b032b897b297b09771308193b97270329271723091307130b9879073b872703272302130) = box14882_15_gram28_run0 :=
  box14882_15_gram28_run0_eq

private def box14882_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram28_run0 0 0 2 3 (77413779309275) false).map Grid.toRows)
private def box14882_15_gram28_left : Option (Grid 12) := box14882_15_gram28_leftRows.map Grid.ofRows
private theorem box14882_15_gram28_left_eq : splitChild? row14882Orientation.signs box14882_15_gram28_run0 0 0 2 3 (77413779309275) false = box14882_15_gram28_left := by decide +kernel

private def box14882_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram28_run0 0 0 2 3 (77413779309275) true).map Grid.toRows)
private def box14882_15_gram28_right : Option (Grid 12) := box14882_15_gram28_rightRows.map Grid.ofRows
private theorem box14882_15_gram28_right_eq : splitChild? row14882Orientation.signs box14882_15_gram28_run0 0 0 2 3 (77413779309275) true = box14882_15_gram28_right := by decide +kernel

private def box14882_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram28_left.bind (run row14882Orientation.signs 32 0x864184b08490864064a994a6408194b084b06480967096b786b7b097b972b632b03260324081927184b09130b897b297b09790738073b97263726172607284327132b032703242b1927182712130))).map Grid.toRows)
private def box14882_15_gram29_run0 : Option (Grid 12) := box14882_15_gram29_run0Rows.map Grid.ofRows
private theorem box14882_15_gram29_run0_eq : (box14882_15_gram28_left.bind (run row14882Orientation.signs 32 0x864184b08490864064a994a6408194b084b06480967096b786b7b097b972b632b03260324081927184b09130b897b297b09790738073b97263726172607284327132b032703242b1927182712130)) = box14882_15_gram29_run0 := by decide +kernel

private def box14882_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram29_run0.bind (run row14882Orientation.signs 7 0x864184b08490864064a994a64081))).map Grid.toRows)
private def box14882_15_gram29_run32 : Option (Grid 12) := box14882_15_gram29_run32Rows.map Grid.ofRows
private theorem box14882_15_gram29_run32_eq : (box14882_15_gram29_run0.bind (run row14882Orientation.signs 7 0x864184b08490864064a994a64081)) = box14882_15_gram29_run32 := by decide +kernel

private theorem box14882_15_gram29_run : box14882_15_gram28_left.bind (run row14882Orientation.signs 39 0x864184b08490864064a994a6408194b084b06480967096b786b7b097b972b632b03260324081927184b09130b897b297b09790738073b97263726172607284327132b032703242b1927182712130) = box14882_15_gram29_run32 :=
  run_from_eq row14882Orientation.signs 32 7 0x864184b08490864064a994a6408194b084b06480967096b786b7b097b972b632b03260324081927184b09130b897b297b09790738073b97263726172607284327132b032703242b1927182712130 box14882_15_gram29_run0_eq (box14882_15_gram29_run32_eq)

def box14882_15_gram29 : Tree 12 := .close 39 0x864184b08490864064a994a6408194b084b06480967096b786b7b097b972b632b03260324081927184b09130b897b297b09790738073b97263726172607284327132b032703242b1927182712130
private theorem box14882_15_gram29_checked : box14882_15_gram29.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box14882_15_gram29_run (by decide +kernel)

private def box14882_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram28_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_15_gram30_run0 : Option (Grid 12) := box14882_15_gram30_run0Rows.map Grid.ofRows
private theorem box14882_15_gram30_run0_eq : (box14882_15_gram28_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_15_gram30_run0 := by decide +kernel

private theorem box14882_15_gram30_run : box14882_15_gram28_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_15_gram30_run0 :=
  box14882_15_gram30_run0_eq

def box14882_15_gram30 : Tree 12 := .close 1 0x7230
private theorem box14882_15_gram30_checked : box14882_15_gram30.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box14882_15_gram30_run (by decide +kernel)

def box14882_15_gram28 : Tree 12 := .split 21 0x42b040b1b187b032b897b297b09771308193b97270329271723091307130b9879073b872703272302130 2 3 (77413779309275) box14882_15_gram29 box14882_15_gram30
private theorem box14882_15_gram28_checked : box14882_15_gram28.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box14882_15_gram28_run box14882_15_gram28_left_eq box14882_15_gram28_right_eq box14882_15_gram29_checked box14882_15_gram30_checked

def box14882_15_gram14 : Tree 12 := .split 2 0x61806072 2 3 (61567976857384) box14882_15_gram15 box14882_15_gram28
private theorem box14882_15_gram14_checked : box14882_15_gram14.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box14882_15_gram14_run box14882_15_gram14_left_eq box14882_15_gram14_right_eq box14882_15_gram15_checked box14882_15_gram28_checked

def box14882_15_gram2 : Tree 12 := .split 2 0x61202130 2 7 (72610256770087) box14882_15_gram3 box14882_15_gram14
private theorem box14882_15_gram2_checked : box14882_15_gram2.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box14882_15_gram2_run box14882_15_gram2_left_eq box14882_15_gram2_right_eq box14882_15_gram3_checked box14882_15_gram14_checked

private def box14882_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_gram1_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_15_gram31_run0 : Option (Grid 12) := box14882_15_gram31_run0Rows.map Grid.ofRows
private theorem box14882_15_gram31_run0_eq : (box14882_15_gram1_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_15_gram31_run0 := by decide +kernel

private theorem box14882_15_gram31_run : box14882_15_gram1_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_15_gram31_run0 :=
  box14882_15_gram31_run0_eq

def box14882_15_gram31 : Tree 12 := .close 1 0x7230
private theorem box14882_15_gram31_checked : box14882_15_gram31.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box14882_15_gram31_run (by decide +kernel)

def box14882_15_gram1 : Tree 12 := .split 0 0x0 2 3 (93259581761167) box14882_15_gram2 box14882_15_gram31
theorem box14882_15_gram1_checked : box14882_15_gram1.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box14882_15_gram1_run box14882_15_gram1_left_eq box14882_15_gram1_right_eq box14882_15_gram2_checked box14882_15_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
