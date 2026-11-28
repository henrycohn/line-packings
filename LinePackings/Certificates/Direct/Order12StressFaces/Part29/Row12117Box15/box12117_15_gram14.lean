module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box15.Bounds

/-! # Gram checks for row 12117 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12117_15_gram14_run : box12117_15_gram10_right.bind (run row12117Orientation.signs 0 0x0) = box12117_15_gram10_right :=
  run_from_zero row12117Orientation.signs 0 box12117_15_gram10_right

private def box12117_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram10_right 0 0 5 9 (-72610256770087) false).map Grid.toRows)
private def box12117_15_gram14_left : Option (Grid 12) := box12117_15_gram14_leftRows.map Grid.ofRows
private theorem box12117_15_gram14_left_eq : splitChild? row12117Orientation.signs box12117_15_gram10_right 0 0 5 9 (-72610256770087) false = box12117_15_gram14_left := by decide +kernel

private def box12117_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram10_right 0 0 5 9 (-72610256770087) true).map Grid.toRows)
private def box12117_15_gram14_right : Option (Grid 12) := box12117_15_gram14_rightRows.map Grid.ofRows
private theorem box12117_15_gram14_right_eq : splitChild? row12117Orientation.signs box12117_15_gram10_right 0 0 5 9 (-72610256770087) true = box12117_15_gram14_right := by decide +kernel

private theorem box12117_15_gram15_run : box12117_15_gram14_left.bind (run row12117Orientation.signs 0 0x0) = box12117_15_gram14_left :=
  run_from_zero row12117Orientation.signs 0 box12117_15_gram14_left

private def box12117_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram14_left 0 0 5 11 (-72354893425002) false).map Grid.toRows)
private def box12117_15_gram15_left : Option (Grid 12) := box12117_15_gram15_leftRows.map Grid.ofRows
private theorem box12117_15_gram15_left_eq : splitChild? row12117Orientation.signs box12117_15_gram14_left 0 0 5 11 (-72354893425002) false = box12117_15_gram15_left := by decide +kernel

private def box12117_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram14_left 0 0 5 11 (-72354893425002) true).map Grid.toRows)
private def box12117_15_gram15_right : Option (Grid 12) := box12117_15_gram15_rightRows.map Grid.ofRows
private theorem box12117_15_gram15_right_eq : splitChild? row12117Orientation.signs box12117_15_gram14_left 0 0 5 11 (-72354893425002) true = box12117_15_gram15_right := by decide +kernel

private theorem box12117_15_gram16_run : box12117_15_gram15_left.bind (run row12117Orientation.signs 0 0x0) = box12117_15_gram15_left :=
  run_from_zero row12117Orientation.signs 0 box12117_15_gram15_left

private def box12117_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram15_left 0 0 5 9 (-93977199178330) false).map Grid.toRows)
private def box12117_15_gram16_left : Option (Grid 12) := box12117_15_gram16_leftRows.map Grid.ofRows
private theorem box12117_15_gram16_left_eq : splitChild? row12117Orientation.signs box12117_15_gram15_left 0 0 5 9 (-93977199178330) false = box12117_15_gram16_left := by decide +kernel

private def box12117_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram15_left 0 0 5 9 (-93977199178330) true).map Grid.toRows)
private def box12117_15_gram16_right : Option (Grid 12) := box12117_15_gram16_rightRows.map Grid.ofRows
private theorem box12117_15_gram16_right_eq : splitChild? row12117Orientation.signs box12117_15_gram15_left 0 0 5 9 (-93977199178330) true = box12117_15_gram16_right := by decide +kernel

private def box12117_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram16_left.bind (run row12117Orientation.signs 6 0x725454ba75b974b992b5b495))).map Grid.toRows)
private def box12117_15_gram17_run0 : Option (Grid 12) := box12117_15_gram17_run0Rows.map Grid.ofRows
private theorem box12117_15_gram17_run0_eq : (box12117_15_gram16_left.bind (run row12117Orientation.signs 6 0x725454ba75b974b992b5b495)) = box12117_15_gram17_run0 := by decide +kernel

private theorem box12117_15_gram17_run : box12117_15_gram16_left.bind (run row12117Orientation.signs 6 0x725454ba75b974b992b5b495) = box12117_15_gram17_run0 :=
  box12117_15_gram17_run0_eq

private def box12117_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram17_run0 0 0 5 11 (-93594154160702) false).map Grid.toRows)
private def box12117_15_gram17_left : Option (Grid 12) := box12117_15_gram17_leftRows.map Grid.ofRows
private theorem box12117_15_gram17_left_eq : splitChild? row12117Orientation.signs box12117_15_gram17_run0 0 0 5 11 (-93594154160702) false = box12117_15_gram17_left := by decide +kernel

private def box12117_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram17_run0 0 0 5 11 (-93594154160702) true).map Grid.toRows)
private def box12117_15_gram17_right : Option (Grid 12) := box12117_15_gram17_rightRows.map Grid.ofRows
private theorem box12117_15_gram17_right_eq : splitChild? row12117Orientation.signs box12117_15_gram17_run0 0 0 5 11 (-93594154160702) true = box12117_15_gram17_right := by decide +kernel

private def box12117_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram17_left.bind (run row12117Orientation.signs 11 0x3120219792749174427174b9429742b6729692b5b495))).map Grid.toRows)
private def box12117_15_gram18_run0 : Option (Grid 12) := box12117_15_gram18_run0Rows.map Grid.ofRows
private theorem box12117_15_gram18_run0_eq : (box12117_15_gram17_left.bind (run row12117Orientation.signs 11 0x3120219792749174427174b9429742b6729692b5b495)) = box12117_15_gram18_run0 := by decide +kernel

private theorem box12117_15_gram18_run : box12117_15_gram17_left.bind (run row12117Orientation.signs 11 0x3120219792749174427174b9429742b6729692b5b495) = box12117_15_gram18_run0 :=
  box12117_15_gram18_run0_eq

def box12117_15_gram18 : Tree 12 := .close 11 0x3120219792749174427174b9429742b6729692b5b495
private theorem box12117_15_gram18_checked : box12117_15_gram18.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram18_run (by decide +kernel)

private theorem box12117_15_gram19_run : box12117_15_gram17_right.bind (run row12117Orientation.signs 0 0x0) = box12117_15_gram17_right :=
  run_from_zero row12117Orientation.signs 0 box12117_15_gram17_right

private def box12117_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram17_right 0 0 5 9 (-104660670382451) false).map Grid.toRows)
private def box12117_15_gram19_left : Option (Grid 12) := box12117_15_gram19_leftRows.map Grid.ofRows
private theorem box12117_15_gram19_left_eq : splitChild? row12117Orientation.signs box12117_15_gram17_right 0 0 5 9 (-104660670382451) false = box12117_15_gram19_left := by decide +kernel

private def box12117_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram17_right 0 0 5 9 (-104660670382451) true).map Grid.toRows)
private def box12117_15_gram19_right : Option (Grid 12) := box12117_15_gram19_rightRows.map Grid.ofRows
private theorem box12117_15_gram19_right_eq : splitChild? row12117Orientation.signs box12117_15_gram17_right 0 0 5 9 (-104660670382451) true = box12117_15_gram19_right := by decide +kernel

private def box12117_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram19_left.bind (run row12117Orientation.signs 29 0x632121306120321063b7219761a4a19461949174b37260722130321091a4217470834297a197a964a7b974b964b942b6a7967296a9b592b5b495))).map Grid.toRows)
private def box12117_15_gram20_run0 : Option (Grid 12) := box12117_15_gram20_run0Rows.map Grid.ofRows
private theorem box12117_15_gram20_run0_eq : (box12117_15_gram19_left.bind (run row12117Orientation.signs 29 0x632121306120321063b7219761a4a19461949174b37260722130321091a4217470834297a197a964a7b974b964b942b6a7967296a9b592b5b495)) = box12117_15_gram20_run0 := by decide +kernel

private theorem box12117_15_gram20_run : box12117_15_gram19_left.bind (run row12117Orientation.signs 29 0x632121306120321063b7219761a4a19461949174b37260722130321091a4217470834297a197a964a7b974b964b942b6a7967296a9b592b5b495) = box12117_15_gram20_run0 :=
  box12117_15_gram20_run0_eq

def box12117_15_gram20 : Tree 12 := .close 29 0x632121306120321063b7219761a4a19461949174b37260722130321091a4217470834297a197a964a7b974b964b942b6a7967296a9b592b5b495
private theorem box12117_15_gram20_checked : box12117_15_gram20.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram20_run (by decide +kernel)

private def box12117_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram19_right.bind (run row12117Orientation.signs 4 0xa7b9a7967596a9b5))).map Grid.toRows)
private def box12117_15_gram21_run0 : Option (Grid 12) := box12117_15_gram21_run0Rows.map Grid.ofRows
private theorem box12117_15_gram21_run0_eq : (box12117_15_gram19_right.bind (run row12117Orientation.signs 4 0xa7b9a7967596a9b5)) = box12117_15_gram21_run0 := by decide +kernel

private theorem box12117_15_gram21_run : box12117_15_gram19_right.bind (run row12117Orientation.signs 4 0xa7b9a7967596a9b5) = box12117_15_gram21_run0 :=
  box12117_15_gram21_run0_eq

private def box12117_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram21_run0 0 0 5 11 (-82974523792852) false).map Grid.toRows)
private def box12117_15_gram21_left : Option (Grid 12) := box12117_15_gram21_leftRows.map Grid.ofRows
private theorem box12117_15_gram21_left_eq : splitChild? row12117Orientation.signs box12117_15_gram21_run0 0 0 5 11 (-82974523792852) false = box12117_15_gram21_left := by decide +kernel

private def box12117_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram21_run0 0 0 5 11 (-82974523792852) true).map Grid.toRows)
private def box12117_15_gram21_right : Option (Grid 12) := box12117_15_gram21_rightRows.map Grid.ofRows
private theorem box12117_15_gram21_right_eq : splitChild? row12117Orientation.signs box12117_15_gram21_run0 0 0 5 11 (-82974523792852) true = box12117_15_gram21_right := by decide +kernel

private def box12117_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram21_left.bind (run row12117Orientation.signs 32 0x632121306120321063b7219761a4a194619492749174b372607242712130321091a4217470834297a197a7b542b5a96454ba75b974b964b942b6a7967296a9b592b5b495))).map Grid.toRows)
private def box12117_15_gram22_run0 : Option (Grid 12) := box12117_15_gram22_run0Rows.map Grid.ofRows
private theorem box12117_15_gram22_run0_eq : (box12117_15_gram21_left.bind (run row12117Orientation.signs 32 0x632121306120321063b7219761a4a194619492749174b372607242712130321091a4217470834297a197a7b542b5a96454ba75b974b964b942b6a7967296a9b592b5b495)) = box12117_15_gram22_run0 := by decide +kernel

private def box12117_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram22_run0.bind (run row12117Orientation.signs 2 0x63212130))).map Grid.toRows)
private def box12117_15_gram22_run32 : Option (Grid 12) := box12117_15_gram22_run32Rows.map Grid.ofRows
private theorem box12117_15_gram22_run32_eq : (box12117_15_gram22_run0.bind (run row12117Orientation.signs 2 0x63212130)) = box12117_15_gram22_run32 := by decide +kernel

private theorem box12117_15_gram22_run : box12117_15_gram21_left.bind (run row12117Orientation.signs 34 0x632121306120321063b7219761a4a194619492749174b372607242712130321091a4217470834297a197a7b542b5a96454ba75b974b964b942b6a7967296a9b592b5b495) = box12117_15_gram22_run32 :=
  run_from_eq row12117Orientation.signs 32 2 0x632121306120321063b7219761a4a194619492749174b372607242712130321091a4217470834297a197a7b542b5a96454ba75b974b964b942b6a7967296a9b592b5b495 box12117_15_gram22_run0_eq (box12117_15_gram22_run32_eq)

def box12117_15_gram22 : Tree 12 := .close 34 0x632121306120321063b7219761a4a194619492749174b372607242712130321091a4217470834297a197a7b542b5a96454ba75b974b964b942b6a7967296a9b592b5b495
private theorem box12117_15_gram22_checked : box12117_15_gram22.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram22_run (by decide +kernel)

private def box12117_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram21_right.bind (run row12117Orientation.signs 9 0x3120219791747296926591a465b9a197a9b5))).map Grid.toRows)
private def box12117_15_gram23_run0 : Option (Grid 12) := box12117_15_gram23_run0Rows.map Grid.ofRows
private theorem box12117_15_gram23_run0_eq : (box12117_15_gram21_right.bind (run row12117Orientation.signs 9 0x3120219791747296926591a465b9a197a9b5)) = box12117_15_gram23_run0 := by decide +kernel

private theorem box12117_15_gram23_run : box12117_15_gram21_right.bind (run row12117Orientation.signs 9 0x3120219791747296926591a465b9a197a9b5) = box12117_15_gram23_run0 :=
  box12117_15_gram23_run0_eq

def box12117_15_gram23 : Tree 12 := .close 9 0x3120219791747296926591a465b9a197a9b5
private theorem box12117_15_gram23_checked : box12117_15_gram23.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box12117_15_gram23_run (by decide +kernel)

def box12117_15_gram21 : Tree 12 := .split 4 0xa7b9a7967596a9b5 5 11 (-82974523792852) box12117_15_gram22 box12117_15_gram23
private theorem box12117_15_gram21_checked : box12117_15_gram21.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram21_run box12117_15_gram21_left_eq box12117_15_gram21_right_eq box12117_15_gram22_checked box12117_15_gram23_checked

def box12117_15_gram19 : Tree 12 := .split 0 0x0 5 9 (-104660670382451) box12117_15_gram20 box12117_15_gram21
private theorem box12117_15_gram19_checked : box12117_15_gram19.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram19_run box12117_15_gram19_left_eq box12117_15_gram19_right_eq box12117_15_gram20_checked box12117_15_gram21_checked

def box12117_15_gram17 : Tree 12 := .split 6 0x725454ba75b974b992b5b495 5 11 (-93594154160702) box12117_15_gram18 box12117_15_gram19
private theorem box12117_15_gram17_checked : box12117_15_gram17.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box12117_15_gram17_run box12117_15_gram17_left_eq box12117_15_gram17_right_eq box12117_15_gram18_checked box12117_15_gram19_checked

private def box12117_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram16_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_15_gram24_run0 : Option (Grid 12) := box12117_15_gram24_run0Rows.map Grid.ofRows
private theorem box12117_15_gram24_run0_eq : (box12117_15_gram16_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_15_gram24_run0 := by decide +kernel

private theorem box12117_15_gram24_run : box12117_15_gram16_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_15_gram24_run0 :=
  box12117_15_gram24_run0_eq

private def box12117_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram24_run0 0 0 5 11 (-93594154160702) false).map Grid.toRows)
private def box12117_15_gram24_left : Option (Grid 12) := box12117_15_gram24_leftRows.map Grid.ofRows
private theorem box12117_15_gram24_left_eq : splitChild? row12117Orientation.signs box12117_15_gram24_run0 0 0 5 11 (-93594154160702) false = box12117_15_gram24_left := by decide +kernel

private def box12117_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram24_run0 0 0 5 11 (-93594154160702) true).map Grid.toRows)
private def box12117_15_gram24_right : Option (Grid 12) := box12117_15_gram24_rightRows.map Grid.ofRows
private theorem box12117_15_gram24_right_eq : splitChild? row12117Orientation.signs box12117_15_gram24_run0 0 0 5 11 (-93594154160702) true = box12117_15_gram24_right := by decide +kernel

private def box12117_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram24_left.bind (run row12117Orientation.signs 6 0x70837285328075b982b5b8a5))).map Grid.toRows)
private def box12117_15_gram25_run0 : Option (Grid 12) := box12117_15_gram25_run0Rows.map Grid.ofRows
private theorem box12117_15_gram25_run0_eq : (box12117_15_gram24_left.bind (run row12117Orientation.signs 6 0x70837285328075b982b5b8a5)) = box12117_15_gram25_run0 := by decide +kernel

private theorem box12117_15_gram25_run : box12117_15_gram24_left.bind (run row12117Orientation.signs 6 0x70837285328075b982b5b8a5) = box12117_15_gram25_run0 :=
  box12117_15_gram25_run0_eq

private def box12117_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram25_run0 0 0 5 9 (-83293727974209) false).map Grid.toRows)
private def box12117_15_gram25_left : Option (Grid 12) := box12117_15_gram25_leftRows.map Grid.ofRows
private theorem box12117_15_gram25_left_eq : splitChild? row12117Orientation.signs box12117_15_gram25_run0 0 0 5 9 (-83293727974209) false = box12117_15_gram25_left := by decide +kernel

private def box12117_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram25_run0 0 0 5 9 (-83293727974209) true).map Grid.toRows)
private def box12117_15_gram25_right : Option (Grid 12) := box12117_15_gram25_rightRows.map Grid.ofRows
private theorem box12117_15_gram25_right_eq : splitChild? row12117Orientation.signs box12117_15_gram25_run0 0 0 5 9 (-83293727974209) true = box12117_15_gram25_right := by decide +kernel

private def box12117_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram25_left.bind (run row12117Orientation.signs 17 0x3041436242712130321063b72174b37221304297429554ba74b942b6729692b5b495))).map Grid.toRows)
private def box12117_15_gram26_run0 : Option (Grid 12) := box12117_15_gram26_run0Rows.map Grid.ofRows
private theorem box12117_15_gram26_run0_eq : (box12117_15_gram25_left.bind (run row12117Orientation.signs 17 0x3041436242712130321063b72174b37221304297429554ba74b942b6729692b5b495)) = box12117_15_gram26_run0 := by decide +kernel

private theorem box12117_15_gram26_run : box12117_15_gram25_left.bind (run row12117Orientation.signs 17 0x3041436242712130321063b72174b37221304297429554ba74b942b6729692b5b495) = box12117_15_gram26_run0 :=
  box12117_15_gram26_run0_eq

def box12117_15_gram26 : Tree 12 := .close 17 0x3041436242712130321063b72174b37221304297429554ba74b942b6729692b5b495
private theorem box12117_15_gram26_checked : box12117_15_gram26.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram26_run (by decide +kernel)

private def box12117_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram25_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_15_gram27_run0 : Option (Grid 12) := box12117_15_gram27_run0Rows.map Grid.ofRows
private theorem box12117_15_gram27_run0_eq : (box12117_15_gram25_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_15_gram27_run0 := by decide +kernel

private theorem box12117_15_gram27_run : box12117_15_gram25_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_15_gram27_run0 :=
  box12117_15_gram27_run0_eq

private def box12117_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram27_run0 0 0 5 11 (-104213784528552) false).map Grid.toRows)
private def box12117_15_gram27_left : Option (Grid 12) := box12117_15_gram27_leftRows.map Grid.ofRows
private theorem box12117_15_gram27_left_eq : splitChild? row12117Orientation.signs box12117_15_gram27_run0 0 0 5 11 (-104213784528552) false = box12117_15_gram27_left := by decide +kernel

private def box12117_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram27_run0 0 0 5 11 (-104213784528552) true).map Grid.toRows)
private def box12117_15_gram27_right : Option (Grid 12) := box12117_15_gram27_rightRows.map Grid.ofRows
private theorem box12117_15_gram27_right_eq : splitChild? row12117Orientation.signs box12117_15_gram27_run0 0 0 5 11 (-104213784528552) true = box12117_15_gram27_right := by decide +kernel

private def box12117_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram27_left.bind (run row12117Orientation.signs 32 0x6031632121306120321063b7219761a461949174b372a197b2967296a7b5926591a4a9646072213075b965b974b964b932b8a197a7967296a9b5a7b592b582b5b8a5b495))).map Grid.toRows)
private def box12117_15_gram28_run0 : Option (Grid 12) := box12117_15_gram28_run0Rows.map Grid.ofRows
private theorem box12117_15_gram28_run0_eq : (box12117_15_gram27_left.bind (run row12117Orientation.signs 32 0x6031632121306120321063b7219761a461949174b372a197b2967296a7b5926591a4a9646072213075b965b974b964b932b8a197a7967296a9b5a7b592b582b5b8a5b495)) = box12117_15_gram28_run0 := by decide +kernel

private def box12117_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram28_run0.bind (run row12117Orientation.signs 2 0x60316321))).map Grid.toRows)
private def box12117_15_gram28_run32 : Option (Grid 12) := box12117_15_gram28_run32Rows.map Grid.ofRows
private theorem box12117_15_gram28_run32_eq : (box12117_15_gram28_run0.bind (run row12117Orientation.signs 2 0x60316321)) = box12117_15_gram28_run32 := by decide +kernel

private theorem box12117_15_gram28_run : box12117_15_gram27_left.bind (run row12117Orientation.signs 34 0x6031632121306120321063b7219761a461949174b372a197b2967296a7b5926591a4a9646072213075b965b974b964b932b8a197a7967296a9b5a7b592b582b5b8a5b495) = box12117_15_gram28_run32 :=
  run_from_eq row12117Orientation.signs 32 2 0x6031632121306120321063b7219761a461949174b372a197b2967296a7b5926591a4a9646072213075b965b974b964b932b8a197a7967296a9b5a7b592b582b5b8a5b495 box12117_15_gram28_run0_eq (box12117_15_gram28_run32_eq)

def box12117_15_gram28 : Tree 12 := .close 34 0x6031632121306120321063b7219761a461949174b372a197b2967296a7b5926591a4a9646072213075b965b974b964b932b8a197a7967296a9b5a7b592b582b5b8a5b495
private theorem box12117_15_gram28_checked : box12117_15_gram28.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram28_run (by decide +kernel)

private def box12117_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram27_right.bind (run row12117Orientation.signs 16 0x519851979174745154ba74b9519791a4517375b953b8a197a9b5a7b5b895b495))).map Grid.toRows)
private def box12117_15_gram29_run0 : Option (Grid 12) := box12117_15_gram29_run0Rows.map Grid.ofRows
private theorem box12117_15_gram29_run0_eq : (box12117_15_gram27_right.bind (run row12117Orientation.signs 16 0x519851979174745154ba74b9519791a4517375b953b8a197a9b5a7b5b895b495)) = box12117_15_gram29_run0 := by decide +kernel

private theorem box12117_15_gram29_run : box12117_15_gram27_right.bind (run row12117Orientation.signs 16 0x519851979174745154ba74b9519791a4517375b953b8a197a9b5a7b5b895b495) = box12117_15_gram29_run0 :=
  box12117_15_gram29_run0_eq

def box12117_15_gram29 : Tree 12 := .close 16 0x519851979174745154ba74b9519791a4517375b953b8a197a9b5a7b5b895b495
private theorem box12117_15_gram29_checked : box12117_15_gram29.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box12117_15_gram29_run (by decide +kernel)

def box12117_15_gram27 : Tree 12 := .split 1 0x7596 5 11 (-104213784528552) box12117_15_gram28 box12117_15_gram29
private theorem box12117_15_gram27_checked : box12117_15_gram27.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram27_run box12117_15_gram27_left_eq box12117_15_gram27_right_eq box12117_15_gram28_checked box12117_15_gram29_checked

def box12117_15_gram25 : Tree 12 := .split 6 0x70837285328075b982b5b8a5 5 9 (-83293727974209) box12117_15_gram26 box12117_15_gram27
private theorem box12117_15_gram25_checked : box12117_15_gram25.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box12117_15_gram25_run box12117_15_gram25_left_eq box12117_15_gram25_right_eq box12117_15_gram26_checked box12117_15_gram27_checked

private theorem box12117_15_gram30_run : box12117_15_gram24_right.bind (run row12117Orientation.signs 0 0x0) = box12117_15_gram24_right :=
  run_from_zero row12117Orientation.signs 0 box12117_15_gram24_right

private def box12117_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram24_right 0 0 5 9 (-83293727974209) false).map Grid.toRows)
private def box12117_15_gram30_left : Option (Grid 12) := box12117_15_gram30_leftRows.map Grid.ofRows
private theorem box12117_15_gram30_left_eq : splitChild? row12117Orientation.signs box12117_15_gram24_right 0 0 5 9 (-83293727974209) false = box12117_15_gram30_left := by decide +kernel

private def box12117_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram24_right 0 0 5 9 (-83293727974209) true).map Grid.toRows)
private def box12117_15_gram30_right : Option (Grid 12) := box12117_15_gram30_rightRows.map Grid.ofRows
private theorem box12117_15_gram30_right_eq : splitChild? row12117Orientation.signs box12117_15_gram24_right 0 0 5 9 (-83293727974209) true = box12117_15_gram30_right := by decide +kernel

private def box12117_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram30_left.bind (run row12117Orientation.signs 4 0x54ba75b992b5b495))).map Grid.toRows)
private def box12117_15_gram31_run0 : Option (Grid 12) := box12117_15_gram31_run0Rows.map Grid.ofRows
private theorem box12117_15_gram31_run0_eq : (box12117_15_gram30_left.bind (run row12117Orientation.signs 4 0x54ba75b992b5b495)) = box12117_15_gram31_run0 := by decide +kernel

private theorem box12117_15_gram31_run : box12117_15_gram30_left.bind (run row12117Orientation.signs 4 0x54ba75b992b5b495) = box12117_15_gram31_run0 :=
  box12117_15_gram31_run0_eq

private def box12117_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram31_run0 0 0 5 11 (-82974523792852) false).map Grid.toRows)
private def box12117_15_gram31_left : Option (Grid 12) := box12117_15_gram31_leftRows.map Grid.ofRows
private theorem box12117_15_gram31_left_eq : splitChild? row12117Orientation.signs box12117_15_gram31_run0 0 0 5 11 (-82974523792852) false = box12117_15_gram31_left := by decide +kernel

private def box12117_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram31_run0 0 0 5 11 (-82974523792852) true).map Grid.toRows)
private def box12117_15_gram31_right : Option (Grid 12) := box12117_15_gram31_rightRows.map Grid.ofRows
private theorem box12117_15_gram31_right_eq : splitChild? row12117Orientation.signs box12117_15_gram31_run0 0 0 5 11 (-82974523792852) true = box12117_15_gram31_right := by decide +kernel

private def box12117_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram31_left.bind (run row12117Orientation.signs 18 0x312021a551745198a1975197a2b591a454ba74b9a2b8a197a9b5a8b5a7b582b5b895b495))).map Grid.toRows)
private def box12117_15_gram32_run0 : Option (Grid 12) := box12117_15_gram32_run0Rows.map Grid.ofRows
private theorem box12117_15_gram32_run0_eq : (box12117_15_gram31_left.bind (run row12117Orientation.signs 18 0x312021a551745198a1975197a2b591a454ba74b9a2b8a197a9b5a8b5a7b582b5b895b495)) = box12117_15_gram32_run0 := by decide +kernel

private theorem box12117_15_gram32_run : box12117_15_gram31_left.bind (run row12117Orientation.signs 18 0x312021a551745198a1975197a2b591a454ba74b9a2b8a197a9b5a8b5a7b582b5b895b495) = box12117_15_gram32_run0 :=
  box12117_15_gram32_run0_eq

def box12117_15_gram32 : Tree 12 := .close 18 0x312021a551745198a1975197a2b591a454ba74b9a2b8a197a9b5a8b5a7b582b5b895b495
private theorem box12117_15_gram32_checked : box12117_15_gram32.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram32_run (by decide +kernel)

private def box12117_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram31_right.bind (run row12117Orientation.signs 22 0x754154212130321042b951972197729642a5926591a4517375b965b953b8a2b8a197a9b5a8b5a7b582b5b895))).map Grid.toRows)
private def box12117_15_gram33_run0 : Option (Grid 12) := box12117_15_gram33_run0Rows.map Grid.ofRows
private theorem box12117_15_gram33_run0_eq : (box12117_15_gram31_right.bind (run row12117Orientation.signs 22 0x754154212130321042b951972197729642a5926591a4517375b965b953b8a2b8a197a9b5a8b5a7b582b5b895)) = box12117_15_gram33_run0 := by decide +kernel

private theorem box12117_15_gram33_run : box12117_15_gram31_right.bind (run row12117Orientation.signs 22 0x754154212130321042b951972197729642a5926591a4517375b965b953b8a2b8a197a9b5a8b5a7b582b5b895) = box12117_15_gram33_run0 :=
  box12117_15_gram33_run0_eq

def box12117_15_gram33 : Tree 12 := .close 22 0x754154212130321042b951972197729642a5926591a4517375b965b953b8a2b8a197a9b5a8b5a7b582b5b895
private theorem box12117_15_gram33_checked : box12117_15_gram33.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box12117_15_gram33_run (by decide +kernel)

def box12117_15_gram31 : Tree 12 := .split 4 0x54ba75b992b5b495 5 11 (-82974523792852) box12117_15_gram32 box12117_15_gram33
private theorem box12117_15_gram31_checked : box12117_15_gram31.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box12117_15_gram31_run box12117_15_gram31_left_eq box12117_15_gram31_right_eq box12117_15_gram32_checked box12117_15_gram33_checked

private def box12117_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram30_right.bind (run row12117Orientation.signs 4 0x9175517375b953b8))).map Grid.toRows)
private def box12117_15_gram34_run0 : Option (Grid 12) := box12117_15_gram34_run0Rows.map Grid.ofRows
private theorem box12117_15_gram34_run0_eq : (box12117_15_gram30_right.bind (run row12117Orientation.signs 4 0x9175517375b953b8)) = box12117_15_gram34_run0 := by decide +kernel

private theorem box12117_15_gram34_run : box12117_15_gram30_right.bind (run row12117Orientation.signs 4 0x9175517375b953b8) = box12117_15_gram34_run0 :=
  box12117_15_gram34_run0_eq

private def box12117_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram34_run0 0 0 5 11 (-82974523792852) false).map Grid.toRows)
private def box12117_15_gram34_left : Option (Grid 12) := box12117_15_gram34_leftRows.map Grid.ofRows
private theorem box12117_15_gram34_left_eq : splitChild? row12117Orientation.signs box12117_15_gram34_run0 0 0 5 11 (-82974523792852) false = box12117_15_gram34_left := by decide +kernel

private def box12117_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram34_run0 0 0 5 11 (-82974523792852) true).map Grid.toRows)
private def box12117_15_gram34_right : Option (Grid 12) := box12117_15_gram34_rightRows.map Grid.ofRows
private theorem box12117_15_gram34_right_eq : splitChild? row12117Orientation.signs box12117_15_gram34_run0 0 0 5 11 (-82974523792852) true = box12117_15_gram34_right := by decide +kernel

private def box12117_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram34_left.bind (run row12117Orientation.signs 6 0xa19791a4a194a197a9b5a7b5))).map Grid.toRows)
private def box12117_15_gram35_run0 : Option (Grid 12) := box12117_15_gram35_run0Rows.map Grid.ofRows
private theorem box12117_15_gram35_run0_eq : (box12117_15_gram34_left.bind (run row12117Orientation.signs 6 0xa19791a4a194a197a9b5a7b5)) = box12117_15_gram35_run0 := by decide +kernel

private theorem box12117_15_gram35_run : box12117_15_gram34_left.bind (run row12117Orientation.signs 6 0xa19791a4a194a197a9b5a7b5) = box12117_15_gram35_run0 :=
  box12117_15_gram35_run0_eq

def box12117_15_gram35 : Tree 12 := .close 6 0xa19791a4a194a197a9b5a7b5
private theorem box12117_15_gram35_checked : box12117_15_gram35.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram35_run (by decide +kernel)

private def box12117_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram34_right.bind (run row12117Orientation.signs 10 0x917591a451a4517375b953b8a197a9b5a7b5b895))).map Grid.toRows)
private def box12117_15_gram36_run0 : Option (Grid 12) := box12117_15_gram36_run0Rows.map Grid.ofRows
private theorem box12117_15_gram36_run0_eq : (box12117_15_gram34_right.bind (run row12117Orientation.signs 10 0x917591a451a4517375b953b8a197a9b5a7b5b895)) = box12117_15_gram36_run0 := by decide +kernel

private theorem box12117_15_gram36_run : box12117_15_gram34_right.bind (run row12117Orientation.signs 10 0x917591a451a4517375b953b8a197a9b5a7b5b895) = box12117_15_gram36_run0 :=
  box12117_15_gram36_run0_eq

def box12117_15_gram36 : Tree 12 := .close 10 0x917591a451a4517375b953b8a197a9b5a7b5b895
private theorem box12117_15_gram36_checked : box12117_15_gram36.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box12117_15_gram36_run (by decide +kernel)

def box12117_15_gram34 : Tree 12 := .split 4 0x9175517375b953b8 5 11 (-82974523792852) box12117_15_gram35 box12117_15_gram36
private theorem box12117_15_gram34_checked : box12117_15_gram34.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram34_run box12117_15_gram34_left_eq box12117_15_gram34_right_eq box12117_15_gram35_checked box12117_15_gram36_checked

def box12117_15_gram30 : Tree 12 := .split 0 0x0 5 9 (-83293727974209) box12117_15_gram31 box12117_15_gram34
private theorem box12117_15_gram30_checked : box12117_15_gram30.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram30_run box12117_15_gram30_left_eq box12117_15_gram30_right_eq box12117_15_gram31_checked box12117_15_gram34_checked

def box12117_15_gram24 : Tree 12 := .split 1 0x7596 5 11 (-93594154160702) box12117_15_gram25 box12117_15_gram30
private theorem box12117_15_gram24_checked : box12117_15_gram24.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram24_run box12117_15_gram24_left_eq box12117_15_gram24_right_eq box12117_15_gram25_checked box12117_15_gram30_checked

def box12117_15_gram16 : Tree 12 := .split 0 0x0 5 9 (-93977199178330) box12117_15_gram17 box12117_15_gram24
private theorem box12117_15_gram16_checked : box12117_15_gram16.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box12117_15_gram16_run box12117_15_gram16_left_eq box12117_15_gram16_right_eq box12117_15_gram17_checked box12117_15_gram24_checked

private theorem box12117_15_gram37_run : box12117_15_gram15_right.bind (run row12117Orientation.signs 0 0x0) = box12117_15_gram15_right :=
  run_from_zero row12117Orientation.signs 0 box12117_15_gram15_right

private def box12117_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram15_right 0 0 5 9 (-93977199178330) false).map Grid.toRows)
private def box12117_15_gram37_left : Option (Grid 12) := box12117_15_gram37_leftRows.map Grid.ofRows
private theorem box12117_15_gram37_left_eq : splitChild? row12117Orientation.signs box12117_15_gram15_right 0 0 5 9 (-93977199178330) false = box12117_15_gram37_left := by decide +kernel

private def box12117_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram15_right 0 0 5 9 (-93977199178330) true).map Grid.toRows)
private def box12117_15_gram37_right : Option (Grid 12) := box12117_15_gram37_rightRows.map Grid.ofRows
private theorem box12117_15_gram37_right_eq : splitChild? row12117Orientation.signs box12117_15_gram15_right 0 0 5 9 (-93977199178330) true = box12117_15_gram37_right := by decide +kernel

private def box12117_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram37_left.bind (run row12117Orientation.signs 2 0x759665b9))).map Grid.toRows)
private def box12117_15_gram38_run0 : Option (Grid 12) := box12117_15_gram38_run0Rows.map Grid.ofRows
private theorem box12117_15_gram38_run0_eq : (box12117_15_gram37_left.bind (run row12117Orientation.signs 2 0x759665b9)) = box12117_15_gram38_run0 := by decide +kernel

private theorem box12117_15_gram38_run : box12117_15_gram37_left.bind (run row12117Orientation.signs 2 0x759665b9) = box12117_15_gram38_run0 :=
  box12117_15_gram38_run0_eq

private def box12117_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram38_run0 0 0 5 11 (-51115632689302) false).map Grid.toRows)
private def box12117_15_gram38_left : Option (Grid 12) := box12117_15_gram38_leftRows.map Grid.ofRows
private theorem box12117_15_gram38_left_eq : splitChild? row12117Orientation.signs box12117_15_gram38_run0 0 0 5 11 (-51115632689302) false = box12117_15_gram38_left := by decide +kernel

private def box12117_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram38_run0 0 0 5 11 (-51115632689302) true).map Grid.toRows)
private def box12117_15_gram38_right : Option (Grid 12) := box12117_15_gram38_rightRows.map Grid.ofRows
private theorem box12117_15_gram38_right_eq : splitChild? row12117Orientation.signs box12117_15_gram38_run0 0 0 5 11 (-51115632689302) true = box12117_15_gram38_right := by decide +kernel

private def box12117_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram38_left.bind (run row12117Orientation.signs 2 0x74b9b495))).map Grid.toRows)
private def box12117_15_gram39_run0 : Option (Grid 12) := box12117_15_gram39_run0Rows.map Grid.ofRows
private theorem box12117_15_gram39_run0_eq : (box12117_15_gram38_left.bind (run row12117Orientation.signs 2 0x74b9b495)) = box12117_15_gram39_run0 := by decide +kernel

private theorem box12117_15_gram39_run : box12117_15_gram38_left.bind (run row12117Orientation.signs 2 0x74b9b495) = box12117_15_gram39_run0 :=
  box12117_15_gram39_run0_eq

private def box12117_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram39_run0 0 0 5 9 (-104660670382451) false).map Grid.toRows)
private def box12117_15_gram39_left : Option (Grid 12) := box12117_15_gram39_leftRows.map Grid.ofRows
private theorem box12117_15_gram39_left_eq : splitChild? row12117Orientation.signs box12117_15_gram39_run0 0 0 5 9 (-104660670382451) false = box12117_15_gram39_left := by decide +kernel

private def box12117_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram39_run0 0 0 5 9 (-104660670382451) true).map Grid.toRows)
private def box12117_15_gram39_right : Option (Grid 12) := box12117_15_gram39_rightRows.map Grid.ofRows
private theorem box12117_15_gram39_right_eq : splitChild? row12117Orientation.signs box12117_15_gram39_run0 0 0 5 9 (-104660670382451) true = box12117_15_gram39_right := by decide +kernel

private def box12117_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram39_left.bind (run row12117Orientation.signs 5 0x9265a7b975b965b9a9b5))).map Grid.toRows)
private def box12117_15_gram40_run0 : Option (Grid 12) := box12117_15_gram40_run0Rows.map Grid.ofRows
private theorem box12117_15_gram40_run0_eq : (box12117_15_gram39_left.bind (run row12117Orientation.signs 5 0x9265a7b975b965b9a9b5)) = box12117_15_gram40_run0 := by decide +kernel

private theorem box12117_15_gram40_run : box12117_15_gram39_left.bind (run row12117Orientation.signs 5 0x9265a7b975b965b9a9b5) = box12117_15_gram40_run0 :=
  box12117_15_gram40_run0_eq

private def box12117_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram40_run0 0 0 5 11 (-61735263057152) false).map Grid.toRows)
private def box12117_15_gram40_left : Option (Grid 12) := box12117_15_gram40_leftRows.map Grid.ofRows
private theorem box12117_15_gram40_left_eq : splitChild? row12117Orientation.signs box12117_15_gram40_run0 0 0 5 11 (-61735263057152) false = box12117_15_gram40_left := by decide +kernel

private def box12117_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram40_run0 0 0 5 11 (-61735263057152) true).map Grid.toRows)
private def box12117_15_gram40_right : Option (Grid 12) := box12117_15_gram40_rightRows.map Grid.ofRows
private theorem box12117_15_gram40_right_eq : splitChild? row12117Orientation.signs box12117_15_gram40_run0 0 0 5 11 (-61735263057152) true = box12117_15_gram40_right := by decide +kernel

private def box12117_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram40_left.bind (run row12117Orientation.signs 26 0x312021b521a5a1855174b154b17251b85197a285b1a491a451a4b17454ba74b9a1977296a9b5a8b5a7b592b582b572b5b895b495))).map Grid.toRows)
private def box12117_15_gram41_run0 : Option (Grid 12) := box12117_15_gram41_run0Rows.map Grid.ofRows
private theorem box12117_15_gram41_run0_eq : (box12117_15_gram40_left.bind (run row12117Orientation.signs 26 0x312021b521a5a1855174b154b17251b85197a285b1a491a451a4b17454ba74b9a1977296a9b5a8b5a7b592b582b572b5b895b495)) = box12117_15_gram41_run0 := by decide +kernel

private theorem box12117_15_gram41_run : box12117_15_gram40_left.bind (run row12117Orientation.signs 26 0x312021b521a5a1855174b154b17251b85197a285b1a491a451a4b17454ba74b9a1977296a9b5a8b5a7b592b582b572b5b895b495) = box12117_15_gram41_run0 :=
  box12117_15_gram41_run0_eq

def box12117_15_gram41 : Tree 12 := .close 26 0x312021b521a5a1855174b154b17251b85197a285b1a491a451a4b17454ba74b9a1977296a9b5a8b5a7b592b582b572b5b895b495
private theorem box12117_15_gram41_checked : box12117_15_gram41.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram41_run (by decide +kernel)

private def box12117_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram40_right.bind (run row12117Orientation.signs 29 0x715451425471745142b954975197b2769276427672b54285917591a451a4517375b964b9b4a974a953b8a197a7967296a9b592b582b572b5b895))).map Grid.toRows)
private def box12117_15_gram42_run0 : Option (Grid 12) := box12117_15_gram42_run0Rows.map Grid.ofRows
private theorem box12117_15_gram42_run0_eq : (box12117_15_gram40_right.bind (run row12117Orientation.signs 29 0x715451425471745142b954975197b2769276427672b54285917591a451a4517375b964b9b4a974a953b8a197a7967296a9b592b582b572b5b895)) = box12117_15_gram42_run0 := by decide +kernel

private theorem box12117_15_gram42_run : box12117_15_gram40_right.bind (run row12117Orientation.signs 29 0x715451425471745142b954975197b2769276427672b54285917591a451a4517375b964b9b4a974a953b8a197a7967296a9b592b582b572b5b895) = box12117_15_gram42_run0 :=
  box12117_15_gram42_run0_eq

def box12117_15_gram42 : Tree 12 := .close 29 0x715451425471745142b954975197b2769276427672b54285917591a451a4517375b964b9b4a974a953b8a197a7967296a9b592b582b572b5b895
private theorem box12117_15_gram42_checked : box12117_15_gram42.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box12117_15_gram42_run (by decide +kernel)

def box12117_15_gram40 : Tree 12 := .split 5 0x9265a7b975b965b9a9b5 5 11 (-61735263057152) box12117_15_gram41 box12117_15_gram42
private theorem box12117_15_gram40_checked : box12117_15_gram40.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box12117_15_gram40_run box12117_15_gram40_left_eq box12117_15_gram40_right_eq box12117_15_gram41_checked box12117_15_gram42_checked

private def box12117_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram39_right.bind (run row12117Orientation.signs 32 0x64526542547142717451425121304210321021b881b57295b1955174b15475415197b1a491a4a19791a4a19791a451a4a19791a4a197829591a45497a197a7b592b591759265517375b965b953b8a796a9b5b895))).map Grid.toRows)
private def box12117_15_gram43_run0 : Option (Grid 12) := box12117_15_gram43_run0Rows.map Grid.ofRows
private theorem box12117_15_gram43_run0_eq : (box12117_15_gram39_right.bind (run row12117Orientation.signs 32 0x64526542547142717451425121304210321021b881b57295b1955174b15475415197b1a491a4a19791a4a19791a451a4a19791a4a197829591a45497a197a7b592b591759265517375b965b953b8a796a9b5b895)) = box12117_15_gram43_run0 := by decide +kernel

private def box12117_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram43_run0.bind (run row12117Orientation.signs 10 0x64526542547142717451425121304210321021b8))).map Grid.toRows)
private def box12117_15_gram43_run32 : Option (Grid 12) := box12117_15_gram43_run32Rows.map Grid.ofRows
private theorem box12117_15_gram43_run32_eq : (box12117_15_gram43_run0.bind (run row12117Orientation.signs 10 0x64526542547142717451425121304210321021b8)) = box12117_15_gram43_run32 := by decide +kernel

private theorem box12117_15_gram43_run : box12117_15_gram39_right.bind (run row12117Orientation.signs 42 0x64526542547142717451425121304210321021b881b57295b1955174b15475415197b1a491a4a19791a4a19791a451a4a19791a4a197829591a45497a197a7b592b591759265517375b965b953b8a796a9b5b895) = box12117_15_gram43_run32 :=
  run_from_eq row12117Orientation.signs 32 10 0x64526542547142717451425121304210321021b881b57295b1955174b15475415197b1a491a4a19791a4a19791a451a4a19791a4a197829591a45497a197a7b592b591759265517375b965b953b8a796a9b5b895 box12117_15_gram43_run0_eq (box12117_15_gram43_run32_eq)

def box12117_15_gram43 : Tree 12 := .close 42 0x64526542547142717451425121304210321021b881b57295b1955174b15475415197b1a491a4a19791a4a19791a451a4a19791a4a197829591a45497a197a7b592b591759265517375b965b953b8a796a9b5b895
private theorem box12117_15_gram43_checked : box12117_15_gram43.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box12117_15_gram43_run (by decide +kernel)

def box12117_15_gram39 : Tree 12 := .split 2 0x74b9b495 5 9 (-104660670382451) box12117_15_gram40 box12117_15_gram43
private theorem box12117_15_gram39_checked : box12117_15_gram39.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box12117_15_gram39_run box12117_15_gram39_left_eq box12117_15_gram39_right_eq box12117_15_gram40_checked box12117_15_gram43_checked

private def box12117_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram38_right.bind (run row12117Orientation.signs 5 0x9285a7b9a9b582b5b895))).map Grid.toRows)
private def box12117_15_gram44_run0 : Option (Grid 12) := box12117_15_gram44_run0Rows.map Grid.ofRows
private theorem box12117_15_gram44_run0_eq : (box12117_15_gram38_right.bind (run row12117Orientation.signs 5 0x9285a7b9a9b582b5b895)) = box12117_15_gram44_run0 := by decide +kernel

private theorem box12117_15_gram44_run : box12117_15_gram38_right.bind (run row12117Orientation.signs 5 0x9285a7b9a9b582b5b895) = box12117_15_gram44_run0 :=
  box12117_15_gram44_run0_eq

private def box12117_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram44_run0 0 0 5 9 (-104660670382451) false).map Grid.toRows)
private def box12117_15_gram44_left : Option (Grid 12) := box12117_15_gram44_leftRows.map Grid.ofRows
private theorem box12117_15_gram44_left_eq : splitChild? row12117Orientation.signs box12117_15_gram44_run0 0 0 5 9 (-104660670382451) false = box12117_15_gram44_left := by decide +kernel

private def box12117_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram44_run0 0 0 5 9 (-104660670382451) true).map Grid.toRows)
private def box12117_15_gram44_right : Option (Grid 12) := box12117_15_gram44_rightRows.map Grid.ofRows
private theorem box12117_15_gram44_right_eq : splitChild? row12117Orientation.signs box12117_15_gram44_run0 0 0 5 9 (-104660670382451) true = box12117_15_gram44_right := by decide +kernel

private def box12117_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram44_left.bind (run row12117Orientation.signs 12 0xa7b9917551a4a964517375b964b9b4a953b8a197a9b5b895))).map Grid.toRows)
private def box12117_15_gram45_run0 : Option (Grid 12) := box12117_15_gram45_run0Rows.map Grid.ofRows
private theorem box12117_15_gram45_run0_eq : (box12117_15_gram44_left.bind (run row12117Orientation.signs 12 0xa7b9917551a4a964517375b964b9b4a953b8a197a9b5b895)) = box12117_15_gram45_run0 := by decide +kernel

private theorem box12117_15_gram45_run : box12117_15_gram44_left.bind (run row12117Orientation.signs 12 0xa7b9917551a4a964517375b964b9b4a953b8a197a9b5b895) = box12117_15_gram45_run0 :=
  box12117_15_gram45_run0_eq

private def box12117_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram45_run0 0 0 5 11 (-40496002321452) false).map Grid.toRows)
private def box12117_15_gram45_left : Option (Grid 12) := box12117_15_gram45_leftRows.map Grid.ofRows
private theorem box12117_15_gram45_left_eq : splitChild? row12117Orientation.signs box12117_15_gram45_run0 0 0 5 11 (-40496002321452) false = box12117_15_gram45_left := by decide +kernel

private def box12117_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram45_run0 0 0 5 11 (-40496002321452) true).map Grid.toRows)
private def box12117_15_gram45_right : Option (Grid 12) := box12117_15_gram45_rightRows.map Grid.ofRows
private theorem box12117_15_gram45_right_eq : splitChild? row12117Orientation.signs box12117_15_gram45_run0 0 0 5 11 (-40496002321452) true = box12117_15_gram45_right := by decide +kernel

private def box12117_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram45_left.bind (run row12117Orientation.signs 7 0xa194917474b9b4a9a197a9b5a7b5))).map Grid.toRows)
private def box12117_15_gram46_run0 : Option (Grid 12) := box12117_15_gram46_run0Rows.map Grid.ofRows
private theorem box12117_15_gram46_run0_eq : (box12117_15_gram45_left.bind (run row12117Orientation.signs 7 0xa194917474b9b4a9a197a9b5a7b5)) = box12117_15_gram46_run0 := by decide +kernel

private theorem box12117_15_gram46_run : box12117_15_gram45_left.bind (run row12117Orientation.signs 7 0xa194917474b9b4a9a197a9b5a7b5) = box12117_15_gram46_run0 :=
  box12117_15_gram46_run0_eq

def box12117_15_gram46 : Tree 12 := .close 7 0xa194917474b9b4a9a197a9b5a7b5
private theorem box12117_15_gram46_checked : box12117_15_gram46.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram46_run (by decide +kernel)

private def box12117_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram45_right.bind (run row12117Orientation.signs 9 0x91a49174a96464b9b4a974a9a197a796a9b5))).map Grid.toRows)
private def box12117_15_gram47_run0 : Option (Grid 12) := box12117_15_gram47_run0Rows.map Grid.ofRows
private theorem box12117_15_gram47_run0_eq : (box12117_15_gram45_right.bind (run row12117Orientation.signs 9 0x91a49174a96464b9b4a974a9a197a796a9b5)) = box12117_15_gram47_run0 := by decide +kernel

private theorem box12117_15_gram47_run : box12117_15_gram45_right.bind (run row12117Orientation.signs 9 0x91a49174a96464b9b4a974a9a197a796a9b5) = box12117_15_gram47_run0 :=
  box12117_15_gram47_run0_eq

def box12117_15_gram47 : Tree 12 := .close 9 0x91a49174a96464b9b4a974a9a197a796a9b5
private theorem box12117_15_gram47_checked : box12117_15_gram47.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box12117_15_gram47_run (by decide +kernel)

def box12117_15_gram45 : Tree 12 := .split 12 0xa7b9917551a4a964517375b964b9b4a953b8a197a9b5b895 5 11 (-40496002321452) box12117_15_gram46 box12117_15_gram47
private theorem box12117_15_gram45_checked : box12117_15_gram45.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box12117_15_gram45_run box12117_15_gram45_left_eq box12117_15_gram45_right_eq box12117_15_gram46_checked box12117_15_gram47_checked

private def box12117_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram44_right.bind (run row12117Orientation.signs 21 0x51979175517451b22130321021b88295b175b1945497927672959175517375b974b9b4a953b892b5b895))).map Grid.toRows)
private def box12117_15_gram48_run0 : Option (Grid 12) := box12117_15_gram48_run0Rows.map Grid.ofRows
private theorem box12117_15_gram48_run0_eq : (box12117_15_gram44_right.bind (run row12117Orientation.signs 21 0x51979175517451b22130321021b88295b175b1945497927672959175517375b974b9b4a953b892b5b895)) = box12117_15_gram48_run0 := by decide +kernel

private theorem box12117_15_gram48_run : box12117_15_gram44_right.bind (run row12117Orientation.signs 21 0x51979175517451b22130321021b88295b175b1945497927672959175517375b974b9b4a953b892b5b895) = box12117_15_gram48_run0 :=
  box12117_15_gram48_run0_eq

def box12117_15_gram48 : Tree 12 := .close 21 0x51979175517451b22130321021b88295b175b1945497927672959175517375b974b9b4a953b892b5b895
private theorem box12117_15_gram48_checked : box12117_15_gram48.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box12117_15_gram48_run (by decide +kernel)

def box12117_15_gram44 : Tree 12 := .split 5 0x9285a7b9a9b582b5b895 5 9 (-104660670382451) box12117_15_gram45 box12117_15_gram48
private theorem box12117_15_gram44_checked : box12117_15_gram44.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram44_run box12117_15_gram44_left_eq box12117_15_gram44_right_eq box12117_15_gram45_checked box12117_15_gram48_checked

def box12117_15_gram38 : Tree 12 := .split 2 0x759665b9 5 11 (-51115632689302) box12117_15_gram39 box12117_15_gram44
private theorem box12117_15_gram38_checked : box12117_15_gram38.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box12117_15_gram38_run box12117_15_gram38_left_eq box12117_15_gram38_right_eq box12117_15_gram39_checked box12117_15_gram44_checked

private def box12117_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram37_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_15_gram49_run0 : Option (Grid 12) := box12117_15_gram49_run0Rows.map Grid.ofRows
private theorem box12117_15_gram49_run0_eq : (box12117_15_gram37_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_15_gram49_run0 := by decide +kernel

private theorem box12117_15_gram49_run : box12117_15_gram37_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_15_gram49_run0 :=
  box12117_15_gram49_run0_eq

private def box12117_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram49_run0 0 0 5 11 (-51115632689302) false).map Grid.toRows)
private def box12117_15_gram49_left : Option (Grid 12) := box12117_15_gram49_leftRows.map Grid.ofRows
private theorem box12117_15_gram49_left_eq : splitChild? row12117Orientation.signs box12117_15_gram49_run0 0 0 5 11 (-51115632689302) false = box12117_15_gram49_left := by decide +kernel

private def box12117_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram49_run0 0 0 5 11 (-51115632689302) true).map Grid.toRows)
private def box12117_15_gram49_right : Option (Grid 12) := box12117_15_gram49_rightRows.map Grid.ofRows
private theorem box12117_15_gram49_right_eq : splitChild? row12117Orientation.signs box12117_15_gram49_run0 0 0 5 11 (-51115632689302) true = box12117_15_gram49_right := by decide +kernel

private def box12117_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram49_left.bind (run row12117Orientation.signs 6 0xa194a7b59175517375b953b8))).map Grid.toRows)
private def box12117_15_gram50_run0 : Option (Grid 12) := box12117_15_gram50_run0Rows.map Grid.ofRows
private theorem box12117_15_gram50_run0_eq : (box12117_15_gram49_left.bind (run row12117Orientation.signs 6 0xa194a7b59175517375b953b8)) = box12117_15_gram50_run0 := by decide +kernel

private theorem box12117_15_gram50_run : box12117_15_gram49_left.bind (run row12117Orientation.signs 6 0xa194a7b59175517375b953b8) = box12117_15_gram50_run0 :=
  box12117_15_gram50_run0_eq

private def box12117_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram50_run0 0 0 5 9 (-83293727974209) false).map Grid.toRows)
private def box12117_15_gram50_left : Option (Grid 12) := box12117_15_gram50_leftRows.map Grid.ofRows
private theorem box12117_15_gram50_left_eq : splitChild? row12117Orientation.signs box12117_15_gram50_run0 0 0 5 9 (-83293727974209) false = box12117_15_gram50_left := by decide +kernel

private def box12117_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram50_run0 0 0 5 9 (-83293727974209) true).map Grid.toRows)
private def box12117_15_gram50_right : Option (Grid 12) := box12117_15_gram50_rightRows.map Grid.ofRows
private theorem box12117_15_gram50_right_eq : splitChild? row12117Orientation.signs box12117_15_gram50_run0 0 0 5 9 (-83293727974209) true = box12117_15_gram50_right := by decide +kernel

private def box12117_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram50_left.bind (run row12117Orientation.signs 13 0x754151b75497b197519774959175b1a451a475b9a197a9b5b495))).map Grid.toRows)
private def box12117_15_gram51_run0 : Option (Grid 12) := box12117_15_gram51_run0Rows.map Grid.ofRows
private theorem box12117_15_gram51_run0_eq : (box12117_15_gram50_left.bind (run row12117Orientation.signs 13 0x754151b75497b197519774959175b1a451a475b9a197a9b5b495)) = box12117_15_gram51_run0 := by decide +kernel

private theorem box12117_15_gram51_run : box12117_15_gram50_left.bind (run row12117Orientation.signs 13 0x754151b75497b197519774959175b1a451a475b9a197a9b5b495) = box12117_15_gram51_run0 :=
  box12117_15_gram51_run0_eq

def box12117_15_gram51 : Tree 12 := .close 13 0x754151b75497b197519774959175b1a451a475b9a197a9b5b495
private theorem box12117_15_gram51_checked : box12117_15_gram51.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram51_run (by decide +kernel)

private def box12117_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram50_right.bind (run row12117Orientation.signs 11 0x917551b2b175b19786959175517375b965b953b8b895))).map Grid.toRows)
private def box12117_15_gram52_run0 : Option (Grid 12) := box12117_15_gram52_run0Rows.map Grid.ofRows
private theorem box12117_15_gram52_run0_eq : (box12117_15_gram50_right.bind (run row12117Orientation.signs 11 0x917551b2b175b19786959175517375b965b953b8b895)) = box12117_15_gram52_run0 := by decide +kernel

private theorem box12117_15_gram52_run : box12117_15_gram50_right.bind (run row12117Orientation.signs 11 0x917551b2b175b19786959175517375b965b953b8b895) = box12117_15_gram52_run0 :=
  box12117_15_gram52_run0_eq

private def box12117_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram52_run0 0 0 5 11 (-61735263057152) false).map Grid.toRows)
private def box12117_15_gram52_left : Option (Grid 12) := box12117_15_gram52_leftRows.map Grid.ofRows
private theorem box12117_15_gram52_left_eq : splitChild? row12117Orientation.signs box12117_15_gram52_run0 0 0 5 11 (-61735263057152) false = box12117_15_gram52_left := by decide +kernel

private def box12117_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram52_run0 0 0 5 11 (-61735263057152) true).map Grid.toRows)
private def box12117_15_gram52_right : Option (Grid 12) := box12117_15_gram52_rightRows.map Grid.ofRows
private theorem box12117_15_gram52_right_eq : splitChild? row12117Orientation.signs box12117_15_gram52_run0 0 0 5 11 (-61735263057152) true = box12117_15_gram52_right := by decide +kernel

private def box12117_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram52_left.bind (run row12117Orientation.signs 13 0xa64161a9619891a781a761a7a1976197a9b5a8b5a7b587b5a194))).map Grid.toRows)
private def box12117_15_gram53_run0 : Option (Grid 12) := box12117_15_gram53_run0Rows.map Grid.ofRows
private theorem box12117_15_gram53_run0_eq : (box12117_15_gram52_left.bind (run row12117Orientation.signs 13 0xa64161a9619891a781a761a7a1976197a9b5a8b5a7b587b5a194)) = box12117_15_gram53_run0 := by decide +kernel

private theorem box12117_15_gram53_run : box12117_15_gram52_left.bind (run row12117Orientation.signs 13 0xa64161a9619891a781a761a7a1976197a9b5a8b5a7b587b5a194) = box12117_15_gram53_run0 :=
  box12117_15_gram53_run0_eq

def box12117_15_gram53 : Tree 12 := .close 13 0xa64161a9619891a781a761a7a1976197a9b5a8b5a7b587b5a194
private theorem box12117_15_gram53_checked : box12117_15_gram53.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram53_run (by decide +kernel)

private def box12117_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram52_right.bind (run row12117Orientation.signs 9 0x917591a451a451a7a197a976a9b5a7b5a194))).map Grid.toRows)
private def box12117_15_gram54_run0 : Option (Grid 12) := box12117_15_gram54_run0Rows.map Grid.ofRows
private theorem box12117_15_gram54_run0_eq : (box12117_15_gram52_right.bind (run row12117Orientation.signs 9 0x917591a451a451a7a197a976a9b5a7b5a194)) = box12117_15_gram54_run0 := by decide +kernel

private theorem box12117_15_gram54_run : box12117_15_gram52_right.bind (run row12117Orientation.signs 9 0x917591a451a451a7a197a976a9b5a7b5a194) = box12117_15_gram54_run0 :=
  box12117_15_gram54_run0_eq

def box12117_15_gram54 : Tree 12 := .close 9 0x917591a451a451a7a197a976a9b5a7b5a194
private theorem box12117_15_gram54_checked : box12117_15_gram54.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box12117_15_gram54_run (by decide +kernel)

def box12117_15_gram52 : Tree 12 := .split 11 0x917551b2b175b19786959175517375b965b953b8b895 5 11 (-61735263057152) box12117_15_gram53 box12117_15_gram54
private theorem box12117_15_gram52_checked : box12117_15_gram52.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram50_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram52_run box12117_15_gram52_left_eq box12117_15_gram52_right_eq box12117_15_gram53_checked box12117_15_gram54_checked

def box12117_15_gram50 : Tree 12 := .split 6 0xa194a7b59175517375b953b8 5 9 (-83293727974209) box12117_15_gram51 box12117_15_gram52
private theorem box12117_15_gram50_checked : box12117_15_gram50.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box12117_15_gram50_run box12117_15_gram50_left_eq box12117_15_gram50_right_eq box12117_15_gram51_checked box12117_15_gram52_checked

private def box12117_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram49_right.bind (run row12117Orientation.signs 24 0x9054547151975198917551b2213051203210219792767295b175b194b19792b591759265517375b965b9b4a953b8a9b5))).map Grid.toRows)
private def box12117_15_gram55_run0 : Option (Grid 12) := box12117_15_gram55_run0Rows.map Grid.ofRows
private theorem box12117_15_gram55_run0_eq : (box12117_15_gram49_right.bind (run row12117Orientation.signs 24 0x9054547151975198917551b2213051203210219792767295b175b194b19792b591759265517375b965b9b4a953b8a9b5)) = box12117_15_gram55_run0 := by decide +kernel

private theorem box12117_15_gram55_run : box12117_15_gram49_right.bind (run row12117Orientation.signs 24 0x9054547151975198917551b2213051203210219792767295b175b194b19792b591759265517375b965b9b4a953b8a9b5) = box12117_15_gram55_run0 :=
  box12117_15_gram55_run0_eq

def box12117_15_gram55 : Tree 12 := .close 24 0x9054547151975198917551b2213051203210219792767295b175b194b19792b591759265517375b965b9b4a953b8a9b5
private theorem box12117_15_gram55_checked : box12117_15_gram55.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box12117_15_gram55_run (by decide +kernel)

def box12117_15_gram49 : Tree 12 := .split 1 0x7596 5 11 (-51115632689302) box12117_15_gram50 box12117_15_gram55
private theorem box12117_15_gram49_checked : box12117_15_gram49.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram49_run box12117_15_gram49_left_eq box12117_15_gram49_right_eq box12117_15_gram50_checked box12117_15_gram55_checked

def box12117_15_gram37 : Tree 12 := .split 0 0x0 5 9 (-93977199178330) box12117_15_gram38 box12117_15_gram49
private theorem box12117_15_gram37_checked : box12117_15_gram37.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram37_run box12117_15_gram37_left_eq box12117_15_gram37_right_eq box12117_15_gram38_checked box12117_15_gram49_checked

def box12117_15_gram15 : Tree 12 := .split 0 0x0 5 11 (-72354893425002) box12117_15_gram16 box12117_15_gram37
private theorem box12117_15_gram15_checked : box12117_15_gram15.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box12117_15_gram15_run box12117_15_gram15_left_eq box12117_15_gram15_right_eq box12117_15_gram16_checked box12117_15_gram37_checked

private def box12117_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram14_right.bind (run row12117Orientation.signs 1 0x7598))).map Grid.toRows)
private def box12117_15_gram56_run0 : Option (Grid 12) := box12117_15_gram56_run0Rows.map Grid.ofRows
private theorem box12117_15_gram56_run0_eq : (box12117_15_gram14_right.bind (run row12117Orientation.signs 1 0x7598)) = box12117_15_gram56_run0 := by decide +kernel

private theorem box12117_15_gram56_run : box12117_15_gram14_right.bind (run row12117Orientation.signs 1 0x7598) = box12117_15_gram56_run0 :=
  box12117_15_gram56_run0_eq

private def box12117_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram56_run0 0 0 5 11 (-72354893425002) false).map Grid.toRows)
private def box12117_15_gram56_left : Option (Grid 12) := box12117_15_gram56_leftRows.map Grid.ofRows
private theorem box12117_15_gram56_left_eq : splitChild? row12117Orientation.signs box12117_15_gram56_run0 0 0 5 11 (-72354893425002) false = box12117_15_gram56_left := by decide +kernel

private def box12117_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram56_run0 0 0 5 11 (-72354893425002) true).map Grid.toRows)
private def box12117_15_gram56_right : Option (Grid 12) := box12117_15_gram56_rightRows.map Grid.ofRows
private theorem box12117_15_gram56_right_eq : splitChild? row12117Orientation.signs box12117_15_gram56_run0 0 0 5 11 (-72354893425002) true = box12117_15_gram56_right := by decide +kernel

private theorem box12117_15_gram57_run : box12117_15_gram56_left.bind (run row12117Orientation.signs 0 0x0) = box12117_15_gram56_left :=
  run_from_zero row12117Orientation.signs 0 box12117_15_gram56_left

private def box12117_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram56_left 0 0 5 9 (-51243314361845) false).map Grid.toRows)
private def box12117_15_gram57_left : Option (Grid 12) := box12117_15_gram57_leftRows.map Grid.ofRows
private theorem box12117_15_gram57_left_eq : splitChild? row12117Orientation.signs box12117_15_gram56_left 0 0 5 9 (-51243314361845) false = box12117_15_gram57_left := by decide +kernel

private def box12117_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram56_left 0 0 5 9 (-51243314361845) true).map Grid.toRows)
private def box12117_15_gram57_right : Option (Grid 12) := box12117_15_gram57_rightRows.map Grid.ofRows
private theorem box12117_15_gram57_right_eq : splitChild? row12117Orientation.signs box12117_15_gram56_left 0 0 5 9 (-51243314361845) true = box12117_15_gram57_right := by decide +kernel

private def box12117_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram57_left.bind (run row12117Orientation.signs 3 0x54ba7596b495))).map Grid.toRows)
private def box12117_15_gram58_run0 : Option (Grid 12) := box12117_15_gram58_run0Rows.map Grid.ofRows
private theorem box12117_15_gram58_run0_eq : (box12117_15_gram57_left.bind (run row12117Orientation.signs 3 0x54ba7596b495)) = box12117_15_gram58_run0 := by decide +kernel

private theorem box12117_15_gram58_run : box12117_15_gram57_left.bind (run row12117Orientation.signs 3 0x54ba7596b495) = box12117_15_gram58_run0 :=
  box12117_15_gram58_run0_eq

private def box12117_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram58_run0 0 0 5 11 (-93594154160702) false).map Grid.toRows)
private def box12117_15_gram58_left : Option (Grid 12) := box12117_15_gram58_leftRows.map Grid.ofRows
private theorem box12117_15_gram58_left_eq : splitChild? row12117Orientation.signs box12117_15_gram58_run0 0 0 5 11 (-93594154160702) false = box12117_15_gram58_left := by decide +kernel

private def box12117_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram58_run0 0 0 5 11 (-93594154160702) true).map Grid.toRows)
private def box12117_15_gram58_right : Option (Grid 12) := box12117_15_gram58_rightRows.map Grid.ofRows
private theorem box12117_15_gram58_right_eq : splitChild? row12117Orientation.signs box12117_15_gram58_run0 0 0 5 11 (-93594154160702) true = box12117_15_gram58_right := by decide +kernel

private def box12117_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram58_left.bind (run row12117Orientation.signs 6 0x54ba53b8a8b582b5b8a5b495))).map Grid.toRows)
private def box12117_15_gram59_run0 : Option (Grid 12) := box12117_15_gram59_run0Rows.map Grid.ofRows
private theorem box12117_15_gram59_run0_eq : (box12117_15_gram58_left.bind (run row12117Orientation.signs 6 0x54ba53b8a8b582b5b8a5b495)) = box12117_15_gram59_run0 := by decide +kernel

private theorem box12117_15_gram59_run : box12117_15_gram58_left.bind (run row12117Orientation.signs 6 0x54ba53b8a8b582b5b8a5b495) = box12117_15_gram59_run0 :=
  box12117_15_gram59_run0_eq

private def box12117_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram59_run0 0 0 5 9 (-61926785565966) false).map Grid.toRows)
private def box12117_15_gram59_left : Option (Grid 12) := box12117_15_gram59_leftRows.map Grid.ofRows
private theorem box12117_15_gram59_left_eq : splitChild? row12117Orientation.signs box12117_15_gram59_run0 0 0 5 9 (-61926785565966) false = box12117_15_gram59_left := by decide +kernel

private def box12117_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram59_run0 0 0 5 9 (-61926785565966) true).map Grid.toRows)
private def box12117_15_gram59_right : Option (Grid 12) := box12117_15_gram59_rightRows.map Grid.ofRows
private theorem box12117_15_gram59_right_eq : splitChild? row12117Orientation.signs box12117_15_gram59_run0 0 0 5 9 (-61926785565966) true = box12117_15_gram59_right := by decide +kernel

private def box12117_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram59_left.bind (run row12117Orientation.signs 8 0x64b9b49554bab495728554ba75b9b495))).map Grid.toRows)
private def box12117_15_gram60_run0 : Option (Grid 12) := box12117_15_gram60_run0Rows.map Grid.ofRows
private theorem box12117_15_gram60_run0_eq : (box12117_15_gram59_left.bind (run row12117Orientation.signs 8 0x64b9b49554bab495728554ba75b9b495)) = box12117_15_gram60_run0 := by decide +kernel

private theorem box12117_15_gram60_run : box12117_15_gram59_left.bind (run row12117Orientation.signs 8 0x64b9b49554bab495728554ba75b9b495) = box12117_15_gram60_run0 :=
  box12117_15_gram60_run0_eq

private def box12117_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram60_run0 0 0 5 11 (-104213784528552) false).map Grid.toRows)
private def box12117_15_gram60_left : Option (Grid 12) := box12117_15_gram60_leftRows.map Grid.ofRows
private theorem box12117_15_gram60_left_eq : splitChild? row12117Orientation.signs box12117_15_gram60_run0 0 0 5 11 (-104213784528552) false = box12117_15_gram60_left := by decide +kernel

private def box12117_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram60_run0 0 0 5 11 (-104213784528552) true).map Grid.toRows)
private def box12117_15_gram60_right : Option (Grid 12) := box12117_15_gram60_rightRows.map Grid.ofRows
private theorem box12117_15_gram60_right_eq : splitChild? row12117Orientation.signs box12117_15_gram60_run0 0 0 5 11 (-104213784528552) true = box12117_15_gram60_right := by decide +kernel

private def box12117_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram60_left.bind (run row12117Orientation.signs 32 0xa164615364526152427174514251213074b964b95198a197519742a6b495328591a454baa6b965b953b8a2b8a1977296a9b5a8b5a7b592b582b5b8a5b495a964))).map Grid.toRows)
private def box12117_15_gram61_run0 : Option (Grid 12) := box12117_15_gram61_run0Rows.map Grid.ofRows
private theorem box12117_15_gram61_run0_eq : (box12117_15_gram60_left.bind (run row12117Orientation.signs 32 0xa164615364526152427174514251213074b964b95198a197519742a6b495328591a454baa6b965b953b8a2b8a1977296a9b5a8b5a7b592b582b5b8a5b495a964)) = box12117_15_gram61_run0 := by decide +kernel

private theorem box12117_15_gram61_run : box12117_15_gram60_left.bind (run row12117Orientation.signs 32 0xa164615364526152427174514251213074b964b95198a197519742a6b495328591a454baa6b965b953b8a2b8a1977296a9b5a8b5a7b592b582b5b8a5b495a964) = box12117_15_gram61_run0 :=
  box12117_15_gram61_run0_eq

def box12117_15_gram61 : Tree 12 := .close 32 0xa164615364526152427174514251213074b964b95198a197519742a6b495328591a454baa6b965b953b8a2b8a1977296a9b5a8b5a7b592b582b5b8a5b495a964
private theorem box12117_15_gram61_checked : box12117_15_gram61.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram60_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram61_run (by decide +kernel)

private def box12117_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram60_right.bind (run row12117Orientation.signs 23 0x54212130321042b95197219742a6729642957195926591a4517354ba75b965b964b953b8a197a9b5a7b5b895b495))).map Grid.toRows)
private def box12117_15_gram62_run0 : Option (Grid 12) := box12117_15_gram62_run0Rows.map Grid.ofRows
private theorem box12117_15_gram62_run0_eq : (box12117_15_gram60_right.bind (run row12117Orientation.signs 23 0x54212130321042b95197219742a6729642957195926591a4517354ba75b965b964b953b8a197a9b5a7b5b895b495)) = box12117_15_gram62_run0 := by decide +kernel

private theorem box12117_15_gram62_run : box12117_15_gram60_right.bind (run row12117Orientation.signs 23 0x54212130321042b95197219742a6729642957195926591a4517354ba75b965b964b953b8a197a9b5a7b5b895b495) = box12117_15_gram62_run0 :=
  box12117_15_gram62_run0_eq

def box12117_15_gram62 : Tree 12 := .close 23 0x54212130321042b95197219742a6729642957195926591a4517354ba75b965b964b953b8a197a9b5a7b5b895b495
private theorem box12117_15_gram62_checked : box12117_15_gram62.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram60_right = true :=
  Tree.checkToFrom_close_eq box12117_15_gram62_run (by decide +kernel)

def box12117_15_gram60 : Tree 12 := .split 8 0x64b9b49554bab495728554ba75b9b495 5 11 (-104213784528552) box12117_15_gram61 box12117_15_gram62
private theorem box12117_15_gram60_checked : box12117_15_gram60.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram59_left = true :=
  Tree.checkToFrom_split_eq box12117_15_gram60_run box12117_15_gram60_left_eq box12117_15_gram60_right_eq box12117_15_gram61_checked box12117_15_gram62_checked

private def box12117_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram59_right.bind (run row12117Orientation.signs 24 0x4197917474838741431091a781a7a19440314310a7b984974087a9b58795849574959175a964517354ba75b964b9b495))).map Grid.toRows)
private def box12117_15_gram63_run0 : Option (Grid 12) := box12117_15_gram63_run0Rows.map Grid.ofRows
private theorem box12117_15_gram63_run0_eq : (box12117_15_gram59_right.bind (run row12117Orientation.signs 24 0x4197917474838741431091a781a7a19440314310a7b984974087a9b58795849574959175a964517354ba75b964b9b495)) = box12117_15_gram63_run0 := by decide +kernel

private theorem box12117_15_gram63_run : box12117_15_gram59_right.bind (run row12117Orientation.signs 24 0x4197917474838741431091a781a7a19440314310a7b984974087a9b58795849574959175a964517354ba75b964b9b495) = box12117_15_gram63_run0 :=
  box12117_15_gram63_run0_eq

def box12117_15_gram63 : Tree 12 := .close 24 0x4197917474838741431091a781a7a19440314310a7b984974087a9b58795849574959175a964517354ba75b964b9b495
private theorem box12117_15_gram63_checked : box12117_15_gram63.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram59_right = true :=
  Tree.checkToFrom_close_eq box12117_15_gram63_run (by decide +kernel)

def box12117_15_gram59 : Tree 12 := .split 6 0x54ba53b8a8b582b5b8a5b495 5 9 (-61926785565966) box12117_15_gram60 box12117_15_gram63
private theorem box12117_15_gram59_checked : box12117_15_gram59.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram58_left = true :=
  Tree.checkToFrom_split_eq box12117_15_gram59_run box12117_15_gram59_left_eq box12117_15_gram59_right_eq box12117_15_gram60_checked box12117_15_gram63_checked

private def box12117_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram58_right.bind (run row12117Orientation.signs 3 0x517375b953b8))).map Grid.toRows)
private def box12117_15_gram64_run0 : Option (Grid 12) := box12117_15_gram64_run0Rows.map Grid.ofRows
private theorem box12117_15_gram64_run0_eq : (box12117_15_gram58_right.bind (run row12117Orientation.signs 3 0x517375b953b8)) = box12117_15_gram64_run0 := by decide +kernel

private theorem box12117_15_gram64_run : box12117_15_gram58_right.bind (run row12117Orientation.signs 3 0x517375b953b8) = box12117_15_gram64_run0 :=
  box12117_15_gram64_run0_eq

private def box12117_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram64_run0 0 0 5 9 (-61926785565966) false).map Grid.toRows)
private def box12117_15_gram64_left : Option (Grid 12) := box12117_15_gram64_leftRows.map Grid.ofRows
private theorem box12117_15_gram64_left_eq : splitChild? row12117Orientation.signs box12117_15_gram64_run0 0 0 5 9 (-61926785565966) false = box12117_15_gram64_left := by decide +kernel

private def box12117_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram64_run0 0 0 5 9 (-61926785565966) true).map Grid.toRows)
private def box12117_15_gram64_right : Option (Grid 12) := box12117_15_gram64_rightRows.map Grid.ofRows
private theorem box12117_15_gram64_right_eq : splitChild? row12117Orientation.signs box12117_15_gram64_run0 0 0 5 9 (-61926785565966) true = box12117_15_gram64_right := by decide +kernel

private def box12117_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram64_left.bind (run row12117Orientation.signs 24 0x7195917591a451a4a194a971a7b991a7a187a9b5a194a976a7b58795917551838173517354ba75b9a8b5b8958795b495))).map Grid.toRows)
private def box12117_15_gram65_run0 : Option (Grid 12) := box12117_15_gram65_run0Rows.map Grid.ofRows
private theorem box12117_15_gram65_run0_eq : (box12117_15_gram64_left.bind (run row12117Orientation.signs 24 0x7195917591a451a4a194a971a7b991a7a187a9b5a194a976a7b58795917551838173517354ba75b9a8b5b8958795b495)) = box12117_15_gram65_run0 := by decide +kernel

private theorem box12117_15_gram65_run : box12117_15_gram64_left.bind (run row12117Orientation.signs 24 0x7195917591a451a4a194a971a7b991a7a187a9b5a194a976a7b58795917551838173517354ba75b9a8b5b8958795b495) = box12117_15_gram65_run0 :=
  box12117_15_gram65_run0_eq

def box12117_15_gram65 : Tree 12 := .close 24 0x7195917591a451a4a194a971a7b991a7a187a9b5a194a976a7b58795917551838173517354ba75b9a8b5b8958795b495
private theorem box12117_15_gram65_checked : box12117_15_gram65.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram64_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram65_run (by decide +kernel)

private def box12117_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram64_right.bind (run row12117Orientation.signs 26 0x916591a461a451a45174615261a751a7a1976197a187a976a7b587959175a19451838173517375b965b9a9b5a8b5b89587959175))).map Grid.toRows)
private def box12117_15_gram66_run0 : Option (Grid 12) := box12117_15_gram66_run0Rows.map Grid.ofRows
private theorem box12117_15_gram66_run0_eq : (box12117_15_gram64_right.bind (run row12117Orientation.signs 26 0x916591a461a451a45174615261a751a7a1976197a187a976a7b587959175a19451838173517375b965b9a9b5a8b5b89587959175)) = box12117_15_gram66_run0 := by decide +kernel

private theorem box12117_15_gram66_run : box12117_15_gram64_right.bind (run row12117Orientation.signs 26 0x916591a461a451a45174615261a751a7a1976197a187a976a7b587959175a19451838173517375b965b9a9b5a8b5b89587959175) = box12117_15_gram66_run0 :=
  box12117_15_gram66_run0_eq

def box12117_15_gram66 : Tree 12 := .close 26 0x916591a461a451a45174615261a751a7a1976197a187a976a7b587959175a19451838173517375b965b9a9b5a8b5b89587959175
private theorem box12117_15_gram66_checked : box12117_15_gram66.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box12117_15_gram66_run (by decide +kernel)

def box12117_15_gram64 : Tree 12 := .split 3 0x517375b953b8 5 9 (-61926785565966) box12117_15_gram65 box12117_15_gram66
private theorem box12117_15_gram64_checked : box12117_15_gram64.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram58_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram64_run box12117_15_gram64_left_eq box12117_15_gram64_right_eq box12117_15_gram65_checked box12117_15_gram66_checked

def box12117_15_gram58 : Tree 12 := .split 3 0x54ba7596b495 5 11 (-93594154160702) box12117_15_gram59 box12117_15_gram64
private theorem box12117_15_gram58_checked : box12117_15_gram58.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram57_left = true :=
  Tree.checkToFrom_split_eq box12117_15_gram58_run box12117_15_gram58_left_eq box12117_15_gram58_right_eq box12117_15_gram59_checked box12117_15_gram64_checked

private def box12117_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram57_right.bind (run row12117Orientation.signs 8 0xa194917551878173879575b975987596))).map Grid.toRows)
private def box12117_15_gram67_run0 : Option (Grid 12) := box12117_15_gram67_run0Rows.map Grid.ofRows
private theorem box12117_15_gram67_run0_eq : (box12117_15_gram57_right.bind (run row12117Orientation.signs 8 0xa194917551878173879575b975987596)) = box12117_15_gram67_run0 := by decide +kernel

private theorem box12117_15_gram67_run : box12117_15_gram57_right.bind (run row12117Orientation.signs 8 0xa194917551878173879575b975987596) = box12117_15_gram67_run0 :=
  box12117_15_gram67_run0_eq

private def box12117_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram67_run0 0 0 5 11 (-93594154160702) false).map Grid.toRows)
private def box12117_15_gram67_left : Option (Grid 12) := box12117_15_gram67_leftRows.map Grid.ofRows
private theorem box12117_15_gram67_left_eq : splitChild? row12117Orientation.signs box12117_15_gram67_run0 0 0 5 11 (-93594154160702) false = box12117_15_gram67_left := by decide +kernel

private def box12117_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram67_run0 0 0 5 11 (-93594154160702) true).map Grid.toRows)
private def box12117_15_gram67_right : Option (Grid 12) := box12117_15_gram67_rightRows.map Grid.ofRows
private theorem box12117_15_gram67_right_eq : splitChild? row12117Orientation.signs box12117_15_gram67_run0 0 0 5 11 (-93594154160702) true = box12117_15_gram67_right := by decide +kernel

private def box12117_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram67_left.bind (run row12117Orientation.signs 15 0x754151a7519791a4a1945183517354ba53b8a187a976a8b5a7b5b8a5b495))).map Grid.toRows)
private def box12117_15_gram68_run0 : Option (Grid 12) := box12117_15_gram68_run0Rows.map Grid.ofRows
private theorem box12117_15_gram68_run0_eq : (box12117_15_gram67_left.bind (run row12117Orientation.signs 15 0x754151a7519791a4a1945183517354ba53b8a187a976a8b5a7b5b8a5b495)) = box12117_15_gram68_run0 := by decide +kernel

private theorem box12117_15_gram68_run : box12117_15_gram67_left.bind (run row12117Orientation.signs 15 0x754151a7519791a4a1945183517354ba53b8a187a976a8b5a7b5b8a5b495) = box12117_15_gram68_run0 :=
  box12117_15_gram68_run0_eq

def box12117_15_gram68 : Tree 12 := .close 15 0x754151a7519791a4a1945183517354ba53b8a187a976a8b5a7b5b8a5b495
private theorem box12117_15_gram68_checked : box12117_15_gram68.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram67_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram68_run (by decide +kernel)

private def box12117_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram67_right.bind (run row12117Orientation.signs 8 0x51a75197a1875187a7b5879575b9a8b5))).map Grid.toRows)
private def box12117_15_gram69_run0 : Option (Grid 12) := box12117_15_gram69_run0Rows.map Grid.ofRows
private theorem box12117_15_gram69_run0_eq : (box12117_15_gram67_right.bind (run row12117Orientation.signs 8 0x51a75197a1875187a7b5879575b9a8b5)) = box12117_15_gram69_run0 := by decide +kernel

private theorem box12117_15_gram69_run : box12117_15_gram67_right.bind (run row12117Orientation.signs 8 0x51a75197a1875187a7b5879575b9a8b5) = box12117_15_gram69_run0 :=
  box12117_15_gram69_run0_eq

def box12117_15_gram69 : Tree 12 := .close 8 0x51a75197a1875187a7b5879575b9a8b5
private theorem box12117_15_gram69_checked : box12117_15_gram69.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram67_right = true :=
  Tree.checkToFrom_close_eq box12117_15_gram69_run (by decide +kernel)

def box12117_15_gram67 : Tree 12 := .split 8 0xa194917551878173879575b975987596 5 11 (-93594154160702) box12117_15_gram68 box12117_15_gram69
private theorem box12117_15_gram67_checked : box12117_15_gram67.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram57_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram67_run box12117_15_gram67_left_eq box12117_15_gram67_right_eq box12117_15_gram68_checked box12117_15_gram69_checked

def box12117_15_gram57 : Tree 12 := .split 0 0x0 5 9 (-51243314361845) box12117_15_gram58 box12117_15_gram67
private theorem box12117_15_gram57_checked : box12117_15_gram57.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box12117_15_gram57_run box12117_15_gram57_left_eq box12117_15_gram57_right_eq box12117_15_gram58_checked box12117_15_gram67_checked

private def box12117_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram56_right.bind (run row12117Orientation.signs 15 0x958753879276a194817372b5879572959175517375b97596928565b982b5))).map Grid.toRows)
private def box12117_15_gram70_run0 : Option (Grid 12) := box12117_15_gram70_run0Rows.map Grid.ofRows
private theorem box12117_15_gram70_run0_eq : (box12117_15_gram56_right.bind (run row12117Orientation.signs 15 0x958753879276a194817372b5879572959175517375b97596928565b982b5)) = box12117_15_gram70_run0 := by decide +kernel

private theorem box12117_15_gram70_run : box12117_15_gram56_right.bind (run row12117Orientation.signs 15 0x958753879276a194817372b5879572959175517375b97596928565b982b5) = box12117_15_gram70_run0 :=
  box12117_15_gram70_run0_eq

private def box12117_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram70_run0 0 0 5 11 (-51115632689302) false).map Grid.toRows)
private def box12117_15_gram70_left : Option (Grid 12) := box12117_15_gram70_leftRows.map Grid.ofRows
private theorem box12117_15_gram70_left_eq : splitChild? row12117Orientation.signs box12117_15_gram70_run0 0 0 5 11 (-51115632689302) false = box12117_15_gram70_left := by decide +kernel

private def box12117_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram70_run0 0 0 5 11 (-51115632689302) true).map Grid.toRows)
private def box12117_15_gram70_right : Option (Grid 12) := box12117_15_gram70_rightRows.map Grid.ofRows
private theorem box12117_15_gram70_right_eq : splitChild? row12117Orientation.signs box12117_15_gram70_run0 0 0 5 11 (-51115632689302) true = box12117_15_gram70_right := by decide +kernel

private def box12117_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram70_left.bind (run row12117Orientation.signs 4 0x91755183517353b8))).map Grid.toRows)
private def box12117_15_gram71_run0 : Option (Grid 12) := box12117_15_gram71_run0Rows.map Grid.ofRows
private theorem box12117_15_gram71_run0_eq : (box12117_15_gram70_left.bind (run row12117Orientation.signs 4 0x91755183517353b8)) = box12117_15_gram71_run0 := by decide +kernel

private theorem box12117_15_gram71_run : box12117_15_gram70_left.bind (run row12117Orientation.signs 4 0x91755183517353b8) = box12117_15_gram71_run0 :=
  box12117_15_gram71_run0_eq

private def box12117_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram71_run0 0 0 5 9 (-52882214646097) false).map Grid.toRows)
private def box12117_15_gram71_left : Option (Grid 12) := box12117_15_gram71_leftRows.map Grid.ofRows
private theorem box12117_15_gram71_left_eq : splitChild? row12117Orientation.signs box12117_15_gram71_run0 0 0 5 9 (-52882214646097) false = box12117_15_gram71_left := by decide +kernel

private def box12117_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram71_run0 0 0 5 9 (-52882214646097) true).map Grid.toRows)
private def box12117_15_gram71_right : Option (Grid 12) := box12117_15_gram71_rightRows.map Grid.ofRows
private theorem box12117_15_gram71_right_eq : splitChild? row12117Orientation.signs box12117_15_gram71_run0 0 0 5 9 (-52882214646097) true = box12117_15_gram71_right := by decide +kernel

private def box12117_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram71_left.bind (run row12117Orientation.signs 12 0x75a1754151979175a1945198a7b59175517375b951985497))).map Grid.toRows)
private def box12117_15_gram72_run0 : Option (Grid 12) := box12117_15_gram72_run0Rows.map Grid.ofRows
private theorem box12117_15_gram72_run0_eq : (box12117_15_gram71_left.bind (run row12117Orientation.signs 12 0x75a1754151979175a1945198a7b59175517375b951985497)) = box12117_15_gram72_run0 := by decide +kernel

private theorem box12117_15_gram72_run : box12117_15_gram71_left.bind (run row12117Orientation.signs 12 0x75a1754151979175a1945198a7b59175517375b951985497) = box12117_15_gram72_run0 :=
  box12117_15_gram72_run0_eq

def box12117_15_gram72 : Tree 12 := .close 12 0x75a1754151979175a1945198a7b59175517375b951985497
private theorem box12117_15_gram72_checked : box12117_15_gram72.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram72_run (by decide +kernel)

private def box12117_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram71_right.bind (run row12117Orientation.signs 2 0x75b97598))).map Grid.toRows)
private def box12117_15_gram73_run0 : Option (Grid 12) := box12117_15_gram73_run0Rows.map Grid.ofRows
private theorem box12117_15_gram73_run0_eq : (box12117_15_gram71_right.bind (run row12117Orientation.signs 2 0x75b97598)) = box12117_15_gram73_run0 := by decide +kernel

private theorem box12117_15_gram73_run : box12117_15_gram71_right.bind (run row12117Orientation.signs 2 0x75b97598) = box12117_15_gram73_run0 :=
  box12117_15_gram73_run0_eq

def box12117_15_gram73 : Tree 12 := .close 2 0x75b97598
private theorem box12117_15_gram73_checked : box12117_15_gram73.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box12117_15_gram73_run (by decide +kernel)

def box12117_15_gram71 : Tree 12 := .split 4 0x91755183517353b8 5 9 (-52882214646097) box12117_15_gram72 box12117_15_gram73
private theorem box12117_15_gram71_checked : box12117_15_gram71.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram70_left = true :=
  Tree.checkToFrom_split_eq box12117_15_gram71_run box12117_15_gram71_left_eq box12117_15_gram71_right_eq box12117_15_gram72_checked box12117_15_gram73_checked

private def box12117_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram70_right.bind (run row12117Orientation.signs 25 0x72307210321021b9b197b2957195b1759175b1a45174517395b253b2703221305120321075b95497219774a67296a7b592b5))).map Grid.toRows)
private def box12117_15_gram74_run0 : Option (Grid 12) := box12117_15_gram74_run0Rows.map Grid.ofRows
private theorem box12117_15_gram74_run0_eq : (box12117_15_gram70_right.bind (run row12117Orientation.signs 25 0x72307210321021b9b197b2957195b1759175b1a45174517395b253b2703221305120321075b95497219774a67296a7b592b5)) = box12117_15_gram74_run0 := by decide +kernel

private theorem box12117_15_gram74_run : box12117_15_gram70_right.bind (run row12117Orientation.signs 25 0x72307210321021b9b197b2957195b1759175b1a45174517395b253b2703221305120321075b95497219774a67296a7b592b5) = box12117_15_gram74_run0 :=
  box12117_15_gram74_run0_eq

def box12117_15_gram74 : Tree 12 := .close 25 0x72307210321021b9b197b2957195b1759175b1a45174517395b253b2703221305120321075b95497219774a67296a7b592b5
private theorem box12117_15_gram74_checked : box12117_15_gram74.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram70_right = true :=
  Tree.checkToFrom_close_eq box12117_15_gram74_run (by decide +kernel)

def box12117_15_gram70 : Tree 12 := .split 15 0x958753879276a194817372b5879572959175517375b97596928565b982b5 5 11 (-51115632689302) box12117_15_gram71 box12117_15_gram74
private theorem box12117_15_gram70_checked : box12117_15_gram70.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram70_run box12117_15_gram70_left_eq box12117_15_gram70_right_eq box12117_15_gram71_checked box12117_15_gram74_checked

def box12117_15_gram56 : Tree 12 := .split 1 0x7598 5 11 (-72354893425002) box12117_15_gram57 box12117_15_gram70
private theorem box12117_15_gram56_checked : box12117_15_gram56.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram56_run box12117_15_gram56_left_eq box12117_15_gram56_right_eq box12117_15_gram57_checked box12117_15_gram70_checked

def box12117_15_gram14 : Tree 12 := .split 0 0x0 5 9 (-72610256770087) box12117_15_gram15 box12117_15_gram56
theorem box12117_15_gram14_checked : box12117_15_gram14.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram14_run box12117_15_gram14_left_eq box12117_15_gram14_right_eq box12117_15_gram15_checked box12117_15_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
