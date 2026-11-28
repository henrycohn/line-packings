module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box14.Bounds

/-! # Gram checks for row 12117 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12117_14_gram12_run : box12117_14_gram8_right.bind (run row12117Orientation.signs 0 0x0) = box12117_14_gram8_right :=
  run_from_zero row12117Orientation.signs 0 box12117_14_gram8_right

private def box12117_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram8_right 0 0 5 9 (-72029283308754) false).map Grid.toRows)
private def box12117_14_gram12_left : Option (Grid 12) := box12117_14_gram12_leftRows.map Grid.ofRows
private theorem box12117_14_gram12_left_eq : splitChild? row12117Orientation.signs box12117_14_gram8_right 0 0 5 9 (-72029283308754) false = box12117_14_gram12_left := by decide +kernel

private def box12117_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram8_right 0 0 5 9 (-72029283308754) true).map Grid.toRows)
private def box12117_14_gram12_right : Option (Grid 12) := box12117_14_gram12_rightRows.map Grid.ofRows
private theorem box12117_14_gram12_right_eq : splitChild? row12117Orientation.signs box12117_14_gram8_right 0 0 5 9 (-72029283308754) true = box12117_14_gram12_right := by decide +kernel

private theorem box12117_14_gram13_run : box12117_14_gram12_left.bind (run row12117Orientation.signs 0 0x0) = box12117_14_gram12_left :=
  run_from_zero row12117Orientation.signs 0 box12117_14_gram12_left

private def box12117_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram12_left 0 0 5 11 (-72016976482320) false).map Grid.toRows)
private def box12117_14_gram13_left : Option (Grid 12) := box12117_14_gram13_leftRows.map Grid.ofRows
private theorem box12117_14_gram13_left_eq : splitChild? row12117Orientation.signs box12117_14_gram12_left 0 0 5 11 (-72016976482320) false = box12117_14_gram13_left := by decide +kernel

private def box12117_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram12_left 0 0 5 11 (-72016976482320) true).map Grid.toRows)
private def box12117_14_gram13_right : Option (Grid 12) := box12117_14_gram13_rightRows.map Grid.ofRows
private theorem box12117_14_gram13_right_eq : splitChild? row12117Orientation.signs box12117_14_gram12_left 0 0 5 11 (-72016976482320) true = box12117_14_gram13_right := by decide +kernel

private theorem box12117_14_gram14_run : box12117_14_gram13_left.bind (run row12117Orientation.signs 0 0x0) = box12117_14_gram13_left :=
  run_from_zero row12117Orientation.signs 0 box12117_14_gram13_left

private def box12117_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram13_left 0 0 5 9 (-93654743833776) false).map Grid.toRows)
private def box12117_14_gram14_left : Option (Grid 12) := box12117_14_gram14_leftRows.map Grid.ofRows
private theorem box12117_14_gram14_left_eq : splitChild? row12117Orientation.signs box12117_14_gram13_left 0 0 5 9 (-93654743833776) false = box12117_14_gram14_left := by decide +kernel

private def box12117_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram13_left 0 0 5 9 (-93654743833776) true).map Grid.toRows)
private def box12117_14_gram14_right : Option (Grid 12) := box12117_14_gram14_rightRows.map Grid.ofRows
private theorem box12117_14_gram14_right_eq : splitChild? row12117Orientation.signs box12117_14_gram13_left 0 0 5 9 (-93654743833776) true = box12117_14_gram14_right := by decide +kernel

private def box12117_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram14_left.bind (run row12117Orientation.signs 6 0xa96454ba75b974b964b9b495))).map Grid.toRows)
private def box12117_14_gram15_run0 : Option (Grid 12) := box12117_14_gram15_run0Rows.map Grid.ofRows
private theorem box12117_14_gram15_run0_eq : (box12117_14_gram14_left.bind (run row12117Orientation.signs 6 0xa96454ba75b974b964b9b495)) = box12117_14_gram15_run0 := by decide +kernel

private theorem box12117_14_gram15_run : box12117_14_gram14_left.bind (run row12117Orientation.signs 6 0xa96454ba75b974b964b9b495) = box12117_14_gram15_run0 :=
  box12117_14_gram15_run0_eq

private def box12117_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram15_run0 0 0 5 11 (-93636283594125) false).map Grid.toRows)
private def box12117_14_gram15_left : Option (Grid 12) := box12117_14_gram15_leftRows.map Grid.ofRows
private theorem box12117_14_gram15_left_eq : splitChild? row12117Orientation.signs box12117_14_gram15_run0 0 0 5 11 (-93636283594125) false = box12117_14_gram15_left := by decide +kernel

private def box12117_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram15_run0 0 0 5 11 (-93636283594125) true).map Grid.toRows)
private def box12117_14_gram15_right : Option (Grid 12) := box12117_14_gram15_rightRows.map Grid.ofRows
private theorem box12117_14_gram15_right_eq : splitChild? row12117Orientation.signs box12117_14_gram15_run0 0 0 5 11 (-93636283594125) true = box12117_14_gram15_right := by decide +kernel

private def box12117_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram15_left.bind (run row12117Orientation.signs 8 0x312021977296917474b992b572b5b495))).map Grid.toRows)
private def box12117_14_gram16_run0 : Option (Grid 12) := box12117_14_gram16_run0Rows.map Grid.ofRows
private theorem box12117_14_gram16_run0_eq : (box12117_14_gram15_left.bind (run row12117Orientation.signs 8 0x312021977296917474b992b572b5b495)) = box12117_14_gram16_run0 := by decide +kernel

private theorem box12117_14_gram16_run : box12117_14_gram15_left.bind (run row12117Orientation.signs 8 0x312021977296917474b992b572b5b495) = box12117_14_gram16_run0 :=
  box12117_14_gram16_run0_eq

def box12117_14_gram16 : Tree 12 := .close 8 0x312021977296917474b992b572b5b495
private theorem box12117_14_gram16_checked : box12117_14_gram16.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box12117_14_gram16_run (by decide +kernel)

private def box12117_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram15_right.bind (run row12117Orientation.signs 4 0xa7b9a796a9b572b5))).map Grid.toRows)
private def box12117_14_gram17_run0 : Option (Grid 12) := box12117_14_gram17_run0Rows.map Grid.ofRows
private theorem box12117_14_gram17_run0_eq : (box12117_14_gram15_right.bind (run row12117Orientation.signs 4 0xa7b9a796a9b572b5)) = box12117_14_gram17_run0 := by decide +kernel

private theorem box12117_14_gram17_run : box12117_14_gram15_right.bind (run row12117Orientation.signs 4 0xa7b9a796a9b572b5) = box12117_14_gram17_run0 :=
  box12117_14_gram17_run0_eq

private def box12117_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram17_run0 0 0 5 9 (-104467474096287) false).map Grid.toRows)
private def box12117_14_gram17_left : Option (Grid 12) := box12117_14_gram17_leftRows.map Grid.ofRows
private theorem box12117_14_gram17_left_eq : splitChild? row12117Orientation.signs box12117_14_gram17_run0 0 0 5 9 (-104467474096287) false = box12117_14_gram17_left := by decide +kernel

private def box12117_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram17_run0 0 0 5 9 (-104467474096287) true).map Grid.toRows)
private def box12117_14_gram17_right : Option (Grid 12) := box12117_14_gram17_rightRows.map Grid.ofRows
private theorem box12117_14_gram17_right_eq : splitChild? row12117Orientation.signs box12117_14_gram17_run0 0 0 5 9 (-104467474096287) true = box12117_14_gram17_right := by decide +kernel

private def box12117_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram17_left.bind (run row12117Orientation.signs 25 0x6031632121306120321063b72197b38761a4a19461949174879591a47594a964607275b974b964b9a1977296a9b592b5b495))).map Grid.toRows)
private def box12117_14_gram18_run0 : Option (Grid 12) := box12117_14_gram18_run0Rows.map Grid.ofRows
private theorem box12117_14_gram18_run0_eq : (box12117_14_gram17_left.bind (run row12117Orientation.signs 25 0x6031632121306120321063b72197b38761a4a19461949174879591a47594a964607275b974b964b9a1977296a9b592b5b495)) = box12117_14_gram18_run0 := by decide +kernel

private theorem box12117_14_gram18_run : box12117_14_gram17_left.bind (run row12117Orientation.signs 25 0x6031632121306120321063b72197b38761a4a19461949174879591a47594a964607275b974b964b9a1977296a9b592b5b495) = box12117_14_gram18_run0 :=
  box12117_14_gram18_run0_eq

def box12117_14_gram18 : Tree 12 := .close 25 0x6031632121306120321063b72197b38761a4a19461949174879591a47594a964607275b974b964b9a1977296a9b592b5b495
private theorem box12117_14_gram18_checked : box12117_14_gram18.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box12117_14_gram18_run (by decide +kernel)

private def box12117_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram17_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_14_gram19_run0 : Option (Grid 12) := box12117_14_gram19_run0Rows.map Grid.ofRows
private theorem box12117_14_gram19_run0_eq : (box12117_14_gram17_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_14_gram19_run0 := by decide +kernel

private theorem box12117_14_gram19_run : box12117_14_gram17_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_14_gram19_run0 :=
  box12117_14_gram19_run0_eq

private def box12117_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram19_run0 0 0 5 11 (-82826630038223) false).map Grid.toRows)
private def box12117_14_gram19_left : Option (Grid 12) := box12117_14_gram19_leftRows.map Grid.ofRows
private theorem box12117_14_gram19_left_eq : splitChild? row12117Orientation.signs box12117_14_gram19_run0 0 0 5 11 (-82826630038223) false = box12117_14_gram19_left := by decide +kernel

private def box12117_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram19_run0 0 0 5 11 (-82826630038223) true).map Grid.toRows)
private def box12117_14_gram19_right : Option (Grid 12) := box12117_14_gram19_rightRows.map Grid.ofRows
private theorem box12117_14_gram19_right_eq : splitChild? row12117Orientation.signs box12117_14_gram19_run0 0 0 5 11 (-82826630038223) true = box12117_14_gram19_right := by decide +kernel

private def box12117_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram19_left.bind (run row12117Orientation.signs 32 0x632121306120321063b721b5b1a461a4a194619491745174b372b1725132213032105197b1a491a451a421744297a197a7b542b591a4a964607254ba75b974b964b953b8a19742b6a7967296a9b592b5b495))).map Grid.toRows)
private def box12117_14_gram20_run0 : Option (Grid 12) := box12117_14_gram20_run0Rows.map Grid.ofRows
private theorem box12117_14_gram20_run0_eq : (box12117_14_gram19_left.bind (run row12117Orientation.signs 32 0x632121306120321063b721b5b1a461a4a194619491745174b372b1725132213032105197b1a491a451a421744297a197a7b542b591a4a964607254ba75b974b964b953b8a19742b6a7967296a9b592b5b495)) = box12117_14_gram20_run0 := by decide +kernel

private def box12117_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram20_run0.bind (run row12117Orientation.signs 9 0x632121306120321063b721b5b1a461a4a194))).map Grid.toRows)
private def box12117_14_gram20_run32 : Option (Grid 12) := box12117_14_gram20_run32Rows.map Grid.ofRows
private theorem box12117_14_gram20_run32_eq : (box12117_14_gram20_run0.bind (run row12117Orientation.signs 9 0x632121306120321063b721b5b1a461a4a194)) = box12117_14_gram20_run32 := by decide +kernel

private theorem box12117_14_gram20_run : box12117_14_gram19_left.bind (run row12117Orientation.signs 41 0x632121306120321063b721b5b1a461a4a194619491745174b372b1725132213032105197b1a491a451a421744297a197a7b542b591a4a964607254ba75b974b964b953b8a19742b6a7967296a9b592b5b495) = box12117_14_gram20_run32 :=
  run_from_eq row12117Orientation.signs 32 9 0x632121306120321063b721b5b1a461a4a194619491745174b372b1725132213032105197b1a491a451a421744297a197a7b542b591a4a964607254ba75b974b964b953b8a19742b6a7967296a9b592b5b495 box12117_14_gram20_run0_eq (box12117_14_gram20_run32_eq)

def box12117_14_gram20 : Tree 12 := .close 41 0x632121306120321063b721b5b1a461a4a194619491745174b372b1725132213032105197b1a491a451a421744297a197a7b542b591a4a964607254ba75b974b964b953b8a19742b6a7967296a9b592b5b495
private theorem box12117_14_gram20_checked : box12117_14_gram20.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box12117_14_gram20_run (by decide +kernel)

private def box12117_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram19_right.bind (run row12117Orientation.signs 17 0x312021a5a18551745197a2b591a451a4517375b953b8a2b8a197a9b5a8b582b5b895))).map Grid.toRows)
private def box12117_14_gram21_run0 : Option (Grid 12) := box12117_14_gram21_run0Rows.map Grid.ofRows
private theorem box12117_14_gram21_run0_eq : (box12117_14_gram19_right.bind (run row12117Orientation.signs 17 0x312021a5a18551745197a2b591a451a4517375b953b8a2b8a197a9b5a8b582b5b895)) = box12117_14_gram21_run0 := by decide +kernel

private theorem box12117_14_gram21_run : box12117_14_gram19_right.bind (run row12117Orientation.signs 17 0x312021a5a18551745197a2b591a451a4517375b953b8a2b8a197a9b5a8b582b5b895) = box12117_14_gram21_run0 :=
  box12117_14_gram21_run0_eq

def box12117_14_gram21 : Tree 12 := .close 17 0x312021a5a18551745197a2b591a451a4517375b953b8a2b8a197a9b5a8b582b5b895
private theorem box12117_14_gram21_checked : box12117_14_gram21.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box12117_14_gram21_run (by decide +kernel)

def box12117_14_gram19 : Tree 12 := .split 1 0x7596 5 11 (-82826630038223) box12117_14_gram20 box12117_14_gram21
private theorem box12117_14_gram19_checked : box12117_14_gram19.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box12117_14_gram19_run box12117_14_gram19_left_eq box12117_14_gram19_right_eq box12117_14_gram20_checked box12117_14_gram21_checked

def box12117_14_gram17 : Tree 12 := .split 4 0xa7b9a796a9b572b5 5 9 (-104467474096287) box12117_14_gram18 box12117_14_gram19
private theorem box12117_14_gram17_checked : box12117_14_gram17.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box12117_14_gram17_run box12117_14_gram17_left_eq box12117_14_gram17_right_eq box12117_14_gram18_checked box12117_14_gram19_checked

def box12117_14_gram15 : Tree 12 := .split 6 0xa96454ba75b974b964b9b495 5 11 (-93636283594125) box12117_14_gram16 box12117_14_gram17
private theorem box12117_14_gram15_checked : box12117_14_gram15.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box12117_14_gram15_run box12117_14_gram15_left_eq box12117_14_gram15_right_eq box12117_14_gram16_checked box12117_14_gram17_checked

private def box12117_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram14_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_14_gram22_run0 : Option (Grid 12) := box12117_14_gram22_run0Rows.map Grid.ofRows
private theorem box12117_14_gram22_run0_eq : (box12117_14_gram14_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_14_gram22_run0 := by decide +kernel

private theorem box12117_14_gram22_run : box12117_14_gram14_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_14_gram22_run0 :=
  box12117_14_gram22_run0_eq

private def box12117_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram22_run0 0 0 5 11 (-93636283594125) false).map Grid.toRows)
private def box12117_14_gram22_left : Option (Grid 12) := box12117_14_gram22_leftRows.map Grid.ofRows
private theorem box12117_14_gram22_left_eq : splitChild? row12117Orientation.signs box12117_14_gram22_run0 0 0 5 11 (-93636283594125) false = box12117_14_gram22_left := by decide +kernel

private def box12117_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram22_run0 0 0 5 11 (-93636283594125) true).map Grid.toRows)
private def box12117_14_gram22_right : Option (Grid 12) := box12117_14_gram22_rightRows.map Grid.ofRows
private theorem box12117_14_gram22_right_eq : splitChild? row12117Orientation.signs box12117_14_gram22_run0 0 0 5 11 (-93636283594125) true = box12117_14_gram22_right := by decide +kernel

private def box12117_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram22_left.bind (run row12117Orientation.signs 3 0x728575b982b5))).map Grid.toRows)
private def box12117_14_gram23_run0 : Option (Grid 12) := box12117_14_gram23_run0Rows.map Grid.ofRows
private theorem box12117_14_gram23_run0_eq : (box12117_14_gram22_left.bind (run row12117Orientation.signs 3 0x728575b982b5)) = box12117_14_gram23_run0 := by decide +kernel

private theorem box12117_14_gram23_run : box12117_14_gram22_left.bind (run row12117Orientation.signs 3 0x728575b982b5) = box12117_14_gram23_run0 :=
  box12117_14_gram23_run0_eq

private def box12117_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram23_run0 0 0 5 9 (-82842013571265) false).map Grid.toRows)
private def box12117_14_gram23_left : Option (Grid 12) := box12117_14_gram23_leftRows.map Grid.ofRows
private theorem box12117_14_gram23_left_eq : splitChild? row12117Orientation.signs box12117_14_gram23_run0 0 0 5 9 (-82842013571265) false = box12117_14_gram23_left := by decide +kernel

private def box12117_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram23_run0 0 0 5 9 (-82842013571265) true).map Grid.toRows)
private def box12117_14_gram23_right : Option (Grid 12) := box12117_14_gram23_rightRows.map Grid.ofRows
private theorem box12117_14_gram23_right_eq : splitChild? row12117Orientation.signs box12117_14_gram23_run0 0 0 5 9 (-82842013571265) true = box12117_14_gram23_right := by decide +kernel

private def box12117_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram23_left.bind (run row12117Orientation.signs 18 0x3041436242712130321063b7b3722130321021744297429554ba74b942b6729692b5b495))).map Grid.toRows)
private def box12117_14_gram24_run0 : Option (Grid 12) := box12117_14_gram24_run0Rows.map Grid.ofRows
private theorem box12117_14_gram24_run0_eq : (box12117_14_gram23_left.bind (run row12117Orientation.signs 18 0x3041436242712130321063b7b3722130321021744297429554ba74b942b6729692b5b495)) = box12117_14_gram24_run0 := by decide +kernel

private theorem box12117_14_gram24_run : box12117_14_gram23_left.bind (run row12117Orientation.signs 18 0x3041436242712130321063b7b3722130321021744297429554ba74b942b6729692b5b495) = box12117_14_gram24_run0 :=
  box12117_14_gram24_run0_eq

def box12117_14_gram24 : Tree 12 := .close 18 0x3041436242712130321063b7b3722130321021744297429554ba74b942b6729692b5b495
private theorem box12117_14_gram24_checked : box12117_14_gram24.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box12117_14_gram24_run (by decide +kernel)

private def box12117_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram23_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_14_gram25_run0 : Option (Grid 12) := box12117_14_gram25_run0Rows.map Grid.ofRows
private theorem box12117_14_gram25_run0_eq : (box12117_14_gram23_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_14_gram25_run0 := by decide +kernel

private theorem box12117_14_gram25_run : box12117_14_gram23_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_14_gram25_run0 :=
  box12117_14_gram25_run0_eq

private def box12117_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram25_run0 0 0 5 11 (-104445937150028) false).map Grid.toRows)
private def box12117_14_gram25_left : Option (Grid 12) := box12117_14_gram25_leftRows.map Grid.ofRows
private theorem box12117_14_gram25_left_eq : splitChild? row12117Orientation.signs box12117_14_gram25_run0 0 0 5 11 (-104445937150028) false = box12117_14_gram25_left := by decide +kernel

private def box12117_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram25_run0 0 0 5 11 (-104445937150028) true).map Grid.toRows)
private def box12117_14_gram25_right : Option (Grid 12) := box12117_14_gram25_rightRows.map Grid.ofRows
private theorem box12117_14_gram25_right_eq : splitChild? row12117Orientation.signs box12117_14_gram25_run0 0 0 5 11 (-104445937150028) true = box12117_14_gram25_right := by decide +kernel

private def box12117_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram25_left.bind (run row12117Orientation.signs 30 0x6031632121306120321063b7219761a4619491742130a197926591a4a964b372607265b974b964b932b8a197a7967296a9b5a7b592b582b5b8a5b495))).map Grid.toRows)
private def box12117_14_gram26_run0 : Option (Grid 12) := box12117_14_gram26_run0Rows.map Grid.ofRows
private theorem box12117_14_gram26_run0_eq : (box12117_14_gram25_left.bind (run row12117Orientation.signs 30 0x6031632121306120321063b7219761a4619491742130a197926591a4a964b372607265b974b964b932b8a197a7967296a9b5a7b592b582b5b8a5b495)) = box12117_14_gram26_run0 := by decide +kernel

private theorem box12117_14_gram26_run : box12117_14_gram25_left.bind (run row12117Orientation.signs 30 0x6031632121306120321063b7219761a4619491742130a197926591a4a964b372607265b974b964b932b8a197a7967296a9b5a7b592b582b5b8a5b495) = box12117_14_gram26_run0 :=
  box12117_14_gram26_run0_eq

def box12117_14_gram26 : Tree 12 := .close 30 0x6031632121306120321063b7219761a4619491742130a197926591a4a964b372607265b974b964b932b8a197a7967296a9b5a7b592b582b5b8a5b495
private theorem box12117_14_gram26_checked : box12117_14_gram26.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box12117_14_gram26_run (by decide +kernel)

private def box12117_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram25_right.bind (run row12117Orientation.signs 10 0x5198519791a4a19791a4a7b975b9a197a9b5a7b5))).map Grid.toRows)
private def box12117_14_gram27_run0 : Option (Grid 12) := box12117_14_gram27_run0Rows.map Grid.ofRows
private theorem box12117_14_gram27_run0_eq : (box12117_14_gram25_right.bind (run row12117Orientation.signs 10 0x5198519791a4a19791a4a7b975b9a197a9b5a7b5)) = box12117_14_gram27_run0 := by decide +kernel

private theorem box12117_14_gram27_run : box12117_14_gram25_right.bind (run row12117Orientation.signs 10 0x5198519791a4a19791a4a7b975b9a197a9b5a7b5) = box12117_14_gram27_run0 :=
  box12117_14_gram27_run0_eq

def box12117_14_gram27 : Tree 12 := .close 10 0x5198519791a4a19791a4a7b975b9a197a9b5a7b5
private theorem box12117_14_gram27_checked : box12117_14_gram27.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box12117_14_gram27_run (by decide +kernel)

def box12117_14_gram25 : Tree 12 := .split 1 0x7596 5 11 (-104445937150028) box12117_14_gram26 box12117_14_gram27
private theorem box12117_14_gram25_checked : box12117_14_gram25.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box12117_14_gram25_run box12117_14_gram25_left_eq box12117_14_gram25_right_eq box12117_14_gram26_checked box12117_14_gram27_checked

def box12117_14_gram23 : Tree 12 := .split 3 0x728575b982b5 5 9 (-82842013571265) box12117_14_gram24 box12117_14_gram25
private theorem box12117_14_gram23_checked : box12117_14_gram23.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box12117_14_gram23_run box12117_14_gram23_left_eq box12117_14_gram23_right_eq box12117_14_gram24_checked box12117_14_gram25_checked

private theorem box12117_14_gram28_run : box12117_14_gram22_right.bind (run row12117Orientation.signs 0 0x0) = box12117_14_gram22_right :=
  run_from_zero row12117Orientation.signs 0 box12117_14_gram22_right

private def box12117_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram22_right 0 0 5 9 (-82842013571265) false).map Grid.toRows)
private def box12117_14_gram28_left : Option (Grid 12) := box12117_14_gram28_leftRows.map Grid.ofRows
private theorem box12117_14_gram28_left_eq : splitChild? row12117Orientation.signs box12117_14_gram22_right 0 0 5 9 (-82842013571265) false = box12117_14_gram28_left := by decide +kernel

private def box12117_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram22_right 0 0 5 9 (-82842013571265) true).map Grid.toRows)
private def box12117_14_gram28_right : Option (Grid 12) := box12117_14_gram28_rightRows.map Grid.ofRows
private theorem box12117_14_gram28_right_eq : splitChild? row12117Orientation.signs box12117_14_gram22_right 0 0 5 9 (-82842013571265) true = box12117_14_gram28_right := by decide +kernel

private def box12117_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram28_left.bind (run row12117Orientation.signs 32 0x654151ba51985197b176a176b1a461a4619491746152a19791a45174a197519791a451a4a19791a4a19791a4a197a7b5517354ba75b965b974b953b8a9b5b895b495))).map Grid.toRows)
private def box12117_14_gram29_run0 : Option (Grid 12) := box12117_14_gram29_run0Rows.map Grid.ofRows
private theorem box12117_14_gram29_run0_eq : (box12117_14_gram28_left.bind (run row12117Orientation.signs 32 0x654151ba51985197b176a176b1a461a4619491746152a19791a45174a197519791a451a4a19791a4a19791a4a197a7b5517354ba75b965b974b953b8a9b5b895b495)) = box12117_14_gram29_run0 := by decide +kernel

private def box12117_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram29_run0.bind (run row12117Orientation.signs 1 0x6541))).map Grid.toRows)
private def box12117_14_gram29_run32 : Option (Grid 12) := box12117_14_gram29_run32Rows.map Grid.ofRows
private theorem box12117_14_gram29_run32_eq : (box12117_14_gram29_run0.bind (run row12117Orientation.signs 1 0x6541)) = box12117_14_gram29_run32 := by decide +kernel

private theorem box12117_14_gram29_run : box12117_14_gram28_left.bind (run row12117Orientation.signs 33 0x654151ba51985197b176a176b1a461a4619491746152a19791a45174a197519791a451a4a19791a4a19791a4a197a7b5517354ba75b965b974b953b8a9b5b895b495) = box12117_14_gram29_run32 :=
  run_from_eq row12117Orientation.signs 32 1 0x654151ba51985197b176a176b1a461a4619491746152a19791a45174a197519791a451a4a19791a4a19791a4a197a7b5517354ba75b965b974b953b8a9b5b895b495 box12117_14_gram29_run0_eq (box12117_14_gram29_run32_eq)

def box12117_14_gram29 : Tree 12 := .close 33 0x654151ba51985197b176a176b1a461a4619491746152a19791a45174a197519791a451a4a19791a4a19791a4a197a7b5517354ba75b965b974b953b8a9b5b895b495
private theorem box12117_14_gram29_checked : box12117_14_gram29.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box12117_14_gram29_run (by decide +kernel)

private def box12117_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram28_right.bind (run row12117Orientation.signs 6 0xa1949175517375b953b8b895))).map Grid.toRows)
private def box12117_14_gram30_run0 : Option (Grid 12) := box12117_14_gram30_run0Rows.map Grid.ofRows
private theorem box12117_14_gram30_run0_eq : (box12117_14_gram28_right.bind (run row12117Orientation.signs 6 0xa1949175517375b953b8b895)) = box12117_14_gram30_run0 := by decide +kernel

private theorem box12117_14_gram30_run : box12117_14_gram28_right.bind (run row12117Orientation.signs 6 0xa1949175517375b953b8b895) = box12117_14_gram30_run0 :=
  box12117_14_gram30_run0_eq

private def box12117_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram30_run0 0 0 5 11 (-82826630038223) false).map Grid.toRows)
private def box12117_14_gram30_left : Option (Grid 12) := box12117_14_gram30_leftRows.map Grid.ofRows
private theorem box12117_14_gram30_left_eq : splitChild? row12117Orientation.signs box12117_14_gram30_run0 0 0 5 11 (-82826630038223) false = box12117_14_gram30_left := by decide +kernel

private def box12117_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram30_run0 0 0 5 11 (-82826630038223) true).map Grid.toRows)
private def box12117_14_gram30_right : Option (Grid 12) := box12117_14_gram30_rightRows.map Grid.ofRows
private theorem box12117_14_gram30_right_eq : splitChild? row12117Orientation.signs box12117_14_gram30_run0 0 0 5 11 (-82826630038223) true = box12117_14_gram30_right := by decide +kernel

private def box12117_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram30_left.bind (run row12117Orientation.signs 10 0x719591a451a4a19454ba91a7a197a9b5a7b5b495))).map Grid.toRows)
private def box12117_14_gram31_run0 : Option (Grid 12) := box12117_14_gram31_run0Rows.map Grid.ofRows
private theorem box12117_14_gram31_run0_eq : (box12117_14_gram30_left.bind (run row12117Orientation.signs 10 0x719591a451a4a19454ba91a7a197a9b5a7b5b495)) = box12117_14_gram31_run0 := by decide +kernel

private theorem box12117_14_gram31_run : box12117_14_gram30_left.bind (run row12117Orientation.signs 10 0x719591a451a4a19454ba91a7a197a9b5a7b5b495) = box12117_14_gram31_run0 :=
  box12117_14_gram31_run0_eq

def box12117_14_gram31 : Tree 12 := .close 10 0x719591a451a4a19454ba91a7a197a9b5a7b5b495
private theorem box12117_14_gram31_checked : box12117_14_gram31.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box12117_14_gram31_run (by decide +kernel)

private def box12117_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram30_right.bind (run row12117Orientation.signs 8 0x917591a451a4517375b9a197a9b5a7b5))).map Grid.toRows)
private def box12117_14_gram32_run0 : Option (Grid 12) := box12117_14_gram32_run0Rows.map Grid.ofRows
private theorem box12117_14_gram32_run0_eq : (box12117_14_gram30_right.bind (run row12117Orientation.signs 8 0x917591a451a4517375b9a197a9b5a7b5)) = box12117_14_gram32_run0 := by decide +kernel

private theorem box12117_14_gram32_run : box12117_14_gram30_right.bind (run row12117Orientation.signs 8 0x917591a451a4517375b9a197a9b5a7b5) = box12117_14_gram32_run0 :=
  box12117_14_gram32_run0_eq

def box12117_14_gram32 : Tree 12 := .close 8 0x917591a451a4517375b9a197a9b5a7b5
private theorem box12117_14_gram32_checked : box12117_14_gram32.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box12117_14_gram32_run (by decide +kernel)

def box12117_14_gram30 : Tree 12 := .split 6 0xa1949175517375b953b8b895 5 11 (-82826630038223) box12117_14_gram31 box12117_14_gram32
private theorem box12117_14_gram30_checked : box12117_14_gram30.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box12117_14_gram30_run box12117_14_gram30_left_eq box12117_14_gram30_right_eq box12117_14_gram31_checked box12117_14_gram32_checked

def box12117_14_gram28 : Tree 12 := .split 0 0x0 5 9 (-82842013571265) box12117_14_gram29 box12117_14_gram30
private theorem box12117_14_gram28_checked : box12117_14_gram28.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box12117_14_gram28_run box12117_14_gram28_left_eq box12117_14_gram28_right_eq box12117_14_gram29_checked box12117_14_gram30_checked

def box12117_14_gram22 : Tree 12 := .split 1 0x7596 5 11 (-93636283594125) box12117_14_gram23 box12117_14_gram28
private theorem box12117_14_gram22_checked : box12117_14_gram22.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box12117_14_gram22_run box12117_14_gram22_left_eq box12117_14_gram22_right_eq box12117_14_gram23_checked box12117_14_gram28_checked

def box12117_14_gram14 : Tree 12 := .split 0 0x0 5 9 (-93654743833776) box12117_14_gram15 box12117_14_gram22
private theorem box12117_14_gram14_checked : box12117_14_gram14.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box12117_14_gram14_run box12117_14_gram14_left_eq box12117_14_gram14_right_eq box12117_14_gram15_checked box12117_14_gram22_checked

private theorem box12117_14_gram33_run : box12117_14_gram13_right.bind (run row12117Orientation.signs 0 0x0) = box12117_14_gram13_right :=
  run_from_zero row12117Orientation.signs 0 box12117_14_gram13_right

private def box12117_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram13_right 0 0 5 9 (-93654743833776) false).map Grid.toRows)
private def box12117_14_gram33_left : Option (Grid 12) := box12117_14_gram33_leftRows.map Grid.ofRows
private theorem box12117_14_gram33_left_eq : splitChild? row12117Orientation.signs box12117_14_gram13_right 0 0 5 9 (-93654743833776) false = box12117_14_gram33_left := by decide +kernel

private def box12117_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram13_right 0 0 5 9 (-93654743833776) true).map Grid.toRows)
private def box12117_14_gram33_right : Option (Grid 12) := box12117_14_gram33_rightRows.map Grid.ofRows
private theorem box12117_14_gram33_right_eq : splitChild? row12117Orientation.signs box12117_14_gram13_right 0 0 5 9 (-93654743833776) true = box12117_14_gram33_right := by decide +kernel

private def box12117_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram33_left.bind (run row12117Orientation.signs 2 0x759665b9))).map Grid.toRows)
private def box12117_14_gram34_run0 : Option (Grid 12) := box12117_14_gram34_run0Rows.map Grid.ofRows
private theorem box12117_14_gram34_run0_eq : (box12117_14_gram33_left.bind (run row12117Orientation.signs 2 0x759665b9)) = box12117_14_gram34_run0 := by decide +kernel

private theorem box12117_14_gram34_run : box12117_14_gram33_left.bind (run row12117Orientation.signs 2 0x759665b9) = box12117_14_gram34_run0 :=
  box12117_14_gram34_run0_eq

private def box12117_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram34_run0 0 0 5 11 (-50397669370515) false).map Grid.toRows)
private def box12117_14_gram34_left : Option (Grid 12) := box12117_14_gram34_leftRows.map Grid.ofRows
private theorem box12117_14_gram34_left_eq : splitChild? row12117Orientation.signs box12117_14_gram34_run0 0 0 5 11 (-50397669370515) false = box12117_14_gram34_left := by decide +kernel

private def box12117_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram34_run0 0 0 5 11 (-50397669370515) true).map Grid.toRows)
private def box12117_14_gram34_right : Option (Grid 12) := box12117_14_gram34_rightRows.map Grid.ofRows
private theorem box12117_14_gram34_right_eq : splitChild? row12117Orientation.signs box12117_14_gram34_run0 0 0 5 11 (-50397669370515) true = box12117_14_gram34_right := by decide +kernel

private def box12117_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram34_left.bind (run row12117Orientation.signs 1 0xb495))).map Grid.toRows)
private def box12117_14_gram35_run0 : Option (Grid 12) := box12117_14_gram35_run0Rows.map Grid.ofRows
private theorem box12117_14_gram35_run0_eq : (box12117_14_gram34_left.bind (run row12117Orientation.signs 1 0xb495)) = box12117_14_gram35_run0 := by decide +kernel

private theorem box12117_14_gram35_run : box12117_14_gram34_left.bind (run row12117Orientation.signs 1 0xb495) = box12117_14_gram35_run0 :=
  box12117_14_gram35_run0_eq

private def box12117_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram35_run0 0 0 5 9 (-104467474096287) false).map Grid.toRows)
private def box12117_14_gram35_left : Option (Grid 12) := box12117_14_gram35_leftRows.map Grid.ofRows
private theorem box12117_14_gram35_left_eq : splitChild? row12117Orientation.signs box12117_14_gram35_run0 0 0 5 9 (-104467474096287) false = box12117_14_gram35_left := by decide +kernel

private def box12117_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram35_run0 0 0 5 9 (-104467474096287) true).map Grid.toRows)
private def box12117_14_gram35_right : Option (Grid 12) := box12117_14_gram35_rightRows.map Grid.ofRows
private theorem box12117_14_gram35_right_eq : splitChild? row12117Orientation.signs box12117_14_gram35_run0 0 0 5 9 (-104467474096287) true = box12117_14_gram35_right := by decide +kernel

private def box12117_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram35_left.bind (run row12117Orientation.signs 3 0x926575b965b9))).map Grid.toRows)
private def box12117_14_gram36_run0 : Option (Grid 12) := box12117_14_gram36_run0Rows.map Grid.ofRows
private theorem box12117_14_gram36_run0_eq : (box12117_14_gram35_left.bind (run row12117Orientation.signs 3 0x926575b965b9)) = box12117_14_gram36_run0 := by decide +kernel

private theorem box12117_14_gram36_run : box12117_14_gram35_left.bind (run row12117Orientation.signs 3 0x926575b965b9) = box12117_14_gram36_run0 :=
  box12117_14_gram36_run0_eq

private def box12117_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram36_run0 0 0 5 11 (-61207322926418) false).map Grid.toRows)
private def box12117_14_gram36_left : Option (Grid 12) := box12117_14_gram36_leftRows.map Grid.ofRows
private theorem box12117_14_gram36_left_eq : splitChild? row12117Orientation.signs box12117_14_gram36_run0 0 0 5 11 (-61207322926418) false = box12117_14_gram36_left := by decide +kernel

private def box12117_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram36_run0 0 0 5 11 (-61207322926418) true).map Grid.toRows)
private def box12117_14_gram36_right : Option (Grid 12) := box12117_14_gram36_rightRows.map Grid.ofRows
private theorem box12117_14_gram36_right_eq : splitChild? row12117Orientation.signs box12117_14_gram36_run0 0 0 5 11 (-61207322926418) true = box12117_14_gram36_right := by decide +kernel

private def box12117_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram36_left.bind (run row12117Orientation.signs 27 0x312021b521a5a285b1a45174b17251b8a1975197729682959265b1a491a451a4b17465b974b954b9a197a9b5a8b5a7b592b5b895b495))).map Grid.toRows)
private def box12117_14_gram37_run0 : Option (Grid 12) := box12117_14_gram37_run0Rows.map Grid.ofRows
private theorem box12117_14_gram37_run0_eq : (box12117_14_gram36_left.bind (run row12117Orientation.signs 27 0x312021b521a5a285b1a45174b17251b8a1975197729682959265b1a491a451a4b17465b974b954b9a197a9b5a8b5a7b592b5b895b495)) = box12117_14_gram37_run0 := by decide +kernel

private theorem box12117_14_gram37_run : box12117_14_gram36_left.bind (run row12117Orientation.signs 27 0x312021b521a5a285b1a45174b17251b8a1975197729682959265b1a491a451a4b17465b974b954b9a197a9b5a8b5a7b592b5b895b495) = box12117_14_gram37_run0 :=
  box12117_14_gram37_run0_eq

def box12117_14_gram37 : Tree 12 := .close 27 0x312021b521a5a285b1a45174b17251b8a1975197729682959265b1a491a451a4b17465b974b954b9a197a9b5a8b5a7b592b5b895b495
private theorem box12117_14_gram37_checked : box12117_14_gram37.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box12117_14_gram37_run (by decide +kernel)

private def box12117_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram36_right.bind (run row12117Orientation.signs 30 0x514254714271745142512130321042b9549751972197927672b542a591a451a4517375b974a953b8a2b8a1977296a9b5a8b5a7b592b582b572b5b895))).map Grid.toRows)
private def box12117_14_gram38_run0 : Option (Grid 12) := box12117_14_gram38_run0Rows.map Grid.ofRows
private theorem box12117_14_gram38_run0_eq : (box12117_14_gram36_right.bind (run row12117Orientation.signs 30 0x514254714271745142512130321042b9549751972197927672b542a591a451a4517375b974a953b8a2b8a1977296a9b5a8b5a7b592b582b572b5b895)) = box12117_14_gram38_run0 := by decide +kernel

private theorem box12117_14_gram38_run : box12117_14_gram36_right.bind (run row12117Orientation.signs 30 0x514254714271745142512130321042b9549751972197927672b542a591a451a4517375b974a953b8a2b8a1977296a9b5a8b5a7b592b582b572b5b895) = box12117_14_gram38_run0 :=
  box12117_14_gram38_run0_eq

def box12117_14_gram38 : Tree 12 := .close 30 0x514254714271745142512130321042b9549751972197927672b542a591a451a4517375b974a953b8a2b8a1977296a9b5a8b5a7b592b582b572b5b895
private theorem box12117_14_gram38_checked : box12117_14_gram38.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box12117_14_gram38_run (by decide +kernel)

def box12117_14_gram36 : Tree 12 := .split 3 0x926575b965b9 5 11 (-61207322926418) box12117_14_gram37 box12117_14_gram38
private theorem box12117_14_gram36_checked : box12117_14_gram36.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box12117_14_gram36_run box12117_14_gram36_left_eq box12117_14_gram36_right_eq box12117_14_gram37_checked box12117_14_gram38_checked

private def box12117_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram35_right.bind (run row12117Orientation.signs 32 0x64526542547142717451425121304210321021b881b5b195b1a45174a197519791a451a4a197829591a45497a197a7b592b5749591759265517375b965b953b8a9b5b895))).map Grid.toRows)
private def box12117_14_gram39_run0 : Option (Grid 12) := box12117_14_gram39_run0Rows.map Grid.ofRows
private theorem box12117_14_gram39_run0_eq : (box12117_14_gram35_right.bind (run row12117Orientation.signs 32 0x64526542547142717451425121304210321021b881b5b195b1a45174a197519791a451a4a197829591a45497a197a7b592b5749591759265517375b965b953b8a9b5b895)) = box12117_14_gram39_run0 := by decide +kernel

private def box12117_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram39_run0.bind (run row12117Orientation.signs 2 0x64526542))).map Grid.toRows)
private def box12117_14_gram39_run32 : Option (Grid 12) := box12117_14_gram39_run32Rows.map Grid.ofRows
private theorem box12117_14_gram39_run32_eq : (box12117_14_gram39_run0.bind (run row12117Orientation.signs 2 0x64526542)) = box12117_14_gram39_run32 := by decide +kernel

private theorem box12117_14_gram39_run : box12117_14_gram35_right.bind (run row12117Orientation.signs 34 0x64526542547142717451425121304210321021b881b5b195b1a45174a197519791a451a4a197829591a45497a197a7b592b5749591759265517375b965b953b8a9b5b895) = box12117_14_gram39_run32 :=
  run_from_eq row12117Orientation.signs 32 2 0x64526542547142717451425121304210321021b881b5b195b1a45174a197519791a451a4a197829591a45497a197a7b592b5749591759265517375b965b953b8a9b5b895 box12117_14_gram39_run0_eq (box12117_14_gram39_run32_eq)

def box12117_14_gram39 : Tree 12 := .close 34 0x64526542547142717451425121304210321021b881b5b195b1a45174a197519791a451a4a197829591a45497a197a7b592b5749591759265517375b965b953b8a9b5b895
private theorem box12117_14_gram39_checked : box12117_14_gram39.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box12117_14_gram39_run (by decide +kernel)

def box12117_14_gram35 : Tree 12 := .split 1 0xb495 5 9 (-104467474096287) box12117_14_gram36 box12117_14_gram39
private theorem box12117_14_gram35_checked : box12117_14_gram35.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box12117_14_gram35_run box12117_14_gram35_left_eq box12117_14_gram35_right_eq box12117_14_gram36_checked box12117_14_gram39_checked

private def box12117_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram34_right.bind (run row12117Orientation.signs 7 0x92655173a7b975b965b953b8a9b5))).map Grid.toRows)
private def box12117_14_gram40_run0 : Option (Grid 12) := box12117_14_gram40_run0Rows.map Grid.ofRows
private theorem box12117_14_gram40_run0_eq : (box12117_14_gram34_right.bind (run row12117Orientation.signs 7 0x92655173a7b975b965b953b8a9b5)) = box12117_14_gram40_run0 := by decide +kernel

private theorem box12117_14_gram40_run : box12117_14_gram34_right.bind (run row12117Orientation.signs 7 0x92655173a7b975b965b953b8a9b5) = box12117_14_gram40_run0 :=
  box12117_14_gram40_run0_eq

private def box12117_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram40_run0 0 0 5 9 (-104467474096287) false).map Grid.toRows)
private def box12117_14_gram40_left : Option (Grid 12) := box12117_14_gram40_leftRows.map Grid.ofRows
private theorem box12117_14_gram40_left_eq : splitChild? row12117Orientation.signs box12117_14_gram40_run0 0 0 5 9 (-104467474096287) false = box12117_14_gram40_left := by decide +kernel

private def box12117_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram40_run0 0 0 5 9 (-104467474096287) true).map Grid.toRows)
private def box12117_14_gram40_right : Option (Grid 12) := box12117_14_gram40_rightRows.map Grid.ofRows
private theorem box12117_14_gram40_right_eq : splitChild? row12117Orientation.signs box12117_14_gram40_run0 0 0 5 9 (-104467474096287) true = box12117_14_gram40_right := by decide +kernel

private def box12117_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram40_left.bind (run row12117Orientation.signs 20 0x7541519791a451a4a197917551a4a9645173a7b975b974b964b9b4a953b85497a197a796a9b5b895))).map Grid.toRows)
private def box12117_14_gram41_run0 : Option (Grid 12) := box12117_14_gram41_run0Rows.map Grid.ofRows
private theorem box12117_14_gram41_run0_eq : (box12117_14_gram40_left.bind (run row12117Orientation.signs 20 0x7541519791a451a4a197917551a4a9645173a7b975b974b964b9b4a953b85497a197a796a9b5b895)) = box12117_14_gram41_run0 := by decide +kernel

private theorem box12117_14_gram41_run : box12117_14_gram40_left.bind (run row12117Orientation.signs 20 0x7541519791a451a4a197917551a4a9645173a7b975b974b964b9b4a953b85497a197a796a9b5b895) = box12117_14_gram41_run0 :=
  box12117_14_gram41_run0_eq

def box12117_14_gram41 : Tree 12 := .close 20 0x7541519791a451a4a197917551a4a9645173a7b975b974b964b9b4a953b85497a197a796a9b5b895
private theorem box12117_14_gram41_checked : box12117_14_gram41.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box12117_14_gram41_run (by decide +kernel)

private def box12117_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram40_right.bind (run row12117Orientation.signs 23 0x51979175517451b2213032105497219792767295b17551a4b194517375b974b9b4a953b8b197a19792b5b8959175))).map Grid.toRows)
private def box12117_14_gram42_run0 : Option (Grid 12) := box12117_14_gram42_run0Rows.map Grid.ofRows
private theorem box12117_14_gram42_run0_eq : (box12117_14_gram40_right.bind (run row12117Orientation.signs 23 0x51979175517451b2213032105497219792767295b17551a4b194517375b974b9b4a953b8b197a19792b5b8959175)) = box12117_14_gram42_run0 := by decide +kernel

private theorem box12117_14_gram42_run : box12117_14_gram40_right.bind (run row12117Orientation.signs 23 0x51979175517451b2213032105497219792767295b17551a4b194517375b974b9b4a953b8b197a19792b5b8959175) = box12117_14_gram42_run0 :=
  box12117_14_gram42_run0_eq

def box12117_14_gram42 : Tree 12 := .close 23 0x51979175517451b2213032105497219792767295b17551a4b194517375b974b9b4a953b8b197a19792b5b8959175
private theorem box12117_14_gram42_checked : box12117_14_gram42.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box12117_14_gram42_run (by decide +kernel)

def box12117_14_gram40 : Tree 12 := .split 7 0x92655173a7b975b965b953b8a9b5 5 9 (-104467474096287) box12117_14_gram41 box12117_14_gram42
private theorem box12117_14_gram40_checked : box12117_14_gram40.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box12117_14_gram40_run box12117_14_gram40_left_eq box12117_14_gram40_right_eq box12117_14_gram41_checked box12117_14_gram42_checked

def box12117_14_gram34 : Tree 12 := .split 2 0x759665b9 5 11 (-50397669370515) box12117_14_gram35 box12117_14_gram40
private theorem box12117_14_gram34_checked : box12117_14_gram34.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box12117_14_gram34_run box12117_14_gram34_left_eq box12117_14_gram34_right_eq box12117_14_gram35_checked box12117_14_gram40_checked

private def box12117_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram33_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_14_gram43_run0 : Option (Grid 12) := box12117_14_gram43_run0Rows.map Grid.ofRows
private theorem box12117_14_gram43_run0_eq : (box12117_14_gram33_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_14_gram43_run0 := by decide +kernel

private theorem box12117_14_gram43_run : box12117_14_gram33_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_14_gram43_run0 :=
  box12117_14_gram43_run0_eq

private def box12117_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram43_run0 0 0 5 11 (-50397669370515) false).map Grid.toRows)
private def box12117_14_gram43_left : Option (Grid 12) := box12117_14_gram43_leftRows.map Grid.ofRows
private theorem box12117_14_gram43_left_eq : splitChild? row12117Orientation.signs box12117_14_gram43_run0 0 0 5 11 (-50397669370515) false = box12117_14_gram43_left := by decide +kernel

private def box12117_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram43_run0 0 0 5 11 (-50397669370515) true).map Grid.toRows)
private def box12117_14_gram43_right : Option (Grid 12) := box12117_14_gram43_rightRows.map Grid.ofRows
private theorem box12117_14_gram43_right_eq : splitChild? row12117Orientation.signs box12117_14_gram43_run0 0 0 5 11 (-50397669370515) true = box12117_14_gram43_right := by decide +kernel

private def box12117_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram43_left.bind (run row12117Orientation.signs 11 0xa1949276a7b572b5729591759265517375b965b953b8))).map Grid.toRows)
private def box12117_14_gram44_run0 : Option (Grid 12) := box12117_14_gram44_run0Rows.map Grid.ofRows
private theorem box12117_14_gram44_run0_eq : (box12117_14_gram43_left.bind (run row12117Orientation.signs 11 0xa1949276a7b572b5729591759265517375b965b953b8)) = box12117_14_gram44_run0 := by decide +kernel

private theorem box12117_14_gram44_run : box12117_14_gram43_left.bind (run row12117Orientation.signs 11 0xa1949276a7b572b5729591759265517375b965b953b8) = box12117_14_gram44_run0 :=
  box12117_14_gram44_run0_eq

private def box12117_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram44_run0 0 0 5 9 (-82842013571265) false).map Grid.toRows)
private def box12117_14_gram44_left : Option (Grid 12) := box12117_14_gram44_leftRows.map Grid.ofRows
private theorem box12117_14_gram44_left_eq : splitChild? row12117Orientation.signs box12117_14_gram44_run0 0 0 5 9 (-82842013571265) false = box12117_14_gram44_left := by decide +kernel

private def box12117_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram44_run0 0 0 5 9 (-82842013571265) true).map Grid.toRows)
private def box12117_14_gram44_right : Option (Grid 12) := box12117_14_gram44_rightRows.map Grid.ofRows
private theorem box12117_14_gram44_right_eq : splitChild? row12117Orientation.signs box12117_14_gram44_run0 0 0 5 9 (-82842013571265) true = box12117_14_gram44_right := by decide +kernel

private def box12117_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram44_left.bind (run row12117Orientation.signs 11 0x754151b75497b1975197b1a451a475b9a197a9b5b495))).map Grid.toRows)
private def box12117_14_gram45_run0 : Option (Grid 12) := box12117_14_gram45_run0Rows.map Grid.ofRows
private theorem box12117_14_gram45_run0_eq : (box12117_14_gram44_left.bind (run row12117Orientation.signs 11 0x754151b75497b1975197b1a451a475b9a197a9b5b495)) = box12117_14_gram45_run0 := by decide +kernel

private theorem box12117_14_gram45_run : box12117_14_gram44_left.bind (run row12117Orientation.signs 11 0x754151b75497b1975197b1a451a475b9a197a9b5b495) = box12117_14_gram45_run0 :=
  box12117_14_gram45_run0_eq

def box12117_14_gram45 : Tree 12 := .close 11 0x754151b75497b1975197b1a451a475b9a197a9b5b495
private theorem box12117_14_gram45_checked : box12117_14_gram45.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box12117_14_gram45_run (by decide +kernel)

private def box12117_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram44_right.bind (run row12117Orientation.signs 26 0x75a1754151979175a1945198917551b22197927674957295b17551205497b19721979276a7b572959175517375b953b892b5b895))).map Grid.toRows)
private def box12117_14_gram46_run0 : Option (Grid 12) := box12117_14_gram46_run0Rows.map Grid.ofRows
private theorem box12117_14_gram46_run0_eq : (box12117_14_gram44_right.bind (run row12117Orientation.signs 26 0x75a1754151979175a1945198917551b22197927674957295b17551205497b19721979276a7b572959175517375b953b892b5b895)) = box12117_14_gram46_run0 := by decide +kernel

private theorem box12117_14_gram46_run : box12117_14_gram44_right.bind (run row12117Orientation.signs 26 0x75a1754151979175a1945198917551b22197927674957295b17551205497b19721979276a7b572959175517375b953b892b5b895) = box12117_14_gram46_run0 :=
  box12117_14_gram46_run0_eq

def box12117_14_gram46 : Tree 12 := .close 26 0x75a1754151979175a1945198917551b22197927674957295b17551205497b19721979276a7b572959175517375b953b892b5b895
private theorem box12117_14_gram46_checked : box12117_14_gram46.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box12117_14_gram46_run (by decide +kernel)

def box12117_14_gram44 : Tree 12 := .split 11 0xa1949276a7b572b5729591759265517375b965b953b8 5 9 (-82842013571265) box12117_14_gram45 box12117_14_gram46
private theorem box12117_14_gram44_checked : box12117_14_gram44.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box12117_14_gram44_run box12117_14_gram44_left_eq box12117_14_gram44_right_eq box12117_14_gram45_checked box12117_14_gram46_checked

private def box12117_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram43_right.bind (run row12117Orientation.signs 21 0x905454715197917551b25120219792767295b175b194b19792b591759265517375b965b9b4a953b8a9b5))).map Grid.toRows)
private def box12117_14_gram47_run0 : Option (Grid 12) := box12117_14_gram47_run0Rows.map Grid.ofRows
private theorem box12117_14_gram47_run0_eq : (box12117_14_gram43_right.bind (run row12117Orientation.signs 21 0x905454715197917551b25120219792767295b175b194b19792b591759265517375b965b9b4a953b8a9b5)) = box12117_14_gram47_run0 := by decide +kernel

private theorem box12117_14_gram47_run : box12117_14_gram43_right.bind (run row12117Orientation.signs 21 0x905454715197917551b25120219792767295b175b194b19792b591759265517375b965b9b4a953b8a9b5) = box12117_14_gram47_run0 :=
  box12117_14_gram47_run0_eq

def box12117_14_gram47 : Tree 12 := .close 21 0x905454715197917551b25120219792767295b175b194b19792b591759265517375b965b9b4a953b8a9b5
private theorem box12117_14_gram47_checked : box12117_14_gram47.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box12117_14_gram47_run (by decide +kernel)

def box12117_14_gram43 : Tree 12 := .split 1 0x7596 5 11 (-50397669370515) box12117_14_gram44 box12117_14_gram47
private theorem box12117_14_gram43_checked : box12117_14_gram43.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box12117_14_gram43_run box12117_14_gram43_left_eq box12117_14_gram43_right_eq box12117_14_gram44_checked box12117_14_gram47_checked

def box12117_14_gram33 : Tree 12 := .split 0 0x0 5 9 (-93654743833776) box12117_14_gram34 box12117_14_gram43
private theorem box12117_14_gram33_checked : box12117_14_gram33.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box12117_14_gram33_run box12117_14_gram33_left_eq box12117_14_gram33_right_eq box12117_14_gram34_checked box12117_14_gram43_checked

def box12117_14_gram13 : Tree 12 := .split 0 0x0 5 11 (-72016976482320) box12117_14_gram14 box12117_14_gram33
private theorem box12117_14_gram13_checked : box12117_14_gram13.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box12117_14_gram13_run box12117_14_gram13_left_eq box12117_14_gram13_right_eq box12117_14_gram14_checked box12117_14_gram33_checked

private def box12117_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram12_right.bind (run row12117Orientation.signs 1 0x7598))).map Grid.toRows)
private def box12117_14_gram48_run0 : Option (Grid 12) := box12117_14_gram48_run0Rows.map Grid.ofRows
private theorem box12117_14_gram48_run0_eq : (box12117_14_gram12_right.bind (run row12117Orientation.signs 1 0x7598)) = box12117_14_gram48_run0 := by decide +kernel

private theorem box12117_14_gram48_run : box12117_14_gram12_right.bind (run row12117Orientation.signs 1 0x7598) = box12117_14_gram48_run0 :=
  box12117_14_gram48_run0_eq

private def box12117_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram48_run0 0 0 5 11 (-72016976482320) false).map Grid.toRows)
private def box12117_14_gram48_left : Option (Grid 12) := box12117_14_gram48_leftRows.map Grid.ofRows
private theorem box12117_14_gram48_left_eq : splitChild? row12117Orientation.signs box12117_14_gram48_run0 0 0 5 11 (-72016976482320) false = box12117_14_gram48_left := by decide +kernel

private def box12117_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram48_run0 0 0 5 11 (-72016976482320) true).map Grid.toRows)
private def box12117_14_gram48_right : Option (Grid 12) := box12117_14_gram48_rightRows.map Grid.ofRows
private theorem box12117_14_gram48_right_eq : splitChild? row12117Orientation.signs box12117_14_gram48_run0 0 0 5 11 (-72016976482320) true = box12117_14_gram48_right := by decide +kernel

private theorem box12117_14_gram49_run : box12117_14_gram48_left.bind (run row12117Orientation.signs 0 0x0) = box12117_14_gram48_left :=
  run_from_zero row12117Orientation.signs 0 box12117_14_gram48_left

private def box12117_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram48_left 0 0 5 9 (-50403822783732) false).map Grid.toRows)
private def box12117_14_gram49_left : Option (Grid 12) := box12117_14_gram49_leftRows.map Grid.ofRows
private theorem box12117_14_gram49_left_eq : splitChild? row12117Orientation.signs box12117_14_gram48_left 0 0 5 9 (-50403822783732) false = box12117_14_gram49_left := by decide +kernel

private def box12117_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram48_left 0 0 5 9 (-50403822783732) true).map Grid.toRows)
private def box12117_14_gram49_right : Option (Grid 12) := box12117_14_gram49_rightRows.map Grid.ofRows
private theorem box12117_14_gram49_right_eq : splitChild? row12117Orientation.signs box12117_14_gram48_left 0 0 5 9 (-50403822783732) true = box12117_14_gram49_right := by decide +kernel

private def box12117_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram49_left.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_14_gram50_run0 : Option (Grid 12) := box12117_14_gram50_run0Rows.map Grid.ofRows
private theorem box12117_14_gram50_run0_eq : (box12117_14_gram49_left.bind (run row12117Orientation.signs 1 0x7596)) = box12117_14_gram50_run0 := by decide +kernel

private theorem box12117_14_gram50_run : box12117_14_gram49_left.bind (run row12117Orientation.signs 1 0x7596) = box12117_14_gram50_run0 :=
  box12117_14_gram50_run0_eq

private def box12117_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram50_run0 0 0 5 11 (-93636283594125) false).map Grid.toRows)
private def box12117_14_gram50_left : Option (Grid 12) := box12117_14_gram50_leftRows.map Grid.ofRows
private theorem box12117_14_gram50_left_eq : splitChild? row12117Orientation.signs box12117_14_gram50_run0 0 0 5 11 (-93636283594125) false = box12117_14_gram50_left := by decide +kernel

private def box12117_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram50_run0 0 0 5 11 (-93636283594125) true).map Grid.toRows)
private def box12117_14_gram50_right : Option (Grid 12) := box12117_14_gram50_rightRows.map Grid.ofRows
private theorem box12117_14_gram50_right_eq : splitChild? row12117Orientation.signs box12117_14_gram50_run0 0 0 5 11 (-93636283594125) true = box12117_14_gram50_right := by decide +kernel

private def box12117_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram50_left.bind (run row12117Orientation.signs 6 0x54ba53b8a8b582b5b8a5b495))).map Grid.toRows)
private def box12117_14_gram51_run0 : Option (Grid 12) := box12117_14_gram51_run0Rows.map Grid.ofRows
private theorem box12117_14_gram51_run0_eq : (box12117_14_gram50_left.bind (run row12117Orientation.signs 6 0x54ba53b8a8b582b5b8a5b495)) = box12117_14_gram51_run0 := by decide +kernel

private theorem box12117_14_gram51_run : box12117_14_gram50_left.bind (run row12117Orientation.signs 6 0x54ba53b8a8b582b5b8a5b495) = box12117_14_gram51_run0 :=
  box12117_14_gram51_run0_eq

private def box12117_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram51_run0 0 0 5 9 (-61216553046243) false).map Grid.toRows)
private def box12117_14_gram51_left : Option (Grid 12) := box12117_14_gram51_leftRows.map Grid.ofRows
private theorem box12117_14_gram51_left_eq : splitChild? row12117Orientation.signs box12117_14_gram51_run0 0 0 5 9 (-61216553046243) false = box12117_14_gram51_left := by decide +kernel

private def box12117_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram51_run0 0 0 5 9 (-61216553046243) true).map Grid.toRows)
private def box12117_14_gram51_right : Option (Grid 12) := box12117_14_gram51_rightRows.map Grid.ofRows
private theorem box12117_14_gram51_right_eq : splitChild? row12117Orientation.signs box12117_14_gram51_run0 0 0 5 9 (-61216553046243) true = box12117_14_gram51_right := by decide +kernel

private def box12117_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram51_left.bind (run row12117Orientation.signs 6 0x64b9b495728554ba75b9b495))).map Grid.toRows)
private def box12117_14_gram52_run0 : Option (Grid 12) := box12117_14_gram52_run0Rows.map Grid.ofRows
private theorem box12117_14_gram52_run0_eq : (box12117_14_gram51_left.bind (run row12117Orientation.signs 6 0x64b9b495728554ba75b9b495)) = box12117_14_gram52_run0 := by decide +kernel

private theorem box12117_14_gram52_run : box12117_14_gram51_left.bind (run row12117Orientation.signs 6 0x64b9b495728554ba75b9b495) = box12117_14_gram52_run0 :=
  box12117_14_gram52_run0_eq

private def box12117_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram52_run0 0 0 5 11 (-104445937150028) false).map Grid.toRows)
private def box12117_14_gram52_left : Option (Grid 12) := box12117_14_gram52_leftRows.map Grid.ofRows
private theorem box12117_14_gram52_left_eq : splitChild? row12117Orientation.signs box12117_14_gram52_run0 0 0 5 11 (-104445937150028) false = box12117_14_gram52_left := by decide +kernel

private def box12117_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram52_run0 0 0 5 11 (-104445937150028) true).map Grid.toRows)
private def box12117_14_gram52_right : Option (Grid 12) := box12117_14_gram52_rightRows.map Grid.ofRows
private theorem box12117_14_gram52_right_eq : splitChild? row12117Orientation.signs box12117_14_gram52_run0 0 0 5 11 (-104445937150028) true = box12117_14_gram52_right := by decide +kernel

private def box12117_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram52_left.bind (run row12117Orientation.signs 28 0x645254714271745142512130321074b964b951985197219742a6b495926591a454ba65b9a2b8a1977296a9b5a8b5a7b592b5b8a5b495a964))).map Grid.toRows)
private def box12117_14_gram53_run0 : Option (Grid 12) := box12117_14_gram53_run0Rows.map Grid.ofRows
private theorem box12117_14_gram53_run0_eq : (box12117_14_gram52_left.bind (run row12117Orientation.signs 28 0x645254714271745142512130321074b964b951985197219742a6b495926591a454ba65b9a2b8a1977296a9b5a8b5a7b592b5b8a5b495a964)) = box12117_14_gram53_run0 := by decide +kernel

private theorem box12117_14_gram53_run : box12117_14_gram52_left.bind (run row12117Orientation.signs 28 0x645254714271745142512130321074b964b951985197219742a6b495926591a454ba65b9a2b8a1977296a9b5a8b5a7b592b5b8a5b495a964) = box12117_14_gram53_run0 :=
  box12117_14_gram53_run0_eq

def box12117_14_gram53 : Tree 12 := .close 28 0x645254714271745142512130321074b964b951985197219742a6b495926591a454ba65b9a2b8a1977296a9b5a8b5a7b592b5b8a5b495a964
private theorem box12117_14_gram53_checked : box12117_14_gram53.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box12117_14_gram53_run (by decide +kernel)

private def box12117_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram52_right.bind (run row12117Orientation.signs 17 0x541051985197408787b591a4507354ba75b974b953b8a197a9b5a7b5b895b4958495))).map Grid.toRows)
private def box12117_14_gram54_run0 : Option (Grid 12) := box12117_14_gram54_run0Rows.map Grid.ofRows
private theorem box12117_14_gram54_run0_eq : (box12117_14_gram52_right.bind (run row12117Orientation.signs 17 0x541051985197408787b591a4507354ba75b974b953b8a197a9b5a7b5b895b4958495)) = box12117_14_gram54_run0 := by decide +kernel

private theorem box12117_14_gram54_run : box12117_14_gram52_right.bind (run row12117Orientation.signs 17 0x541051985197408787b591a4507354ba75b974b953b8a197a9b5a7b5b895b4958495) = box12117_14_gram54_run0 :=
  box12117_14_gram54_run0_eq

def box12117_14_gram54 : Tree 12 := .close 17 0x541051985197408787b591a4507354ba75b974b953b8a197a9b5a7b5b895b4958495
private theorem box12117_14_gram54_checked : box12117_14_gram54.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box12117_14_gram54_run (by decide +kernel)

def box12117_14_gram52 : Tree 12 := .split 6 0x64b9b495728554ba75b9b495 5 11 (-104445937150028) box12117_14_gram53 box12117_14_gram54
private theorem box12117_14_gram52_checked : box12117_14_gram52.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box12117_14_gram52_run box12117_14_gram52_left_eq box12117_14_gram52_right_eq box12117_14_gram53_checked box12117_14_gram54_checked

private def box12117_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram51_right.bind (run row12117Orientation.signs 25 0x91a491747483a9718741431091a781a7a1874087a194a7b98497a9b5a7b58795849574959175a964517354ba75b964b9b495))).map Grid.toRows)
private def box12117_14_gram55_run0 : Option (Grid 12) := box12117_14_gram55_run0Rows.map Grid.ofRows
private theorem box12117_14_gram55_run0_eq : (box12117_14_gram51_right.bind (run row12117Orientation.signs 25 0x91a491747483a9718741431091a781a7a1874087a194a7b98497a9b5a7b58795849574959175a964517354ba75b964b9b495)) = box12117_14_gram55_run0 := by decide +kernel

private theorem box12117_14_gram55_run : box12117_14_gram51_right.bind (run row12117Orientation.signs 25 0x91a491747483a9718741431091a781a7a1874087a194a7b98497a9b5a7b58795849574959175a964517354ba75b964b9b495) = box12117_14_gram55_run0 :=
  box12117_14_gram55_run0_eq

def box12117_14_gram55 : Tree 12 := .close 25 0x91a491747483a9718741431091a781a7a1874087a194a7b98497a9b5a7b58795849574959175a964517354ba75b964b9b495
private theorem box12117_14_gram55_checked : box12117_14_gram55.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box12117_14_gram55_run (by decide +kernel)

def box12117_14_gram51 : Tree 12 := .split 6 0x54ba53b8a8b582b5b8a5b495 5 9 (-61216553046243) box12117_14_gram52 box12117_14_gram55
private theorem box12117_14_gram51_checked : box12117_14_gram51.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box12117_14_gram51_run box12117_14_gram51_left_eq box12117_14_gram51_right_eq box12117_14_gram52_checked box12117_14_gram55_checked

private def box12117_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram50_right.bind (run row12117Orientation.signs 6 0xa194a7b59175517375b953b8))).map Grid.toRows)
private def box12117_14_gram56_run0 : Option (Grid 12) := box12117_14_gram56_run0Rows.map Grid.ofRows
private theorem box12117_14_gram56_run0_eq : (box12117_14_gram50_right.bind (run row12117Orientation.signs 6 0xa194a7b59175517375b953b8)) = box12117_14_gram56_run0 := by decide +kernel

private theorem box12117_14_gram56_run : box12117_14_gram50_right.bind (run row12117Orientation.signs 6 0xa194a7b59175517375b953b8) = box12117_14_gram56_run0 :=
  box12117_14_gram56_run0_eq

private def box12117_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram56_run0 0 0 5 9 (-61216553046243) false).map Grid.toRows)
private def box12117_14_gram56_left : Option (Grid 12) := box12117_14_gram56_leftRows.map Grid.ofRows
private theorem box12117_14_gram56_left_eq : splitChild? row12117Orientation.signs box12117_14_gram56_run0 0 0 5 9 (-61216553046243) false = box12117_14_gram56_left := by decide +kernel

private def box12117_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram56_run0 0 0 5 9 (-61216553046243) true).map Grid.toRows)
private def box12117_14_gram56_right : Option (Grid 12) := box12117_14_gram56_rightRows.map Grid.ofRows
private theorem box12117_14_gram56_right_eq : splitChild? row12117Orientation.signs box12117_14_gram56_run0 0 0 5 9 (-61216553046243) true = box12117_14_gram56_right := by decide +kernel

private def box12117_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram56_left.bind (run row12117Orientation.signs 20 0xa971a94191a7a197a187a9b591a4a19481a7a187a976a7b587959175518375b981a7a8b5b8958795))).map Grid.toRows)
private def box12117_14_gram57_run0 : Option (Grid 12) := box12117_14_gram57_run0Rows.map Grid.ofRows
private theorem box12117_14_gram57_run0_eq : (box12117_14_gram56_left.bind (run row12117Orientation.signs 20 0xa971a94191a7a197a187a9b591a4a19481a7a187a976a7b587959175518375b981a7a8b5b8958795)) = box12117_14_gram57_run0 := by decide +kernel

private theorem box12117_14_gram57_run : box12117_14_gram56_left.bind (run row12117Orientation.signs 20 0xa971a94191a7a197a187a9b591a4a19481a7a187a976a7b587959175518375b981a7a8b5b8958795) = box12117_14_gram57_run0 :=
  box12117_14_gram57_run0_eq

def box12117_14_gram57 : Tree 12 := .close 20 0xa971a94191a7a197a187a9b591a4a19481a7a187a976a7b587959175518375b981a7a8b5b8958795
private theorem box12117_14_gram57_checked : box12117_14_gram57.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box12117_14_gram57_run (by decide +kernel)

private def box12117_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram56_right.bind (run row12117Orientation.signs 15 0x91a4a197a187a976a7b58795917551838173517375b9a9b5a8b5b8958795))).map Grid.toRows)
private def box12117_14_gram58_run0 : Option (Grid 12) := box12117_14_gram58_run0Rows.map Grid.ofRows
private theorem box12117_14_gram58_run0_eq : (box12117_14_gram56_right.bind (run row12117Orientation.signs 15 0x91a4a197a187a976a7b58795917551838173517375b9a9b5a8b5b8958795)) = box12117_14_gram58_run0 := by decide +kernel

private theorem box12117_14_gram58_run : box12117_14_gram56_right.bind (run row12117Orientation.signs 15 0x91a4a197a187a976a7b58795917551838173517375b9a9b5a8b5b8958795) = box12117_14_gram58_run0 :=
  box12117_14_gram58_run0_eq

def box12117_14_gram58 : Tree 12 := .close 15 0x91a4a197a187a976a7b58795917551838173517375b9a9b5a8b5b8958795
private theorem box12117_14_gram58_checked : box12117_14_gram58.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box12117_14_gram58_run (by decide +kernel)

def box12117_14_gram56 : Tree 12 := .split 6 0xa194a7b59175517375b953b8 5 9 (-61216553046243) box12117_14_gram57 box12117_14_gram58
private theorem box12117_14_gram56_checked : box12117_14_gram56.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box12117_14_gram56_run box12117_14_gram56_left_eq box12117_14_gram56_right_eq box12117_14_gram57_checked box12117_14_gram58_checked

def box12117_14_gram50 : Tree 12 := .split 1 0x7596 5 11 (-93636283594125) box12117_14_gram51 box12117_14_gram56
private theorem box12117_14_gram50_checked : box12117_14_gram50.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box12117_14_gram50_run box12117_14_gram50_left_eq box12117_14_gram50_right_eq box12117_14_gram51_checked box12117_14_gram56_checked

private def box12117_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram49_right.bind (run row12117Orientation.signs 8 0xa194917551878173879575b975987596))).map Grid.toRows)
private def box12117_14_gram59_run0 : Option (Grid 12) := box12117_14_gram59_run0Rows.map Grid.ofRows
private theorem box12117_14_gram59_run0_eq : (box12117_14_gram49_right.bind (run row12117Orientation.signs 8 0xa194917551878173879575b975987596)) = box12117_14_gram59_run0 := by decide +kernel

private theorem box12117_14_gram59_run : box12117_14_gram49_right.bind (run row12117Orientation.signs 8 0xa194917551878173879575b975987596) = box12117_14_gram59_run0 :=
  box12117_14_gram59_run0_eq

private def box12117_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram59_run0 0 0 5 11 (-93636283594125) false).map Grid.toRows)
private def box12117_14_gram59_left : Option (Grid 12) := box12117_14_gram59_leftRows.map Grid.ofRows
private theorem box12117_14_gram59_left_eq : splitChild? row12117Orientation.signs box12117_14_gram59_run0 0 0 5 11 (-93636283594125) false = box12117_14_gram59_left := by decide +kernel

private def box12117_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram59_run0 0 0 5 11 (-93636283594125) true).map Grid.toRows)
private def box12117_14_gram59_right : Option (Grid 12) := box12117_14_gram59_rightRows.map Grid.ofRows
private theorem box12117_14_gram59_right_eq : splitChild? row12117Orientation.signs box12117_14_gram59_run0 0 0 5 11 (-93636283594125) true = box12117_14_gram59_right := by decide +kernel

private def box12117_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram59_left.bind (run row12117Orientation.signs 13 0x754151a751975187a1945183517354ba53b8a976a7b5b8a5b495))).map Grid.toRows)
private def box12117_14_gram60_run0 : Option (Grid 12) := box12117_14_gram60_run0Rows.map Grid.ofRows
private theorem box12117_14_gram60_run0_eq : (box12117_14_gram59_left.bind (run row12117Orientation.signs 13 0x754151a751975187a1945183517354ba53b8a976a7b5b8a5b495)) = box12117_14_gram60_run0 := by decide +kernel

private theorem box12117_14_gram60_run : box12117_14_gram59_left.bind (run row12117Orientation.signs 13 0x754151a751975187a1945183517354ba53b8a976a7b5b8a5b495) = box12117_14_gram60_run0 :=
  box12117_14_gram60_run0_eq

def box12117_14_gram60 : Tree 12 := .close 13 0x754151a751975187a1945183517354ba53b8a976a7b5b8a5b495
private theorem box12117_14_gram60_checked : box12117_14_gram60.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box12117_14_gram60_run (by decide +kernel)

private def box12117_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram59_right.bind (run row12117Orientation.signs 8 0x51a75197a1875187a7b5879575b9a8b5))).map Grid.toRows)
private def box12117_14_gram61_run0 : Option (Grid 12) := box12117_14_gram61_run0Rows.map Grid.ofRows
private theorem box12117_14_gram61_run0_eq : (box12117_14_gram59_right.bind (run row12117Orientation.signs 8 0x51a75197a1875187a7b5879575b9a8b5)) = box12117_14_gram61_run0 := by decide +kernel

private theorem box12117_14_gram61_run : box12117_14_gram59_right.bind (run row12117Orientation.signs 8 0x51a75197a1875187a7b5879575b9a8b5) = box12117_14_gram61_run0 :=
  box12117_14_gram61_run0_eq

def box12117_14_gram61 : Tree 12 := .close 8 0x51a75197a1875187a7b5879575b9a8b5
private theorem box12117_14_gram61_checked : box12117_14_gram61.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box12117_14_gram61_run (by decide +kernel)

def box12117_14_gram59 : Tree 12 := .split 8 0xa194917551878173879575b975987596 5 11 (-93636283594125) box12117_14_gram60 box12117_14_gram61
private theorem box12117_14_gram59_checked : box12117_14_gram59.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box12117_14_gram59_run box12117_14_gram59_left_eq box12117_14_gram59_right_eq box12117_14_gram60_checked box12117_14_gram61_checked

def box12117_14_gram49 : Tree 12 := .split 0 0x0 5 9 (-50403822783732) box12117_14_gram50 box12117_14_gram59
private theorem box12117_14_gram49_checked : box12117_14_gram49.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram48_left = true :=
  Tree.checkToFrom_split_eq box12117_14_gram49_run box12117_14_gram49_left_eq box12117_14_gram49_right_eq box12117_14_gram50_checked box12117_14_gram59_checked

private def box12117_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram48_right.bind (run row12117Orientation.signs 32 0x21979276729521303210219795879276879572952130321075b9219795879276879572952130321075b9927672959587927687957295b1979587927672b5879572959175517375b97596928565b982b5))).map Grid.toRows)
private def box12117_14_gram62_run0 : Option (Grid 12) := box12117_14_gram62_run0Rows.map Grid.ofRows
private theorem box12117_14_gram62_run0_eq : (box12117_14_gram48_right.bind (run row12117Orientation.signs 32 0x21979276729521303210219795879276879572952130321075b9219795879276879572952130321075b9927672959587927687957295b1979587927672b5879572959175517375b97596928565b982b5)) = box12117_14_gram62_run0 := by decide +kernel

private def box12117_14_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram62_run0.bind (run row12117Orientation.signs 8 0x21979276729521303210219795879276))).map Grid.toRows)
private def box12117_14_gram62_run32 : Option (Grid 12) := box12117_14_gram62_run32Rows.map Grid.ofRows
private theorem box12117_14_gram62_run32_eq : (box12117_14_gram62_run0.bind (run row12117Orientation.signs 8 0x21979276729521303210219795879276)) = box12117_14_gram62_run32 := by decide +kernel

private theorem box12117_14_gram62_run : box12117_14_gram48_right.bind (run row12117Orientation.signs 40 0x21979276729521303210219795879276879572952130321075b9219795879276879572952130321075b9927672959587927687957295b1979587927672b5879572959175517375b97596928565b982b5) = box12117_14_gram62_run32 :=
  run_from_eq row12117Orientation.signs 32 8 0x21979276729521303210219795879276879572952130321075b9219795879276879572952130321075b9927672959587927687957295b1979587927672b5879572959175517375b97596928565b982b5 box12117_14_gram62_run0_eq (box12117_14_gram62_run32_eq)

private def box12117_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram62_run32 0 0 5 11 (-50397669370515) false).map Grid.toRows)
private def box12117_14_gram62_left : Option (Grid 12) := box12117_14_gram62_leftRows.map Grid.ofRows
private theorem box12117_14_gram62_left_eq : splitChild? row12117Orientation.signs box12117_14_gram62_run32 0 0 5 11 (-50397669370515) false = box12117_14_gram62_left := by decide +kernel

private def box12117_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram62_run32 0 0 5 11 (-50397669370515) true).map Grid.toRows)
private def box12117_14_gram62_right : Option (Grid 12) := box12117_14_gram62_rightRows.map Grid.ofRows
private theorem box12117_14_gram62_right_eq : splitChild? row12117Orientation.signs box12117_14_gram62_run32 0 0 5 11 (-50397669370515) true = box12117_14_gram62_right := by decide +kernel

private def box12117_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram62_left.bind (run row12117Orientation.signs 5 0x9175a194517353b86197))).map Grid.toRows)
private def box12117_14_gram63_run0 : Option (Grid 12) := box12117_14_gram63_run0Rows.map Grid.ofRows
private theorem box12117_14_gram63_run0_eq : (box12117_14_gram62_left.bind (run row12117Orientation.signs 5 0x9175a194517353b86197)) = box12117_14_gram63_run0 := by decide +kernel

private theorem box12117_14_gram63_run : box12117_14_gram62_left.bind (run row12117Orientation.signs 5 0x9175a194517353b86197) = box12117_14_gram63_run0 :=
  box12117_14_gram63_run0_eq

private def box12117_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram63_run0 0 0 5 9 (-52039684808714) false).map Grid.toRows)
private def box12117_14_gram63_left : Option (Grid 12) := box12117_14_gram63_leftRows.map Grid.ofRows
private theorem box12117_14_gram63_left_eq : splitChild? row12117Orientation.signs box12117_14_gram63_run0 0 0 5 9 (-52039684808714) false = box12117_14_gram63_left := by decide +kernel

private def box12117_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_14_gram63_run0 0 0 5 9 (-52039684808714) true).map Grid.toRows)
private def box12117_14_gram63_right : Option (Grid 12) := box12117_14_gram63_rightRows.map Grid.ofRows
private theorem box12117_14_gram63_right_eq : splitChild? row12117Orientation.signs box12117_14_gram63_run0 0 0 5 9 (-52039684808714) true = box12117_14_gram63_right := by decide +kernel

private def box12117_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram63_left.bind (run row12117Orientation.signs 25 0xa75175415197a16451b2613221303210519861a721979276a7b57295b1759175b1a451732130321075b95198549721977295))).map Grid.toRows)
private def box12117_14_gram64_run0 : Option (Grid 12) := box12117_14_gram64_run0Rows.map Grid.ofRows
private theorem box12117_14_gram64_run0_eq : (box12117_14_gram63_left.bind (run row12117Orientation.signs 25 0xa75175415197a16451b2613221303210519861a721979276a7b57295b1759175b1a451732130321075b95198549721977295)) = box12117_14_gram64_run0 := by decide +kernel

private theorem box12117_14_gram64_run : box12117_14_gram63_left.bind (run row12117Orientation.signs 25 0xa75175415197a16451b2613221303210519861a721979276a7b57295b1759175b1a451732130321075b95198549721977295) = box12117_14_gram64_run0 :=
  box12117_14_gram64_run0_eq

def box12117_14_gram64 : Tree 12 := .close 25 0xa75175415197a16451b2613221303210519861a721979276a7b57295b1759175b1a451732130321075b95198549721977295
private theorem box12117_14_gram64_checked : box12117_14_gram64.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box12117_14_gram64_run (by decide +kernel)

private def box12117_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram63_right.bind (run row12117Orientation.signs 4 0x75b9759895878795))).map Grid.toRows)
private def box12117_14_gram65_run0 : Option (Grid 12) := box12117_14_gram65_run0Rows.map Grid.ofRows
private theorem box12117_14_gram65_run0_eq : (box12117_14_gram63_right.bind (run row12117Orientation.signs 4 0x75b9759895878795)) = box12117_14_gram65_run0 := by decide +kernel

private theorem box12117_14_gram65_run : box12117_14_gram63_right.bind (run row12117Orientation.signs 4 0x75b9759895878795) = box12117_14_gram65_run0 :=
  box12117_14_gram65_run0_eq

def box12117_14_gram65 : Tree 12 := .close 4 0x75b9759895878795
private theorem box12117_14_gram65_checked : box12117_14_gram65.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box12117_14_gram65_run (by decide +kernel)

def box12117_14_gram63 : Tree 12 := .split 5 0x9175a194517353b86197 5 9 (-52039684808714) box12117_14_gram64 box12117_14_gram65
private theorem box12117_14_gram63_checked : box12117_14_gram63.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box12117_14_gram63_run box12117_14_gram63_left_eq box12117_14_gram63_right_eq box12117_14_gram64_checked box12117_14_gram65_checked

private def box12117_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_14_gram62_right.bind (run row12117Orientation.signs 18 0x7195517395b253b27592723121305120321075b92197b387729692b5b29595b221303210))).map Grid.toRows)
private def box12117_14_gram66_run0 : Option (Grid 12) := box12117_14_gram66_run0Rows.map Grid.ofRows
private theorem box12117_14_gram66_run0_eq : (box12117_14_gram62_right.bind (run row12117Orientation.signs 18 0x7195517395b253b27592723121305120321075b92197b387729692b5b29595b221303210)) = box12117_14_gram66_run0 := by decide +kernel

private theorem box12117_14_gram66_run : box12117_14_gram62_right.bind (run row12117Orientation.signs 18 0x7195517395b253b27592723121305120321075b92197b387729692b5b29595b221303210) = box12117_14_gram66_run0 :=
  box12117_14_gram66_run0_eq

def box12117_14_gram66 : Tree 12 := .close 18 0x7195517395b253b27592723121305120321075b92197b387729692b5b29595b221303210
private theorem box12117_14_gram66_checked : box12117_14_gram66.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box12117_14_gram66_run (by decide +kernel)

def box12117_14_gram62 : Tree 12 := .split 40 0x21979276729521303210219795879276879572952130321075b9219795879276879572952130321075b9927672959587927687957295b1979587927672b5879572959175517375b97596928565b982b5 5 11 (-50397669370515) box12117_14_gram63 box12117_14_gram66
private theorem box12117_14_gram62_checked : box12117_14_gram62.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box12117_14_gram62_run box12117_14_gram62_left_eq box12117_14_gram62_right_eq box12117_14_gram63_checked box12117_14_gram66_checked

def box12117_14_gram48 : Tree 12 := .split 1 0x7598 5 11 (-72016976482320) box12117_14_gram49 box12117_14_gram62
private theorem box12117_14_gram48_checked : box12117_14_gram48.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box12117_14_gram48_run box12117_14_gram48_left_eq box12117_14_gram48_right_eq box12117_14_gram49_checked box12117_14_gram62_checked

def box12117_14_gram12 : Tree 12 := .split 0 0x0 5 9 (-72029283308754) box12117_14_gram13 box12117_14_gram48
theorem box12117_14_gram12_checked : box12117_14_gram12.checkToFrom row12117Orientation.signs (fun _ => false) box12117_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box12117_14_gram12_run box12117_14_gram12_left_eq box12117_14_gram12_right_eq box12117_14_gram13_checked box12117_14_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
