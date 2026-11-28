module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box06.Bounds

/-! # Gram checks for row 11987 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11987_6_gram1_run : box11987_6_gram0_left.bind (run row11987Orientation.signs 0 0x0) = box11987_6_gram0_left :=
  run_from_zero row11987Orientation.signs 0 box11987_6_gram0_left

private def box11987_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram0_left 0 0 0 7 (115447380884958) false).map Grid.toRows)
private def box11987_6_gram1_left : Option (Grid 12) := box11987_6_gram1_leftRows.map Grid.ofRows
private theorem box11987_6_gram1_left_eq : splitChild? row11987Orientation.signs box11987_6_gram0_left 0 0 0 7 (115447380884958) false = box11987_6_gram1_left := by decide +kernel

private def box11987_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram0_left 0 0 0 7 (115447380884958) true).map Grid.toRows)
private def box11987_6_gram1_right : Option (Grid 12) := box11987_6_gram1_rightRows.map Grid.ofRows
private theorem box11987_6_gram1_right_eq : splitChild? row11987Orientation.signs box11987_6_gram0_left 0 0 0 7 (115447380884958) true = box11987_6_gram1_right := by decide +kernel

private def box11987_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram1_left.bind (run row11987Orientation.signs 1 0x4071))).map Grid.toRows)
private def box11987_6_gram2_run0 : Option (Grid 12) := box11987_6_gram2_run0Rows.map Grid.ofRows
private theorem box11987_6_gram2_run0_eq : (box11987_6_gram1_left.bind (run row11987Orientation.signs 1 0x4071)) = box11987_6_gram2_run0 := by decide +kernel

private theorem box11987_6_gram2_run : box11987_6_gram1_left.bind (run row11987Orientation.signs 1 0x4071) = box11987_6_gram2_run0 :=
  box11987_6_gram2_run0_eq

private def box11987_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram2_run0 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box11987_6_gram2_left : Option (Grid 12) := box11987_6_gram2_leftRows.map Grid.ofRows
private theorem box11987_6_gram2_left_eq : splitChild? row11987Orientation.signs box11987_6_gram2_run0 0 0 0 5 (66565018421401) false = box11987_6_gram2_left := by decide +kernel

private def box11987_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram2_run0 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box11987_6_gram2_right : Option (Grid 12) := box11987_6_gram2_rightRows.map Grid.ofRows
private theorem box11987_6_gram2_right_eq : splitChild? row11987Orientation.signs box11987_6_gram2_run0 0 0 0 5 (66565018421401) true = box11987_6_gram2_right := by decide +kernel

private theorem box11987_6_gram3_run : box11987_6_gram2_left.bind (run row11987Orientation.signs 0 0x0) = box11987_6_gram2_left :=
  run_from_zero row11987Orientation.signs 0 box11987_6_gram2_left

private def box11987_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram2_left 0 0 0 7 (69984104083915) false).map Grid.toRows)
private def box11987_6_gram3_left : Option (Grid 12) := box11987_6_gram3_leftRows.map Grid.ofRows
private theorem box11987_6_gram3_left_eq : splitChild? row11987Orientation.signs box11987_6_gram2_left 0 0 0 7 (69984104083915) false = box11987_6_gram3_left := by decide +kernel

private def box11987_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram2_left 0 0 0 7 (69984104083915) true).map Grid.toRows)
private def box11987_6_gram3_right : Option (Grid 12) := box11987_6_gram3_rightRows.map Grid.ofRows
private theorem box11987_6_gram3_right_eq : splitChild? row11987Orientation.signs box11987_6_gram2_left 0 0 0 7 (69984104083915) true = box11987_6_gram3_right := by decide +kernel

private def box11987_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750))).map Grid.toRows)
private def box11987_6_gram4_run0 : Option (Grid 12) := box11987_6_gram4_run0Rows.map Grid.ofRows
private theorem box11987_6_gram4_run0_eq : (box11987_6_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750)) = box11987_6_gram4_run0 := by decide +kernel

private theorem box11987_6_gram4_run : box11987_6_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750) = box11987_6_gram4_run0 :=
  box11987_6_gram4_run0_eq

def box11987_6_gram4 : Tree 12 := .close 4 0x5480847054708750
private theorem box11987_6_gram4_checked : box11987_6_gram4.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box11987_6_gram4_run (by decide +kernel)

private def box11987_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram3_right.bind (run row11987Orientation.signs 6 0x805484705470407187507130))).map Grid.toRows)
private def box11987_6_gram5_run0 : Option (Grid 12) := box11987_6_gram5_run0Rows.map Grid.ofRows
private theorem box11987_6_gram5_run0_eq : (box11987_6_gram3_right.bind (run row11987Orientation.signs 6 0x805484705470407187507130)) = box11987_6_gram5_run0 := by decide +kernel

private theorem box11987_6_gram5_run : box11987_6_gram3_right.bind (run row11987Orientation.signs 6 0x805484705470407187507130) = box11987_6_gram5_run0 :=
  box11987_6_gram5_run0_eq

def box11987_6_gram5 : Tree 12 := .close 6 0x805484705470407187507130
private theorem box11987_6_gram5_checked : box11987_6_gram5.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box11987_6_gram5_run (by decide +kernel)

def box11987_6_gram3 : Tree 12 := .split 0 0x0 0 7 (69984104083915) box11987_6_gram4 box11987_6_gram5
private theorem box11987_6_gram3_checked : box11987_6_gram3.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box11987_6_gram3_run box11987_6_gram3_left_eq box11987_6_gram3_right_eq box11987_6_gram4_checked box11987_6_gram5_checked

private theorem box11987_6_gram6_run : box11987_6_gram2_right.bind (run row11987Orientation.signs 0 0x0) = box11987_6_gram2_right :=
  run_from_zero row11987Orientation.signs 0 box11987_6_gram2_right

private def box11987_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram2_right 0 0 0 7 (69984104083915) false).map Grid.toRows)
private def box11987_6_gram6_left : Option (Grid 12) := box11987_6_gram6_leftRows.map Grid.ofRows
private theorem box11987_6_gram6_left_eq : splitChild? row11987Orientation.signs box11987_6_gram2_right 0 0 0 7 (69984104083915) false = box11987_6_gram6_left := by decide +kernel

private def box11987_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram2_right 0 0 0 7 (69984104083915) true).map Grid.toRows)
private def box11987_6_gram6_right : Option (Grid 12) := box11987_6_gram6_rightRows.map Grid.ofRows
private theorem box11987_6_gram6_right_eq : splitChild? row11987Orientation.signs box11987_6_gram2_right 0 0 0 7 (69984104083915) true = box11987_6_gram6_right := by decide +kernel

private def box11987_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram6_left.bind (run row11987Orientation.signs 6 0x108551a45470a18340718170))).map Grid.toRows)
private def box11987_6_gram7_run0 : Option (Grid 12) := box11987_6_gram7_run0Rows.map Grid.ofRows
private theorem box11987_6_gram7_run0_eq : (box11987_6_gram6_left.bind (run row11987Orientation.signs 6 0x108551a45470a18340718170)) = box11987_6_gram7_run0 := by decide +kernel

private theorem box11987_6_gram7_run : box11987_6_gram6_left.bind (run row11987Orientation.signs 6 0x108551a45470a18340718170) = box11987_6_gram7_run0 :=
  box11987_6_gram7_run0_eq

def box11987_6_gram7 : Tree 12 := .close 6 0x108551a45470a18340718170
private theorem box11987_6_gram7_checked : box11987_6_gram7.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box11987_6_gram7_run (by decide +kernel)

private def box11987_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram6_right.bind (run row11987Orientation.signs 4 0x4210b07240712170))).map Grid.toRows)
private def box11987_6_gram8_run0 : Option (Grid 12) := box11987_6_gram8_run0Rows.map Grid.ofRows
private theorem box11987_6_gram8_run0_eq : (box11987_6_gram6_right.bind (run row11987Orientation.signs 4 0x4210b07240712170)) = box11987_6_gram8_run0 := by decide +kernel

private theorem box11987_6_gram8_run : box11987_6_gram6_right.bind (run row11987Orientation.signs 4 0x4210b07240712170) = box11987_6_gram8_run0 :=
  box11987_6_gram8_run0_eq

private def box11987_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram8_run0 0 0 0 5 (89815473589112) false).map Grid.toRows)
private def box11987_6_gram8_left : Option (Grid 12) := box11987_6_gram8_leftRows.map Grid.ofRows
private theorem box11987_6_gram8_left_eq : splitChild? row11987Orientation.signs box11987_6_gram8_run0 0 0 0 5 (89815473589112) false = box11987_6_gram8_left := by decide +kernel

private def box11987_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram8_run0 0 0 0 5 (89815473589112) true).map Grid.toRows)
private def box11987_6_gram8_right : Option (Grid 12) := box11987_6_gram8_rightRows.map Grid.ofRows
private theorem box11987_6_gram8_right_eq : splitChild? row11987Orientation.signs box11987_6_gram8_run0 0 0 0 5 (89815473589112) true = box11987_6_gram8_right := by decide +kernel

private theorem box11987_6_gram9_run : box11987_6_gram8_left.bind (run row11987Orientation.signs 0 0x0) = box11987_6_gram8_left :=
  run_from_zero row11987Orientation.signs 0 box11987_6_gram8_left

private def box11987_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram8_left 0 0 0 7 (92715742484436) false).map Grid.toRows)
private def box11987_6_gram9_left : Option (Grid 12) := box11987_6_gram9_leftRows.map Grid.ofRows
private theorem box11987_6_gram9_left_eq : splitChild? row11987Orientation.signs box11987_6_gram8_left 0 0 0 7 (92715742484436) false = box11987_6_gram9_left := by decide +kernel

private def box11987_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram8_left 0 0 0 7 (92715742484436) true).map Grid.toRows)
private def box11987_6_gram9_right : Option (Grid 12) := box11987_6_gram9_rightRows.map Grid.ofRows
private theorem box11987_6_gram9_right_eq : splitChild? row11987Orientation.signs box11987_6_gram8_left 0 0 0 7 (92715742484436) true = box11987_6_gram9_right := by decide +kernel

private def box11987_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram9_left.bind (run row11987Orientation.signs 6 0x405242715470217072507130))).map Grid.toRows)
private def box11987_6_gram10_run0 : Option (Grid 12) := box11987_6_gram10_run0Rows.map Grid.ofRows
private theorem box11987_6_gram10_run0_eq : (box11987_6_gram9_left.bind (run row11987Orientation.signs 6 0x405242715470217072507130)) = box11987_6_gram10_run0 := by decide +kernel

private theorem box11987_6_gram10_run : box11987_6_gram9_left.bind (run row11987Orientation.signs 6 0x405242715470217072507130) = box11987_6_gram10_run0 :=
  box11987_6_gram10_run0_eq

def box11987_6_gram10 : Tree 12 := .close 6 0x405242715470217072507130
private theorem box11987_6_gram10_checked : box11987_6_gram10.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box11987_6_gram10_run (by decide +kernel)

private def box11987_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram9_right.bind (run row11987Orientation.signs 32 0x213032104031437021502130431032105174403154a0437021502130431032105174a074403154a04370215043105174403154a04310a0b7a0748254b054427140315480b4708470437021304310807340713270517087507130))).map Grid.toRows)
private def box11987_6_gram11_run0 : Option (Grid 12) := box11987_6_gram11_run0Rows.map Grid.ofRows
private theorem box11987_6_gram11_run0_eq : (box11987_6_gram9_right.bind (run row11987Orientation.signs 32 0x213032104031437021502130431032105174403154a0437021502130431032105174a074403154a04370215043105174403154a04310a0b7a0748254b054427140315480b4708470437021304310807340713270517087507130)) = box11987_6_gram11_run0 := by decide +kernel

private def box11987_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram11_run0.bind (run row11987Orientation.signs 13 0x213032104031437021502130431032105174403154a043702150))).map Grid.toRows)
private def box11987_6_gram11_run32 : Option (Grid 12) := box11987_6_gram11_run32Rows.map Grid.ofRows
private theorem box11987_6_gram11_run32_eq : (box11987_6_gram11_run0.bind (run row11987Orientation.signs 13 0x213032104031437021502130431032105174403154a043702150)) = box11987_6_gram11_run32 := by decide +kernel

private theorem box11987_6_gram11_run : box11987_6_gram9_right.bind (run row11987Orientation.signs 45 0x213032104031437021502130431032105174403154a0437021502130431032105174a074403154a04370215043105174403154a04310a0b7a0748254b054427140315480b4708470437021304310807340713270517087507130) = box11987_6_gram11_run32 :=
  run_from_eq row11987Orientation.signs 32 13 0x213032104031437021502130431032105174403154a0437021502130431032105174a074403154a04370215043105174403154a04310a0b7a0748254b054427140315480b4708470437021304310807340713270517087507130 box11987_6_gram11_run0_eq (box11987_6_gram11_run32_eq)

private def box11987_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram11_run32 0 0 0 5 (78190246005256) false).map Grid.toRows)
private def box11987_6_gram11_left : Option (Grid 12) := box11987_6_gram11_leftRows.map Grid.ofRows
private theorem box11987_6_gram11_left_eq : splitChild? row11987Orientation.signs box11987_6_gram11_run32 0 0 0 5 (78190246005256) false = box11987_6_gram11_left := by decide +kernel

private def box11987_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram11_run32 0 0 0 5 (78190246005256) true).map Grid.toRows)
private def box11987_6_gram11_right : Option (Grid 12) := box11987_6_gram11_rightRows.map Grid.ofRows
private theorem box11987_6_gram11_right_eq : splitChild? row11987Orientation.signs box11987_6_gram11_run32 0 0 0 5 (78190246005256) true = box11987_6_gram11_right := by decide +kernel

private def box11987_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram11_left.bind (run row11987Orientation.signs 13 0x7054704340315470437074504310407554714031437051204310))).map Grid.toRows)
private def box11987_6_gram12_run0 : Option (Grid 12) := box11987_6_gram12_run0Rows.map Grid.ofRows
private theorem box11987_6_gram12_run0_eq : (box11987_6_gram11_left.bind (run row11987Orientation.signs 13 0x7054704340315470437074504310407554714031437051204310)) = box11987_6_gram12_run0 := by decide +kernel

private theorem box11987_6_gram12_run : box11987_6_gram11_left.bind (run row11987Orientation.signs 13 0x7054704340315470437074504310407554714031437051204310) = box11987_6_gram12_run0 :=
  box11987_6_gram12_run0_eq

def box11987_6_gram12 : Tree 12 := .close 13 0x7054704340315470437074504310407554714031437051204310
private theorem box11987_6_gram12_checked : box11987_6_gram12.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box11987_6_gram12_run (by decide +kernel)

private def box11987_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram11_right.bind (run row11987Orientation.signs 2 0x54a0a085))).map Grid.toRows)
private def box11987_6_gram13_run0 : Option (Grid 12) := box11987_6_gram13_run0Rows.map Grid.ofRows
private theorem box11987_6_gram13_run0_eq : (box11987_6_gram11_right.bind (run row11987Orientation.signs 2 0x54a0a085)) = box11987_6_gram13_run0 := by decide +kernel

private theorem box11987_6_gram13_run : box11987_6_gram11_right.bind (run row11987Orientation.signs 2 0x54a0a085) = box11987_6_gram13_run0 :=
  box11987_6_gram13_run0_eq

private def box11987_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram13_run0 0 0 0 7 (104081561684697) false).map Grid.toRows)
private def box11987_6_gram13_left : Option (Grid 12) := box11987_6_gram13_leftRows.map Grid.ofRows
private theorem box11987_6_gram13_left_eq : splitChild? row11987Orientation.signs box11987_6_gram13_run0 0 0 0 7 (104081561684697) false = box11987_6_gram13_left := by decide +kernel

private def box11987_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram13_run0 0 0 0 7 (104081561684697) true).map Grid.toRows)
private def box11987_6_gram13_right : Option (Grid 12) := box11987_6_gram13_rightRows.map Grid.ofRows
private theorem box11987_6_gram13_right_eq : splitChild? row11987Orientation.signs box11987_6_gram13_run0 0 0 0 7 (104081561684697) true = box11987_6_gram13_right := by decide +kernel

private def box11987_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram13_left.bind (run row11987Orientation.signs 5 0x43104075547043707450))).map Grid.toRows)
private def box11987_6_gram14_run0 : Option (Grid 12) := box11987_6_gram14_run0Rows.map Grid.ofRows
private theorem box11987_6_gram14_run0_eq : (box11987_6_gram13_left.bind (run row11987Orientation.signs 5 0x43104075547043707450)) = box11987_6_gram14_run0 := by decide +kernel

private theorem box11987_6_gram14_run : box11987_6_gram13_left.bind (run row11987Orientation.signs 5 0x43104075547043707450) = box11987_6_gram14_run0 :=
  box11987_6_gram14_run0_eq

def box11987_6_gram14 : Tree 12 := .close 5 0x43104075547043707450
private theorem box11987_6_gram14_checked : box11987_6_gram14.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box11987_6_gram14_run (by decide +kernel)

private def box11987_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram13_right.bind (run row11987Orientation.signs 32 0xb296b985b28595439243b962b8505340431054bab4a7b276b28593845374b05492434271403184a04370845082504250534074302130431054bab4a7b875a07480734031b470437032708750743072307130))).map Grid.toRows)
private def box11987_6_gram15_run0 : Option (Grid 12) := box11987_6_gram15_run0Rows.map Grid.ofRows
private theorem box11987_6_gram15_run0_eq : (box11987_6_gram13_right.bind (run row11987Orientation.signs 32 0xb296b985b28595439243b962b8505340431054bab4a7b276b28593845374b05492434271403184a04370845082504250534074302130431054bab4a7b875a07480734031b470437032708750743072307130)) = box11987_6_gram15_run0 := by decide +kernel

private def box11987_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram15_run0.bind (run row11987Orientation.signs 9 0xb296b985b28595439243b962b85053404310))).map Grid.toRows)
private def box11987_6_gram15_run32 : Option (Grid 12) := box11987_6_gram15_run32Rows.map Grid.ofRows
private theorem box11987_6_gram15_run32_eq : (box11987_6_gram15_run0.bind (run row11987Orientation.signs 9 0xb296b985b28595439243b962b85053404310)) = box11987_6_gram15_run32 := by decide +kernel

private theorem box11987_6_gram15_run : box11987_6_gram13_right.bind (run row11987Orientation.signs 41 0xb296b985b28595439243b962b8505340431054bab4a7b276b28593845374b05492434271403184a04370845082504250534074302130431054bab4a7b875a07480734031b470437032708750743072307130) = box11987_6_gram15_run32 :=
  run_from_eq row11987Orientation.signs 32 9 0xb296b985b28595439243b962b8505340431054bab4a7b276b28593845374b05492434271403184a04370845082504250534074302130431054bab4a7b875a07480734031b470437032708750743072307130 box11987_6_gram15_run0_eq (box11987_6_gram15_run32_eq)

def box11987_6_gram15 : Tree 12 := .close 41 0xb296b985b28595439243b962b8505340431054bab4a7b276b28593845374b05492434271403184a04370845082504250534074302130431054bab4a7b875a07480734031b470437032708750743072307130
private theorem box11987_6_gram15_checked : box11987_6_gram15.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box11987_6_gram15_run (by decide +kernel)

def box11987_6_gram13 : Tree 12 := .split 2 0x54a0a085 0 7 (104081561684697) box11987_6_gram14 box11987_6_gram15
private theorem box11987_6_gram13_checked : box11987_6_gram13.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box11987_6_gram13_run box11987_6_gram13_left_eq box11987_6_gram13_right_eq box11987_6_gram14_checked box11987_6_gram15_checked

def box11987_6_gram11 : Tree 12 := .split 45 0x213032104031437021502130431032105174403154a0437021502130431032105174a074403154a04370215043105174403154a04310a0b7a0748254b054427140315480b4708470437021304310807340713270517087507130 0 5 (78190246005256) box11987_6_gram12 box11987_6_gram13
private theorem box11987_6_gram11_checked : box11987_6_gram11.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box11987_6_gram11_run box11987_6_gram11_left_eq box11987_6_gram11_right_eq box11987_6_gram12_checked box11987_6_gram13_checked

def box11987_6_gram9 : Tree 12 := .split 0 0x0 0 7 (92715742484436) box11987_6_gram10 box11987_6_gram11
private theorem box11987_6_gram9_checked : box11987_6_gram9.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box11987_6_gram9_run box11987_6_gram9_left_eq box11987_6_gram9_right_eq box11987_6_gram10_checked box11987_6_gram11_checked

private def box11987_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram8_right.bind (run row11987Orientation.signs 2 0xa0858750))).map Grid.toRows)
private def box11987_6_gram16_run0 : Option (Grid 12) := box11987_6_gram16_run0Rows.map Grid.ofRows
private theorem box11987_6_gram16_run0_eq : (box11987_6_gram8_right.bind (run row11987Orientation.signs 2 0xa0858750)) = box11987_6_gram16_run0 := by decide +kernel

private theorem box11987_6_gram16_run : box11987_6_gram8_right.bind (run row11987Orientation.signs 2 0xa0858750) = box11987_6_gram16_run0 :=
  box11987_6_gram16_run0_eq

private def box11987_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram16_run0 0 0 0 7 (92715742484436) false).map Grid.toRows)
private def box11987_6_gram16_left : Option (Grid 12) := box11987_6_gram16_leftRows.map Grid.ofRows
private theorem box11987_6_gram16_left_eq : splitChild? row11987Orientation.signs box11987_6_gram16_run0 0 0 0 7 (92715742484436) false = box11987_6_gram16_left := by decide +kernel

private def box11987_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram16_run0 0 0 0 7 (92715742484436) true).map Grid.toRows)
private def box11987_6_gram16_right : Option (Grid 12) := box11987_6_gram16_rightRows.map Grid.ofRows
private theorem box11987_6_gram16_right_eq : splitChild? row11987Orientation.signs box11987_6_gram16_run0 0 0 0 7 (92715742484436) true = box11987_6_gram16_right := by decide +kernel

private def box11987_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram16_left.bind (run row11987Orientation.signs 8 0x8470a074825442714071847021707130))).map Grid.toRows)
private def box11987_6_gram17_run0 : Option (Grid 12) := box11987_6_gram17_run0Rows.map Grid.ofRows
private theorem box11987_6_gram17_run0_eq : (box11987_6_gram16_left.bind (run row11987Orientation.signs 8 0x8470a074825442714071847021707130)) = box11987_6_gram17_run0 := by decide +kernel

private theorem box11987_6_gram17_run : box11987_6_gram16_left.bind (run row11987Orientation.signs 8 0x8470a074825442714071847021707130) = box11987_6_gram17_run0 :=
  box11987_6_gram17_run0_eq

private def box11987_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram17_run0 0 0 0 5 (101440701172968) false).map Grid.toRows)
private def box11987_6_gram17_left : Option (Grid 12) := box11987_6_gram17_leftRows.map Grid.ofRows
private theorem box11987_6_gram17_left_eq : splitChild? row11987Orientation.signs box11987_6_gram17_run0 0 0 0 5 (101440701172968) false = box11987_6_gram17_left := by decide +kernel

private def box11987_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram17_run0 0 0 0 5 (101440701172968) true).map Grid.toRows)
private def box11987_6_gram17_right : Option (Grid 12) := box11987_6_gram17_rightRows.map Grid.ofRows
private theorem box11987_6_gram17_right_eq : splitChild? row11987Orientation.signs box11987_6_gram17_run0 0 0 0 5 (101440701172968) true = box11987_6_gram17_right := by decide +kernel

private def box11987_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram17_left.bind (run row11987Orientation.signs 7 0x70547043547074104310407554a0))).map Grid.toRows)
private def box11987_6_gram18_run0 : Option (Grid 12) := box11987_6_gram18_run0Rows.map Grid.ofRows
private theorem box11987_6_gram18_run0_eq : (box11987_6_gram17_left.bind (run row11987Orientation.signs 7 0x70547043547074104310407554a0)) = box11987_6_gram18_run0 := by decide +kernel

private theorem box11987_6_gram18_run : box11987_6_gram17_left.bind (run row11987Orientation.signs 7 0x70547043547074104310407554a0) = box11987_6_gram18_run0 :=
  box11987_6_gram18_run0_eq

def box11987_6_gram18 : Tree 12 := .close 7 0x70547043547074104310407554a0
private theorem box11987_6_gram18_checked : box11987_6_gram18.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box11987_6_gram18_run (by decide +kernel)

private def box11987_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram17_right.bind (run row11987Orientation.signs 24 0x905295429042429892b6b985b28592859580845082509084807387b590a4b850a0b5b05454a0b4508450b085a0855480))).map Grid.toRows)
private def box11987_6_gram19_run0 : Option (Grid 12) := box11987_6_gram19_run0Rows.map Grid.ofRows
private theorem box11987_6_gram19_run0_eq : (box11987_6_gram17_right.bind (run row11987Orientation.signs 24 0x905295429042429892b6b985b28592859580845082509084807387b590a4b850a0b5b05454a0b4508450b085a0855480)) = box11987_6_gram19_run0 := by decide +kernel

private theorem box11987_6_gram19_run : box11987_6_gram17_right.bind (run row11987Orientation.signs 24 0x905295429042429892b6b985b28592859580845082509084807387b590a4b850a0b5b05454a0b4508450b085a0855480) = box11987_6_gram19_run0 :=
  box11987_6_gram19_run0_eq

def box11987_6_gram19 : Tree 12 := .close 24 0x905295429042429892b6b985b28592859580845082509084807387b590a4b850a0b5b05454a0b4508450b085a0855480
private theorem box11987_6_gram19_checked : box11987_6_gram19.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box11987_6_gram19_run (by decide +kernel)

def box11987_6_gram17 : Tree 12 := .split 8 0x8470a074825442714071847021707130 0 5 (101440701172968) box11987_6_gram18 box11987_6_gram19
private theorem box11987_6_gram17_checked : box11987_6_gram17.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box11987_6_gram17_run box11987_6_gram17_left_eq box11987_6_gram17_right_eq box11987_6_gram18_checked box11987_6_gram19_checked

private def box11987_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram16_right.bind (run row11987Orientation.signs 16 0xb27676b2b276b285825095a8b875a87582738073607242714071327087507130))).map Grid.toRows)
private def box11987_6_gram20_run0 : Option (Grid 12) := box11987_6_gram20_run0Rows.map Grid.ofRows
private theorem box11987_6_gram20_run0_eq : (box11987_6_gram16_right.bind (run row11987Orientation.signs 16 0xb27676b2b276b285825095a8b875a87582738073607242714071327087507130)) = box11987_6_gram20_run0 := by decide +kernel

private theorem box11987_6_gram20_run : box11987_6_gram16_right.bind (run row11987Orientation.signs 16 0xb27676b2b276b285825095a8b875a87582738073607242714071327087507130) = box11987_6_gram20_run0 :=
  box11987_6_gram20_run0_eq

private def box11987_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram20_run0 0 0 0 5 (101440701172968) false).map Grid.toRows)
private def box11987_6_gram20_left : Option (Grid 12) := box11987_6_gram20_leftRows.map Grid.ofRows
private theorem box11987_6_gram20_left_eq : splitChild? row11987Orientation.signs box11987_6_gram20_run0 0 0 0 5 (101440701172968) false = box11987_6_gram20_left := by decide +kernel

private def box11987_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram20_run0 0 0 0 5 (101440701172968) true).map Grid.toRows)
private def box11987_6_gram20_right : Option (Grid 12) := box11987_6_gram20_rightRows.map Grid.ofRows
private theorem box11987_6_gram20_right_eq : splitChild? row11987Orientation.signs box11987_6_gram20_run0 0 0 0 5 (101440701172968) true = box11987_6_gram20_right := by decide +kernel

private def box11987_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram20_left.bind (run row11987Orientation.signs 26 0x938476b24031437084504310b27676b2403184a043704310b27676b240314370431040314370b2857285a0754031437082504310))).map Grid.toRows)
private def box11987_6_gram21_run0 : Option (Grid 12) := box11987_6_gram21_run0Rows.map Grid.ofRows
private theorem box11987_6_gram21_run0_eq : (box11987_6_gram20_left.bind (run row11987Orientation.signs 26 0x938476b24031437084504310b27676b2403184a043704310b27676b240314370431040314370b2857285a0754031437082504310)) = box11987_6_gram21_run0 := by decide +kernel

private theorem box11987_6_gram21_run : box11987_6_gram20_left.bind (run row11987Orientation.signs 26 0x938476b24031437084504310b27676b2403184a043704310b27676b240314370431040314370b2857285a0754031437082504310) = box11987_6_gram21_run0 :=
  box11987_6_gram21_run0_eq

private def box11987_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram21_run0 0 0 0 7 (104081561684697) false).map Grid.toRows)
private def box11987_6_gram21_left : Option (Grid 12) := box11987_6_gram21_leftRows.map Grid.ofRows
private theorem box11987_6_gram21_left_eq : splitChild? row11987Orientation.signs box11987_6_gram21_run0 0 0 0 7 (104081561684697) false = box11987_6_gram21_left := by decide +kernel

private def box11987_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_6_gram21_run0 0 0 0 7 (104081561684697) true).map Grid.toRows)
private def box11987_6_gram21_right : Option (Grid 12) := box11987_6_gram21_rightRows.map Grid.ofRows
private theorem box11987_6_gram21_right_eq : splitChild? row11987Orientation.signs box11987_6_gram21_run0 0 0 0 7 (104081561684697) true = box11987_6_gram21_right := by decide +kernel

private def box11987_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram21_left.bind (run row11987Orientation.signs 32 0x92b6b985b285924395804370b8504310429693849084b05492439062403154a0b47084704370845074306420431090a49384a07460749243427140316470437032702170425071304310))).map Grid.toRows)
private def box11987_6_gram22_run0 : Option (Grid 12) := box11987_6_gram22_run0Rows.map Grid.ofRows
private theorem box11987_6_gram22_run0_eq : (box11987_6_gram21_left.bind (run row11987Orientation.signs 32 0x92b6b985b285924395804370b8504310429693849084b05492439062403154a0b47084704370845074306420431090a49384a07460749243427140316470437032702170425071304310)) = box11987_6_gram22_run0 := by decide +kernel

private def box11987_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram22_run0.bind (run row11987Orientation.signs 5 0x92b6b985b28592439580))).map Grid.toRows)
private def box11987_6_gram22_run32 : Option (Grid 12) := box11987_6_gram22_run32Rows.map Grid.ofRows
private theorem box11987_6_gram22_run32_eq : (box11987_6_gram22_run0.bind (run row11987Orientation.signs 5 0x92b6b985b28592439580)) = box11987_6_gram22_run32 := by decide +kernel

private theorem box11987_6_gram22_run : box11987_6_gram21_left.bind (run row11987Orientation.signs 37 0x92b6b985b285924395804370b8504310429693849084b05492439062403154a0b47084704370845074306420431090a49384a07460749243427140316470437032702170425071304310) = box11987_6_gram22_run32 :=
  run_from_eq row11987Orientation.signs 32 5 0x92b6b985b285924395804370b8504310429693849084b05492439062403154a0b47084704370845074306420431090a49384a07460749243427140316470437032702170425071304310 box11987_6_gram22_run0_eq (box11987_6_gram22_run32_eq)

def box11987_6_gram22 : Tree 12 := .close 37 0x92b6b985b285924395804370b8504310429693849084b05492439062403154a0b47084704370845074306420431090a49384a07460749243427140316470437032702170425071304310
private theorem box11987_6_gram22_checked : box11987_6_gram22.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box11987_6_gram22_run (by decide +kernel)

private def box11987_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram21_right.bind (run row11987Orientation.signs 32 0x321032b621b6b285b375b1a463949384617476b264726372a1726172427184a04370b1708450a25082504250a14074302130642061205310431053a8a0b7b4a7b276b285b875a875b0756074b154807376b2403154a0b470437032705170217087504250743072307130))).map Grid.toRows)
private def box11987_6_gram23_run0 : Option (Grid 12) := box11987_6_gram23_run0Rows.map Grid.ofRows
private theorem box11987_6_gram23_run0_eq : (box11987_6_gram21_right.bind (run row11987Orientation.signs 32 0x321032b621b6b285b375b1a463949384617476b264726372a1726172427184a04370b1708450a25082504250a14074302130642061205310431053a8a0b7b4a7b276b285b875a875b0756074b154807376b2403154a0b470437032705170217087504250743072307130)) = box11987_6_gram23_run0 := by decide +kernel

private def box11987_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram23_run0.bind (run row11987Orientation.signs 21 0x321032b621b6b285b375b1a463949384617476b264726372a1726172427184a04370b1708450a2508250))).map Grid.toRows)
private def box11987_6_gram23_run32 : Option (Grid 12) := box11987_6_gram23_run32Rows.map Grid.ofRows
private theorem box11987_6_gram23_run32_eq : (box11987_6_gram23_run0.bind (run row11987Orientation.signs 21 0x321032b621b6b285b375b1a463949384617476b264726372a1726172427184a04370b1708450a2508250)) = box11987_6_gram23_run32 := by decide +kernel

private theorem box11987_6_gram23_run : box11987_6_gram21_right.bind (run row11987Orientation.signs 53 0x321032b621b6b285b375b1a463949384617476b264726372a1726172427184a04370b1708450a25082504250a14074302130642061205310431053a8a0b7b4a7b276b285b875a875b0756074b154807376b2403154a0b470437032705170217087504250743072307130) = box11987_6_gram23_run32 :=
  run_from_eq row11987Orientation.signs 32 21 0x321032b621b6b285b375b1a463949384617476b264726372a1726172427184a04370b1708450a25082504250a14074302130642061205310431053a8a0b7b4a7b276b285b875a875b0756074b154807376b2403154a0b470437032705170217087504250743072307130 box11987_6_gram23_run0_eq (box11987_6_gram23_run32_eq)

def box11987_6_gram23 : Tree 12 := .close 53 0x321032b621b6b285b375b1a463949384617476b264726372a1726172427184a04370b1708450a25082504250a14074302130642061205310431053a8a0b7b4a7b276b285b875a875b0756074b154807376b2403154a0b470437032705170217087504250743072307130
private theorem box11987_6_gram23_checked : box11987_6_gram23.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box11987_6_gram23_run (by decide +kernel)

def box11987_6_gram21 : Tree 12 := .split 26 0x938476b24031437084504310b27676b2403184a043704310b27676b240314370431040314370b2857285a0754031437082504310 0 7 (104081561684697) box11987_6_gram22 box11987_6_gram23
private theorem box11987_6_gram21_checked : box11987_6_gram21.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box11987_6_gram21_run box11987_6_gram21_left_eq box11987_6_gram21_right_eq box11987_6_gram22_checked box11987_6_gram23_checked

private def box11987_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram20_right.bind (run row11987Orientation.signs 32 0x809490629271403197a084a0978043702150431092b672b6b28591849084607476b260b2403184a0437081708450825051306420431053a890a8b2857285b085a085b875a875a07590a4a074807360524031437051708750825042504310))).map Grid.toRows)
private def box11987_6_gram24_run0 : Option (Grid 12) := box11987_6_gram24_run0Rows.map Grid.ofRows
private theorem box11987_6_gram24_run0_eq : (box11987_6_gram20_right.bind (run row11987Orientation.signs 32 0x809490629271403197a084a0978043702150431092b672b6b28591849084607476b260b2403184a0437081708450825051306420431053a890a8b2857285b085a085b875a875a07590a4a074807360524031437051708750825042504310)) = box11987_6_gram24_run0 := by decide +kernel

private def box11987_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram24_run0.bind (run row11987Orientation.signs 15 0x809490629271403197a084a0978043702150431092b672b6b28591849084))).map Grid.toRows)
private def box11987_6_gram24_run32 : Option (Grid 12) := box11987_6_gram24_run32Rows.map Grid.ofRows
private theorem box11987_6_gram24_run32_eq : (box11987_6_gram24_run0.bind (run row11987Orientation.signs 15 0x809490629271403197a084a0978043702150431092b672b6b28591849084)) = box11987_6_gram24_run32 := by decide +kernel

private theorem box11987_6_gram24_run : box11987_6_gram20_right.bind (run row11987Orientation.signs 47 0x809490629271403197a084a0978043702150431092b672b6b28591849084607476b260b2403184a0437081708450825051306420431053a890a8b2857285b085a085b875a875a07590a4a074807360524031437051708750825042504310) = box11987_6_gram24_run32 :=
  run_from_eq row11987Orientation.signs 32 15 0x809490629271403197a084a0978043702150431092b672b6b28591849084607476b260b2403184a0437081708450825051306420431053a890a8b2857285b085a085b875a875a07590a4a074807360524031437051708750825042504310 box11987_6_gram24_run0_eq (box11987_6_gram24_run32_eq)

def box11987_6_gram24 : Tree 12 := .close 47 0x809490629271403197a084a0978043702150431092b672b6b28591849084607476b260b2403184a0437081708450825051306420431053a890a8b2857285b085a085b875a875a07590a4a074807360524031437051708750825042504310
private theorem box11987_6_gram24_checked : box11987_6_gram24.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box11987_6_gram24_run (by decide +kernel)

def box11987_6_gram20 : Tree 12 := .split 16 0xb27676b2b276b285825095a8b875a87582738073607242714071327087507130 0 5 (101440701172968) box11987_6_gram21 box11987_6_gram24
private theorem box11987_6_gram20_checked : box11987_6_gram20.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box11987_6_gram20_run box11987_6_gram20_left_eq box11987_6_gram20_right_eq box11987_6_gram21_checked box11987_6_gram24_checked

def box11987_6_gram16 : Tree 12 := .split 2 0xa0858750 0 7 (92715742484436) box11987_6_gram17 box11987_6_gram20
private theorem box11987_6_gram16_checked : box11987_6_gram16.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box11987_6_gram16_run box11987_6_gram16_left_eq box11987_6_gram16_right_eq box11987_6_gram17_checked box11987_6_gram20_checked

def box11987_6_gram8 : Tree 12 := .split 4 0x4210b07240712170 0 5 (89815473589112) box11987_6_gram9 box11987_6_gram16
private theorem box11987_6_gram8_checked : box11987_6_gram8.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box11987_6_gram8_run box11987_6_gram8_left_eq box11987_6_gram8_right_eq box11987_6_gram9_checked box11987_6_gram16_checked

def box11987_6_gram6 : Tree 12 := .split 0 0x0 0 7 (69984104083915) box11987_6_gram7 box11987_6_gram8
private theorem box11987_6_gram6_checked : box11987_6_gram6.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box11987_6_gram6_run box11987_6_gram6_left_eq box11987_6_gram6_right_eq box11987_6_gram7_checked box11987_6_gram8_checked

def box11987_6_gram2 : Tree 12 := .split 1 0x4071 0 5 (66565018421401) box11987_6_gram3 box11987_6_gram6
private theorem box11987_6_gram2_checked : box11987_6_gram2.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11987_6_gram2_run box11987_6_gram2_left_eq box11987_6_gram2_right_eq box11987_6_gram3_checked box11987_6_gram6_checked

private def box11987_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram1_right.bind (run row11987Orientation.signs 32 0x21b6b18681b5b875b1a48694a1746174517486a3875376b263b26472b372a37263726172764276b1b271427184a05340743071302130642061204310321054baa6b7b4a742b6b2768475b1a45374a174a074607480734073704376b2b172a1726172437021708740743071302130642043104210321054bab4a7b2a7b2768475a274b132703242714031532184a043702170874074307130213043104210321084755174b17376b25472b372514270324271403184a0b4704370217087407130213043104210321070324031437021707130213043103210a0b7b276a07476b2703240712170713021303210b27670322170713021303210703221707130213032107032217071302130321070323270217071302130b0727032327060725072703232707230))).map Grid.toRows)
private def box11987_6_gram25_run0 : Option (Grid 12) := box11987_6_gram25_run0Rows.map Grid.ofRows
private theorem box11987_6_gram25_run0_eq : (box11987_6_gram1_right.bind (run row11987Orientation.signs 32 0x21b6b18681b5b875b1a48694a1746174517486a3875376b263b26472b372a37263726172764276b1b271427184a05340743071302130642061204310321054baa6b7b4a742b6b2768475b1a45374a174a074607480734073704376b2b172a1726172437021708740743071302130642043104210321054bab4a7b2a7b2768475a274b132703242714031532184a043702170874074307130213043104210321084755174b17376b25472b372514270324271403184a0b4704370217087407130213043104210321070324031437021707130213043103210a0b7b276a07476b2703240712170713021303210b27670322170713021303210703221707130213032107032217071302130321070323270217071302130b0727032327060725072703232707230)) = box11987_6_gram25_run0 := by decide +kernel

private def box11987_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram25_run0.bind (run row11987Orientation.signs 32 0x21b6b18681b5b875b1a48694a1746174517486a3875376b263b26472b372a37263726172764276b1b271427184a05340743071302130642061204310321054baa6b7b4a742b6b2768475b1a45374a174a074607480734073704376b2b172a1726172437021708740743071302130642043104210321054bab4a7b2a7b2768475a274b132703242714031532184a043702170874074307130213043104210321084755174b17376b25472b372514270324271403184a0b4704370217087407130213043104210321070324031437021707130213043103210a0b7b276a07476b2703240712170))).map Grid.toRows)
private def box11987_6_gram25_run32 : Option (Grid 12) := box11987_6_gram25_run32Rows.map Grid.ofRows
private theorem box11987_6_gram25_run32_eq : (box11987_6_gram25_run0.bind (run row11987Orientation.signs 32 0x21b6b18681b5b875b1a48694a1746174517486a3875376b263b26472b372a37263726172764276b1b271427184a05340743071302130642061204310321054baa6b7b4a742b6b2768475b1a45374a174a074607480734073704376b2b172a1726172437021708740743071302130642043104210321054bab4a7b2a7b2768475a274b132703242714031532184a043702170874074307130213043104210321084755174b17376b25472b372514270324271403184a0b4704370217087407130213043104210321070324031437021707130213043103210a0b7b276a07476b2703240712170)) = box11987_6_gram25_run32 := by decide +kernel

private def box11987_6_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram25_run32.bind (run row11987Orientation.signs 32 0x21b6b18681b5b875b1a48694a1746174517486a3875376b263b26472b372a37263726172764276b1b271427184a05340743071302130642061204310321054baa6b7b4a742b6b2768475b1a45374a174a074607480734073704376b2b172a1726172437021708740743071302130642043104210321054bab4a7b2a7b2768475a274b132703242714031532184a043702170874074307130213043104210321084755174b173))).map Grid.toRows)
private def box11987_6_gram25_run64 : Option (Grid 12) := box11987_6_gram25_run64Rows.map Grid.ofRows
private theorem box11987_6_gram25_run64_eq : (box11987_6_gram25_run32.bind (run row11987Orientation.signs 32 0x21b6b18681b5b875b1a48694a1746174517486a3875376b263b26472b372a37263726172764276b1b271427184a05340743071302130642061204310321054baa6b7b4a742b6b2768475b1a45374a174a074607480734073704376b2b172a1726172437021708740743071302130642043104210321054bab4a7b2a7b2768475a274b132703242714031532184a043702170874074307130213043104210321084755174b173)) = box11987_6_gram25_run64 := by decide +kernel

private def box11987_6_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram25_run64.bind (run row11987Orientation.signs 32 0x21b6b18681b5b875b1a48694a1746174517486a3875376b263b26472b372a37263726172764276b1b271427184a05340743071302130642061204310321054baa6b7b4a742b6b2768475b1a45374a174a074607480734073704376b2b172a172617243702170))).map Grid.toRows)
private def box11987_6_gram25_run96 : Option (Grid 12) := box11987_6_gram25_run96Rows.map Grid.ofRows
private theorem box11987_6_gram25_run96_eq : (box11987_6_gram25_run64.bind (run row11987Orientation.signs 32 0x21b6b18681b5b875b1a48694a1746174517486a3875376b263b26472b372a37263726172764276b1b271427184a05340743071302130642061204310321054baa6b7b4a742b6b2768475b1a45374a174a074607480734073704376b2b172a172617243702170)) = box11987_6_gram25_run96 := by decide +kernel

private def box11987_6_gram25_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_6_gram25_run96.bind (run row11987Orientation.signs 19 0x21b6b18681b5b875b1a48694a1746174517486a3875376b263b26472b372a372637261727642))).map Grid.toRows)
private def box11987_6_gram25_run128 : Option (Grid 12) := box11987_6_gram25_run128Rows.map Grid.ofRows
private theorem box11987_6_gram25_run128_eq : (box11987_6_gram25_run96.bind (run row11987Orientation.signs 19 0x21b6b18681b5b875b1a48694a1746174517486a3875376b263b26472b372a372637261727642)) = box11987_6_gram25_run128 := by decide +kernel

private theorem box11987_6_gram25_run : box11987_6_gram1_right.bind (run row11987Orientation.signs 147 0x21b6b18681b5b875b1a48694a1746174517486a3875376b263b26472b372a37263726172764276b1b271427184a05340743071302130642061204310321054baa6b7b4a742b6b2768475b1a45374a174a074607480734073704376b2b172a1726172437021708740743071302130642043104210321054bab4a7b2a7b2768475a274b132703242714031532184a043702170874074307130213043104210321084755174b17376b25472b372514270324271403184a0b4704370217087407130213043104210321070324031437021707130213043103210a0b7b276a07476b2703240712170713021303210b27670322170713021303210703221707130213032107032217071302130321070323270217071302130b0727032327060725072703232707230) = box11987_6_gram25_run128 :=
  run_from_eq row11987Orientation.signs 32 115 0x21b6b18681b5b875b1a48694a1746174517486a3875376b263b26472b372a37263726172764276b1b271427184a05340743071302130642061204310321054baa6b7b4a742b6b2768475b1a45374a174a074607480734073704376b2b172a1726172437021708740743071302130642043104210321054bab4a7b2a7b2768475a274b132703242714031532184a043702170874074307130213043104210321084755174b17376b25472b372514270324271403184a0b4704370217087407130213043104210321070324031437021707130213043103210a0b7b276a07476b2703240712170713021303210b27670322170713021303210703221707130213032107032217071302130321070323270217071302130b0727032327060725072703232707230 box11987_6_gram25_run0_eq (run_from_eq row11987Orientation.signs 32 83 0x21b6b18681b5b875b1a48694a1746174517486a3875376b263b26472b372a37263726172764276b1b271427184a05340743071302130642061204310321054baa6b7b4a742b6b2768475b1a45374a174a074607480734073704376b2b172a1726172437021708740743071302130642043104210321054bab4a7b2a7b2768475a274b132703242714031532184a043702170874074307130213043104210321084755174b17376b25472b372514270324271403184a0b4704370217087407130213043104210321070324031437021707130213043103210a0b7b276a07476b2703240712170 box11987_6_gram25_run32_eq (run_from_eq row11987Orientation.signs 32 51 0x21b6b18681b5b875b1a48694a1746174517486a3875376b263b26472b372a37263726172764276b1b271427184a05340743071302130642061204310321054baa6b7b4a742b6b2768475b1a45374a174a074607480734073704376b2b172a1726172437021708740743071302130642043104210321054bab4a7b2a7b2768475a274b132703242714031532184a043702170874074307130213043104210321084755174b173 box11987_6_gram25_run64_eq (run_from_eq row11987Orientation.signs 32 19 0x21b6b18681b5b875b1a48694a1746174517486a3875376b263b26472b372a37263726172764276b1b271427184a05340743071302130642061204310321054baa6b7b4a742b6b2768475b1a45374a174a074607480734073704376b2b172a172617243702170 box11987_6_gram25_run96_eq (box11987_6_gram25_run128_eq))))

def box11987_6_gram25 : Tree 12 := .close 147 0x21b6b18681b5b875b1a48694a1746174517486a3875376b263b26472b372a37263726172764276b1b271427184a05340743071302130642061204310321054baa6b7b4a742b6b2768475b1a45374a174a074607480734073704376b2b172a1726172437021708740743071302130642043104210321054bab4a7b2a7b2768475a274b132703242714031532184a043702170874074307130213043104210321084755174b17376b25472b372514270324271403184a0b4704370217087407130213043104210321070324031437021707130213043103210a0b7b276a07476b2703240712170713021303210b27670322170713021303210703221707130213032107032217071302130321070323270217071302130b0727032327060725072703232707230
private theorem box11987_6_gram25_checked : box11987_6_gram25.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box11987_6_gram25_run (by decide +kernel)

def box11987_6_gram1 : Tree 12 := .split 0 0x0 0 7 (115447380884958) box11987_6_gram2 box11987_6_gram25
theorem box11987_6_gram1_checked : box11987_6_gram1.checkToFrom row11987Orientation.signs (fun _ => false) box11987_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11987_6_gram1_run box11987_6_gram1_left_eq box11987_6_gram1_right_eq box11987_6_gram2_checked box11987_6_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
