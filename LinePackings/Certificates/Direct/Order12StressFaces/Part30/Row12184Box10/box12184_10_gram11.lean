module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box10.Bounds

/-! # Gram checks for row 12184 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_10_gram11_run : box12184_10_gram10_left.bind (run row12184Orientation.signs 0 0x0) = box12184_10_gram10_left :=
  run_from_zero row12184Orientation.signs 0 box12184_10_gram10_left

private def box12184_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram10_left 0 0 0 5 (161990188302143) false).map Grid.toRows)
private def box12184_10_gram11_left : Option (Grid 12) := box12184_10_gram11_leftRows.map Grid.ofRows
private theorem box12184_10_gram11_left_eq : splitChild? row12184Orientation.signs box12184_10_gram10_left 0 0 0 5 (161990188302143) false = box12184_10_gram11_left := by decide +kernel

private def box12184_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram10_left 0 0 0 5 (161990188302143) true).map Grid.toRows)
private def box12184_10_gram11_right : Option (Grid 12) := box12184_10_gram11_rightRows.map Grid.ofRows
private theorem box12184_10_gram11_right_eq : splitChild? row12184Orientation.signs box12184_10_gram10_left 0 0 0 5 (161990188302143) true = box12184_10_gram11_right := by decide +kernel

private theorem box12184_10_gram12_run : box12184_10_gram11_left.bind (run row12184Orientation.signs 0 0x0) = box12184_10_gram11_left :=
  run_from_zero row12184Orientation.signs 0 box12184_10_gram11_left

private def box12184_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram11_left 0 0 0 7 (73411554828950) false).map Grid.toRows)
private def box12184_10_gram12_left : Option (Grid 12) := box12184_10_gram12_leftRows.map Grid.ofRows
private theorem box12184_10_gram12_left_eq : splitChild? row12184Orientation.signs box12184_10_gram11_left 0 0 0 7 (73411554828950) false = box12184_10_gram12_left := by decide +kernel

private def box12184_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram11_left 0 0 0 7 (73411554828950) true).map Grid.toRows)
private def box12184_10_gram12_right : Option (Grid 12) := box12184_10_gram12_rightRows.map Grid.ofRows
private theorem box12184_10_gram12_right_eq : splitChild? row12184Orientation.signs box12184_10_gram11_left 0 0 0 7 (73411554828950) true = box12184_10_gram12_right := by decide +kernel

private def box12184_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram12_left.bind (run row12184Orientation.signs 6 0x8570875085b785a785708730))).map Grid.toRows)
private def box12184_10_gram13_run0 : Option (Grid 12) := box12184_10_gram13_run0Rows.map Grid.ofRows
private theorem box12184_10_gram13_run0_eq : (box12184_10_gram12_left.bind (run row12184Orientation.signs 6 0x8570875085b785a785708730)) = box12184_10_gram13_run0 := by decide +kernel

private theorem box12184_10_gram13_run : box12184_10_gram12_left.bind (run row12184Orientation.signs 6 0x8570875085b785a785708730) = box12184_10_gram13_run0 :=
  box12184_10_gram13_run0_eq

def box12184_10_gram13 : Tree 12 := .close 6 0x8570875085b785a785708730
private theorem box12184_10_gram13_checked : box12184_10_gram13.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box12184_10_gram13_run (by decide +kernel)

private def box12184_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram12_right.bind (run row12184Orientation.signs 6 0x217072303210217072507130))).map Grid.toRows)
private def box12184_10_gram14_run0 : Option (Grid 12) := box12184_10_gram14_run0Rows.map Grid.ofRows
private theorem box12184_10_gram14_run0_eq : (box12184_10_gram12_right.bind (run row12184Orientation.signs 6 0x217072303210217072507130)) = box12184_10_gram14_run0 := by decide +kernel

private theorem box12184_10_gram14_run : box12184_10_gram12_right.bind (run row12184Orientation.signs 6 0x217072303210217072507130) = box12184_10_gram14_run0 :=
  box12184_10_gram14_run0_eq

private def box12184_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram14_run0 0 0 0 5 (139059443395827) false).map Grid.toRows)
private def box12184_10_gram14_left : Option (Grid 12) := box12184_10_gram14_leftRows.map Grid.ofRows
private theorem box12184_10_gram14_left_eq : splitChild? row12184Orientation.signs box12184_10_gram14_run0 0 0 0 5 (139059443395827) false = box12184_10_gram14_left := by decide +kernel

private def box12184_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram14_run0 0 0 0 5 (139059443395827) true).map Grid.toRows)
private def box12184_10_gram14_right : Option (Grid 12) := box12184_10_gram14_rightRows.map Grid.ofRows
private theorem box12184_10_gram14_right_eq : splitChild? row12184Orientation.signs box12184_10_gram14_run0 0 0 0 5 (139059443395827) true = box12184_10_gram14_right := by decide +kernel

private def box12184_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram14_left.bind (run row12184Orientation.signs 4 0x7530531051705120))).map Grid.toRows)
private def box12184_10_gram15_run0 : Option (Grid 12) := box12184_10_gram15_run0Rows.map Grid.ofRows
private theorem box12184_10_gram15_run0_eq : (box12184_10_gram14_left.bind (run row12184Orientation.signs 4 0x7530531051705120)) = box12184_10_gram15_run0 := by decide +kernel

private theorem box12184_10_gram15_run : box12184_10_gram14_left.bind (run row12184Orientation.signs 4 0x7530531051705120) = box12184_10_gram15_run0 :=
  box12184_10_gram15_run0_eq

def box12184_10_gram15 : Tree 12 := .close 4 0x7530531051705120
private theorem box12184_10_gram15_checked : box12184_10_gram15.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box12184_10_gram15_run (by decide +kernel)

private def box12184_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram14_right.bind (run row12184Orientation.signs 32 0x8073705387b05320321053b7b375b0757083b0738073325187b051302130b3105310b1a5b175a175b0753251517053205120b0a5a075a05232702170725072303210))).map Grid.toRows)
private def box12184_10_gram16_run0 : Option (Grid 12) := box12184_10_gram16_run0Rows.map Grid.ofRows
private theorem box12184_10_gram16_run0_eq : (box12184_10_gram14_right.bind (run row12184Orientation.signs 32 0x8073705387b05320321053b7b375b0757083b0738073325187b051302130b3105310b1a5b175a175b0753251517053205120b0a5a075a05232702170725072303210)) = box12184_10_gram16_run0 := by decide +kernel

private def box12184_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram16_run0.bind (run row12184Orientation.signs 1 0x8073))).map Grid.toRows)
private def box12184_10_gram16_run32 : Option (Grid 12) := box12184_10_gram16_run32Rows.map Grid.ofRows
private theorem box12184_10_gram16_run32_eq : (box12184_10_gram16_run0.bind (run row12184Orientation.signs 1 0x8073)) = box12184_10_gram16_run32 := by decide +kernel

private theorem box12184_10_gram16_run : box12184_10_gram14_right.bind (run row12184Orientation.signs 33 0x8073705387b05320321053b7b375b0757083b0738073325187b051302130b3105310b1a5b175a175b0753251517053205120b0a5a075a05232702170725072303210) = box12184_10_gram16_run32 :=
  run_from_eq row12184Orientation.signs 32 1 0x8073705387b05320321053b7b375b0757083b0738073325187b051302130b3105310b1a5b175a175b0753251517053205120b0a5a075a05232702170725072303210 box12184_10_gram16_run0_eq (box12184_10_gram16_run32_eq)

def box12184_10_gram16 : Tree 12 := .close 33 0x8073705387b05320321053b7b375b0757083b0738073325187b051302130b3105310b1a5b175a175b0753251517053205120b0a5a075a05232702170725072303210
private theorem box12184_10_gram16_checked : box12184_10_gram16.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box12184_10_gram16_run (by decide +kernel)

def box12184_10_gram14 : Tree 12 := .split 6 0x217072303210217072507130 0 5 (139059443395827) box12184_10_gram15 box12184_10_gram16
private theorem box12184_10_gram14_checked : box12184_10_gram14.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box12184_10_gram14_run box12184_10_gram14_left_eq box12184_10_gram14_right_eq box12184_10_gram15_checked box12184_10_gram16_checked

def box12184_10_gram12 : Tree 12 := .split 0 0x0 0 7 (73411554828950) box12184_10_gram13 box12184_10_gram14
private theorem box12184_10_gram12_checked : box12184_10_gram12.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box12184_10_gram12_run box12184_10_gram12_left_eq box12184_10_gram12_right_eq box12184_10_gram13_checked box12184_10_gram14_checked

private def box12184_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram11_right.bind (run row12184Orientation.signs 3 0xa05260525120))).map Grid.toRows)
private def box12184_10_gram17_run0 : Option (Grid 12) := box12184_10_gram17_run0Rows.map Grid.ofRows
private theorem box12184_10_gram17_run0_eq : (box12184_10_gram11_right.bind (run row12184Orientation.signs 3 0xa05260525120)) = box12184_10_gram17_run0 := by decide +kernel

private theorem box12184_10_gram17_run : box12184_10_gram11_right.bind (run row12184Orientation.signs 3 0xa05260525120) = box12184_10_gram17_run0 :=
  box12184_10_gram17_run0_eq

private def box12184_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram17_run0 0 0 0 7 (73411554828950) false).map Grid.toRows)
private def box12184_10_gram17_left : Option (Grid 12) := box12184_10_gram17_leftRows.map Grid.ofRows
private theorem box12184_10_gram17_left_eq : splitChild? row12184Orientation.signs box12184_10_gram17_run0 0 0 0 7 (73411554828950) false = box12184_10_gram17_left := by decide +kernel

private def box12184_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram17_run0 0 0 0 7 (73411554828950) true).map Grid.toRows)
private def box12184_10_gram17_right : Option (Grid 12) := box12184_10_gram17_rightRows.map Grid.ofRows
private theorem box12184_10_gram17_right_eq : splitChild? row12184Orientation.signs box12184_10_gram17_run0 0 0 0 7 (73411554828950) true = box12184_10_gram17_right := by decide +kernel

private def box12184_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram17_left.bind (run row12184Orientation.signs 12 0x875085b7508787b58073857085b787b585b785a785708730))).map Grid.toRows)
private def box12184_10_gram18_run0 : Option (Grid 12) := box12184_10_gram18_run0Rows.map Grid.ofRows
private theorem box12184_10_gram18_run0_eq : (box12184_10_gram17_left.bind (run row12184Orientation.signs 12 0x875085b7508787b58073857085b787b585b785a785708730)) = box12184_10_gram18_run0 := by decide +kernel

private theorem box12184_10_gram18_run : box12184_10_gram17_left.bind (run row12184Orientation.signs 12 0x875085b7508787b58073857085b787b585b785a785708730) = box12184_10_gram18_run0 :=
  box12184_10_gram18_run0_eq

def box12184_10_gram18 : Tree 12 := .close 12 0x875085b7508787b58073857085b787b585b785a785708730
private theorem box12184_10_gram18_checked : box12184_10_gram18.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box12184_10_gram18_run (by decide +kernel)

private def box12184_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram17_right.bind (run row12184Orientation.signs 1 0x7130))).map Grid.toRows)
private def box12184_10_gram19_run0 : Option (Grid 12) := box12184_10_gram19_run0Rows.map Grid.ofRows
private theorem box12184_10_gram19_run0_eq : (box12184_10_gram17_right.bind (run row12184Orientation.signs 1 0x7130)) = box12184_10_gram19_run0 := by decide +kernel

private theorem box12184_10_gram19_run : box12184_10_gram17_right.bind (run row12184Orientation.signs 1 0x7130) = box12184_10_gram19_run0 :=
  box12184_10_gram19_run0_eq

private def box12184_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram19_run0 0 0 0 5 (184920933208458) false).map Grid.toRows)
private def box12184_10_gram19_left : Option (Grid 12) := box12184_10_gram19_leftRows.map Grid.ofRows
private theorem box12184_10_gram19_left_eq : splitChild? row12184Orientation.signs box12184_10_gram19_run0 0 0 0 5 (184920933208458) false = box12184_10_gram19_left := by decide +kernel

private def box12184_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram19_run0 0 0 0 5 (184920933208458) true).map Grid.toRows)
private def box12184_10_gram19_right : Option (Grid 12) := box12184_10_gram19_rightRows.map Grid.ofRows
private theorem box12184_10_gram19_right_eq : splitChild? row12184Orientation.signs box12184_10_gram19_run0 0 0 0 5 (184920933208458) true = box12184_10_gram19_right := by decide +kernel

private def box12184_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram19_left.bind (run row12184Orientation.signs 10 0x81306120b3878173807387b02170b075b0a5a075))).map Grid.toRows)
private def box12184_10_gram20_run0 : Option (Grid 12) := box12184_10_gram20_run0Rows.map Grid.ofRows
private theorem box12184_10_gram20_run0_eq : (box12184_10_gram19_left.bind (run row12184Orientation.signs 10 0x81306120b3878173807387b02170b075b0a5a075)) = box12184_10_gram20_run0 := by decide +kernel

private theorem box12184_10_gram20_run : box12184_10_gram19_left.bind (run row12184Orientation.signs 10 0x81306120b3878173807387b02170b075b0a5a075) = box12184_10_gram20_run0 :=
  box12184_10_gram20_run0_eq

private def box12184_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram20_run0 0 0 0 7 (95818242043254) false).map Grid.toRows)
private def box12184_10_gram20_left : Option (Grid 12) := box12184_10_gram20_leftRows.map Grid.ofRows
private theorem box12184_10_gram20_left_eq : splitChild? row12184Orientation.signs box12184_10_gram20_run0 0 0 0 7 (95818242043254) false = box12184_10_gram20_left := by decide +kernel

private def box12184_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram20_run0 0 0 0 7 (95818242043254) true).map Grid.toRows)
private def box12184_10_gram20_right : Option (Grid 12) := box12184_10_gram20_rightRows.map Grid.ofRows
private theorem box12184_10_gram20_right_eq : splitChild? row12184Orientation.signs box12184_10_gram20_run0 0 0 0 7 (95818242043254) true = box12184_10_gram20_right := by decide +kernel

private def box12184_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram20_left.bind (run row12184Orientation.signs 5 0x80b7b075708387b08730))).map Grid.toRows)
private def box12184_10_gram21_run0 : Option (Grid 12) := box12184_10_gram21_run0Rows.map Grid.ofRows
private theorem box12184_10_gram21_run0_eq : (box12184_10_gram20_left.bind (run row12184Orientation.signs 5 0x80b7b075708387b08730)) = box12184_10_gram21_run0 := by decide +kernel

private theorem box12184_10_gram21_run : box12184_10_gram20_left.bind (run row12184Orientation.signs 5 0x80b7b075708387b08730) = box12184_10_gram21_run0 :=
  box12184_10_gram21_run0_eq

def box12184_10_gram21 : Tree 12 := .close 5 0x80b7b075708387b08730
private theorem box12184_10_gram21_checked : box12184_10_gram21.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box12184_10_gram21_run (by decide +kernel)

private def box12184_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram20_right.bind (run row12184Orientation.signs 32 0x217661a464b06498b6a786a78496a675a671652186b084b064b06170217086b940b6b9866072726121707261725161b461a440b1a67164b061702170a1b751b7a67560b4b183607240b1b375b1838073725187b086b0b37053705310b175b075b183b0735170217072507130))).map Grid.toRows)
private def box12184_10_gram22_run0 : Option (Grid 12) := box12184_10_gram22_run0Rows.map Grid.ofRows
private theorem box12184_10_gram22_run0_eq : (box12184_10_gram20_right.bind (run row12184Orientation.signs 32 0x217661a464b06498b6a786a78496a675a671652186b084b064b06170217086b940b6b9866072726121707261725161b461a440b1a67164b061702170a1b751b7a67560b4b183607240b1b375b1838073725187b086b0b37053705310b175b075b183b0735170217072507130)) = box12184_10_gram22_run0 := by decide +kernel

private def box12184_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram22_run0.bind (run row12184Orientation.signs 22 0x217661a464b06498b6a786a78496a675a671652186b084b064b06170217086b940b6b9866072726121707261))).map Grid.toRows)
private def box12184_10_gram22_run32 : Option (Grid 12) := box12184_10_gram22_run32Rows.map Grid.ofRows
private theorem box12184_10_gram22_run32_eq : (box12184_10_gram22_run0.bind (run row12184Orientation.signs 22 0x217661a464b06498b6a786a78496a675a671652186b084b064b06170217086b940b6b9866072726121707261)) = box12184_10_gram22_run32 := by decide +kernel

private theorem box12184_10_gram22_run : box12184_10_gram20_right.bind (run row12184Orientation.signs 54 0x217661a464b06498b6a786a78496a675a671652186b084b064b06170217086b940b6b9866072726121707261725161b461a440b1a67164b061702170a1b751b7a67560b4b183607240b1b375b1838073725187b086b0b37053705310b175b075b183b0735170217072507130) = box12184_10_gram22_run32 :=
  run_from_eq row12184Orientation.signs 32 22 0x217661a464b06498b6a786a78496a675a671652186b084b064b06170217086b940b6b9866072726121707261725161b461a440b1a67164b061702170a1b751b7a67560b4b183607240b1b375b1838073725187b086b0b37053705310b175b075b183b0735170217072507130 box12184_10_gram22_run0_eq (box12184_10_gram22_run32_eq)

def box12184_10_gram22 : Tree 12 := .close 54 0x217661a464b06498b6a786a78496a675a671652186b084b064b06170217086b940b6b9866072726121707261725161b461a440b1a67164b061702170a1b751b7a67560b4b183607240b1b375b1838073725187b086b0b37053705310b175b075b183b0735170217072507130
private theorem box12184_10_gram22_checked : box12184_10_gram22.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box12184_10_gram22_run (by decide +kernel)

def box12184_10_gram20 : Tree 12 := .split 10 0x81306120b3878173807387b02170b075b0a5a075 0 7 (95818242043254) box12184_10_gram21 box12184_10_gram22
private theorem box12184_10_gram20_checked : box12184_10_gram20.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box12184_10_gram20_run box12184_10_gram20_left_eq box12184_10_gram20_right_eq box12184_10_gram21_checked box12184_10_gram22_checked

private def box12184_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram19_right.bind (run row12184Orientation.signs 2 0x61755120))).map Grid.toRows)
private def box12184_10_gram23_run0 : Option (Grid 12) := box12184_10_gram23_run0Rows.map Grid.ofRows
private theorem box12184_10_gram23_run0_eq : (box12184_10_gram19_right.bind (run row12184Orientation.signs 2 0x61755120)) = box12184_10_gram23_run0 := by decide +kernel

private theorem box12184_10_gram23_run : box12184_10_gram19_right.bind (run row12184Orientation.signs 2 0x61755120) = box12184_10_gram23_run0 :=
  box12184_10_gram23_run0_eq

private def box12184_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram23_run0 0 0 0 7 (95818242043254) false).map Grid.toRows)
private def box12184_10_gram23_left : Option (Grid 12) := box12184_10_gram23_leftRows.map Grid.ofRows
private theorem box12184_10_gram23_left_eq : splitChild? row12184Orientation.signs box12184_10_gram23_run0 0 0 0 7 (95818242043254) false = box12184_10_gram23_left := by decide +kernel

private def box12184_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram23_run0 0 0 0 7 (95818242043254) true).map Grid.toRows)
private def box12184_10_gram23_right : Option (Grid 12) := box12184_10_gram23_rightRows.map Grid.ofRows
private theorem box12184_10_gram23_right_eq : splitChild? row12184Orientation.signs box12184_10_gram23_run0 0 0 0 7 (95818242043254) true = box12184_10_gram23_right := by decide +kernel

private def box12184_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram23_left.bind (run row12184Orientation.signs 32 0x20757261217072307130321061a4a1837083725187b064b051702170a8b7a3b7b6a7b387b087a675b375b07570836072a67172514031652187b061705170217087307230713053203210b07561b460b4b183a1837083807360724351725187b064b03270517021707230813071303210a8b7a3b753b7b387b087b375b07570837251403187b051702170873072307130532032108175b075708380736072435187b07230213053203210b07554a121303210a1b7b3a5b0a5b175a075a052537032702170723053103210b1a5a275a175437172515170217072307130))).map Grid.toRows)
private def box12184_10_gram24_run0 : Option (Grid 12) := box12184_10_gram24_run0Rows.map Grid.ofRows
private theorem box12184_10_gram24_run0_eq : (box12184_10_gram23_left.bind (run row12184Orientation.signs 32 0x20757261217072307130321061a4a1837083725187b064b051702170a8b7a3b7b6a7b387b087a675b375b07570836072a67172514031652187b061705170217087307230713053203210b07561b460b4b183a1837083807360724351725187b064b03270517021707230813071303210a8b7a3b753b7b387b087b375b07570837251403187b051702170873072307130532032108175b075708380736072435187b07230213053203210b07554a121303210a1b7b3a5b0a5b175a075a052537032702170723053103210b1a5a275a175437172515170217072307130)) = box12184_10_gram24_run0 := by decide +kernel

private def box12184_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram24_run0.bind (run row12184Orientation.signs 32 0x20757261217072307130321061a4a1837083725187b064b051702170a8b7a3b7b6a7b387b087a675b375b07570836072a67172514031652187b061705170217087307230713053203210b07561b460b4b183a1837083807360724351725187b064b03270517021707230813071303210a8b7a3b753b7b387b087b375b07570837251403187b051702170873072307130532032108175b07570838073))).map Grid.toRows)
private def box12184_10_gram24_run32 : Option (Grid 12) := box12184_10_gram24_run32Rows.map Grid.ofRows
private theorem box12184_10_gram24_run32_eq : (box12184_10_gram24_run0.bind (run row12184Orientation.signs 32 0x20757261217072307130321061a4a1837083725187b064b051702170a8b7a3b7b6a7b387b087a675b375b07570836072a67172514031652187b061705170217087307230713053203210b07561b460b4b183a1837083807360724351725187b064b03270517021707230813071303210a8b7a3b753b7b387b087b375b07570837251403187b051702170873072307130532032108175b07570838073)) = box12184_10_gram24_run32 := by decide +kernel

private def box12184_10_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram24_run32.bind (run row12184Orientation.signs 32 0x20757261217072307130321061a4a1837083725187b064b051702170a8b7a3b7b6a7b387b087a675b375b07570836072a67172514031652187b061705170217087307230713053203210b07561b460b4b183a1837083807360724351))).map Grid.toRows)
private def box12184_10_gram24_run64 : Option (Grid 12) := box12184_10_gram24_run64Rows.map Grid.ofRows
private theorem box12184_10_gram24_run64_eq : (box12184_10_gram24_run32.bind (run row12184Orientation.signs 32 0x20757261217072307130321061a4a1837083725187b064b051702170a8b7a3b7b6a7b387b087a675b375b07570836072a67172514031652187b061705170217087307230713053203210b07561b460b4b183a1837083807360724351)) = box12184_10_gram24_run64 := by decide +kernel

private def box12184_10_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram24_run64.bind (run row12184Orientation.signs 14 0x20757261217072307130321061a4a1837083725187b064b051702170))).map Grid.toRows)
private def box12184_10_gram24_run96 : Option (Grid 12) := box12184_10_gram24_run96Rows.map Grid.ofRows
private theorem box12184_10_gram24_run96_eq : (box12184_10_gram24_run64.bind (run row12184Orientation.signs 14 0x20757261217072307130321061a4a1837083725187b064b051702170)) = box12184_10_gram24_run96 := by decide +kernel

private theorem box12184_10_gram24_run : box12184_10_gram23_left.bind (run row12184Orientation.signs 110 0x20757261217072307130321061a4a1837083725187b064b051702170a8b7a3b7b6a7b387b087a675b375b07570836072a67172514031652187b061705170217087307230713053203210b07561b460b4b183a1837083807360724351725187b064b03270517021707230813071303210a8b7a3b753b7b387b087b375b07570837251403187b051702170873072307130532032108175b075708380736072435187b07230213053203210b07554a121303210a1b7b3a5b0a5b175a075a052537032702170723053103210b1a5a275a175437172515170217072307130) = box12184_10_gram24_run96 :=
  run_from_eq row12184Orientation.signs 32 78 0x20757261217072307130321061a4a1837083725187b064b051702170a8b7a3b7b6a7b387b087a675b375b07570836072a67172514031652187b061705170217087307230713053203210b07561b460b4b183a1837083807360724351725187b064b03270517021707230813071303210a8b7a3b753b7b387b087b375b07570837251403187b051702170873072307130532032108175b075708380736072435187b07230213053203210b07554a121303210a1b7b3a5b0a5b175a075a052537032702170723053103210b1a5a275a175437172515170217072307130 box12184_10_gram24_run0_eq (run_from_eq row12184Orientation.signs 32 46 0x20757261217072307130321061a4a1837083725187b064b051702170a8b7a3b7b6a7b387b087a675b375b07570836072a67172514031652187b061705170217087307230713053203210b07561b460b4b183a1837083807360724351725187b064b03270517021707230813071303210a8b7a3b753b7b387b087b375b07570837251403187b051702170873072307130532032108175b07570838073 box12184_10_gram24_run32_eq (run_from_eq row12184Orientation.signs 32 14 0x20757261217072307130321061a4a1837083725187b064b051702170a8b7a3b7b6a7b387b087a675b375b07570836072a67172514031652187b061705170217087307230713053203210b07561b460b4b183a1837083807360724351 box12184_10_gram24_run64_eq (box12184_10_gram24_run96_eq)))

def box12184_10_gram24 : Tree 12 := .close 110 0x20757261217072307130321061a4a1837083725187b064b051702170a8b7a3b7b6a7b387b087a675b375b07570836072a67172514031652187b061705170217087307230713053203210b07561b460b4b183a1837083807360724351725187b064b03270517021707230813071303210a8b7a3b753b7b387b087b375b07570837251403187b051702170873072307130532032108175b075708380736072435187b07230213053203210b07554a121303210a1b7b3a5b0a5b175a075a052537032702170723053103210b1a5a275a175437172515170217072307130
private theorem box12184_10_gram24_checked : box12184_10_gram24.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box12184_10_gram24_run (by decide +kernel)

private def box12184_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram23_right.bind (run row12184Orientation.signs 4 0x6120607521707130))).map Grid.toRows)
private def box12184_10_gram25_run0 : Option (Grid 12) := box12184_10_gram25_run0Rows.map Grid.ofRows
private theorem box12184_10_gram25_run0_eq : (box12184_10_gram23_right.bind (run row12184Orientation.signs 4 0x6120607521707130)) = box12184_10_gram25_run0 := by decide +kernel

private theorem box12184_10_gram25_run : box12184_10_gram23_right.bind (run row12184Orientation.signs 4 0x6120607521707130) = box12184_10_gram25_run0 :=
  box12184_10_gram25_run0_eq

private def box12184_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram25_run0 0 0 0 5 (196386305661616) false).map Grid.toRows)
private def box12184_10_gram25_left : Option (Grid 12) := box12184_10_gram25_leftRows.map Grid.ofRows
private theorem box12184_10_gram25_left_eq : splitChild? row12184Orientation.signs box12184_10_gram25_run0 0 0 0 5 (196386305661616) false = box12184_10_gram25_left := by decide +kernel

private def box12184_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram25_run0 0 0 0 5 (196386305661616) true).map Grid.toRows)
private def box12184_10_gram25_right : Option (Grid 12) := box12184_10_gram25_rightRows.map Grid.ofRows
private theorem box12184_10_gram25_right_eq : splitChild? row12184Orientation.signs box12184_10_gram25_run0 0 0 0 5 (196386305661616) true = box12184_10_gram25_right := by decide +kernel

private def box12184_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram25_left.bind (run row12184Orientation.signs 22 0x3210b18360522170b3756375b075817340a1725187b05310b3a5b0a5a175a075a05253705170217072505310))).map Grid.toRows)
private def box12184_10_gram26_run0 : Option (Grid 12) := box12184_10_gram26_run0Rows.map Grid.ofRows
private theorem box12184_10_gram26_run0_eq : (box12184_10_gram25_left.bind (run row12184Orientation.signs 22 0x3210b18360522170b3756375b075817340a1725187b05310b3a5b0a5a175a075a05253705170217072505310)) = box12184_10_gram26_run0 := by decide +kernel

private theorem box12184_10_gram26_run : box12184_10_gram25_left.bind (run row12184Orientation.signs 22 0x3210b18360522170b3756375b075817340a1725187b05310b3a5b0a5a175a075a05253705170217072505310) = box12184_10_gram26_run0 :=
  box12184_10_gram26_run0_eq

private def box12184_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram26_run0 0 0 0 7 (107021585650406) false).map Grid.toRows)
private def box12184_10_gram26_left : Option (Grid 12) := box12184_10_gram26_leftRows.map Grid.ofRows
private theorem box12184_10_gram26_left_eq : splitChild? row12184Orientation.signs box12184_10_gram26_run0 0 0 0 7 (107021585650406) false = box12184_10_gram26_left := by decide +kernel

private def box12184_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram26_run0 0 0 0 7 (107021585650406) true).map Grid.toRows)
private def box12184_10_gram26_right : Option (Grid 12) := box12184_10_gram26_rightRows.map Grid.ofRows
private theorem box12184_10_gram26_right_eq : splitChild? row12184Orientation.signs box12184_10_gram26_run0 0 0 0 7 (107021585650406) true = box12184_10_gram26_right := by decide +kernel

private def box12184_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram26_left.bind (run row12184Orientation.signs 22 0x71207210217661a4a67164b06170a675a175b0756072653240b17251637053703270b1705170217072507130))).map Grid.toRows)
private def box12184_10_gram27_run0 : Option (Grid 12) := box12184_10_gram27_run0Rows.map Grid.ofRows
private theorem box12184_10_gram27_run0_eq : (box12184_10_gram26_left.bind (run row12184Orientation.signs 22 0x71207210217661a4a67164b06170a675a175b0756072653240b17251637053703270b1705170217072507130)) = box12184_10_gram27_run0 := by decide +kernel

private theorem box12184_10_gram27_run : box12184_10_gram26_left.bind (run row12184Orientation.signs 22 0x71207210217661a4a67164b06170a675a175b0756072653240b17251637053703270b1705170217072507130) = box12184_10_gram27_run0 :=
  box12184_10_gram27_run0_eq

def box12184_10_gram27 : Tree 12 := .close 22 0x71207210217661a4a67164b06170a675a175b0756072653240b17251637053703270b1705170217072507130
private theorem box12184_10_gram27_checked : box12184_10_gram27.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box12184_10_gram27_run (by decide +kernel)

private def box12184_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram26_right.bind (run row12184Orientation.signs 32 0x6052657160716521217061a464b0a675605240a1726165216170a1b761b461a4b183a6b064b0a675b375b175a175b075a075605265326370537032705170217072507130))).map Grid.toRows)
private def box12184_10_gram28_run0 : Option (Grid 12) := box12184_10_gram28_run0Rows.map Grid.ofRows
private theorem box12184_10_gram28_run0_eq : (box12184_10_gram26_right.bind (run row12184Orientation.signs 32 0x6052657160716521217061a464b0a675605240a1726165216170a1b761b461a4b183a6b064b0a675b375b175a175b075a075605265326370537032705170217072507130)) = box12184_10_gram28_run0 := by decide +kernel

private def box12184_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram28_run0.bind (run row12184Orientation.signs 2 0x60526571))).map Grid.toRows)
private def box12184_10_gram28_run32 : Option (Grid 12) := box12184_10_gram28_run32Rows.map Grid.ofRows
private theorem box12184_10_gram28_run32_eq : (box12184_10_gram28_run0.bind (run row12184Orientation.signs 2 0x60526571)) = box12184_10_gram28_run32 := by decide +kernel

private theorem box12184_10_gram28_run : box12184_10_gram26_right.bind (run row12184Orientation.signs 34 0x6052657160716521217061a464b0a675605240a1726165216170a1b761b461a4b183a6b064b0a675b375b175a175b075a075605265326370537032705170217072507130) = box12184_10_gram28_run32 :=
  run_from_eq row12184Orientation.signs 32 2 0x6052657160716521217061a464b0a675605240a1726165216170a1b761b461a4b183a6b064b0a675b375b175a175b075a075605265326370537032705170217072507130 box12184_10_gram28_run0_eq (box12184_10_gram28_run32_eq)

def box12184_10_gram28 : Tree 12 := .close 34 0x6052657160716521217061a464b0a675605240a1726165216170a1b761b461a4b183a6b064b0a675b375b175a175b075a075605265326370537032705170217072507130
private theorem box12184_10_gram28_checked : box12184_10_gram28.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box12184_10_gram28_run (by decide +kernel)

def box12184_10_gram26 : Tree 12 := .split 22 0x3210b18360522170b3756375b075817340a1725187b05310b3a5b0a5a175a075a05253705170217072505310 0 7 (107021585650406) box12184_10_gram27 box12184_10_gram28
private theorem box12184_10_gram26_checked : box12184_10_gram26.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box12184_10_gram26_run box12184_10_gram26_left_eq box12184_10_gram26_right_eq box12184_10_gram27_checked box12184_10_gram28_checked

private def box12184_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram25_right.bind (run row12184Orientation.signs 32 0x637561b4605264b040a165715310a1b7b1756170517051b7b170b1a260526571b18081706170a183817387b0b2a5b075a250b0a56175a0756075a0526052217072505120))).map Grid.toRows)
private def box12184_10_gram29_run0 : Option (Grid 12) := box12184_10_gram29_run0Rows.map Grid.ofRows
private theorem box12184_10_gram29_run0_eq : (box12184_10_gram25_right.bind (run row12184Orientation.signs 32 0x637561b4605264b040a165715310a1b7b1756170517051b7b170b1a260526571b18081706170a183817387b0b2a5b075a250b0a56175a0756075a0526052217072505120)) = box12184_10_gram29_run0 := by decide +kernel

private def box12184_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram29_run0.bind (run row12184Orientation.signs 2 0x637561b4))).map Grid.toRows)
private def box12184_10_gram29_run32 : Option (Grid 12) := box12184_10_gram29_run32Rows.map Grid.ofRows
private theorem box12184_10_gram29_run32_eq : (box12184_10_gram29_run0.bind (run row12184Orientation.signs 2 0x637561b4)) = box12184_10_gram29_run32 := by decide +kernel

private theorem box12184_10_gram29_run : box12184_10_gram25_right.bind (run row12184Orientation.signs 34 0x637561b4605264b040a165715310a1b7b1756170517051b7b170b1a260526571b18081706170a183817387b0b2a5b075a250b0a56175a0756075a0526052217072505120) = box12184_10_gram29_run32 :=
  run_from_eq row12184Orientation.signs 32 2 0x637561b4605264b040a165715310a1b7b1756170517051b7b170b1a260526571b18081706170a183817387b0b2a5b075a250b0a56175a0756075a0526052217072505120 box12184_10_gram29_run0_eq (box12184_10_gram29_run32_eq)

private def box12184_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram29_run32 0 0 0 7 (107021585650406) false).map Grid.toRows)
private def box12184_10_gram29_left : Option (Grid 12) := box12184_10_gram29_leftRows.map Grid.ofRows
private theorem box12184_10_gram29_left_eq : splitChild? row12184Orientation.signs box12184_10_gram29_run32 0 0 0 7 (107021585650406) false = box12184_10_gram29_left := by decide +kernel

private def box12184_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram29_run32 0 0 0 7 (107021585650406) true).map Grid.toRows)
private def box12184_10_gram29_right : Option (Grid 12) := box12184_10_gram29_rightRows.map Grid.ofRows
private theorem box12184_10_gram29_right_eq : splitChild? row12184Orientation.signs box12184_10_gram29_run32 0 0 0 7 (107021585650406) true = box12184_10_gram29_right := by decide +kernel

private def box12184_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram29_left.bind (run row12184Orientation.signs 21 0x60526571607165216170217061a4605264b17261a1b7b6a7a675b175a671652161705170217072507130))).map Grid.toRows)
private def box12184_10_gram30_run0 : Option (Grid 12) := box12184_10_gram30_run0Rows.map Grid.ofRows
private theorem box12184_10_gram30_run0_eq : (box12184_10_gram29_left.bind (run row12184Orientation.signs 21 0x60526571607165216170217061a4605264b17261a1b7b6a7a675b175a671652161705170217072507130)) = box12184_10_gram30_run0 := by decide +kernel

private theorem box12184_10_gram30_run : box12184_10_gram29_left.bind (run row12184Orientation.signs 21 0x60526571607165216170217061a4605264b17261a1b7b6a7a675b175a671652161705170217072507130) = box12184_10_gram30_run0 :=
  box12184_10_gram30_run0_eq

def box12184_10_gram30 : Tree 12 := .close 21 0x60526571607165216170217061a4605264b17261a1b7b6a7a675b175a671652161705170217072507130
private theorem box12184_10_gram30_checked : box12184_10_gram30.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box12184_10_gram30_run (by decide +kernel)

private def box12184_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram29_right.bind (run row12184Orientation.signs 32 0x217672b5b2a5b275a27561a4b271726164b02170a67561a46052653264b140a17261637032706170a1b7b6a7a6756375b175b075a07561b460526532a6717261637053703270b17061705170217072507130))).map Grid.toRows)
private def box12184_10_gram31_run0 : Option (Grid 12) := box12184_10_gram31_run0Rows.map Grid.ofRows
private theorem box12184_10_gram31_run0_eq : (box12184_10_gram29_right.bind (run row12184Orientation.signs 32 0x217672b5b2a5b275a27561a4b271726164b02170a67561a46052653264b140a17261637032706170a1b7b6a7a6756375b175b075a07561b460526532a6717261637053703270b17061705170217072507130)) = box12184_10_gram31_run0 := by decide +kernel

private def box12184_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram31_run0.bind (run row12184Orientation.signs 9 0x217672b5b2a5b275a27561a4b271726164b0))).map Grid.toRows)
private def box12184_10_gram31_run32 : Option (Grid 12) := box12184_10_gram31_run32Rows.map Grid.ofRows
private theorem box12184_10_gram31_run32_eq : (box12184_10_gram31_run0.bind (run row12184Orientation.signs 9 0x217672b5b2a5b275a27561a4b271726164b0)) = box12184_10_gram31_run32 := by decide +kernel

private theorem box12184_10_gram31_run : box12184_10_gram29_right.bind (run row12184Orientation.signs 41 0x217672b5b2a5b275a27561a4b271726164b02170a67561a46052653264b140a17261637032706170a1b7b6a7a6756375b175b075a07561b460526532a6717261637053703270b17061705170217072507130) = box12184_10_gram31_run32 :=
  run_from_eq row12184Orientation.signs 32 9 0x217672b5b2a5b275a27561a4b271726164b02170a67561a46052653264b140a17261637032706170a1b7b6a7a6756375b175b075a07561b460526532a6717261637053703270b17061705170217072507130 box12184_10_gram31_run0_eq (box12184_10_gram31_run32_eq)

def box12184_10_gram31 : Tree 12 := .close 41 0x217672b5b2a5b275a27561a4b271726164b02170a67561a46052653264b140a17261637032706170a1b7b6a7a6756375b175b075a07561b460526532a6717261637053703270b17061705170217072507130
private theorem box12184_10_gram31_checked : box12184_10_gram31.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box12184_10_gram31_run (by decide +kernel)

def box12184_10_gram29 : Tree 12 := .split 34 0x637561b4605264b040a165715310a1b7b1756170517051b7b170b1a260526571b18081706170a183817387b0b2a5b075a250b0a56175a0756075a0526052217072505120 0 7 (107021585650406) box12184_10_gram30 box12184_10_gram31
private theorem box12184_10_gram29_checked : box12184_10_gram29.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box12184_10_gram29_run box12184_10_gram29_left_eq box12184_10_gram29_right_eq box12184_10_gram30_checked box12184_10_gram31_checked

def box12184_10_gram25 : Tree 12 := .split 4 0x6120607521707130 0 5 (196386305661616) box12184_10_gram26 box12184_10_gram29
private theorem box12184_10_gram25_checked : box12184_10_gram25.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box12184_10_gram25_run box12184_10_gram25_left_eq box12184_10_gram25_right_eq box12184_10_gram26_checked box12184_10_gram29_checked

def box12184_10_gram23 : Tree 12 := .split 2 0x61755120 0 7 (95818242043254) box12184_10_gram24 box12184_10_gram25
private theorem box12184_10_gram23_checked : box12184_10_gram23.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box12184_10_gram23_run box12184_10_gram23_left_eq box12184_10_gram23_right_eq box12184_10_gram24_checked box12184_10_gram25_checked

def box12184_10_gram19 : Tree 12 := .split 1 0x7130 0 5 (184920933208458) box12184_10_gram20 box12184_10_gram23
private theorem box12184_10_gram19_checked : box12184_10_gram19.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box12184_10_gram19_run box12184_10_gram19_left_eq box12184_10_gram19_right_eq box12184_10_gram20_checked box12184_10_gram23_checked

def box12184_10_gram17 : Tree 12 := .split 3 0xa05260525120 0 7 (73411554828950) box12184_10_gram18 box12184_10_gram19
private theorem box12184_10_gram17_checked : box12184_10_gram17.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box12184_10_gram17_run box12184_10_gram17_left_eq box12184_10_gram17_right_eq box12184_10_gram18_checked box12184_10_gram19_checked

def box12184_10_gram11 : Tree 12 := .split 0 0x0 0 5 (161990188302143) box12184_10_gram12 box12184_10_gram17
theorem box12184_10_gram11_checked : box12184_10_gram11.checkToFrom row12184Orientation.signs (fun _ => false) box12184_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box12184_10_gram11_run box12184_10_gram11_left_eq box12184_10_gram11_right_eq box12184_10_gram12_checked box12184_10_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
