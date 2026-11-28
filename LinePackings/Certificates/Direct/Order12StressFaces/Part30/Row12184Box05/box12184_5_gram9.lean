module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box05.Bounds

/-! # Gram checks for row 12184 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_5_gram9_run : box12184_5_gram8_left.bind (run row12184Orientation.signs 0 0x0) = box12184_5_gram8_left :=
  run_from_zero row12184Orientation.signs 0 box12184_5_gram8_left

private def box12184_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram8_left 0 0 0 5 (159249262494504) false).map Grid.toRows)
private def box12184_5_gram9_left : Option (Grid 12) := box12184_5_gram9_leftRows.map Grid.ofRows
private theorem box12184_5_gram9_left_eq : splitChild? row12184Orientation.signs box12184_5_gram8_left 0 0 0 5 (159249262494504) false = box12184_5_gram9_left := by decide +kernel

private def box12184_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram8_left 0 0 0 5 (159249262494504) true).map Grid.toRows)
private def box12184_5_gram9_right : Option (Grid 12) := box12184_5_gram9_rightRows.map Grid.ofRows
private theorem box12184_5_gram9_right_eq : splitChild? row12184Orientation.signs box12184_5_gram8_left 0 0 0 5 (159249262494504) true = box12184_5_gram9_right := by decide +kernel

private theorem box12184_5_gram10_run : box12184_5_gram9_left.bind (run row12184Orientation.signs 0 0x0) = box12184_5_gram9_left :=
  run_from_zero row12184Orientation.signs 0 box12184_5_gram9_left

private def box12184_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram9_left 0 0 0 7 (69132184190016) false).map Grid.toRows)
private def box12184_5_gram10_left : Option (Grid 12) := box12184_5_gram10_leftRows.map Grid.ofRows
private theorem box12184_5_gram10_left_eq : splitChild? row12184Orientation.signs box12184_5_gram9_left 0 0 0 7 (69132184190016) false = box12184_5_gram10_left := by decide +kernel

private def box12184_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram9_left 0 0 0 7 (69132184190016) true).map Grid.toRows)
private def box12184_5_gram10_right : Option (Grid 12) := box12184_5_gram10_rightRows.map Grid.ofRows
private theorem box12184_5_gram10_right_eq : splitChild? row12184Orientation.signs box12184_5_gram9_left 0 0 0 7 (69132184190016) true = box12184_5_gram10_right := by decide +kernel

private def box12184_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram10_left.bind (run row12184Orientation.signs 7 0x53b7b387538787b587a585708730))).map Grid.toRows)
private def box12184_5_gram11_run0 : Option (Grid 12) := box12184_5_gram11_run0Rows.map Grid.ofRows
private theorem box12184_5_gram11_run0_eq : (box12184_5_gram10_left.bind (run row12184Orientation.signs 7 0x53b7b387538787b587a585708730)) = box12184_5_gram11_run0 := by decide +kernel

private theorem box12184_5_gram11_run : box12184_5_gram10_left.bind (run row12184Orientation.signs 7 0x53b7b387538787b587a585708730) = box12184_5_gram11_run0 :=
  box12184_5_gram11_run0_eq

def box12184_5_gram11 : Tree 12 := .close 7 0x53b7b387538787b587a585708730
private theorem box12184_5_gram11_checked : box12184_5_gram11.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box12184_5_gram11_run (by decide +kernel)

private def box12184_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram10_right.bind (run row12184Orientation.signs 19 0x5120217072303210217072303210217072303210217072303210217072303210217072507130))).map Grid.toRows)
private def box12184_5_gram12_run0 : Option (Grid 12) := box12184_5_gram12_run0Rows.map Grid.ofRows
private theorem box12184_5_gram12_run0_eq : (box12184_5_gram10_right.bind (run row12184Orientation.signs 19 0x5120217072303210217072303210217072303210217072303210217072303210217072507130)) = box12184_5_gram12_run0 := by decide +kernel

private theorem box12184_5_gram12_run : box12184_5_gram10_right.bind (run row12184Orientation.signs 19 0x5120217072303210217072303210217072303210217072303210217072303210217072507130) = box12184_5_gram12_run0 :=
  box12184_5_gram12_run0_eq

private def box12184_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram12_run0 0 0 0 5 (135871644451701) false).map Grid.toRows)
private def box12184_5_gram12_left : Option (Grid 12) := box12184_5_gram12_leftRows.map Grid.ofRows
private theorem box12184_5_gram12_left_eq : splitChild? row12184Orientation.signs box12184_5_gram12_run0 0 0 0 5 (135871644451701) false = box12184_5_gram12_left := by decide +kernel

private def box12184_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram12_run0 0 0 0 5 (135871644451701) true).map Grid.toRows)
private def box12184_5_gram12_right : Option (Grid 12) := box12184_5_gram12_rightRows.map Grid.ofRows
private theorem box12184_5_gram12_right_eq : splitChild? row12184Orientation.signs box12184_5_gram12_run0 0 0 0 5 (135871644451701) true = box12184_5_gram12_right := by decide +kernel

private def box12184_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram12_left.bind (run row12184Orientation.signs 8 0x52315321537032705170725032505310))).map Grid.toRows)
private def box12184_5_gram13_run0 : Option (Grid 12) := box12184_5_gram13_run0Rows.map Grid.ofRows
private theorem box12184_5_gram13_run0_eq : (box12184_5_gram12_left.bind (run row12184Orientation.signs 8 0x52315321537032705170725032505310)) = box12184_5_gram13_run0 := by decide +kernel

private theorem box12184_5_gram13_run : box12184_5_gram12_left.bind (run row12184Orientation.signs 8 0x52315321537032705170725032505310) = box12184_5_gram13_run0 :=
  box12184_5_gram13_run0_eq

def box12184_5_gram13 : Tree 12 := .close 8 0x52315321537032705170725032505310
private theorem box12184_5_gram13_checked : box12184_5_gram13.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box12184_5_gram13_run (by decide +kernel)

private def box12184_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram12_right.bind (run row12184Orientation.signs 9 0x205332515031532121505130531051705120))).map Grid.toRows)
private def box12184_5_gram14_run0 : Option (Grid 12) := box12184_5_gram14_run0Rows.map Grid.ofRows
private theorem box12184_5_gram14_run0_eq : (box12184_5_gram12_right.bind (run row12184Orientation.signs 9 0x205332515031532121505130531051705120)) = box12184_5_gram14_run0 := by decide +kernel

private theorem box12184_5_gram14_run : box12184_5_gram12_right.bind (run row12184Orientation.signs 9 0x205332515031532121505130531051705120) = box12184_5_gram14_run0 :=
  box12184_5_gram14_run0_eq

def box12184_5_gram14 : Tree 12 := .close 9 0x205332515031532121505130531051705120
private theorem box12184_5_gram14_checked : box12184_5_gram14.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box12184_5_gram14_run (by decide +kernel)

def box12184_5_gram12 : Tree 12 := .split 19 0x5120217072303210217072303210217072303210217072303210217072303210217072507130 0 5 (135871644451701) box12184_5_gram13 box12184_5_gram14
private theorem box12184_5_gram12_checked : box12184_5_gram12.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box12184_5_gram12_run box12184_5_gram12_left_eq box12184_5_gram12_right_eq box12184_5_gram13_checked box12184_5_gram14_checked

def box12184_5_gram10 : Tree 12 := .split 0 0x0 0 7 (69132184190016) box12184_5_gram11 box12184_5_gram12
private theorem box12184_5_gram10_checked : box12184_5_gram10.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box12184_5_gram10_run box12184_5_gram10_left_eq box12184_5_gram10_right_eq box12184_5_gram11_checked box12184_5_gram12_checked

private def box12184_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram9_right.bind (run row12184Orientation.signs 4 0x6175a05260525120))).map Grid.toRows)
private def box12184_5_gram15_run0 : Option (Grid 12) := box12184_5_gram15_run0Rows.map Grid.ofRows
private theorem box12184_5_gram15_run0_eq : (box12184_5_gram9_right.bind (run row12184Orientation.signs 4 0x6175a05260525120)) = box12184_5_gram15_run0 := by decide +kernel

private theorem box12184_5_gram15_run : box12184_5_gram9_right.bind (run row12184Orientation.signs 4 0x6175a05260525120) = box12184_5_gram15_run0 :=
  box12184_5_gram15_run0_eq

private def box12184_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram15_run0 0 0 0 7 (69132184190016) false).map Grid.toRows)
private def box12184_5_gram15_left : Option (Grid 12) := box12184_5_gram15_leftRows.map Grid.ofRows
private theorem box12184_5_gram15_left_eq : splitChild? row12184Orientation.signs box12184_5_gram15_run0 0 0 0 7 (69132184190016) false = box12184_5_gram15_left := by decide +kernel

private def box12184_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram15_run0 0 0 0 7 (69132184190016) true).map Grid.toRows)
private def box12184_5_gram15_right : Option (Grid 12) := box12184_5_gram15_rightRows.map Grid.ofRows
private theorem box12184_5_gram15_right_eq : splitChild? row12184Orientation.signs box12184_5_gram15_run0 0 0 0 7 (69132184190016) true = box12184_5_gram15_right := by decide +kernel

private def box12184_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram15_left.bind (run row12184Orientation.signs 9 0x875085b7508787b5708585b785a785708730))).map Grid.toRows)
private def box12184_5_gram16_run0 : Option (Grid 12) := box12184_5_gram16_run0Rows.map Grid.ofRows
private theorem box12184_5_gram16_run0_eq : (box12184_5_gram15_left.bind (run row12184Orientation.signs 9 0x875085b7508787b5708585b785a785708730)) = box12184_5_gram16_run0 := by decide +kernel

private theorem box12184_5_gram16_run : box12184_5_gram15_left.bind (run row12184Orientation.signs 9 0x875085b7508787b5708585b785a785708730) = box12184_5_gram16_run0 :=
  box12184_5_gram16_run0_eq

def box12184_5_gram16 : Tree 12 := .close 9 0x875085b7508787b5708585b785a785708730
private theorem box12184_5_gram16_checked : box12184_5_gram16.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box12184_5_gram16_run (by decide +kernel)

private def box12184_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram15_right.bind (run row12184Orientation.signs 5 0x4031a183817087307130))).map Grid.toRows)
private def box12184_5_gram17_run0 : Option (Grid 12) := box12184_5_gram17_run0Rows.map Grid.ofRows
private theorem box12184_5_gram17_run0_eq : (box12184_5_gram15_right.bind (run row12184Orientation.signs 5 0x4031a183817087307130)) = box12184_5_gram17_run0 := by decide +kernel

private theorem box12184_5_gram17_run : box12184_5_gram15_right.bind (run row12184Orientation.signs 5 0x4031a183817087307130) = box12184_5_gram17_run0 :=
  box12184_5_gram17_run0_eq

private def box12184_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram17_run0 0 0 0 5 (182626880537307) false).map Grid.toRows)
private def box12184_5_gram17_left : Option (Grid 12) := box12184_5_gram17_leftRows.map Grid.ofRows
private theorem box12184_5_gram17_left_eq : splitChild? row12184Orientation.signs box12184_5_gram17_run0 0 0 0 5 (182626880537307) false = box12184_5_gram17_left := by decide +kernel

private def box12184_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram17_run0 0 0 0 5 (182626880537307) true).map Grid.toRows)
private def box12184_5_gram17_right : Option (Grid 12) := box12184_5_gram17_rightRows.map Grid.ofRows
private theorem box12184_5_gram17_right_eq : splitChild? row12184Orientation.signs box12184_5_gram17_run0 0 0 0 5 (182626880537307) true = box12184_5_gram17_right := by decide +kernel

private def box12184_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram17_left.bind (run row12184Orientation.signs 32 0x3210217661b461a4b183a18364b1a671725164b0617071302130a8b7a3b7a675b375b175b183a1837083b07365b260727251325187b0537051702170725087307230813071306120321053b7b387b0757083807387b0217072303210b075217072303210b0a5a07521707250))).map Grid.toRows)
private def box12184_5_gram18_run0 : Option (Grid 12) := box12184_5_gram18_run0Rows.map Grid.ofRows
private theorem box12184_5_gram18_run0_eq : (box12184_5_gram17_left.bind (run row12184Orientation.signs 32 0x3210217661b461a4b183a18364b1a671725164b0617071302130a8b7a3b7a675b375b175b183a1837083b07365b260727251325187b0537051702170725087307230813071306120321053b7b387b0757083807387b0217072303210b075217072303210b0a5a07521707250)) = box12184_5_gram18_run0 := by decide +kernel

private def box12184_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram18_run0.bind (run row12184Orientation.signs 22 0x3210217661b461a4b183a18364b1a671725164b0617071302130a8b7a3b7a675b375b175b183a1837083b073))).map Grid.toRows)
private def box12184_5_gram18_run32 : Option (Grid 12) := box12184_5_gram18_run32Rows.map Grid.ofRows
private theorem box12184_5_gram18_run32_eq : (box12184_5_gram18_run0.bind (run row12184Orientation.signs 22 0x3210217661b461a4b183a18364b1a671725164b0617071302130a8b7a3b7a675b375b175b183a1837083b073)) = box12184_5_gram18_run32 := by decide +kernel

private theorem box12184_5_gram18_run : box12184_5_gram17_left.bind (run row12184Orientation.signs 54 0x3210217661b461a4b183a18364b1a671725164b0617071302130a8b7a3b7a675b375b175b183a1837083b07365b260727251325187b0537051702170725087307230813071306120321053b7b387b0757083807387b0217072303210b075217072303210b0a5a07521707250) = box12184_5_gram18_run32 :=
  run_from_eq row12184Orientation.signs 32 22 0x3210217661b461a4b183a18364b1a671725164b0617071302130a8b7a3b7a675b375b175b183a1837083b07365b260727251325187b0537051702170725087307230813071306120321053b7b387b0757083807387b0217072303210b075217072303210b0a5a07521707250 box12184_5_gram18_run0_eq (box12184_5_gram18_run32_eq)

def box12184_5_gram18 : Tree 12 := .close 54 0x3210217661b461a4b183a18364b1a671725164b0617071302130a8b7a3b7a675b375b175b183a1837083b07365b260727251325187b0537051702170725087307230813071306120321053b7b387b0757083807387b0217072303210b075217072303210b0a5a07521707250
private theorem box12184_5_gram18_checked : box12184_5_gram18.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box12184_5_gram18_run (by decide +kernel)

private def box12184_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram17_right.bind (run row12184Orientation.signs 13 0x217072303210217072303210217072303210a052217072505120))).map Grid.toRows)
private def box12184_5_gram19_run0 : Option (Grid 12) := box12184_5_gram19_run0Rows.map Grid.ofRows
private theorem box12184_5_gram19_run0_eq : (box12184_5_gram17_right.bind (run row12184Orientation.signs 13 0x217072303210217072303210217072303210a052217072505120)) = box12184_5_gram19_run0 := by decide +kernel

private theorem box12184_5_gram19_run : box12184_5_gram17_right.bind (run row12184Orientation.signs 13 0x217072303210217072303210217072303210a052217072505120) = box12184_5_gram19_run0 :=
  box12184_5_gram19_run0_eq

private def box12184_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram19_run0 0 0 0 7 (91944236588365) false).map Grid.toRows)
private def box12184_5_gram19_left : Option (Grid 12) := box12184_5_gram19_leftRows.map Grid.ofRows
private theorem box12184_5_gram19_left_eq : splitChild? row12184Orientation.signs box12184_5_gram19_run0 0 0 0 7 (91944236588365) false = box12184_5_gram19_left := by decide +kernel

private def box12184_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram19_run0 0 0 0 7 (91944236588365) true).map Grid.toRows)
private def box12184_5_gram19_right : Option (Grid 12) := box12184_5_gram19_rightRows.map Grid.ofRows
private theorem box12184_5_gram19_right_eq : splitChild? row12184Orientation.signs box12184_5_gram19_run0 0 0 0 7 (91944236588365) true = box12184_5_gram19_right := by decide +kernel

private def box12184_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram19_left.bind (run row12184Orientation.signs 26 0x3210217661b461a464b1a67164b032706170b1a5b0a5a675b175a175a0756072a052a27172515170217072507230713061203210))).map Grid.toRows)
private def box12184_5_gram20_run0 : Option (Grid 12) := box12184_5_gram20_run0Rows.map Grid.ofRows
private theorem box12184_5_gram20_run0_eq : (box12184_5_gram19_left.bind (run row12184Orientation.signs 26 0x3210217661b461a464b1a67164b032706170b1a5b0a5a675b175a175a0756072a052a27172515170217072507230713061203210)) = box12184_5_gram20_run0 := by decide +kernel

private theorem box12184_5_gram20_run : box12184_5_gram19_left.bind (run row12184Orientation.signs 26 0x3210217661b461a464b1a67164b032706170b1a5b0a5a675b175a175a0756072a052a27172515170217072507230713061203210) = box12184_5_gram20_run0 :=
  box12184_5_gram20_run0_eq

def box12184_5_gram20 : Tree 12 := .close 26 0x3210217661b461a464b1a67164b032706170b1a5b0a5a675b175a175a0756072a052a27172515170217072507230713061203210
private theorem box12184_5_gram20_checked : box12184_5_gram20.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box12184_5_gram20_run (by decide +kernel)

private def box12184_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram19_right.bind (run row12184Orientation.signs 32 0x217672b5b2a5b275a27561b4b671b271726164b061702170a2b561b46052b671b2717261652164b021707230321061b461a440b1a67164b06170217072303210a1b7a675b183b3756052653240b1637053703270217053103210b1756052657172516170517021707230321051b7b170b1836052b37081702170b387657187b0b075b0a5a075a0526170a25072306120a075217071303210))).map Grid.toRows)
private def box12184_5_gram21_run0 : Option (Grid 12) := box12184_5_gram21_run0Rows.map Grid.ofRows
private theorem box12184_5_gram21_run0_eq : (box12184_5_gram19_right.bind (run row12184Orientation.signs 32 0x217672b5b2a5b275a27561b4b671b271726164b061702170a2b561b46052b671b2717261652164b021707230321061b461a440b1a67164b06170217072303210a1b7a675b183b3756052653240b1637053703270217053103210b1756052657172516170517021707230321051b7b170b1836052b37081702170b387657187b0b075b0a5a075a0526170a25072306120a075217071303210)) = box12184_5_gram21_run0 := by decide +kernel

private def box12184_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram21_run0.bind (run row12184Orientation.signs 32 0x217672b5b2a5b275a27561b4b671b271726164b061702170a2b561b46052b671b2717261652164b021707230321061b461a440b1a67164b06170217072303210a1b7a675b183b3756052653240b163705370327021705310))).map Grid.toRows)
private def box12184_5_gram21_run32 : Option (Grid 12) := box12184_5_gram21_run32Rows.map Grid.ofRows
private theorem box12184_5_gram21_run32_eq : (box12184_5_gram21_run0.bind (run row12184Orientation.signs 32 0x217672b5b2a5b275a27561b4b671b271726164b061702170a2b561b46052b671b2717261652164b021707230321061b461a440b1a67164b06170217072303210a1b7a675b183b3756052653240b163705370327021705310)) = box12184_5_gram21_run32 := by decide +kernel

private def box12184_5_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram21_run32.bind (run row12184Orientation.signs 12 0x217672b5b2a5b275a27561b4b671b271726164b061702170))).map Grid.toRows)
private def box12184_5_gram21_run64 : Option (Grid 12) := box12184_5_gram21_run64Rows.map Grid.ofRows
private theorem box12184_5_gram21_run64_eq : (box12184_5_gram21_run32.bind (run row12184Orientation.signs 12 0x217672b5b2a5b275a27561b4b671b271726164b061702170)) = box12184_5_gram21_run64 := by decide +kernel

private theorem box12184_5_gram21_run : box12184_5_gram19_right.bind (run row12184Orientation.signs 76 0x217672b5b2a5b275a27561b4b671b271726164b061702170a2b561b46052b671b2717261652164b021707230321061b461a440b1a67164b06170217072303210a1b7a675b183b3756052653240b1637053703270217053103210b1756052657172516170517021707230321051b7b170b1836052b37081702170b387657187b0b075b0a5a075a0526170a25072306120a075217071303210) = box12184_5_gram21_run64 :=
  run_from_eq row12184Orientation.signs 32 44 0x217672b5b2a5b275a27561b4b671b271726164b061702170a2b561b46052b671b2717261652164b021707230321061b461a440b1a67164b06170217072303210a1b7a675b183b3756052653240b1637053703270217053103210b1756052657172516170517021707230321051b7b170b1836052b37081702170b387657187b0b075b0a5a075a0526170a25072306120a075217071303210 box12184_5_gram21_run0_eq (run_from_eq row12184Orientation.signs 32 12 0x217672b5b2a5b275a27561b4b671b271726164b061702170a2b561b46052b671b2717261652164b021707230321061b461a440b1a67164b06170217072303210a1b7a675b183b3756052653240b163705370327021705310 box12184_5_gram21_run32_eq (box12184_5_gram21_run64_eq))

private def box12184_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram21_run64 0 0 0 5 (194315689558708) false).map Grid.toRows)
private def box12184_5_gram21_left : Option (Grid 12) := box12184_5_gram21_leftRows.map Grid.ofRows
private theorem box12184_5_gram21_left_eq : splitChild? row12184Orientation.signs box12184_5_gram21_run64 0 0 0 5 (194315689558708) false = box12184_5_gram21_left := by decide +kernel

private def box12184_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram21_run64 0 0 0 5 (194315689558708) true).map Grid.toRows)
private def box12184_5_gram21_right : Option (Grid 12) := box12184_5_gram21_rightRows.map Grid.ofRows
private theorem box12184_5_gram21_right_eq : splitChild? row12184Orientation.signs box12184_5_gram21_run64 0 0 0 5 (194315689558708) true = box12184_5_gram21_right := by decide +kernel

private def box12184_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram21_left.bind (run row12184Orientation.signs 2 0x75207210))).map Grid.toRows)
private def box12184_5_gram22_run0 : Option (Grid 12) := box12184_5_gram22_run0Rows.map Grid.ofRows
private theorem box12184_5_gram22_run0_eq : (box12184_5_gram21_left.bind (run row12184Orientation.signs 2 0x75207210)) = box12184_5_gram22_run0 := by decide +kernel

private theorem box12184_5_gram22_run : box12184_5_gram21_left.bind (run row12184Orientation.signs 2 0x75207210) = box12184_5_gram22_run0 :=
  box12184_5_gram22_run0_eq

def box12184_5_gram22 : Tree 12 := .close 2 0x75207210
private theorem box12184_5_gram22_checked : box12184_5_gram22.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box12184_5_gram22_run (by decide +kernel)

private def box12184_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram21_right.bind (run row12184Orientation.signs 5 0x75212170712051207210))).map Grid.toRows)
private def box12184_5_gram23_run0 : Option (Grid 12) := box12184_5_gram23_run0Rows.map Grid.ofRows
private theorem box12184_5_gram23_run0_eq : (box12184_5_gram21_right.bind (run row12184Orientation.signs 5 0x75212170712051207210)) = box12184_5_gram23_run0 := by decide +kernel

private theorem box12184_5_gram23_run : box12184_5_gram21_right.bind (run row12184Orientation.signs 5 0x75212170712051207210) = box12184_5_gram23_run0 :=
  box12184_5_gram23_run0_eq

def box12184_5_gram23 : Tree 12 := .close 5 0x75212170712051207210
private theorem box12184_5_gram23_checked : box12184_5_gram23.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box12184_5_gram23_run (by decide +kernel)

def box12184_5_gram21 : Tree 12 := .split 76 0x217672b5b2a5b275a27561b4b671b271726164b061702170a2b561b46052b671b2717261652164b021707230321061b461a440b1a67164b06170217072303210a1b7a675b183b3756052653240b1637053703270217053103210b1756052657172516170517021707230321051b7b170b1836052b37081702170b387657187b0b075b0a5a075a0526170a25072306120a075217071303210 0 5 (194315689558708) box12184_5_gram22 box12184_5_gram23
private theorem box12184_5_gram21_checked : box12184_5_gram21.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box12184_5_gram21_run box12184_5_gram21_left_eq box12184_5_gram21_right_eq box12184_5_gram22_checked box12184_5_gram23_checked

def box12184_5_gram19 : Tree 12 := .split 13 0x217072303210217072303210217072303210a052217072505120 0 7 (91944236588365) box12184_5_gram20 box12184_5_gram21
private theorem box12184_5_gram19_checked : box12184_5_gram19.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box12184_5_gram19_run box12184_5_gram19_left_eq box12184_5_gram19_right_eq box12184_5_gram20_checked box12184_5_gram21_checked

def box12184_5_gram17 : Tree 12 := .split 5 0x4031a183817087307130 0 5 (182626880537307) box12184_5_gram18 box12184_5_gram19
private theorem box12184_5_gram17_checked : box12184_5_gram17.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box12184_5_gram17_run box12184_5_gram17_left_eq box12184_5_gram17_right_eq box12184_5_gram18_checked box12184_5_gram19_checked

def box12184_5_gram15 : Tree 12 := .split 4 0x6175a05260525120 0 7 (69132184190016) box12184_5_gram16 box12184_5_gram17
private theorem box12184_5_gram15_checked : box12184_5_gram15.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box12184_5_gram15_run box12184_5_gram15_left_eq box12184_5_gram15_right_eq box12184_5_gram16_checked box12184_5_gram17_checked

def box12184_5_gram9 : Tree 12 := .split 0 0x0 0 5 (159249262494504) box12184_5_gram10 box12184_5_gram15
theorem box12184_5_gram9_checked : box12184_5_gram9.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box12184_5_gram9_run box12184_5_gram9_left_eq box12184_5_gram9_right_eq box12184_5_gram10_checked box12184_5_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
