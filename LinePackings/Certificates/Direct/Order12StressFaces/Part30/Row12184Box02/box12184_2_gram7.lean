module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box02.Bounds

/-! # Gram checks for row 12184 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_2_gram7_run : box12184_2_gram6_left.bind (run row12184Orientation.signs 0 0x0) = box12184_2_gram6_left :=
  run_from_zero row12184Orientation.signs 0 box12184_2_gram6_left

private def box12184_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram6_left 0 0 0 5 (157610525625455) false).map Grid.toRows)
private def box12184_2_gram7_left : Option (Grid 12) := box12184_2_gram7_leftRows.map Grid.ofRows
private theorem box12184_2_gram7_left_eq : splitChild? row12184Orientation.signs box12184_2_gram6_left 0 0 0 5 (157610525625455) false = box12184_2_gram7_left := by decide +kernel

private def box12184_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram6_left 0 0 0 5 (157610525625455) true).map Grid.toRows)
private def box12184_2_gram7_right : Option (Grid 12) := box12184_2_gram7_rightRows.map Grid.ofRows
private theorem box12184_2_gram7_right_eq : splitChild? row12184Orientation.signs box12184_2_gram6_left 0 0 0 5 (157610525625455) true = box12184_2_gram7_right := by decide +kernel

private theorem box12184_2_gram8_run : box12184_2_gram7_left.bind (run row12184Orientation.signs 0 0x0) = box12184_2_gram7_left :=
  run_from_zero row12184Orientation.signs 0 box12184_2_gram7_left

private def box12184_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram7_left 0 0 0 7 (66588335732533) false).map Grid.toRows)
private def box12184_2_gram8_left : Option (Grid 12) := box12184_2_gram8_leftRows.map Grid.ofRows
private theorem box12184_2_gram8_left_eq : splitChild? row12184Orientation.signs box12184_2_gram7_left 0 0 0 7 (66588335732533) false = box12184_2_gram8_left := by decide +kernel

private def box12184_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram7_left 0 0 0 7 (66588335732533) true).map Grid.toRows)
private def box12184_2_gram8_right : Option (Grid 12) := box12184_2_gram8_rightRows.map Grid.ofRows
private theorem box12184_2_gram8_right_eq : splitChild? row12184Orientation.signs box12184_2_gram7_left 0 0 0 7 (66588335732533) true = box12184_2_gram8_right := by decide +kernel

private def box12184_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram8_left.bind (run row12184Orientation.signs 4 0x87b587a585708730))).map Grid.toRows)
private def box12184_2_gram9_run0 : Option (Grid 12) := box12184_2_gram9_run0Rows.map Grid.ofRows
private theorem box12184_2_gram9_run0_eq : (box12184_2_gram8_left.bind (run row12184Orientation.signs 4 0x87b587a585708730)) = box12184_2_gram9_run0 := by decide +kernel

private theorem box12184_2_gram9_run : box12184_2_gram8_left.bind (run row12184Orientation.signs 4 0x87b587a585708730) = box12184_2_gram9_run0 :=
  box12184_2_gram9_run0_eq

def box12184_2_gram9 : Tree 12 := .close 4 0x87b587a585708730
private theorem box12184_2_gram9_checked : box12184_2_gram9.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box12184_2_gram9_run (by decide +kernel)

private def box12184_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram8_right.bind (run row12184Orientation.signs 23 0x87538570875085b7538787b587a585a3857053a887a5857087a5857087a5857087a585a3857053a887a585708730))).map Grid.toRows)
private def box12184_2_gram10_run0 : Option (Grid 12) := box12184_2_gram10_run0Rows.map Grid.ofRows
private theorem box12184_2_gram10_run0_eq : (box12184_2_gram8_right.bind (run row12184Orientation.signs 23 0x87538570875085b7538787b587a585a3857053a887a5857087a5857087a5857087a585a3857053a887a585708730)) = box12184_2_gram10_run0 := by decide +kernel

private theorem box12184_2_gram10_run : box12184_2_gram8_right.bind (run row12184Orientation.signs 23 0x87538570875085b7538787b587a585a3857053a887a5857087a5857087a5857087a585a3857053a887a585708730) = box12184_2_gram10_run0 :=
  box12184_2_gram10_run0_eq

def box12184_2_gram10 : Tree 12 := .close 23 0x87538570875085b7538787b587a585a3857053a887a5857087a5857087a5857087a585a3857053a887a585708730
private theorem box12184_2_gram10_checked : box12184_2_gram10.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box12184_2_gram10_run (by decide +kernel)

def box12184_2_gram8 : Tree 12 := .split 0 0x0 0 7 (66588335732533) box12184_2_gram9 box12184_2_gram10
private theorem box12184_2_gram8_checked : box12184_2_gram8.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box12184_2_gram8_run box12184_2_gram8_left_eq box12184_2_gram8_right_eq box12184_2_gram9_checked box12184_2_gram10_checked

private def box12184_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram7_right.bind (run row12184Orientation.signs 2 0xa0525120))).map Grid.toRows)
private def box12184_2_gram11_run0 : Option (Grid 12) := box12184_2_gram11_run0Rows.map Grid.ofRows
private theorem box12184_2_gram11_run0_eq : (box12184_2_gram7_right.bind (run row12184Orientation.signs 2 0xa0525120)) = box12184_2_gram11_run0 := by decide +kernel

private theorem box12184_2_gram11_run : box12184_2_gram7_right.bind (run row12184Orientation.signs 2 0xa0525120) = box12184_2_gram11_run0 :=
  box12184_2_gram11_run0_eq

private def box12184_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram11_run0 0 0 0 7 (66588335732533) false).map Grid.toRows)
private def box12184_2_gram11_left : Option (Grid 12) := box12184_2_gram11_leftRows.map Grid.ofRows
private theorem box12184_2_gram11_left_eq : splitChild? row12184Orientation.signs box12184_2_gram11_run0 0 0 0 7 (66588335732533) false = box12184_2_gram11_left := by decide +kernel

private def box12184_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram11_run0 0 0 0 7 (66588335732533) true).map Grid.toRows)
private def box12184_2_gram11_right : Option (Grid 12) := box12184_2_gram11_rightRows.map Grid.ofRows
private theorem box12184_2_gram11_right_eq : splitChild? row12184Orientation.signs box12184_2_gram11_run0 0 0 0 7 (66588335732533) true = box12184_2_gram11_right := by decide +kernel

private def box12184_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram11_left.bind (run row12184Orientation.signs 11 0x807570838753532085b785a787a58570327072508730))).map Grid.toRows)
private def box12184_2_gram12_run0 : Option (Grid 12) := box12184_2_gram12_run0Rows.map Grid.ofRows
private theorem box12184_2_gram12_run0_eq : (box12184_2_gram11_left.bind (run row12184Orientation.signs 11 0x807570838753532085b785a787a58570327072508730)) = box12184_2_gram12_run0 := by decide +kernel

private theorem box12184_2_gram12_run : box12184_2_gram11_left.bind (run row12184Orientation.signs 11 0x807570838753532085b785a787a58570327072508730) = box12184_2_gram12_run0 :=
  box12184_2_gram12_run0_eq

def box12184_2_gram12 : Tree 12 := .close 11 0x807570838753532085b785a787a58570327072508730
private theorem box12184_2_gram12_checked : box12184_2_gram12.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box12184_2_gram12_run (by decide +kernel)

private def box12184_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram11_right.bind (run row12184Orientation.signs 3 0x437121707130))).map Grid.toRows)
private def box12184_2_gram13_run0 : Option (Grid 12) := box12184_2_gram13_run0Rows.map Grid.ofRows
private theorem box12184_2_gram13_run0_eq : (box12184_2_gram11_right.bind (run row12184Orientation.signs 3 0x437121707130)) = box12184_2_gram13_run0 := by decide +kernel

private theorem box12184_2_gram13_run : box12184_2_gram11_right.bind (run row12184Orientation.signs 3 0x437121707130) = box12184_2_gram13_run0 :=
  box12184_2_gram13_run0_eq

private def box12184_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram13_run0 0 0 0 5 (181253358242383) false).map Grid.toRows)
private def box12184_2_gram13_left : Option (Grid 12) := box12184_2_gram13_leftRows.map Grid.ofRows
private theorem box12184_2_gram13_left_eq : splitChild? row12184Orientation.signs box12184_2_gram13_run0 0 0 0 5 (181253358242383) false = box12184_2_gram13_left := by decide +kernel

private def box12184_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram13_run0 0 0 0 5 (181253358242383) true).map Grid.toRows)
private def box12184_2_gram13_right : Option (Grid 12) := box12184_2_gram13_rightRows.map Grid.ofRows
private theorem box12184_2_gram13_right_eq : splitChild? row12184Orientation.signs box12184_2_gram13_run0 0 0 0 5 (181253358242383) true = box12184_2_gram13_right := by decide +kernel

private def box12184_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram13_left.bind (run row12184Orientation.signs 32 0x804184b08410b08740b6b07560b47083b0738073607240b1725187b064b0b18051702170725087307230813071303210b075b18370838173b07380736052403187b0217072303210b3a5b075b07365b253702170723053203210b3a5b0a5a075327021707250723053103210))).map Grid.toRows)
private def box12184_2_gram14_run0 : Option (Grid 12) := box12184_2_gram14_run0Rows.map Grid.ofRows
private theorem box12184_2_gram14_run0_eq : (box12184_2_gram13_left.bind (run row12184Orientation.signs 32 0x804184b08410b08740b6b07560b47083b0738073607240b1725187b064b0b18051702170725087307230813071303210b075b18370838173b07380736052403187b0217072303210b3a5b075b07365b253702170723053203210b3a5b0a5a075327021707250723053103210)) = box12184_2_gram14_run0 := by decide +kernel

private def box12184_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram14_run0.bind (run row12184Orientation.signs 22 0x804184b08410b08740b6b07560b47083b0738073607240b1725187b064b0b180517021707250873072308130))).map Grid.toRows)
private def box12184_2_gram14_run32 : Option (Grid 12) := box12184_2_gram14_run32Rows.map Grid.ofRows
private theorem box12184_2_gram14_run32_eq : (box12184_2_gram14_run0.bind (run row12184Orientation.signs 22 0x804184b08410b08740b6b07560b47083b0738073607240b1725187b064b0b180517021707250873072308130)) = box12184_2_gram14_run32 := by decide +kernel

private theorem box12184_2_gram14_run : box12184_2_gram13_left.bind (run row12184Orientation.signs 54 0x804184b08410b08740b6b07560b47083b0738073607240b1725187b064b0b18051702170725087307230813071303210b075b18370838173b07380736052403187b0217072303210b3a5b075b07365b253702170723053203210b3a5b0a5a075327021707250723053103210) = box12184_2_gram14_run32 :=
  run_from_eq row12184Orientation.signs 32 22 0x804184b08410b08740b6b07560b47083b0738073607240b1725187b064b0b18051702170725087307230813071303210b075b18370838173b07380736052403187b0217072303210b3a5b075b07365b253702170723053203210b3a5b0a5a075327021707250723053103210 box12184_2_gram14_run0_eq (box12184_2_gram14_run32_eq)

def box12184_2_gram14 : Tree 12 := .close 54 0x804184b08410b08740b6b07560b47083b0738073607240b1725187b064b0b18051702170725087307230813071303210b075b18370838173b07380736052403187b0217072303210b3a5b075b07365b253702170723053203210b3a5b0a5a075327021707250723053103210
private theorem box12184_2_gram14_checked : box12184_2_gram14.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box12184_2_gram14_run (by decide +kernel)

private def box12184_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram13_right.bind (run row12184Orientation.signs 11 0x2170723032102170b0a5a075a0527250723051203210))).map Grid.toRows)
private def box12184_2_gram15_run0 : Option (Grid 12) := box12184_2_gram15_run0Rows.map Grid.ofRows
private theorem box12184_2_gram15_run0_eq : (box12184_2_gram13_right.bind (run row12184Orientation.signs 11 0x2170723032102170b0a5a075a0527250723051203210)) = box12184_2_gram15_run0 := by decide +kernel

private theorem box12184_2_gram15_run : box12184_2_gram13_right.bind (run row12184Orientation.signs 11 0x2170723032102170b0a5a075a0527250723051203210) = box12184_2_gram15_run0 :=
  box12184_2_gram15_run0_eq

private def box12184_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram15_run0 0 0 0 7 (89639644920329) false).map Grid.toRows)
private def box12184_2_gram15_left : Option (Grid 12) := box12184_2_gram15_leftRows.map Grid.ofRows
private theorem box12184_2_gram15_left_eq : splitChild? row12184Orientation.signs box12184_2_gram15_run0 0 0 0 7 (89639644920329) false = box12184_2_gram15_left := by decide +kernel

private def box12184_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_2_gram15_run0 0 0 0 7 (89639644920329) true).map Grid.toRows)
private def box12184_2_gram15_right : Option (Grid 12) := box12184_2_gram15_rightRows.map Grid.ofRows
private theorem box12184_2_gram15_right_eq : splitChild? row12184Orientation.signs box12184_2_gram15_run0 0 0 0 7 (89639644920329) true = box12184_2_gram15_right := by decide +kernel

private def box12184_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram15_left.bind (run row12184Orientation.signs 20 0xa052a251a2412170723071204210321040b6a175b075607272514251517021707250723071303210))).map Grid.toRows)
private def box12184_2_gram16_run0 : Option (Grid 12) := box12184_2_gram16_run0Rows.map Grid.ofRows
private theorem box12184_2_gram16_run0_eq : (box12184_2_gram15_left.bind (run row12184Orientation.signs 20 0xa052a251a2412170723071204210321040b6a175b075607272514251517021707250723071303210)) = box12184_2_gram16_run0 := by decide +kernel

private theorem box12184_2_gram16_run : box12184_2_gram15_left.bind (run row12184Orientation.signs 20 0xa052a251a2412170723071204210321040b6a175b075607272514251517021707250723071303210) = box12184_2_gram16_run0 :=
  box12184_2_gram16_run0_eq

def box12184_2_gram16 : Tree 12 := .close 20 0xa052a251a2412170723071204210321040b6a175b075607272514251517021707250723071303210
private theorem box12184_2_gram16_checked : box12184_2_gram16.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box12184_2_gram16_run (by decide +kernel)

private def box12184_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram15_right.bind (run row12184Orientation.signs 32 0x7210217661b461a4b183a67164b061702170723081303210a1b7b37580736052653240b1403187b0217072303210b3a5b175b07563705370327021705310b1a5b0a5a0756152605272518170517021707130))).map Grid.toRows)
private def box12184_2_gram17_run0 : Option (Grid 12) := box12184_2_gram17_run0Rows.map Grid.ofRows
private theorem box12184_2_gram17_run0_eq : (box12184_2_gram15_right.bind (run row12184Orientation.signs 32 0x7210217661b461a4b183a67164b061702170723081303210a1b7b37580736052653240b1403187b0217072303210b3a5b175b07563705370327021705310b1a5b0a5a0756152605272518170517021707130)) = box12184_2_gram17_run0 := by decide +kernel

private def box12184_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_2_gram17_run0.bind (run row12184Orientation.signs 9 0x7210217661b461a4b183a67164b061702170))).map Grid.toRows)
private def box12184_2_gram17_run32 : Option (Grid 12) := box12184_2_gram17_run32Rows.map Grid.ofRows
private theorem box12184_2_gram17_run32_eq : (box12184_2_gram17_run0.bind (run row12184Orientation.signs 9 0x7210217661b461a4b183a67164b061702170)) = box12184_2_gram17_run32 := by decide +kernel

private theorem box12184_2_gram17_run : box12184_2_gram15_right.bind (run row12184Orientation.signs 41 0x7210217661b461a4b183a67164b061702170723081303210a1b7b37580736052653240b1403187b0217072303210b3a5b175b07563705370327021705310b1a5b0a5a0756152605272518170517021707130) = box12184_2_gram17_run32 :=
  run_from_eq row12184Orientation.signs 32 9 0x7210217661b461a4b183a67164b061702170723081303210a1b7b37580736052653240b1403187b0217072303210b3a5b175b07563705370327021705310b1a5b0a5a0756152605272518170517021707130 box12184_2_gram17_run0_eq (box12184_2_gram17_run32_eq)

def box12184_2_gram17 : Tree 12 := .close 41 0x7210217661b461a4b183a67164b061702170723081303210a1b7b37580736052653240b1403187b0217072303210b3a5b175b07563705370327021705310b1a5b0a5a0756152605272518170517021707130
private theorem box12184_2_gram17_checked : box12184_2_gram17.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box12184_2_gram17_run (by decide +kernel)

def box12184_2_gram15 : Tree 12 := .split 11 0x2170723032102170b0a5a075a0527250723051203210 0 7 (89639644920329) box12184_2_gram16 box12184_2_gram17
private theorem box12184_2_gram15_checked : box12184_2_gram15.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box12184_2_gram15_run box12184_2_gram15_left_eq box12184_2_gram15_right_eq box12184_2_gram16_checked box12184_2_gram17_checked

def box12184_2_gram13 : Tree 12 := .split 3 0x437121707130 0 5 (181253358242383) box12184_2_gram14 box12184_2_gram15
private theorem box12184_2_gram13_checked : box12184_2_gram13.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box12184_2_gram13_run box12184_2_gram13_left_eq box12184_2_gram13_right_eq box12184_2_gram14_checked box12184_2_gram15_checked

def box12184_2_gram11 : Tree 12 := .split 2 0xa0525120 0 7 (66588335732533) box12184_2_gram12 box12184_2_gram13
private theorem box12184_2_gram11_checked : box12184_2_gram11.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box12184_2_gram11_run box12184_2_gram11_left_eq box12184_2_gram11_right_eq box12184_2_gram12_checked box12184_2_gram13_checked

def box12184_2_gram7 : Tree 12 := .split 0 0x0 0 5 (157610525625455) box12184_2_gram8 box12184_2_gram11
theorem box12184_2_gram7_checked : box12184_2_gram7.checkToFrom row12184Orientation.signs (fun _ => false) box12184_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box12184_2_gram7_run box12184_2_gram7_left_eq box12184_2_gram7_right_eq box12184_2_gram8_checked box12184_2_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
