module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box14.Bounds

/-! # Gram checks for row 14457 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box14457_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram0_left.bind (run row14457Orientation.signs 9 0x408184908043431040818490649740818490))).map Grid.toRows)
private def box14457_14_gram1_run0 : Option (Grid 12) := box14457_14_gram1_run0Rows.map Grid.ofRows
private theorem box14457_14_gram1_run0_eq : (box14457_14_gram0_left.bind (run row14457Orientation.signs 9 0x408184908043431040818490649740818490)) = box14457_14_gram1_run0 := by decide +kernel

private theorem box14457_14_gram1_run : box14457_14_gram0_left.bind (run row14457Orientation.signs 9 0x408184908043431040818490649740818490) = box14457_14_gram1_run0 :=
  box14457_14_gram1_run0_eq

private def box14457_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram1_run0 0 0 3 4 (87419147499987) false).map Grid.toRows)
private def box14457_14_gram1_left : Option (Grid 12) := box14457_14_gram1_leftRows.map Grid.ofRows
private theorem box14457_14_gram1_left_eq : splitChild? row14457Orientation.signs box14457_14_gram1_run0 0 0 3 4 (87419147499987) false = box14457_14_gram1_left := by decide +kernel

private def box14457_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram1_run0 0 0 3 4 (87419147499987) true).map Grid.toRows)
private def box14457_14_gram1_right : Option (Grid 12) := box14457_14_gram1_rightRows.map Grid.ofRows
private theorem box14457_14_gram1_right_eq : splitChild? row14457Orientation.signs box14457_14_gram1_run0 0 0 3 4 (87419147499987) true = box14457_14_gram1_right := by decide +kernel

private def box14457_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram1_left.bind (run row14457Orientation.signs 15 0xb09740818490819391439043804343814081b0413260b197819391438043))).map Grid.toRows)
private def box14457_14_gram2_run0 : Option (Grid 12) := box14457_14_gram2_run0Rows.map Grid.ofRows
private theorem box14457_14_gram2_run0_eq : (box14457_14_gram1_left.bind (run row14457Orientation.signs 15 0xb09740818490819391439043804343814081b0413260b197819391438043)) = box14457_14_gram2_run0 := by decide +kernel

private theorem box14457_14_gram2_run : box14457_14_gram1_left.bind (run row14457Orientation.signs 15 0xb09740818490819391439043804343814081b0413260b197819391438043) = box14457_14_gram2_run0 :=
  box14457_14_gram2_run0_eq

private def box14457_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram2_run0 0 0 4 7 (-128735684480375) false).map Grid.toRows)
private def box14457_14_gram2_left : Option (Grid 12) := box14457_14_gram2_leftRows.map Grid.ofRows
private theorem box14457_14_gram2_left_eq : splitChild? row14457Orientation.signs box14457_14_gram2_run0 0 0 4 7 (-128735684480375) false = box14457_14_gram2_left := by decide +kernel

private def box14457_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram2_run0 0 0 4 7 (-128735684480375) true).map Grid.toRows)
private def box14457_14_gram2_right : Option (Grid 12) := box14457_14_gram2_rightRows.map Grid.ofRows
private theorem box14457_14_gram2_right_eq : splitChild? row14457Orientation.signs box14457_14_gram2_run0 0 0 4 7 (-128735684480375) true = box14457_14_gram2_right := by decide +kernel

private def box14457_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram2_left.bind (run row14457Orientation.signs 1 0x6497))).map Grid.toRows)
private def box14457_14_gram3_run0 : Option (Grid 12) := box14457_14_gram3_run0Rows.map Grid.ofRows
private theorem box14457_14_gram3_run0_eq : (box14457_14_gram2_left.bind (run row14457Orientation.signs 1 0x6497)) = box14457_14_gram3_run0 := by decide +kernel

private theorem box14457_14_gram3_run : box14457_14_gram2_left.bind (run row14457Orientation.signs 1 0x6497) = box14457_14_gram3_run0 :=
  box14457_14_gram3_run0_eq

private def box14457_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram3_run0 0 0 4 7 (-140842990036820) false).map Grid.toRows)
private def box14457_14_gram3_left : Option (Grid 12) := box14457_14_gram3_leftRows.map Grid.ofRows
private theorem box14457_14_gram3_left_eq : splitChild? row14457Orientation.signs box14457_14_gram3_run0 0 0 4 7 (-140842990036820) false = box14457_14_gram3_left := by decide +kernel

private def box14457_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram3_run0 0 0 4 7 (-140842990036820) true).map Grid.toRows)
private def box14457_14_gram3_right : Option (Grid 12) := box14457_14_gram3_rightRows.map Grid.ofRows
private theorem box14457_14_gram3_right_eq : splitChild? row14457Orientation.signs box14457_14_gram3_run0 0 0 4 7 (-140842990036820) true = box14457_14_gram3_right := by decide +kernel

private def box14457_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram3_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_14_gram4_run0 : Option (Grid 12) := box14457_14_gram4_run0Rows.map Grid.ofRows
private theorem box14457_14_gram4_run0_eq : (box14457_14_gram3_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_14_gram4_run0 := by decide +kernel

private theorem box14457_14_gram4_run : box14457_14_gram3_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_14_gram4_run0 :=
  box14457_14_gram4_run0_eq

def box14457_14_gram4 : Tree 12 := .close 1 0x7043
private theorem box14457_14_gram4_checked : box14457_14_gram4.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box14457_14_gram4_run (by decide +kernel)

private def box14457_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram3_right.bind (run row14457Orientation.signs 16 0x21303240421042b02130a8b7b3a7a3b4b041b840a9b7b3a7b1a7a3b4b6a4ba74))).map Grid.toRows)
private def box14457_14_gram5_run0 : Option (Grid 12) := box14457_14_gram5_run0Rows.map Grid.ofRows
private theorem box14457_14_gram5_run0_eq : (box14457_14_gram3_right.bind (run row14457Orientation.signs 16 0x21303240421042b02130a8b7b3a7a3b4b041b840a9b7b3a7b1a7a3b4b6a4ba74)) = box14457_14_gram5_run0 := by decide +kernel

private theorem box14457_14_gram5_run : box14457_14_gram3_right.bind (run row14457Orientation.signs 16 0x21303240421042b02130a8b7b3a7a3b4b041b840a9b7b3a7b1a7a3b4b6a4ba74) = box14457_14_gram5_run0 :=
  box14457_14_gram5_run0_eq

private def box14457_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram5_run0 0 0 3 4 (75449052939311) false).map Grid.toRows)
private def box14457_14_gram5_left : Option (Grid 12) := box14457_14_gram5_leftRows.map Grid.ofRows
private theorem box14457_14_gram5_left_eq : splitChild? row14457Orientation.signs box14457_14_gram5_run0 0 0 3 4 (75449052939311) false = box14457_14_gram5_left := by decide +kernel

private def box14457_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram5_run0 0 0 3 4 (75449052939311) true).map Grid.toRows)
private def box14457_14_gram5_right : Option (Grid 12) := box14457_14_gram5_rightRows.map Grid.ofRows
private theorem box14457_14_gram5_right_eq : splitChild? row14457Orientation.signs box14457_14_gram5_run0 0 0 3 4 (75449052939311) true = box14457_14_gram5_right := by decide +kernel

private def box14457_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram5_left.bind (run row14457Orientation.signs 32 0x3120219792b672b632b692a6b285b374978372639743874376a14381a971b940b8408240324072304210b697619742a6a184a874b0748793649381939783974387439143714390438043704376a14381b041a260a230213061b96098a3b476a4a8946194a184a084a87464938193409386439143804360324381843132404210))).map Grid.toRows)
private def box14457_14_gram6_run0 : Option (Grid 12) := box14457_14_gram6_run0Rows.map Grid.ofRows
private theorem box14457_14_gram6_run0_eq : (box14457_14_gram5_left.bind (run row14457Orientation.signs 32 0x3120219792b672b632b692a6b285b374978372639743874376a14381a971b940b8408240324072304210b697619742a6a184a874b0748793649381939783974387439143714390438043704376a14381b041a260a230213061b96098a3b476a4a8946194a184a084a87464938193409386439143804360324381843132404210)) = box14457_14_gram6_run0 := by decide +kernel

private def box14457_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram6_run0.bind (run row14457Orientation.signs 32 0x3120219792b672b632b692a6b285b374978372639743874376a14381a971b940b8408240324072304210b697619742a6a184a874b07487936493819397839743))).map Grid.toRows)
private def box14457_14_gram6_run32 : Option (Grid 12) := box14457_14_gram6_run32Rows.map Grid.ofRows
private theorem box14457_14_gram6_run32_eq : (box14457_14_gram6_run0.bind (run row14457Orientation.signs 32 0x3120219792b672b632b692a6b285b374978372639743874376a14381a971b940b8408240324072304210b697619742a6a184a874b07487936493819397839743)) = box14457_14_gram6_run32 := by decide +kernel

private theorem box14457_14_gram6_run : box14457_14_gram5_left.bind (run row14457Orientation.signs 64 0x3120219792b672b632b692a6b285b374978372639743874376a14381a971b940b8408240324072304210b697619742a6a184a874b0748793649381939783974387439143714390438043704376a14381b041a260a230213061b96098a3b476a4a8946194a184a084a87464938193409386439143804360324381843132404210) = box14457_14_gram6_run32 :=
  run_from_eq row14457Orientation.signs 32 32 0x3120219792b672b632b692a6b285b374978372639743874376a14381a971b940b8408240324072304210b697619742a6a184a874b0748793649381939783974387439143714390438043704376a14381b041a260a230213061b96098a3b476a4a8946194a184a084a87464938193409386439143804360324381843132404210 box14457_14_gram6_run0_eq (box14457_14_gram6_run32_eq)

def box14457_14_gram6 : Tree 12 := .close 64 0x3120219792b672b632b692a6b285b374978372639743874376a14381a971b940b8408240324072304210b697619742a6a184a874b0748793649381939783974387439143714390438043704376a14381b041a260a230213061b96098a3b476a4a8946194a184a084a87464938193409386439143804360324381843132404210
private theorem box14457_14_gram6_checked : box14457_14_gram6.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box14457_14_gram6_run (by decide +kernel)

private def box14457_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram5_right.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_14_gram7_run0 : Option (Grid 12) := box14457_14_gram7_run0Rows.map Grid.ofRows
private theorem box14457_14_gram7_run0_eq : (box14457_14_gram5_right.bind (run row14457Orientation.signs 1 0x7043)) = box14457_14_gram7_run0 := by decide +kernel

private theorem box14457_14_gram7_run : box14457_14_gram5_right.bind (run row14457Orientation.signs 1 0x7043) = box14457_14_gram7_run0 :=
  box14457_14_gram7_run0_eq

def box14457_14_gram7 : Tree 12 := .close 1 0x7043
private theorem box14457_14_gram7_checked : box14457_14_gram7.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box14457_14_gram7_run (by decide +kernel)

def box14457_14_gram5 : Tree 12 := .split 16 0x21303240421042b02130a8b7b3a7a3b4b041b840a9b7b3a7b1a7a3b4b6a4ba74 3 4 (75449052939311) box14457_14_gram6 box14457_14_gram7
private theorem box14457_14_gram5_checked : box14457_14_gram5.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box14457_14_gram5_run box14457_14_gram5_left_eq box14457_14_gram5_right_eq box14457_14_gram6_checked box14457_14_gram7_checked

def box14457_14_gram3 : Tree 12 := .split 1 0x6497 4 7 (-140842990036820) box14457_14_gram4 box14457_14_gram5
private theorem box14457_14_gram3_checked : box14457_14_gram3.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box14457_14_gram3_run box14457_14_gram3_left_eq box14457_14_gram3_right_eq box14457_14_gram4_checked box14457_14_gram5_checked

private def box14457_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram2_right.bind (run row14457Orientation.signs 4 0xa8b7b840ba74b074))).map Grid.toRows)
private def box14457_14_gram8_run0 : Option (Grid 12) := box14457_14_gram8_run0Rows.map Grid.ofRows
private theorem box14457_14_gram8_run0_eq : (box14457_14_gram2_right.bind (run row14457Orientation.signs 4 0xa8b7b840ba74b074)) = box14457_14_gram8_run0 := by decide +kernel

private theorem box14457_14_gram8_run : box14457_14_gram2_right.bind (run row14457Orientation.signs 4 0xa8b7b840ba74b074) = box14457_14_gram8_run0 :=
  box14457_14_gram8_run0_eq

private def box14457_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram8_run0 0 0 4 7 (-116628378923930) false).map Grid.toRows)
private def box14457_14_gram8_left : Option (Grid 12) := box14457_14_gram8_leftRows.map Grid.ofRows
private theorem box14457_14_gram8_left_eq : splitChild? row14457Orientation.signs box14457_14_gram8_run0 0 0 4 7 (-116628378923930) false = box14457_14_gram8_left := by decide +kernel

private def box14457_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram8_run0 0 0 4 7 (-116628378923930) true).map Grid.toRows)
private def box14457_14_gram8_right : Option (Grid 12) := box14457_14_gram8_rightRows.map Grid.ofRows
private theorem box14457_14_gram8_right_eq : splitChild? row14457Orientation.signs box14457_14_gram8_run0 0 0 4 7 (-116628378923930) true = box14457_14_gram8_right := by decide +kernel

private def box14457_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram8_left.bind (run row14457Orientation.signs 11 0x2130324042102130b6a442b0a8b76497a0b4ba74b074))).map Grid.toRows)
private def box14457_14_gram9_run0 : Option (Grid 12) := box14457_14_gram9_run0Rows.map Grid.ofRows
private theorem box14457_14_gram9_run0_eq : (box14457_14_gram8_left.bind (run row14457Orientation.signs 11 0x2130324042102130b6a442b0a8b76497a0b4ba74b074)) = box14457_14_gram9_run0 := by decide +kernel

private theorem box14457_14_gram9_run : box14457_14_gram8_left.bind (run row14457Orientation.signs 11 0x2130324042102130b6a442b0a8b76497a0b4ba74b074) = box14457_14_gram9_run0 :=
  box14457_14_gram9_run0_eq

private def box14457_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram9_run0 0 0 3 4 (75449052939311) false).map Grid.toRows)
private def box14457_14_gram9_left : Option (Grid 12) := box14457_14_gram9_leftRows.map Grid.ofRows
private theorem box14457_14_gram9_left_eq : splitChild? row14457Orientation.signs box14457_14_gram9_run0 0 0 3 4 (75449052939311) false = box14457_14_gram9_left := by decide +kernel

private def box14457_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram9_run0 0 0 3 4 (75449052939311) true).map Grid.toRows)
private def box14457_14_gram9_right : Option (Grid 12) := box14457_14_gram9_rightRows.map Grid.ofRows
private theorem box14457_14_gram9_right_eq : splitChild? row14457Orientation.signs box14457_14_gram9_run0 0 0 3 4 (75449052939311) true = box14457_14_gram9_right := by decide +kernel

private def box14457_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram9_left.bind (run row14457Orientation.signs 32 0xb920b0a792b6b285a0b470b4b062b63282903290b940b840324092b6b285b374b06243819031b9408240421042a6b285b6a492b0a260b8408240a230213042106098a084a874a374b074649381934093864391439043804360324381843132404210))).map Grid.toRows)
private def box14457_14_gram10_run0 : Option (Grid 12) := box14457_14_gram10_run0Rows.map Grid.ofRows
private theorem box14457_14_gram10_run0_eq : (box14457_14_gram9_left.bind (run row14457Orientation.signs 32 0xb920b0a792b6b285a0b470b4b062b63282903290b940b840324092b6b285b374b06243819031b9408240421042a6b285b6a492b0a260b8408240a230213042106098a084a874a374b074649381934093864391439043804360324381843132404210)) = box14457_14_gram10_run0 := by decide +kernel

private def box14457_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram10_run0.bind (run row14457Orientation.signs 17 0xb920b0a792b6b285a0b470b4b062b63282903290b940b840324092b6b285b374b062))).map Grid.toRows)
private def box14457_14_gram10_run32 : Option (Grid 12) := box14457_14_gram10_run32Rows.map Grid.ofRows
private theorem box14457_14_gram10_run32_eq : (box14457_14_gram10_run0.bind (run row14457Orientation.signs 17 0xb920b0a792b6b285a0b470b4b062b63282903290b940b840324092b6b285b374b062)) = box14457_14_gram10_run32 := by decide +kernel

private theorem box14457_14_gram10_run : box14457_14_gram9_left.bind (run row14457Orientation.signs 49 0xb920b0a792b6b285a0b470b4b062b63282903290b940b840324092b6b285b374b06243819031b9408240421042a6b285b6a492b0a260b8408240a230213042106098a084a874a374b074649381934093864391439043804360324381843132404210) = box14457_14_gram10_run32 :=
  run_from_eq row14457Orientation.signs 32 17 0xb920b0a792b6b285a0b470b4b062b63282903290b940b840324092b6b285b374b06243819031b9408240421042a6b285b6a492b0a260b8408240a230213042106098a084a874a374b074649381934093864391439043804360324381843132404210 box14457_14_gram10_run0_eq (box14457_14_gram10_run32_eq)

def box14457_14_gram10 : Tree 12 := .close 49 0xb920b0a792b6b285a0b470b4b062b63282903290b940b840324092b6b285b374b06243819031b9408240421042a6b285b6a492b0a260b8408240a230213042106098a084a874a374b074649381934093864391439043804360324381843132404210
private theorem box14457_14_gram10_checked : box14457_14_gram10.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box14457_14_gram10_run (by decide +kernel)

private def box14457_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram9_right.bind (run row14457Orientation.signs 32 0xb74242b07290429072b9b0a792b64296b285a0b470b4b092b63292b08290b940b840324092b6b285b092423142b08290b940b840213092b6b285b062b940b8408240324092a6b285b062a971423182403240213042a6b28542318490b84082403240a230213042a6a0b4a184a874b0744081423184903240a23021306098b374a37481938643914390438043423132404210))).map Grid.toRows)
private def box14457_14_gram11_run0 : Option (Grid 12) := box14457_14_gram11_run0Rows.map Grid.ofRows
private theorem box14457_14_gram11_run0_eq : (box14457_14_gram9_right.bind (run row14457Orientation.signs 32 0xb74242b07290429072b9b0a792b64296b285a0b470b4b092b63292b08290b940b840324092b6b285b092423142b08290b940b840213092b6b285b062b940b8408240324092a6b285b062a971423182403240213042a6b28542318490b84082403240a230213042a6a0b4a184a874b0744081423184903240a23021306098b374a37481938643914390438043423132404210)) = box14457_14_gram11_run0 := by decide +kernel

private def box14457_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram11_run0.bind (run row14457Orientation.signs 32 0xb74242b07290429072b9b0a792b64296b285a0b470b4b092b63292b08290b940b840324092b6b285b092423142b08290b940b840213092b6b285b062b940b8408240324092a6b285b062a971423182403240))).map Grid.toRows)
private def box14457_14_gram11_run32 : Option (Grid 12) := box14457_14_gram11_run32Rows.map Grid.ofRows
private theorem box14457_14_gram11_run32_eq : (box14457_14_gram11_run0.bind (run row14457Orientation.signs 32 0xb74242b07290429072b9b0a792b64296b285a0b470b4b092b63292b08290b940b840324092b6b285b092423142b08290b940b840213092b6b285b062b940b8408240324092a6b285b062a971423182403240)) = box14457_14_gram11_run32 := by decide +kernel

private def box14457_14_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram11_run32.bind (run row14457Orientation.signs 9 0xb74242b07290429072b9b0a792b64296b285))).map Grid.toRows)
private def box14457_14_gram11_run64 : Option (Grid 12) := box14457_14_gram11_run64Rows.map Grid.ofRows
private theorem box14457_14_gram11_run64_eq : (box14457_14_gram11_run32.bind (run row14457Orientation.signs 9 0xb74242b07290429072b9b0a792b64296b285)) = box14457_14_gram11_run64 := by decide +kernel

private theorem box14457_14_gram11_run : box14457_14_gram9_right.bind (run row14457Orientation.signs 73 0xb74242b07290429072b9b0a792b64296b285a0b470b4b092b63292b08290b940b840324092b6b285b092423142b08290b940b840213092b6b285b062b940b8408240324092a6b285b062a971423182403240213042a6b28542318490b84082403240a230213042a6a0b4a184a874b0744081423184903240a23021306098b374a37481938643914390438043423132404210) = box14457_14_gram11_run64 :=
  run_from_eq row14457Orientation.signs 32 41 0xb74242b07290429072b9b0a792b64296b285a0b470b4b092b63292b08290b940b840324092b6b285b092423142b08290b940b840213092b6b285b062b940b8408240324092a6b285b062a971423182403240213042a6b28542318490b84082403240a230213042a6a0b4a184a874b0744081423184903240a23021306098b374a37481938643914390438043423132404210 box14457_14_gram11_run0_eq (run_from_eq row14457Orientation.signs 32 9 0xb74242b07290429072b9b0a792b64296b285a0b470b4b092b63292b08290b940b840324092b6b285b092423142b08290b940b840213092b6b285b062b940b8408240324092a6b285b062a971423182403240 box14457_14_gram11_run32_eq (box14457_14_gram11_run64_eq))

def box14457_14_gram11 : Tree 12 := .close 73 0xb74242b07290429072b9b0a792b64296b285a0b470b4b092b63292b08290b940b840324092b6b285b092423142b08290b940b840213092b6b285b062b940b8408240324092a6b285b062a971423182403240213042a6b28542318490b84082403240a230213042a6a0b4a184a874b0744081423184903240a23021306098b374a37481938643914390438043423132404210
private theorem box14457_14_gram11_checked : box14457_14_gram11.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box14457_14_gram11_run (by decide +kernel)

def box14457_14_gram9 : Tree 12 := .split 11 0x2130324042102130b6a442b0a8b76497a0b4ba74b074 3 4 (75449052939311) box14457_14_gram10 box14457_14_gram11
private theorem box14457_14_gram9_checked : box14457_14_gram9.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box14457_14_gram9_run box14457_14_gram9_left_eq box14457_14_gram9_right_eq box14457_14_gram10_checked box14457_14_gram11_checked

private def box14457_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram8_right.bind (run row14457Orientation.signs 15 0x2130324042102130a381a1b4b17442b0b1a776a4a184ba74a974a874b074))).map Grid.toRows)
private def box14457_14_gram12_run0 : Option (Grid 12) := box14457_14_gram12_run0Rows.map Grid.ofRows
private theorem box14457_14_gram12_run0_eq : (box14457_14_gram8_right.bind (run row14457Orientation.signs 15 0x2130324042102130a381a1b4b17442b0b1a776a4a184ba74a974a874b074)) = box14457_14_gram12_run0 := by decide +kernel

private theorem box14457_14_gram12_run : box14457_14_gram8_right.bind (run row14457Orientation.signs 15 0x2130324042102130a381a1b4b17442b0b1a776a4a184ba74a974a874b074) = box14457_14_gram12_run0 :=
  box14457_14_gram12_run0_eq

private def box14457_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram12_run0 0 0 3 4 (75449052939311) false).map Grid.toRows)
private def box14457_14_gram12_left : Option (Grid 12) := box14457_14_gram12_leftRows.map Grid.ofRows
private theorem box14457_14_gram12_left_eq : splitChild? row14457Orientation.signs box14457_14_gram12_run0 0 0 3 4 (75449052939311) false = box14457_14_gram12_left := by decide +kernel

private def box14457_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram12_run0 0 0 3 4 (75449052939311) true).map Grid.toRows)
private def box14457_14_gram12_right : Option (Grid 12) := box14457_14_gram12_rightRows.map Grid.ofRows
private theorem box14457_14_gram12_right_eq : splitChild? row14457Orientation.signs box14457_14_gram12_run0 0 0 3 4 (75449052939311) true = box14457_14_gram12_right := by decide +kernel

private def box14457_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram12_left.bind (run row14457Orientation.signs 32 0x704374b27290429092b6b28572634263829032903240421092b692a642a6b285b6a46493904376a14381a260b8408240a230213042106098b9a46194a984a084a874b0746493819340938643914380436032843132404210))).map Grid.toRows)
private def box14457_14_gram13_run0 : Option (Grid 12) := box14457_14_gram13_run0Rows.map Grid.ofRows
private theorem box14457_14_gram13_run0_eq : (box14457_14_gram12_left.bind (run row14457Orientation.signs 32 0x704374b27290429092b6b28572634263829032903240421092b692a642a6b285b6a46493904376a14381a260b8408240a230213042106098b9a46194a984a084a874b0746493819340938643914380436032843132404210)) = box14457_14_gram13_run0 := by decide +kernel

private def box14457_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram13_run0.bind (run row14457Orientation.signs 12 0x704374b27290429092b6b285726342638290329032404210))).map Grid.toRows)
private def box14457_14_gram13_run32 : Option (Grid 12) := box14457_14_gram13_run32Rows.map Grid.ofRows
private theorem box14457_14_gram13_run32_eq : (box14457_14_gram13_run0.bind (run row14457Orientation.signs 12 0x704374b27290429092b6b285726342638290329032404210)) = box14457_14_gram13_run32 := by decide +kernel

private theorem box14457_14_gram13_run : box14457_14_gram12_left.bind (run row14457Orientation.signs 44 0x704374b27290429092b6b28572634263829032903240421092b692a642a6b285b6a46493904376a14381a260b8408240a230213042106098b9a46194a984a084a874b0746493819340938643914380436032843132404210) = box14457_14_gram13_run32 :=
  run_from_eq row14457Orientation.signs 32 12 0x704374b27290429092b6b28572634263829032903240421092b692a642a6b285b6a46493904376a14381a260b8408240a230213042106098b9a46194a984a084a874b0746493819340938643914380436032843132404210 box14457_14_gram13_run0_eq (box14457_14_gram13_run32_eq)

def box14457_14_gram13 : Tree 12 := .close 44 0x704374b27290429092b6b28572634263829032903240421092b692a642a6b285b6a46493904376a14381a260b8408240a230213042106098b9a46194a984a084a874b0746493819340938643914380436032843132404210
private theorem box14457_14_gram13_checked : box14457_14_gram13.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box14457_14_gram13_run (by decide +kernel)

private def box14457_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram12_right.bind (run row14457Orientation.signs 24 0x42313240213042313240423192b042b0849032402130a9b7b0748643904340814231b940649381939143804332404210))).map Grid.toRows)
private def box14457_14_gram14_run0 : Option (Grid 12) := box14457_14_gram14_run0Rows.map Grid.ofRows
private theorem box14457_14_gram14_run0_eq : (box14457_14_gram12_right.bind (run row14457Orientation.signs 24 0x42313240213042313240423192b042b0849032402130a9b7b0748643904340814231b940649381939143804332404210)) = box14457_14_gram14_run0 := by decide +kernel

private theorem box14457_14_gram14_run : box14457_14_gram12_right.bind (run row14457Orientation.signs 24 0x42313240213042313240423192b042b0849032402130a9b7b0748643904340814231b940649381939143804332404210) = box14457_14_gram14_run0 :=
  box14457_14_gram14_run0_eq

private def box14457_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram14_run0 0 0 4 7 (-110574726145707) false).map Grid.toRows)
private def box14457_14_gram14_left : Option (Grid 12) := box14457_14_gram14_leftRows.map Grid.ofRows
private theorem box14457_14_gram14_left_eq : splitChild? row14457Orientation.signs box14457_14_gram14_run0 0 0 4 7 (-110574726145707) false = box14457_14_gram14_left := by decide +kernel

private def box14457_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram14_run0 0 0 4 7 (-110574726145707) true).map Grid.toRows)
private def box14457_14_gram14_right : Option (Grid 12) := box14457_14_gram14_rightRows.map Grid.ofRows
private theorem box14457_14_gram14_right_eq : splitChild? row14457Orientation.signs box14457_14_gram14_run0 0 0 4 7 (-110574726145707) true = box14457_14_gram14_right := by decide +kernel

private def box14457_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram14_left.bind (run row14457Orientation.signs 30 0x4085809354b290b250b2b092b96292b042b0b29092b6b285b8a4b092829092b6a896b285b9a4a9748240a9b7b9a4b8a4b6a4ba74a874b07442313240))).map Grid.toRows)
private def box14457_14_gram15_run0 : Option (Grid 12) := box14457_14_gram15_run0Rows.map Grid.ofRows
private theorem box14457_14_gram15_run0_eq : (box14457_14_gram14_left.bind (run row14457Orientation.signs 30 0x4085809354b290b250b2b092b96292b042b0b29092b6b285b8a4b092829092b6a896b285b9a4a9748240a9b7b9a4b8a4b6a4ba74a874b07442313240)) = box14457_14_gram15_run0 := by decide +kernel

private theorem box14457_14_gram15_run : box14457_14_gram14_left.bind (run row14457Orientation.signs 30 0x4085809354b290b250b2b092b96292b042b0b29092b6b285b8a4b092829092b6a896b285b9a4a9748240a9b7b9a4b8a4b6a4ba74a874b07442313240) = box14457_14_gram15_run0 :=
  box14457_14_gram15_run0_eq

def box14457_14_gram15 : Tree 12 := .close 30 0x4085809354b290b250b2b092b96292b042b0b29092b6b285b8a4b092829092b6a896b285b9a4a9748240a9b7b9a4b8a4b6a4ba74a874b07442313240
private theorem box14457_14_gram15_checked : box14457_14_gram15.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box14457_14_gram15_run (by decide +kernel)

private def box14457_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram14_right.bind (run row14457Orientation.signs 32 0xb9a2a962a27192b0b290729072402140213072baa2b972b992b642a6a296b28570b4b09292b082903240a2b942b992b6b285b8a4423182903240213042b992b6a896b285a1b4b9a4b8a4b6a4ba74a974a874b174b07482403240))).map Grid.toRows)
private def box14457_14_gram16_run0 : Option (Grid 12) := box14457_14_gram16_run0Rows.map Grid.ofRows
private theorem box14457_14_gram16_run0_eq : (box14457_14_gram14_right.bind (run row14457Orientation.signs 32 0xb9a2a962a27192b0b290729072402140213072baa2b972b992b642a6a296b28570b4b09292b082903240a2b942b992b6b285b8a4423182903240213042b992b6a896b285a1b4b9a4b8a4b6a4ba74a974a874b174b07482403240)) = box14457_14_gram16_run0 := by decide +kernel

private def box14457_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram16_run0.bind (run row14457Orientation.signs 13 0xb9a2a962a27192b0b290729072402140213072baa2b972b992b6))).map Grid.toRows)
private def box14457_14_gram16_run32 : Option (Grid 12) := box14457_14_gram16_run32Rows.map Grid.ofRows
private theorem box14457_14_gram16_run32_eq : (box14457_14_gram16_run0.bind (run row14457Orientation.signs 13 0xb9a2a962a27192b0b290729072402140213072baa2b972b992b6)) = box14457_14_gram16_run32 := by decide +kernel

private theorem box14457_14_gram16_run : box14457_14_gram14_right.bind (run row14457Orientation.signs 45 0xb9a2a962a27192b0b290729072402140213072baa2b972b992b642a6a296b28570b4b09292b082903240a2b942b992b6b285b8a4423182903240213042b992b6a896b285a1b4b9a4b8a4b6a4ba74a974a874b174b07482403240) = box14457_14_gram16_run32 :=
  run_from_eq row14457Orientation.signs 32 13 0xb9a2a962a27192b0b290729072402140213072baa2b972b992b642a6a296b28570b4b09292b082903240a2b942b992b6b285b8a4423182903240213042b992b6a896b285a1b4b9a4b8a4b6a4ba74a974a874b174b07482403240 box14457_14_gram16_run0_eq (box14457_14_gram16_run32_eq)

def box14457_14_gram16 : Tree 12 := .close 45 0xb9a2a962a27192b0b290729072402140213072baa2b972b992b642a6a296b28570b4b09292b082903240a2b942b992b6b285b8a4423182903240213042b992b6a896b285a1b4b9a4b8a4b6a4ba74a974a874b174b07482403240
private theorem box14457_14_gram16_checked : box14457_14_gram16.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box14457_14_gram16_run (by decide +kernel)

def box14457_14_gram14 : Tree 12 := .split 24 0x42313240213042313240423192b042b0849032402130a9b7b0748643904340814231b940649381939143804332404210 4 7 (-110574726145707) box14457_14_gram15 box14457_14_gram16
private theorem box14457_14_gram14_checked : box14457_14_gram14.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box14457_14_gram14_run box14457_14_gram14_left_eq box14457_14_gram14_right_eq box14457_14_gram15_checked box14457_14_gram16_checked

def box14457_14_gram12 : Tree 12 := .split 15 0x2130324042102130a381a1b4b17442b0b1a776a4a184ba74a974a874b074 3 4 (75449052939311) box14457_14_gram13 box14457_14_gram14
private theorem box14457_14_gram12_checked : box14457_14_gram12.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box14457_14_gram12_run box14457_14_gram12_left_eq box14457_14_gram12_right_eq box14457_14_gram13_checked box14457_14_gram14_checked

def box14457_14_gram8 : Tree 12 := .split 4 0xa8b7b840ba74b074 4 7 (-116628378923930) box14457_14_gram9 box14457_14_gram12
private theorem box14457_14_gram8_checked : box14457_14_gram8.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box14457_14_gram8_run box14457_14_gram8_left_eq box14457_14_gram8_right_eq box14457_14_gram9_checked box14457_14_gram12_checked

def box14457_14_gram2 : Tree 12 := .split 15 0xb09740818490819391439043804343814081b0413260b197819391438043 4 7 (-128735684480375) box14457_14_gram3 box14457_14_gram8
private theorem box14457_14_gram2_checked : box14457_14_gram2.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box14457_14_gram2_run box14457_14_gram2_left_eq box14457_14_gram2_right_eq box14457_14_gram3_checked box14457_14_gram8_checked

private def box14457_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram1_right.bind (run row14457Orientation.signs 5 0xb097b041b19791434310))).map Grid.toRows)
private def box14457_14_gram17_run0 : Option (Grid 12) := box14457_14_gram17_run0Rows.map Grid.ofRows
private theorem box14457_14_gram17_run0_eq : (box14457_14_gram1_right.bind (run row14457Orientation.signs 5 0xb097b041b19791434310)) = box14457_14_gram17_run0 := by decide +kernel

private theorem box14457_14_gram17_run : box14457_14_gram1_right.bind (run row14457Orientation.signs 5 0xb097b041b19791434310) = box14457_14_gram17_run0 :=
  box14457_14_gram17_run0_eq

private def box14457_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram17_run0 0 0 4 7 (-121351667764146) false).map Grid.toRows)
private def box14457_14_gram17_left : Option (Grid 12) := box14457_14_gram17_leftRows.map Grid.ofRows
private theorem box14457_14_gram17_left_eq : splitChild? row14457Orientation.signs box14457_14_gram17_run0 0 0 4 7 (-121351667764146) false = box14457_14_gram17_left := by decide +kernel

private def box14457_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram17_run0 0 0 4 7 (-121351667764146) true).map Grid.toRows)
private def box14457_14_gram17_right : Option (Grid 12) := box14457_14_gram17_rightRows.map Grid.ofRows
private theorem box14457_14_gram17_right_eq : splitChild? row14457Orientation.signs box14457_14_gram17_run0 0 0 4 7 (-121351667764146) true = box14457_14_gram17_right := by decide +kernel

private def box14457_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram17_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_14_gram18_run0 : Option (Grid 12) := box14457_14_gram18_run0Rows.map Grid.ofRows
private theorem box14457_14_gram18_run0_eq : (box14457_14_gram17_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_14_gram18_run0 := by decide +kernel

private theorem box14457_14_gram18_run : box14457_14_gram17_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_14_gram18_run0 :=
  box14457_14_gram18_run0_eq

def box14457_14_gram18 : Tree 12 := .close 1 0x7043
private theorem box14457_14_gram18_checked : box14457_14_gram18.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box14457_14_gram18_run (by decide +kernel)

private def box14457_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram17_right.bind (run row14457Orientation.signs 2 0xba743260))).map Grid.toRows)
private def box14457_14_gram19_run0 : Option (Grid 12) := box14457_14_gram19_run0Rows.map Grid.ofRows
private theorem box14457_14_gram19_run0_eq : (box14457_14_gram17_right.bind (run row14457Orientation.signs 2 0xba743260)) = box14457_14_gram19_run0 := by decide +kernel

private theorem box14457_14_gram19_run : box14457_14_gram17_right.bind (run row14457Orientation.signs 2 0xba743260) = box14457_14_gram19_run0 :=
  box14457_14_gram19_run0_eq

private def box14457_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram19_run0 0 0 3 4 (99968761318181) false).map Grid.toRows)
private def box14457_14_gram19_left : Option (Grid 12) := box14457_14_gram19_leftRows.map Grid.ofRows
private theorem box14457_14_gram19_left_eq : splitChild? row14457Orientation.signs box14457_14_gram19_run0 0 0 3 4 (99968761318181) false = box14457_14_gram19_left := by decide +kernel

private def box14457_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram19_run0 0 0 3 4 (99968761318181) true).map Grid.toRows)
private def box14457_14_gram19_right : Option (Grid 12) := box14457_14_gram19_rightRows.map Grid.ofRows
private theorem box14457_14_gram19_right_eq : splitChild? row14457Orientation.signs box14457_14_gram19_run0 0 0 3 4 (99968761318181) true = box14457_14_gram19_right := by decide +kernel

private def box14457_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram19_left.bind (run row14457Orientation.signs 26 0x423121303240423132402130423142b03240a8b7b074a843b0439043408142b0b8404210b074849381939143b043804340312130))).map Grid.toRows)
private def box14457_14_gram20_run0 : Option (Grid 12) := box14457_14_gram20_run0Rows.map Grid.ofRows
private theorem box14457_14_gram20_run0_eq : (box14457_14_gram19_left.bind (run row14457Orientation.signs 26 0x423121303240423132402130423142b03240a8b7b074a843b0439043408142b0b8404210b074849381939143b043804340312130)) = box14457_14_gram20_run0 := by decide +kernel

private theorem box14457_14_gram20_run : box14457_14_gram19_left.bind (run row14457Orientation.signs 26 0x423121303240423132402130423142b03240a8b7b074a843b0439043408142b0b8404210b074849381939143b043804340312130) = box14457_14_gram20_run0 :=
  box14457_14_gram20_run0_eq

private def box14457_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram20_run0 0 0 4 7 (-112936370565815) false).map Grid.toRows)
private def box14457_14_gram20_left : Option (Grid 12) := box14457_14_gram20_leftRows.map Grid.ofRows
private theorem box14457_14_gram20_left_eq : splitChild? row14457Orientation.signs box14457_14_gram20_run0 0 0 4 7 (-112936370565815) false = box14457_14_gram20_left := by decide +kernel

private def box14457_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_14_gram20_run0 0 0 4 7 (-112936370565815) true).map Grid.toRows)
private def box14457_14_gram20_right : Option (Grid 12) := box14457_14_gram20_rightRows.map Grid.ofRows
private theorem box14457_14_gram20_right_eq : splitChild? row14457Orientation.signs box14457_14_gram20_run0 0 0 4 7 (-112936370565815) true = box14457_14_gram20_right := by decide +kernel

private def box14457_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram20_left.bind (run row14457Orientation.signs 19 0x429092a642a6a974a263a9714231a2302130a0b4a184ba74a874a374b0749783974387433240))).map Grid.toRows)
private def box14457_14_gram21_run0 : Option (Grid 12) := box14457_14_gram21_run0Rows.map Grid.ofRows
private theorem box14457_14_gram21_run0_eq : (box14457_14_gram20_left.bind (run row14457Orientation.signs 19 0x429092a642a6a974a263a9714231a2302130a0b4a184ba74a874a374b0749783974387433240)) = box14457_14_gram21_run0 := by decide +kernel

private theorem box14457_14_gram21_run : box14457_14_gram20_left.bind (run row14457Orientation.signs 19 0x429092a642a6a974a263a9714231a2302130a0b4a184ba74a874a374b0749783974387433240) = box14457_14_gram21_run0 :=
  box14457_14_gram21_run0_eq

def box14457_14_gram21 : Tree 12 := .close 19 0x429092a642a6a974a263a9714231a2302130a0b4a184ba74a874a374b0749783974387433240
private theorem box14457_14_gram21_checked : box14457_14_gram21.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box14457_14_gram21_run (by decide +kernel)

private def box14457_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram20_right.bind (run row14457Orientation.signs 32 0x92809240824092a682b5a294429392b0b290324092a642a6a296b285b9a4a974423192b0b940b84082403240a2302130a9b7b285a0b4b8a4ba74b974a874a374b074423182403240))).map Grid.toRows)
private def box14457_14_gram22_run0 : Option (Grid 12) := box14457_14_gram22_run0Rows.map Grid.ofRows
private theorem box14457_14_gram22_run0_eq : (box14457_14_gram20_right.bind (run row14457Orientation.signs 32 0x92809240824092a682b5a294429392b0b290324092a642a6a296b285b9a4a974423192b0b940b84082403240a2302130a9b7b285a0b4b8a4ba74b974a874a374b074423182403240)) = box14457_14_gram22_run0 := by decide +kernel

private def box14457_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram22_run0.bind (run row14457Orientation.signs 4 0x92809240824092a6))).map Grid.toRows)
private def box14457_14_gram22_run32 : Option (Grid 12) := box14457_14_gram22_run32Rows.map Grid.ofRows
private theorem box14457_14_gram22_run32_eq : (box14457_14_gram22_run0.bind (run row14457Orientation.signs 4 0x92809240824092a6)) = box14457_14_gram22_run32 := by decide +kernel

private theorem box14457_14_gram22_run : box14457_14_gram20_right.bind (run row14457Orientation.signs 36 0x92809240824092a682b5a294429392b0b290324092a642a6a296b285b9a4a974423192b0b940b84082403240a2302130a9b7b285a0b4b8a4ba74b974a874a374b074423182403240) = box14457_14_gram22_run32 :=
  run_from_eq row14457Orientation.signs 32 4 0x92809240824092a682b5a294429392b0b290324092a642a6a296b285b9a4a974423192b0b940b84082403240a2302130a9b7b285a0b4b8a4ba74b974a874a374b074423182403240 box14457_14_gram22_run0_eq (box14457_14_gram22_run32_eq)

def box14457_14_gram22 : Tree 12 := .close 36 0x92809240824092a682b5a294429392b0b290324092a642a6a296b285b9a4a974423192b0b940b84082403240a2302130a9b7b285a0b4b8a4ba74b974a874a374b074423182403240
private theorem box14457_14_gram22_checked : box14457_14_gram22.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box14457_14_gram22_run (by decide +kernel)

def box14457_14_gram20 : Tree 12 := .split 26 0x423121303240423132402130423142b03240a8b7b074a843b0439043408142b0b8404210b074849381939143b043804340312130 4 7 (-112936370565815) box14457_14_gram21 box14457_14_gram22
private theorem box14457_14_gram20_checked : box14457_14_gram20.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box14457_14_gram20_run box14457_14_gram20_left_eq box14457_14_gram20_right_eq box14457_14_gram21_checked box14457_14_gram22_checked

private def box14457_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_14_gram19_right.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_14_gram23_run0 : Option (Grid 12) := box14457_14_gram23_run0Rows.map Grid.ofRows
private theorem box14457_14_gram23_run0_eq : (box14457_14_gram19_right.bind (run row14457Orientation.signs 1 0x7043)) = box14457_14_gram23_run0 := by decide +kernel

private theorem box14457_14_gram23_run : box14457_14_gram19_right.bind (run row14457Orientation.signs 1 0x7043) = box14457_14_gram23_run0 :=
  box14457_14_gram23_run0_eq

def box14457_14_gram23 : Tree 12 := .close 1 0x7043
private theorem box14457_14_gram23_checked : box14457_14_gram23.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box14457_14_gram23_run (by decide +kernel)

def box14457_14_gram19 : Tree 12 := .split 2 0xba743260 3 4 (99968761318181) box14457_14_gram20 box14457_14_gram23
private theorem box14457_14_gram19_checked : box14457_14_gram19.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box14457_14_gram19_run box14457_14_gram19_left_eq box14457_14_gram19_right_eq box14457_14_gram20_checked box14457_14_gram23_checked

def box14457_14_gram17 : Tree 12 := .split 5 0xb097b041b19791434310 4 7 (-121351667764146) box14457_14_gram18 box14457_14_gram19
private theorem box14457_14_gram17_checked : box14457_14_gram17.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box14457_14_gram17_run box14457_14_gram17_left_eq box14457_14_gram17_right_eq box14457_14_gram18_checked box14457_14_gram19_checked

def box14457_14_gram1 : Tree 12 := .split 9 0x408184908043431040818490649740818490 3 4 (87419147499987) box14457_14_gram2 box14457_14_gram17
theorem box14457_14_gram1_checked : box14457_14_gram1.checkToFrom row14457Orientation.signs (fun _ => false) box14457_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box14457_14_gram1_run box14457_14_gram1_left_eq box14457_14_gram1_right_eq box14457_14_gram2_checked box14457_14_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
