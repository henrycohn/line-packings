module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box07.Bounds

/-! # Gram checks for row 12184 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_7_gram42_run : box12184_7_gram26_right.bind (run row12184Orientation.signs 0 0x0) = box12184_7_gram26_right :=
  run_from_zero row12184Orientation.signs 0 box12184_7_gram26_right

private def box12184_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram26_right 0 0 0 7 (161441581636485) false).map Grid.toRows)
private def box12184_7_gram42_left : Option (Grid 12) := box12184_7_gram42_leftRows.map Grid.ofRows
private theorem box12184_7_gram42_left_eq : splitChild? row12184Orientation.signs box12184_7_gram26_right 0 0 0 7 (161441581636485) false = box12184_7_gram42_left := by decide +kernel

private def box12184_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram26_right 0 0 0 7 (161441581636485) true).map Grid.toRows)
private def box12184_7_gram42_right : Option (Grid 12) := box12184_7_gram42_rightRows.map Grid.ofRows
private theorem box12184_7_gram42_right_eq : splitChild? row12184Orientation.signs box12184_7_gram26_right 0 0 0 7 (161441581636485) true = box12184_7_gram42_right := by decide +kernel

private theorem box12184_7_gram43_run : box12184_7_gram42_left.bind (run row12184Orientation.signs 0 0x0) = box12184_7_gram42_left :=
  run_from_zero row12184Orientation.signs 0 box12184_7_gram42_left

private def box12184_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram42_left 0 0 0 5 (183543774278826) false).map Grid.toRows)
private def box12184_7_gram43_left : Option (Grid 12) := box12184_7_gram43_leftRows.map Grid.ofRows
private theorem box12184_7_gram43_left_eq : splitChild? row12184Orientation.signs box12184_7_gram42_left 0 0 0 5 (183543774278826) false = box12184_7_gram43_left := by decide +kernel

private def box12184_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram42_left 0 0 0 5 (183543774278826) true).map Grid.toRows)
private def box12184_7_gram43_right : Option (Grid 12) := box12184_7_gram43_rightRows.map Grid.ofRows
private theorem box12184_7_gram43_right_eq : splitChild? row12184Orientation.signs box12184_7_gram42_left 0 0 0 5 (183543774278826) true = box12184_7_gram43_right := by decide +kernel

private def box12184_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram43_left.bind (run row12184Orientation.signs 1 0xa052))).map Grid.toRows)
private def box12184_7_gram44_run0 : Option (Grid 12) := box12184_7_gram44_run0Rows.map Grid.ofRows
private theorem box12184_7_gram44_run0_eq : (box12184_7_gram43_left.bind (run row12184Orientation.signs 1 0xa052)) = box12184_7_gram44_run0 := by decide +kernel

private theorem box12184_7_gram44_run : box12184_7_gram43_left.bind (run row12184Orientation.signs 1 0xa052) = box12184_7_gram44_run0 :=
  box12184_7_gram44_run0_eq

private def box12184_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram44_run0 0 0 0 7 (138790687257739) false).map Grid.toRows)
private def box12184_7_gram44_left : Option (Grid 12) := box12184_7_gram44_leftRows.map Grid.ofRows
private theorem box12184_7_gram44_left_eq : splitChild? row12184Orientation.signs box12184_7_gram44_run0 0 0 0 7 (138790687257739) false = box12184_7_gram44_left := by decide +kernel

private def box12184_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram44_run0 0 0 0 7 (138790687257739) true).map Grid.toRows)
private def box12184_7_gram44_right : Option (Grid 12) := box12184_7_gram44_rightRows.map Grid.ofRows
private theorem box12184_7_gram44_right_eq : splitChild? row12184Orientation.signs box12184_7_gram44_run0 0 0 0 7 (138790687257739) true = box12184_7_gram44_right := by decide +kernel

private def box12184_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram44_left.bind (run row12184Orientation.signs 4 0x5120b0a5a0757130))).map Grid.toRows)
private def box12184_7_gram45_run0 : Option (Grid 12) := box12184_7_gram45_run0Rows.map Grid.ofRows
private theorem box12184_7_gram45_run0_eq : (box12184_7_gram44_left.bind (run row12184Orientation.signs 4 0x5120b0a5a0757130)) = box12184_7_gram45_run0 := by decide +kernel

private theorem box12184_7_gram45_run : box12184_7_gram44_left.bind (run row12184Orientation.signs 4 0x5120b0a5a0757130) = box12184_7_gram45_run0 :=
  box12184_7_gram45_run0_eq

private def box12184_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram45_run0 0 0 0 5 (171943976221251) false).map Grid.toRows)
private def box12184_7_gram45_left : Option (Grid 12) := box12184_7_gram45_leftRows.map Grid.ofRows
private theorem box12184_7_gram45_left_eq : splitChild? row12184Orientation.signs box12184_7_gram45_run0 0 0 0 5 (171943976221251) false = box12184_7_gram45_left := by decide +kernel

private def box12184_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram45_run0 0 0 0 5 (171943976221251) true).map Grid.toRows)
private def box12184_7_gram45_right : Option (Grid 12) := box12184_7_gram45_rightRows.map Grid.ofRows
private theorem box12184_7_gram45_right_eq : splitChild? row12184Orientation.signs box12184_7_gram45_run0 0 0 0 5 (171943976221251) true = box12184_7_gram45_right := by decide +kernel

private def box12184_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram45_left.bind (run row12184Orientation.signs 32 0x64988496869486b084b064b080736052653240b140a187b06375b183a1838173b0738073653287b032a06370a25053b7b3a7b3a5a375b075a07560525370327072505310))).map Grid.toRows)
private def box12184_7_gram46_run0 : Option (Grid 12) := box12184_7_gram46_run0Rows.map Grid.ofRows
private theorem box12184_7_gram46_run0_eq : (box12184_7_gram45_left.bind (run row12184Orientation.signs 32 0x64988496869486b084b064b080736052653240b140a187b06375b183a1838173b0738073653287b032a06370a25053b7b3a7b3a5a375b075a07560525370327072505310)) = box12184_7_gram46_run0 := by decide +kernel

private def box12184_7_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram46_run0.bind (run row12184Orientation.signs 2 0x64988496))).map Grid.toRows)
private def box12184_7_gram46_run32 : Option (Grid 12) := box12184_7_gram46_run32Rows.map Grid.ofRows
private theorem box12184_7_gram46_run32_eq : (box12184_7_gram46_run0.bind (run row12184Orientation.signs 2 0x64988496)) = box12184_7_gram46_run32 := by decide +kernel

private theorem box12184_7_gram46_run : box12184_7_gram45_left.bind (run row12184Orientation.signs 34 0x64988496869486b084b064b080736052653240b140a187b06375b183a1838173b0738073653287b032a06370a25053b7b3a7b3a5a375b075a07560525370327072505310) = box12184_7_gram46_run32 :=
  run_from_eq row12184Orientation.signs 32 2 0x64988496869486b084b064b080736052653240b140a187b06375b183a1838173b0738073653287b032a06370a25053b7b3a7b3a5a375b075a07560525370327072505310 box12184_7_gram46_run0_eq (box12184_7_gram46_run32_eq)

def box12184_7_gram46 : Tree 12 := .close 34 0x64988496869486b084b064b080736052653240b140a187b06375b183a1838173b0738073653287b032a06370a25053b7b3a7b3a5a375b075a07560525370327072505310
private theorem box12184_7_gram46_checked : box12184_7_gram46.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram45_left = true :=
  Tree.checkToFrom_close_eq box12184_7_gram46_run (by decide +kernel)

private def box12184_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram45_right.bind (run row12184Orientation.signs 32 0xb640649840b6849660b48694605286b084b064b06520649840b6849660b46052653240b186b084b064b0637086b940b6b986637560b4b18380736052653240b1b375b175b1838173b07387b086b032a0b370637053b7b3a5b075a07560756052537032705170a250725051205310))).map Grid.toRows)
private def box12184_7_gram47_run0 : Option (Grid 12) := box12184_7_gram47_run0Rows.map Grid.ofRows
private theorem box12184_7_gram47_run0_eq : (box12184_7_gram45_right.bind (run row12184Orientation.signs 32 0xb640649840b6849660b48694605286b084b064b06520649840b6849660b46052653240b186b084b064b0637086b940b6b986637560b4b18380736052653240b1b375b175b1838173b07387b086b032a0b370637053b7b3a5b075a07560756052537032705170a250725051205310)) = box12184_7_gram47_run0 := by decide +kernel

private def box12184_7_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram47_run0.bind (run row12184Orientation.signs 23 0xb640649840b6849660b48694605286b084b064b06520649840b6849660b46052653240b186b084b064b0637086b9))).map Grid.toRows)
private def box12184_7_gram47_run32 : Option (Grid 12) := box12184_7_gram47_run32Rows.map Grid.ofRows
private theorem box12184_7_gram47_run32_eq : (box12184_7_gram47_run0.bind (run row12184Orientation.signs 23 0xb640649840b6849660b48694605286b084b064b06520649840b6849660b46052653240b186b084b064b0637086b9)) = box12184_7_gram47_run32 := by decide +kernel

private theorem box12184_7_gram47_run : box12184_7_gram45_right.bind (run row12184Orientation.signs 55 0xb640649840b6849660b48694605286b084b064b06520649840b6849660b46052653240b186b084b064b0637086b940b6b986637560b4b18380736052653240b1b375b175b1838173b07387b086b032a0b370637053b7b3a5b075a07560756052537032705170a250725051205310) = box12184_7_gram47_run32 :=
  run_from_eq row12184Orientation.signs 32 23 0xb640649840b6849660b48694605286b084b064b06520649840b6849660b46052653240b186b084b064b0637086b940b6b986637560b4b18380736052653240b1b375b175b1838173b07387b086b032a0b370637053b7b3a5b075a07560756052537032705170a250725051205310 box12184_7_gram47_run0_eq (box12184_7_gram47_run32_eq)

def box12184_7_gram47 : Tree 12 := .close 55 0xb640649840b6849660b48694605286b084b064b06520649840b6849660b46052653240b186b084b064b0637086b940b6b986637560b4b18380736052653240b1b375b175b1838173b07387b086b032a0b370637053b7b3a5b075a07560756052537032705170a250725051205310
private theorem box12184_7_gram47_checked : box12184_7_gram47.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram45_right = true :=
  Tree.checkToFrom_close_eq box12184_7_gram47_run (by decide +kernel)

def box12184_7_gram45 : Tree 12 := .split 4 0x5120b0a5a0757130 0 5 (171943976221251) box12184_7_gram46 box12184_7_gram47
private theorem box12184_7_gram45_checked : box12184_7_gram45.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box12184_7_gram45_run box12184_7_gram45_left_eq box12184_7_gram45_right_eq box12184_7_gram46_checked box12184_7_gram47_checked

private def box12184_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram44_right.bind (run row12184Orientation.signs 14 0x63706375a0526052653232a06370a2505310a0756075605251707130))).map Grid.toRows)
private def box12184_7_gram48_run0 : Option (Grid 12) := box12184_7_gram48_run0Rows.map Grid.ofRows
private theorem box12184_7_gram48_run0_eq : (box12184_7_gram44_right.bind (run row12184Orientation.signs 14 0x63706375a0526052653232a06370a2505310a0756075605251707130)) = box12184_7_gram48_run0 := by decide +kernel

private theorem box12184_7_gram48_run : box12184_7_gram44_right.bind (run row12184Orientation.signs 14 0x63706375a0526052653232a06370a2505310a0756075605251707130) = box12184_7_gram48_run0 :=
  box12184_7_gram48_run0_eq

private def box12184_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram48_run0 0 0 0 5 (171943976221251) false).map Grid.toRows)
private def box12184_7_gram48_left : Option (Grid 12) := box12184_7_gram48_leftRows.map Grid.ofRows
private theorem box12184_7_gram48_left_eq : splitChild? row12184Orientation.signs box12184_7_gram48_run0 0 0 0 5 (171943976221251) false = box12184_7_gram48_left := by decide +kernel

private def box12184_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram48_run0 0 0 0 5 (171943976221251) true).map Grid.toRows)
private def box12184_7_gram48_right : Option (Grid 12) := box12184_7_gram48_rightRows.map Grid.ofRows
private theorem box12184_7_gram48_right_eq : splitChild? row12184Orientation.signs box12184_7_gram48_run0 0 0 0 5 (171943976221251) true = box12184_7_gram48_right := by decide +kernel

private def box12184_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram48_left.bind (run row12184Orientation.signs 32 0xa64164b061b0b460b6406498b6a78496a67561b460b46052653264b140b186b084b061b086b96498b6a740b68496b986a675637561b461a4b183a18381736052653240b1a8b087b086b084b064b032a0b17086b9b6a740b6b986a675b3756375b07587b3b173b073a253a0526052653240a186b032a0a130a3b753b7b6a7b0a5a675b3756375a075b365b073a653a253b3a2a0526052653232a053705360a250))).map Grid.toRows)
private def box12184_7_gram49_run0 : Option (Grid 12) := box12184_7_gram49_run0Rows.map Grid.ofRows
private theorem box12184_7_gram49_run0_eq : (box12184_7_gram48_left.bind (run row12184Orientation.signs 32 0xa64164b061b0b460b6406498b6a78496a67561b460b46052653264b140b186b084b061b086b96498b6a740b68496b986a675637561b461a4b183a18381736052653240b1a8b087b086b084b064b032a0b17086b9b6a740b6b986a675b3756375b07587b3b173b073a253a0526052653240a186b032a0a130a3b753b7b6a7b0a5a675b3756375a075b365b073a653a253b3a2a0526052653232a053705360a250)) = box12184_7_gram49_run0 := by decide +kernel

private def box12184_7_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram49_run0.bind (run row12184Orientation.signs 32 0xa64164b061b0b460b6406498b6a78496a67561b460b46052653264b140b186b084b061b086b96498b6a740b68496b986a675637561b461a4b183a18381736052653240b1a8b087b086b084b064b032a0b17086b9b6a740b6b986a675b3756375))).map Grid.toRows)
private def box12184_7_gram49_run32 : Option (Grid 12) := box12184_7_gram49_run32Rows.map Grid.ofRows
private theorem box12184_7_gram49_run32_eq : (box12184_7_gram49_run0.bind (run row12184Orientation.signs 32 0xa64164b061b0b460b6406498b6a78496a67561b460b46052653264b140b186b084b061b086b96498b6a740b68496b986a675637561b461a4b183a18381736052653240b1a8b087b086b084b064b032a0b17086b9b6a740b6b986a675b3756375)) = box12184_7_gram49_run32 := by decide +kernel

private def box12184_7_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram49_run32.bind (run row12184Orientation.signs 16 0xa64164b061b0b460b6406498b6a78496a67561b460b46052653264b140b186b0))).map Grid.toRows)
private def box12184_7_gram49_run64 : Option (Grid 12) := box12184_7_gram49_run64Rows.map Grid.ofRows
private theorem box12184_7_gram49_run64_eq : (box12184_7_gram49_run32.bind (run row12184Orientation.signs 16 0xa64164b061b0b460b6406498b6a78496a67561b460b46052653264b140b186b0)) = box12184_7_gram49_run64 := by decide +kernel

private theorem box12184_7_gram49_run : box12184_7_gram48_left.bind (run row12184Orientation.signs 80 0xa64164b061b0b460b6406498b6a78496a67561b460b46052653264b140b186b084b061b086b96498b6a740b68496b986a675637561b461a4b183a18381736052653240b1a8b087b086b084b064b032a0b17086b9b6a740b6b986a675b3756375b07587b3b173b073a253a0526052653240a186b032a0a130a3b753b7b6a7b0a5a675b3756375a075b365b073a653a253b3a2a0526052653232a053705360a250) = box12184_7_gram49_run64 :=
  run_from_eq row12184Orientation.signs 32 48 0xa64164b061b0b460b6406498b6a78496a67561b460b46052653264b140b186b084b061b086b96498b6a740b68496b986a675637561b461a4b183a18381736052653240b1a8b087b086b084b064b032a0b17086b9b6a740b6b986a675b3756375b07587b3b173b073a253a0526052653240a186b032a0a130a3b753b7b6a7b0a5a675b3756375a075b365b073a653a253b3a2a0526052653232a053705360a250 box12184_7_gram49_run0_eq (run_from_eq row12184Orientation.signs 32 16 0xa64164b061b0b460b6406498b6a78496a67561b460b46052653264b140b186b084b061b086b96498b6a740b68496b986a675637561b461a4b183a18381736052653240b1a8b087b086b084b064b032a0b17086b9b6a740b6b986a675b3756375 box12184_7_gram49_run32_eq (box12184_7_gram49_run64_eq))

def box12184_7_gram49 : Tree 12 := .close 80 0xa64164b061b0b460b6406498b6a78496a67561b460b46052653264b140b186b084b061b086b96498b6a740b68496b986a675637561b461a4b183a18381736052653240b1a8b087b086b084b064b032a0b17086b9b6a740b6b986a675b3756375b07587b3b173b073a253a0526052653240a186b032a0a130a3b753b7b6a7b0a5a675b3756375a075b365b073a653a253b3a2a0526052653232a053705360a250
private theorem box12184_7_gram49_checked : box12184_7_gram49.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram48_left = true :=
  Tree.checkToFrom_close_eq box12184_7_gram49_run (by decide +kernel)

private def box12184_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram48_right.bind (run row12184Orientation.signs 32 0x304143a040b6a0526498b6a78496a6756532403186b064b084a053a0431086b96498a3b7b6a740b68496a675b375605265324031a8b086b064b084a053a032a0b980a250431086b9b6a740b6b986b0a5a6759062a0526052653240a190414031a8b086b064b032a063705360a250a1304310a3b753b7b6a792b640b6b0a5b675a675b375a0526052653240a1a6b0b3a0b2a032a06370b3605360a250a130b0a56375b075a0756075a05260526532))).map Grid.toRows)
private def box12184_7_gram50_run0 : Option (Grid 12) := box12184_7_gram50_run0Rows.map Grid.ofRows
private theorem box12184_7_gram50_run0_eq : (box12184_7_gram48_right.bind (run row12184Orientation.signs 32 0x304143a040b6a0526498b6a78496a6756532403186b064b084a053a0431086b96498a3b7b6a740b68496a675b375605265324031a8b086b064b084a053a032a0b980a250431086b9b6a740b6b986b0a5a6759062a0526052653240a190414031a8b086b064b032a063705360a250a1304310a3b753b7b6a792b640b6b0a5b675a675b375a0526052653240a1a6b0b3a0b2a032a06370b3605360a250a130b0a56375b075a0756075a05260526532)) = box12184_7_gram50_run0 := by decide +kernel

private def box12184_7_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram50_run0.bind (run row12184Orientation.signs 32 0x304143a040b6a0526498b6a78496a6756532403186b064b084a053a0431086b96498a3b7b6a740b68496a675b375605265324031a8b086b064b084a053a032a0b980a250431086b9b6a740b6b986b0a5a6759062a0526052653240a190414031a8b086b064b032a063705360a250))).map Grid.toRows)
private def box12184_7_gram50_run32 : Option (Grid 12) := box12184_7_gram50_run32Rows.map Grid.ofRows
private theorem box12184_7_gram50_run32_eq : (box12184_7_gram50_run0.bind (run row12184Orientation.signs 32 0x304143a040b6a0526498b6a78496a6756532403186b064b084a053a0431086b96498a3b7b6a740b68496a675b375605265324031a8b086b064b084a053a032a0b980a250431086b9b6a740b6b986b0a5a6759062a0526052653240a190414031a8b086b064b032a063705360a250)) = box12184_7_gram50_run32 := by decide +kernel

private def box12184_7_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram50_run32.bind (run row12184Orientation.signs 23 0x304143a040b6a0526498b6a78496a6756532403186b064b084a053a0431086b96498a3b7b6a740b68496a675b375))).map Grid.toRows)
private def box12184_7_gram50_run64 : Option (Grid 12) := box12184_7_gram50_run64Rows.map Grid.ofRows
private theorem box12184_7_gram50_run64_eq : (box12184_7_gram50_run32.bind (run row12184Orientation.signs 23 0x304143a040b6a0526498b6a78496a6756532403186b064b084a053a0431086b96498a3b7b6a740b68496a675b375)) = box12184_7_gram50_run64 := by decide +kernel

private theorem box12184_7_gram50_run : box12184_7_gram48_right.bind (run row12184Orientation.signs 87 0x304143a040b6a0526498b6a78496a6756532403186b064b084a053a0431086b96498a3b7b6a740b68496a675b375605265324031a8b086b064b084a053a032a0b980a250431086b9b6a740b6b986b0a5a6759062a0526052653240a190414031a8b086b064b032a063705360a250a1304310a3b753b7b6a792b640b6b0a5b675a675b375a0526052653240a1a6b0b3a0b2a032a06370b3605360a250a130b0a56375b075a0756075a05260526532) = box12184_7_gram50_run64 :=
  run_from_eq row12184Orientation.signs 32 55 0x304143a040b6a0526498b6a78496a6756532403186b064b084a053a0431086b96498a3b7b6a740b68496a675b375605265324031a8b086b064b084a053a032a0b980a250431086b9b6a740b6b986b0a5a6759062a0526052653240a190414031a8b086b064b032a063705360a250a1304310a3b753b7b6a792b640b6b0a5b675a675b375a0526052653240a1a6b0b3a0b2a032a06370b3605360a250a130b0a56375b075a0756075a05260526532 box12184_7_gram50_run0_eq (run_from_eq row12184Orientation.signs 32 23 0x304143a040b6a0526498b6a78496a6756532403186b064b084a053a0431086b96498a3b7b6a740b68496a675b375605265324031a8b086b064b084a053a032a0b980a250431086b9b6a740b6b986b0a5a6759062a0526052653240a190414031a8b086b064b032a063705360a250 box12184_7_gram50_run32_eq (box12184_7_gram50_run64_eq))

def box12184_7_gram50 : Tree 12 := .close 87 0x304143a040b6a0526498b6a78496a6756532403186b064b084a053a0431086b96498a3b7b6a740b68496a675b375605265324031a8b086b064b084a053a032a0b980a250431086b9b6a740b6b986b0a5a6759062a0526052653240a190414031a8b086b064b032a063705360a250a1304310a3b753b7b6a792b640b6b0a5b675a675b375a0526052653240a1a6b0b3a0b2a032a06370b3605360a250a130b0a56375b075a0756075a05260526532
private theorem box12184_7_gram50_checked : box12184_7_gram50.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box12184_7_gram50_run (by decide +kernel)

def box12184_7_gram48 : Tree 12 := .split 14 0x63706375a0526052653232a06370a2505310a0756075605251707130 0 5 (171943976221251) box12184_7_gram49 box12184_7_gram50
private theorem box12184_7_gram48_checked : box12184_7_gram48.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box12184_7_gram48_run box12184_7_gram48_left_eq box12184_7_gram48_right_eq box12184_7_gram49_checked box12184_7_gram50_checked

def box12184_7_gram44 : Tree 12 := .split 1 0xa052 0 7 (138790687257739) box12184_7_gram45 box12184_7_gram48
private theorem box12184_7_gram44_checked : box12184_7_gram44.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box12184_7_gram44_run box12184_7_gram44_left_eq box12184_7_gram44_right_eq box12184_7_gram45_checked box12184_7_gram48_checked

private def box12184_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram43_right.bind (run row12184Orientation.signs 12 0xa0526052a25061306520a0526370a250a0756075a0526052))).map Grid.toRows)
private def box12184_7_gram51_run0 : Option (Grid 12) := box12184_7_gram51_run0Rows.map Grid.ofRows
private theorem box12184_7_gram51_run0_eq : (box12184_7_gram43_right.bind (run row12184Orientation.signs 12 0xa0526052a25061306520a0526370a250a0756075a0526052)) = box12184_7_gram51_run0 := by decide +kernel

private theorem box12184_7_gram51_run : box12184_7_gram43_right.bind (run row12184Orientation.signs 12 0xa0526052a25061306520a0526370a250a0756075a0526052) = box12184_7_gram51_run0 :=
  box12184_7_gram51_run0_eq

private def box12184_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram51_run0 0 0 0 7 (138790687257739) false).map Grid.toRows)
private def box12184_7_gram51_left : Option (Grid 12) := box12184_7_gram51_leftRows.map Grid.ofRows
private theorem box12184_7_gram51_left_eq : splitChild? row12184Orientation.signs box12184_7_gram51_run0 0 0 0 7 (138790687257739) false = box12184_7_gram51_left := by decide +kernel

private def box12184_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram51_run0 0 0 0 7 (138790687257739) true).map Grid.toRows)
private def box12184_7_gram51_right : Option (Grid 12) := box12184_7_gram51_rightRows.map Grid.ofRows
private theorem box12184_7_gram51_right_eq : splitChild? row12184Orientation.signs box12184_7_gram51_run0 0 0 0 7 (138790687257739) true = box12184_7_gram51_right := by decide +kernel

private def box12184_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram51_left.bind (run row12184Orientation.signs 7 0x64b04031b0a5a0524371a2507130))).map Grid.toRows)
private def box12184_7_gram52_run0 : Option (Grid 12) := box12184_7_gram52_run0Rows.map Grid.ofRows
private theorem box12184_7_gram52_run0_eq : (box12184_7_gram51_left.bind (run row12184Orientation.signs 7 0x64b04031b0a5a0524371a2507130)) = box12184_7_gram52_run0 := by decide +kernel

private theorem box12184_7_gram52_run : box12184_7_gram51_left.bind (run row12184Orientation.signs 7 0x64b04031b0a5a0524371a2507130) = box12184_7_gram52_run0 :=
  box12184_7_gram52_run0_eq

private def box12184_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram52_run0 0 0 0 5 (195143572336401) false).map Grid.toRows)
private def box12184_7_gram52_left : Option (Grid 12) := box12184_7_gram52_leftRows.map Grid.ofRows
private theorem box12184_7_gram52_left_eq : splitChild? row12184Orientation.signs box12184_7_gram52_run0 0 0 0 5 (195143572336401) false = box12184_7_gram52_left := by decide +kernel

private def box12184_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram52_run0 0 0 0 5 (195143572336401) true).map Grid.toRows)
private def box12184_7_gram52_right : Option (Grid 12) := box12184_7_gram52_rightRows.map Grid.ofRows
private theorem box12184_7_gram52_right_eq : splitChild? row12184Orientation.signs box12184_7_gram52_run0 0 0 0 5 (195143572336401) true = box12184_7_gram52_right := by decide +kernel

private def box12184_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram52_left.bind (run row12184Orientation.signs 31 0x86b9b98661b461a4a6b086b064b040b153b7a675b183a1836052b370817065208073b3a2605287b0a2506520b2a5b075a052605232a0a2506520b0a5a075))).map Grid.toRows)
private def box12184_7_gram53_run0 : Option (Grid 12) := box12184_7_gram53_run0Rows.map Grid.ofRows
private theorem box12184_7_gram53_run0_eq : (box12184_7_gram52_left.bind (run row12184Orientation.signs 31 0x86b9b98661b461a4a6b086b064b040b153b7a675b183a1836052b370817065208073b3a2605287b0a2506520b2a5b075a052605232a0a2506520b0a5a075)) = box12184_7_gram53_run0 := by decide +kernel

private theorem box12184_7_gram53_run : box12184_7_gram52_left.bind (run row12184Orientation.signs 31 0x86b9b98661b461a4a6b086b064b040b153b7a675b183a1836052b370817065208073b3a2605287b0a2506520b2a5b075a052605232a0a2506520b0a5a075) = box12184_7_gram53_run0 :=
  box12184_7_gram53_run0_eq

private def box12184_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram53_run0 0 0 0 7 (127465240068366) false).map Grid.toRows)
private def box12184_7_gram53_left : Option (Grid 12) := box12184_7_gram53_leftRows.map Grid.ofRows
private theorem box12184_7_gram53_left_eq : splitChild? row12184Orientation.signs box12184_7_gram53_run0 0 0 0 7 (127465240068366) false = box12184_7_gram53_left := by decide +kernel

private def box12184_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram53_run0 0 0 0 7 (127465240068366) true).map Grid.toRows)
private def box12184_7_gram53_right : Option (Grid 12) := box12184_7_gram53_rightRows.map Grid.ofRows
private theorem box12184_7_gram53_right_eq : splitChild? row12184Orientation.signs box12184_7_gram53_run0 0 0 0 7 (127465240068366) true = box12184_7_gram53_right := by decide +kernel

private def box12184_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram53_left.bind (run row12184Orientation.signs 32 0xb6406498b6a786a740b68496a67565726052653264b140a16371726187b086b084b0637032706170217086b9a1b7b6a740b6b986a675b175b075a07561b4b1838073605240b160717261652187b0b3705370b17061705170217072507130))).map Grid.toRows)
private def box12184_7_gram54_run0 : Option (Grid 12) := box12184_7_gram54_run0Rows.map Grid.ofRows
private theorem box12184_7_gram54_run0_eq : (box12184_7_gram53_left.bind (run row12184Orientation.signs 32 0xb6406498b6a786a740b68496a67565726052653264b140a16371726187b086b084b0637032706170217086b9a1b7b6a740b6b986a675b175b075a07561b4b1838073605240b160717261652187b0b3705370b17061705170217072507130)) = box12184_7_gram54_run0 := by decide +kernel

private def box12184_7_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram54_run0.bind (run row12184Orientation.signs 15 0xb6406498b6a786a740b68496a67565726052653264b140a16371726187b0))).map Grid.toRows)
private def box12184_7_gram54_run32 : Option (Grid 12) := box12184_7_gram54_run32Rows.map Grid.ofRows
private theorem box12184_7_gram54_run32_eq : (box12184_7_gram54_run0.bind (run row12184Orientation.signs 15 0xb6406498b6a786a740b68496a67565726052653264b140a16371726187b0)) = box12184_7_gram54_run32 := by decide +kernel

private theorem box12184_7_gram54_run : box12184_7_gram53_left.bind (run row12184Orientation.signs 47 0xb6406498b6a786a740b68496a67565726052653264b140a16371726187b086b084b0637032706170217086b9a1b7b6a740b6b986a675b175b075a07561b4b1838073605240b160717261652187b0b3705370b17061705170217072507130) = box12184_7_gram54_run32 :=
  run_from_eq row12184Orientation.signs 32 15 0xb6406498b6a786a740b68496a67565726052653264b140a16371726187b086b084b0637032706170217086b9a1b7b6a740b6b986a675b175b075a07561b4b1838073605240b160717261652187b0b3705370b17061705170217072507130 box12184_7_gram54_run0_eq (box12184_7_gram54_run32_eq)

def box12184_7_gram54 : Tree 12 := .close 47 0xb6406498b6a786a740b68496a67565726052653264b140a16371726187b086b084b0637032706170217086b9a1b7b6a740b6b986a675b175b075a07561b4b1838073605240b160717261652187b0b3705370b17061705170217072507130
private theorem box12184_7_gram54_checked : box12184_7_gram54.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram53_left = true :=
  Tree.checkToFrom_close_eq box12184_7_gram54_run (by decide +kernel)

private def box12184_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram53_right.bind (run row12184Orientation.signs 30 0xb6406498b6a740b68496a6756052653240b186b084b064b06370b1705310b6a740b6a6756375b0756052653240b1637053703270b170517072507130))).map Grid.toRows)
private def box12184_7_gram55_run0 : Option (Grid 12) := box12184_7_gram55_run0Rows.map Grid.ofRows
private theorem box12184_7_gram55_run0_eq : (box12184_7_gram53_right.bind (run row12184Orientation.signs 30 0xb6406498b6a740b68496a6756052653240b186b084b064b06370b1705310b6a740b6a6756375b0756052653240b1637053703270b170517072507130)) = box12184_7_gram55_run0 := by decide +kernel

private theorem box12184_7_gram55_run : box12184_7_gram53_right.bind (run row12184Orientation.signs 30 0xb6406498b6a740b68496a6756052653240b186b084b064b06370b1705310b6a740b6a6756375b0756052653240b1637053703270b170517072507130) = box12184_7_gram55_run0 :=
  box12184_7_gram55_run0_eq

def box12184_7_gram55 : Tree 12 := .close 30 0xb6406498b6a740b68496a6756052653240b186b084b064b06370b1705310b6a740b6a6756375b0756052653240b1637053703270b170517072507130
private theorem box12184_7_gram55_checked : box12184_7_gram55.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram53_right = true :=
  Tree.checkToFrom_close_eq box12184_7_gram55_run (by decide +kernel)

def box12184_7_gram53 : Tree 12 := .split 31 0x86b9b98661b461a4a6b086b064b040b153b7a675b183a1836052b370817065208073b3a2605287b0a2506520b2a5b075a052605232a0a2506520b0a5a075 0 7 (127465240068366) box12184_7_gram54 box12184_7_gram55
private theorem box12184_7_gram53_checked : box12184_7_gram53.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram52_left = true :=
  Tree.checkToFrom_split_eq box12184_7_gram53_run box12184_7_gram53_left_eq box12184_7_gram53_right_eq box12184_7_gram54_checked box12184_7_gram55_checked

private def box12184_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram52_right.bind (run row12184Orientation.signs 32 0xa0944031a9b0b9804310409890b690b490a4b980a98090b684a0b980b986b0a590a49062a05260526071403186b061706520431086b9b6a792b640b6b986a2b5b2a5b0a5a67561b4b1a2a0526052403186b064b0b2a065204310b6a740b6b176a2b5b2a5b0a5a675a05260524031a6b064b0b2a06170a250a1306520431040b6b0a5b1756175b075a0756075a0526052657051702170a2507250))).map Grid.toRows)
private def box12184_7_gram56_run0 : Option (Grid 12) := box12184_7_gram56_run0Rows.map Grid.ofRows
private theorem box12184_7_gram56_run0_eq : (box12184_7_gram52_right.bind (run row12184Orientation.signs 32 0xa0944031a9b0b9804310409890b690b490a4b980a98090b684a0b980b986b0a590a49062a05260526071403186b061706520431086b9b6a792b640b6b986a2b5b2a5b0a5a67561b4b1a2a0526052403186b064b0b2a065204310b6a740b6b176a2b5b2a5b0a5a675a05260524031a6b064b0b2a06170a250a1306520431040b6b0a5b1756175b075a0756075a0526052657051702170a2507250)) = box12184_7_gram56_run0 := by decide +kernel

private def box12184_7_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram56_run0.bind (run row12184Orientation.signs 32 0xa0944031a9b0b9804310409890b690b490a4b980a98090b684a0b980b986b0a590a49062a05260526071403186b061706520431086b9b6a792b640b6b986a2b5b2a5b0a5a67561b4b1a2a0526052403186b064b0b2a065204310))).map Grid.toRows)
private def box12184_7_gram56_run32 : Option (Grid 12) := box12184_7_gram56_run32Rows.map Grid.ofRows
private theorem box12184_7_gram56_run32_eq : (box12184_7_gram56_run0.bind (run row12184Orientation.signs 32 0xa0944031a9b0b9804310409890b690b490a4b980a98090b684a0b980b986b0a590a49062a05260526071403186b061706520431086b9b6a792b640b6b986a2b5b2a5b0a5a67561b4b1a2a0526052403186b064b0b2a065204310)) = box12184_7_gram56_run32 := by decide +kernel

private def box12184_7_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram56_run32.bind (run row12184Orientation.signs 13 0xa0944031a9b0b9804310409890b690b490a4b980a98090b684a0))).map Grid.toRows)
private def box12184_7_gram56_run64 : Option (Grid 12) := box12184_7_gram56_run64Rows.map Grid.ofRows
private theorem box12184_7_gram56_run64_eq : (box12184_7_gram56_run32.bind (run row12184Orientation.signs 13 0xa0944031a9b0b9804310409890b690b490a4b980a98090b684a0)) = box12184_7_gram56_run64 := by decide +kernel

private theorem box12184_7_gram56_run : box12184_7_gram52_right.bind (run row12184Orientation.signs 77 0xa0944031a9b0b9804310409890b690b490a4b980a98090b684a0b980b986b0a590a49062a05260526071403186b061706520431086b9b6a792b640b6b986a2b5b2a5b0a5a67561b4b1a2a0526052403186b064b0b2a065204310b6a740b6b176a2b5b2a5b0a5a675a05260524031a6b064b0b2a06170a250a1306520431040b6b0a5b1756175b075a0756075a0526052657051702170a2507250) = box12184_7_gram56_run64 :=
  run_from_eq row12184Orientation.signs 32 45 0xa0944031a9b0b9804310409890b690b490a4b980a98090b684a0b980b986b0a590a49062a05260526071403186b061706520431086b9b6a792b640b6b986a2b5b2a5b0a5a67561b4b1a2a0526052403186b064b0b2a065204310b6a740b6b176a2b5b2a5b0a5a675a05260524031a6b064b0b2a06170a250a1306520431040b6b0a5b1756175b075a0756075a0526052657051702170a2507250 box12184_7_gram56_run0_eq (run_from_eq row12184Orientation.signs 32 13 0xa0944031a9b0b9804310409890b690b490a4b980a98090b684a0b980b986b0a590a49062a05260526071403186b061706520431086b9b6a792b640b6b986a2b5b2a5b0a5a67561b4b1a2a0526052403186b064b0b2a065204310 box12184_7_gram56_run32_eq (box12184_7_gram56_run64_eq))

def box12184_7_gram56 : Tree 12 := .close 77 0xa0944031a9b0b9804310409890b690b490a4b980a98090b684a0b980b986b0a590a49062a05260526071403186b061706520431086b9b6a792b640b6b986a2b5b2a5b0a5a67561b4b1a2a0526052403186b064b0b2a065204310b6a740b6b176a2b5b2a5b0a5a675a05260524031a6b064b0b2a06170a250a1306520431040b6b0a5b1756175b075a0756075a0526052657051702170a2507250
private theorem box12184_7_gram56_checked : box12184_7_gram56.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram52_right = true :=
  Tree.checkToFrom_close_eq box12184_7_gram56_run (by decide +kernel)

def box12184_7_gram52 : Tree 12 := .split 7 0x64b04031b0a5a0524371a2507130 0 5 (195143572336401) box12184_7_gram53 box12184_7_gram56
private theorem box12184_7_gram52_checked : box12184_7_gram52.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram51_left = true :=
  Tree.checkToFrom_split_eq box12184_7_gram52_run box12184_7_gram52_left_eq box12184_7_gram52_right_eq box12184_7_gram53_checked box12184_7_gram56_checked

private def box12184_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram51_right.bind (run row12184Orientation.signs 32 0x403143a0431040b6b0a5a07550a26052a041403164b043a0a13065204310b6a740b6a2b5b0a5a675a07550a2a052605240a164b0b2a0a1306520b6a7a2b5b2a5b0a5a675a07550a2a052605240a1a6b0b2a0a250a1306520b075a0756075))).map Grid.toRows)
private def box12184_7_gram57_run0 : Option (Grid 12) := box12184_7_gram57_run0Rows.map Grid.ofRows
private theorem box12184_7_gram57_run0_eq : (box12184_7_gram51_right.bind (run row12184Orientation.signs 32 0x403143a0431040b6b0a5a07550a26052a041403164b043a0a13065204310b6a740b6a2b5b0a5a675a07550a2a052605240a164b0b2a0a1306520b6a7a2b5b2a5b0a5a675a07550a2a052605240a1a6b0b2a0a250a1306520b075a0756075)) = box12184_7_gram57_run0 := by decide +kernel

private def box12184_7_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram57_run0.bind (run row12184Orientation.signs 15 0x403143a0431040b6b0a5a07550a26052a041403164b043a0a13065204310))).map Grid.toRows)
private def box12184_7_gram57_run32 : Option (Grid 12) := box12184_7_gram57_run32Rows.map Grid.ofRows
private theorem box12184_7_gram57_run32_eq : (box12184_7_gram57_run0.bind (run row12184Orientation.signs 15 0x403143a0431040b6b0a5a07550a26052a041403164b043a0a13065204310)) = box12184_7_gram57_run32 := by decide +kernel

private theorem box12184_7_gram57_run : box12184_7_gram51_right.bind (run row12184Orientation.signs 47 0x403143a0431040b6b0a5a07550a26052a041403164b043a0a13065204310b6a740b6a2b5b0a5a675a07550a2a052605240a164b0b2a0a1306520b6a7a2b5b2a5b0a5a675a07550a2a052605240a1a6b0b2a0a250a1306520b075a0756075) = box12184_7_gram57_run32 :=
  run_from_eq row12184Orientation.signs 32 15 0x403143a0431040b6b0a5a07550a26052a041403164b043a0a13065204310b6a740b6a2b5b0a5a675a07550a2a052605240a164b0b2a0a1306520b6a7a2b5b2a5b0a5a675a07550a2a052605240a1a6b0b2a0a250a1306520b075a0756075 box12184_7_gram57_run0_eq (box12184_7_gram57_run32_eq)

def box12184_7_gram57 : Tree 12 := .close 47 0x403143a0431040b6b0a5a07550a26052a041403164b043a0a13065204310b6a740b6a2b5b0a5a675a07550a2a052605240a164b0b2a0a1306520b6a7a2b5b2a5b0a5a675a07550a2a052605240a1a6b0b2a0a250a1306520b075a0756075
private theorem box12184_7_gram57_checked : box12184_7_gram57.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box12184_7_gram57_run (by decide +kernel)

def box12184_7_gram51 : Tree 12 := .split 12 0xa0526052a25061306520a0526370a250a0756075a0526052 0 7 (138790687257739) box12184_7_gram52 box12184_7_gram57
private theorem box12184_7_gram51_checked : box12184_7_gram51.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram43_right = true :=
  Tree.checkToFrom_split_eq box12184_7_gram51_run box12184_7_gram51_left_eq box12184_7_gram51_right_eq box12184_7_gram52_checked box12184_7_gram57_checked

def box12184_7_gram43 : Tree 12 := .split 0 0x0 0 5 (183543774278826) box12184_7_gram44 box12184_7_gram51
private theorem box12184_7_gram43_checked : box12184_7_gram43.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box12184_7_gram43_run box12184_7_gram43_left_eq box12184_7_gram43_right_eq box12184_7_gram44_checked box12184_7_gram51_checked

private def box12184_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram42_right.bind (run row12184Orientation.signs 32 0x40b6b0a5a07550a2a05260526532403164b043a032a05360a25043106498b6a740b68496b0a5a675a07550a2a05260526532403186b064b084a043a032a063705360a250431070ba86b9b6a740b6b986b0a5a675a07580a350a2a0526052653240a186b064b032a063705360a250a13070ba86b9a3b7b6a7b986b0a5a675b3756375a07580a350a2a052605240a186b05360a250a1306520b6a7a07550a2a0526052a250a075b3a250a2a05232a0a250b0a5a6756375a07550a2a052a250a075b26550a2a052a075a25350a232a053606520a6b56375a075a25350a2a052605232a05360a25065206375a0755062a05260526370652060756052))).map Grid.toRows)
private def box12184_7_gram58_run0 : Option (Grid 12) := box12184_7_gram58_run0Rows.map Grid.ofRows
private theorem box12184_7_gram58_run0_eq : (box12184_7_gram42_right.bind (run row12184Orientation.signs 32 0x40b6b0a5a07550a2a05260526532403164b043a032a05360a25043106498b6a740b68496b0a5a675a07550a2a05260526532403186b064b084a043a032a063705360a250431070ba86b9b6a740b6b986b0a5a675a07580a350a2a0526052653240a186b064b032a063705360a250a13070ba86b9a3b7b6a7b986b0a5a675b3756375a07580a350a2a052605240a186b05360a250a1306520b6a7a07550a2a0526052a250a075b3a250a2a05232a0a250b0a5a6756375a07550a2a052a250a075b26550a2a052a075a25350a232a053606520a6b56375a075a25350a2a052605232a05360a25065206375a0755062a05260526370652060756052)) = box12184_7_gram58_run0 := by decide +kernel

private def box12184_7_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram58_run0.bind (run row12184Orientation.signs 32 0x40b6b0a5a07550a2a05260526532403164b043a032a05360a25043106498b6a740b68496b0a5a675a07550a2a05260526532403186b064b084a043a032a063705360a250431070ba86b9b6a740b6b986b0a5a675a07580a350a2a0526052653240a186b064b032a063705360a250a13070ba86b9a3b7b6a7b986b0a5a675b3756375a07580a350a2a052605240a186b05360a250a1306520b6a7a07550a2a0526052a250a075b3a250a2a05232a0a250b0a5a6756375a07550a2))).map Grid.toRows)
private def box12184_7_gram58_run32 : Option (Grid 12) := box12184_7_gram58_run32Rows.map Grid.ofRows
private theorem box12184_7_gram58_run32_eq : (box12184_7_gram58_run0.bind (run row12184Orientation.signs 32 0x40b6b0a5a07550a2a05260526532403164b043a032a05360a25043106498b6a740b68496b0a5a675a07550a2a05260526532403186b064b084a043a032a063705360a250431070ba86b9b6a740b6b986b0a5a675a07580a350a2a0526052653240a186b064b032a063705360a250a13070ba86b9a3b7b6a7b986b0a5a675b3756375a07580a350a2a052605240a186b05360a250a1306520b6a7a07550a2a0526052a250a075b3a250a2a05232a0a250b0a5a6756375a07550a2)) = box12184_7_gram58_run32 := by decide +kernel

private def box12184_7_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram58_run32.bind (run row12184Orientation.signs 32 0x40b6b0a5a07550a2a05260526532403164b043a032a05360a25043106498b6a740b68496b0a5a675a07550a2a05260526532403186b064b084a043a032a063705360a250431070ba86b9b6a740b6b986b0a5a675a07580a350a2a0526052653240a186b064b032a063705360a250a13070ba86b9a3b7b6a7b986))).map Grid.toRows)
private def box12184_7_gram58_run64 : Option (Grid 12) := box12184_7_gram58_run64Rows.map Grid.ofRows
private theorem box12184_7_gram58_run64_eq : (box12184_7_gram58_run32.bind (run row12184Orientation.signs 32 0x40b6b0a5a07550a2a05260526532403164b043a032a05360a25043106498b6a740b68496b0a5a675a07550a2a05260526532403186b064b084a043a032a063705360a250431070ba86b9b6a740b6b986b0a5a675a07580a350a2a0526052653240a186b064b032a063705360a250a13070ba86b9a3b7b6a7b986)) = box12184_7_gram58_run64 := by decide +kernel

private def box12184_7_gram58_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram58_run64.bind (run row12184Orientation.signs 29 0x40b6b0a5a07550a2a05260526532403164b043a032a05360a25043106498b6a740b68496b0a5a675a07550a2a05260526532403186b064b084a0))).map Grid.toRows)
private def box12184_7_gram58_run96 : Option (Grid 12) := box12184_7_gram58_run96Rows.map Grid.ofRows
private theorem box12184_7_gram58_run96_eq : (box12184_7_gram58_run64.bind (run row12184Orientation.signs 29 0x40b6b0a5a07550a2a05260526532403164b043a032a05360a25043106498b6a740b68496b0a5a675a07550a2a05260526532403186b064b084a0)) = box12184_7_gram58_run96 := by decide +kernel

private theorem box12184_7_gram58_run : box12184_7_gram42_right.bind (run row12184Orientation.signs 125 0x40b6b0a5a07550a2a05260526532403164b043a032a05360a25043106498b6a740b68496b0a5a675a07550a2a05260526532403186b064b084a043a032a063705360a250431070ba86b9b6a740b6b986b0a5a675a07580a350a2a0526052653240a186b064b032a063705360a250a13070ba86b9a3b7b6a7b986b0a5a675b3756375a07580a350a2a052605240a186b05360a250a1306520b6a7a07550a2a0526052a250a075b3a250a2a05232a0a250b0a5a6756375a07550a2a052a250a075b26550a2a052a075a25350a232a053606520a6b56375a075a25350a2a052605232a05360a25065206375a0755062a05260526370652060756052) = box12184_7_gram58_run96 :=
  run_from_eq row12184Orientation.signs 32 93 0x40b6b0a5a07550a2a05260526532403164b043a032a05360a25043106498b6a740b68496b0a5a675a07550a2a05260526532403186b064b084a043a032a063705360a250431070ba86b9b6a740b6b986b0a5a675a07580a350a2a0526052653240a186b064b032a063705360a250a13070ba86b9a3b7b6a7b986b0a5a675b3756375a07580a350a2a052605240a186b05360a250a1306520b6a7a07550a2a0526052a250a075b3a250a2a05232a0a250b0a5a6756375a07550a2a052a250a075b26550a2a052a075a25350a232a053606520a6b56375a075a25350a2a052605232a05360a25065206375a0755062a05260526370652060756052 box12184_7_gram58_run0_eq (run_from_eq row12184Orientation.signs 32 61 0x40b6b0a5a07550a2a05260526532403164b043a032a05360a25043106498b6a740b68496b0a5a675a07550a2a05260526532403186b064b084a043a032a063705360a250431070ba86b9b6a740b6b986b0a5a675a07580a350a2a0526052653240a186b064b032a063705360a250a13070ba86b9a3b7b6a7b986b0a5a675b3756375a07580a350a2a052605240a186b05360a250a1306520b6a7a07550a2a0526052a250a075b3a250a2a05232a0a250b0a5a6756375a07550a2 box12184_7_gram58_run32_eq (run_from_eq row12184Orientation.signs 32 29 0x40b6b0a5a07550a2a05260526532403164b043a032a05360a25043106498b6a740b68496b0a5a675a07550a2a05260526532403186b064b084a043a032a063705360a250431070ba86b9b6a740b6b986b0a5a675a07580a350a2a0526052653240a186b064b032a063705360a250a13070ba86b9a3b7b6a7b986 box12184_7_gram58_run64_eq (box12184_7_gram58_run96_eq)))

private def box12184_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram58_run96 0 0 0 7 (179089118571303) false).map Grid.toRows)
private def box12184_7_gram58_left : Option (Grid 12) := box12184_7_gram58_leftRows.map Grid.ofRows
private theorem box12184_7_gram58_left_eq : splitChild? row12184Orientation.signs box12184_7_gram58_run96 0 0 0 7 (179089118571303) false = box12184_7_gram58_left := by decide +kernel

private def box12184_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram58_run96 0 0 0 7 (179089118571303) true).map Grid.toRows)
private def box12184_7_gram58_right : Option (Grid 12) := box12184_7_gram58_rightRows.map Grid.ofRows
private theorem box12184_7_gram58_right_eq : splitChild? row12184Orientation.signs box12184_7_gram58_run96 0 0 0 7 (179089118571303) true = box12184_7_gram58_right := by decide +kernel

private def box12184_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram58_left.bind (run row12184Orientation.signs 2 0x304143a0))).map Grid.toRows)
private def box12184_7_gram59_run0 : Option (Grid 12) := box12184_7_gram59_run0Rows.map Grid.ofRows
private theorem box12184_7_gram59_run0_eq : (box12184_7_gram58_left.bind (run row12184Orientation.signs 2 0x304143a0)) = box12184_7_gram59_run0 := by decide +kernel

private theorem box12184_7_gram59_run : box12184_7_gram58_left.bind (run row12184Orientation.signs 2 0x304143a0) = box12184_7_gram59_run0 :=
  box12184_7_gram59_run0_eq

def box12184_7_gram59 : Tree 12 := .close 2 0x304143a0
private theorem box12184_7_gram59_checked : box12184_7_gram59.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram58_left = true :=
  Tree.checkToFrom_close_eq box12184_7_gram59_run (by decide +kernel)

private def box12184_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram58_right.bind (run row12184Orientation.signs 1 0xa170))).map Grid.toRows)
private def box12184_7_gram60_run0 : Option (Grid 12) := box12184_7_gram60_run0Rows.map Grid.ofRows
private theorem box12184_7_gram60_run0_eq : (box12184_7_gram58_right.bind (run row12184Orientation.signs 1 0xa170)) = box12184_7_gram60_run0 := by decide +kernel

private theorem box12184_7_gram60_run : box12184_7_gram58_right.bind (run row12184Orientation.signs 1 0xa170) = box12184_7_gram60_run0 :=
  box12184_7_gram60_run0_eq

def box12184_7_gram60 : Tree 12 := .close 1 0xa170
private theorem box12184_7_gram60_checked : box12184_7_gram60.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram58_right = true :=
  Tree.checkToFrom_close_eq box12184_7_gram60_run (by decide +kernel)

def box12184_7_gram58 : Tree 12 := .split 125 0x40b6b0a5a07550a2a05260526532403164b043a032a05360a25043106498b6a740b68496b0a5a675a07550a2a05260526532403186b064b084a043a032a063705360a250431070ba86b9b6a740b6b986b0a5a675a07580a350a2a0526052653240a186b064b032a063705360a250a13070ba86b9a3b7b6a7b986b0a5a675b3756375a07580a350a2a052605240a186b05360a250a1306520b6a7a07550a2a0526052a250a075b3a250a2a05232a0a250b0a5a6756375a07550a2a052a250a075b26550a2a052a075a25350a232a053606520a6b56375a075a25350a2a052605232a05360a25065206375a0755062a05260526370652060756052 0 7 (179089118571303) box12184_7_gram59 box12184_7_gram60
private theorem box12184_7_gram58_checked : box12184_7_gram58.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram42_right = true :=
  Tree.checkToFrom_split_eq box12184_7_gram58_run box12184_7_gram58_left_eq box12184_7_gram58_right_eq box12184_7_gram59_checked box12184_7_gram60_checked

def box12184_7_gram42 : Tree 12 := .split 0 0x0 0 7 (161441581636485) box12184_7_gram43 box12184_7_gram58
theorem box12184_7_gram42_checked : box12184_7_gram42.checkToFrom row12184Orientation.signs (fun _ => false) box12184_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box12184_7_gram42_run box12184_7_gram42_left_eq box12184_7_gram42_right_eq box12184_7_gram43_checked box12184_7_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
