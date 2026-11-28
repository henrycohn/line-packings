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
private theorem box12184_5_gram38_run : box12184_5_gram24_right.bind (run row12184Orientation.signs 0 0x0) = box12184_5_gram24_right :=
  run_from_zero row12184Orientation.signs 0 box12184_5_gram24_right

private def box12184_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram24_right 0 0 0 7 (160380393783412) false).map Grid.toRows)
private def box12184_5_gram38_left : Option (Grid 12) := box12184_5_gram38_leftRows.map Grid.ofRows
private theorem box12184_5_gram38_left_eq : splitChild? row12184Orientation.signs box12184_5_gram24_right 0 0 0 7 (160380393783412) false = box12184_5_gram38_left := by decide +kernel

private def box12184_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram24_right 0 0 0 7 (160380393783412) true).map Grid.toRows)
private def box12184_5_gram38_right : Option (Grid 12) := box12184_5_gram38_rightRows.map Grid.ofRows
private theorem box12184_5_gram38_right_eq : splitChild? row12184Orientation.signs box12184_5_gram24_right 0 0 0 7 (160380393783412) true = box12184_5_gram38_right := by decide +kernel

private theorem box12184_5_gram39_run : box12184_5_gram38_left.bind (run row12184Orientation.signs 0 0x0) = box12184_5_gram38_left :=
  run_from_zero row12184Orientation.signs 0 box12184_5_gram38_left

private def box12184_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram38_left 0 0 0 5 (182626880537307) false).map Grid.toRows)
private def box12184_5_gram39_left : Option (Grid 12) := box12184_5_gram39_leftRows.map Grid.ofRows
private theorem box12184_5_gram39_left_eq : splitChild? row12184Orientation.signs box12184_5_gram38_left 0 0 0 5 (182626880537307) false = box12184_5_gram39_left := by decide +kernel

private def box12184_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram38_left 0 0 0 5 (182626880537307) true).map Grid.toRows)
private def box12184_5_gram39_right : Option (Grid 12) := box12184_5_gram39_rightRows.map Grid.ofRows
private theorem box12184_5_gram39_right_eq : splitChild? row12184Orientation.signs box12184_5_gram38_left 0 0 0 5 (182626880537307) true = box12184_5_gram39_right := by decide +kernel

private def box12184_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram39_left.bind (run row12184Orientation.signs 5 0xb0a5a052a250a075a052))).map Grid.toRows)
private def box12184_5_gram40_run0 : Option (Grid 12) := box12184_5_gram40_run0Rows.map Grid.ofRows
private theorem box12184_5_gram40_run0_eq : (box12184_5_gram39_left.bind (run row12184Orientation.signs 5 0xb0a5a052a250a075a052)) = box12184_5_gram40_run0 := by decide +kernel

private theorem box12184_5_gram40_run : box12184_5_gram39_left.bind (run row12184Orientation.signs 5 0xb0a5a052a250a075a052) = box12184_5_gram40_run0 :=
  box12184_5_gram40_run0_eq

private def box12184_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram40_run0 0 0 0 7 (137568341385063) false).map Grid.toRows)
private def box12184_5_gram40_left : Option (Grid 12) := box12184_5_gram40_leftRows.map Grid.ofRows
private theorem box12184_5_gram40_left_eq : splitChild? row12184Orientation.signs box12184_5_gram40_run0 0 0 0 7 (137568341385063) false = box12184_5_gram40_left := by decide +kernel

private def box12184_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram40_run0 0 0 0 7 (137568341385063) true).map Grid.toRows)
private def box12184_5_gram40_right : Option (Grid 12) := box12184_5_gram40_rightRows.map Grid.ofRows
private theorem box12184_5_gram40_right_eq : splitChild? row12184Orientation.signs box12184_5_gram40_run0 0 0 0 7 (137568341385063) true = box12184_5_gram40_right := by decide +kernel

private def box12184_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram40_left.bind (run row12184Orientation.signs 32 0xb0646052657165206498849661b460b461a486b084b064b040b14031a6b051705120b183a183b073b370217072ba86b9b3878173605287b0a250b075a07572507130))).map Grid.toRows)
private def box12184_5_gram41_run0 : Option (Grid 12) := box12184_5_gram41_run0Rows.map Grid.ofRows
private theorem box12184_5_gram41_run0_eq : (box12184_5_gram40_left.bind (run row12184Orientation.signs 32 0xb0646052657165206498849661b460b461a486b084b064b040b14031a6b051705120b183a183b073b370217072ba86b9b3878173605287b0a250b075a07572507130)) = box12184_5_gram41_run0 := by decide +kernel

private def box12184_5_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram41_run0.bind (run row12184Orientation.signs 1 0xb064))).map Grid.toRows)
private def box12184_5_gram41_run32 : Option (Grid 12) := box12184_5_gram41_run32Rows.map Grid.ofRows
private theorem box12184_5_gram41_run32_eq : (box12184_5_gram41_run0.bind (run row12184Orientation.signs 1 0xb064)) = box12184_5_gram41_run32 := by decide +kernel

private theorem box12184_5_gram41_run : box12184_5_gram40_left.bind (run row12184Orientation.signs 33 0xb0646052657165206498849661b460b461a486b084b064b040b14031a6b051705120b183a183b073b370217072ba86b9b3878173605287b0a250b075a07572507130) = box12184_5_gram41_run32 :=
  run_from_eq row12184Orientation.signs 32 1 0xb0646052657165206498849661b460b461a486b084b064b040b14031a6b051705120b183a183b073b370217072ba86b9b3878173605287b0a250b075a07572507130 box12184_5_gram41_run0_eq (box12184_5_gram41_run32_eq)

def box12184_5_gram41 : Tree 12 := .close 33 0xb0646052657165206498849661b460b461a486b084b064b040b14031a6b051705120b183a183b073b370217072ba86b9b3878173605287b0a250b075a07572507130
private theorem box12184_5_gram41_checked : box12184_5_gram41.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram40_left = true :=
  Tree.checkToFrom_close_eq box12184_5_gram41_run (by decide +kernel)

private def box12184_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram40_right.bind (run row12184Orientation.signs 11 0x86b940316370b0a5b075a07560756052437151707130))).map Grid.toRows)
private def box12184_5_gram42_run0 : Option (Grid 12) := box12184_5_gram42_run0Rows.map Grid.ofRows
private theorem box12184_5_gram42_run0_eq : (box12184_5_gram40_right.bind (run row12184Orientation.signs 11 0x86b940316370b0a5b075a07560756052437151707130)) = box12184_5_gram42_run0 := by decide +kernel

private theorem box12184_5_gram42_run : box12184_5_gram40_right.bind (run row12184Orientation.signs 11 0x86b940316370b0a5b075a07560756052437151707130) = box12184_5_gram42_run0 :=
  box12184_5_gram42_run0_eq

private def box12184_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram42_run0 0 0 0 5 (170938071515905) false).map Grid.toRows)
private def box12184_5_gram42_left : Option (Grid 12) := box12184_5_gram42_leftRows.map Grid.ofRows
private theorem box12184_5_gram42_left_eq : splitChild? row12184Orientation.signs box12184_5_gram42_run0 0 0 0 5 (170938071515905) false = box12184_5_gram42_left := by decide +kernel

private def box12184_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram42_run0 0 0 0 5 (170938071515905) true).map Grid.toRows)
private def box12184_5_gram42_right : Option (Grid 12) := box12184_5_gram42_rightRows.map Grid.ofRows
private theorem box12184_5_gram42_right_eq : splitChild? row12184Orientation.signs box12184_5_gram42_run0 0 0 0 5 (170938071515905) true = box12184_5_gram42_right := by decide +kernel

private def box12184_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram42_left.bind (run row12184Orientation.signs 32 0xb64161b06498b6a78496a675b17561b461a4b183a18381736052653287b086b084b064b032a086b9b6a740b6b986a675b3756375b075b073a253605265325132403186b032a051705130431053b7b6a740b6b0a5a675b3756375a075b365b073a653a253b3a26052653264b032a053702170a25072505310))).map Grid.toRows)
private def box12184_5_gram43_run0 : Option (Grid 12) := box12184_5_gram43_run0Rows.map Grid.ofRows
private theorem box12184_5_gram43_run0_eq : (box12184_5_gram42_left.bind (run row12184Orientation.signs 32 0xb64161b06498b6a78496a675b17561b461a4b183a18381736052653287b086b084b064b032a086b9b6a740b6b986a675b3756375b075b073a253605265325132403186b032a051705130431053b7b6a740b6b0a5a675b3756375a075b365b073a653a253b3a26052653264b032a053702170a25072505310)) = box12184_5_gram43_run0 := by decide +kernel

private def box12184_5_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram43_run0.bind (run row12184Orientation.signs 28 0xb64161b06498b6a78496a675b17561b461a4b183a18381736052653287b086b084b064b032a086b9b6a740b6b986a675b3756375b075b073))).map Grid.toRows)
private def box12184_5_gram43_run32 : Option (Grid 12) := box12184_5_gram43_run32Rows.map Grid.ofRows
private theorem box12184_5_gram43_run32_eq : (box12184_5_gram43_run0.bind (run row12184Orientation.signs 28 0xb64161b06498b6a78496a675b17561b461a4b183a18381736052653287b086b084b064b032a086b9b6a740b6b986a675b3756375b075b073)) = box12184_5_gram43_run32 := by decide +kernel

private theorem box12184_5_gram43_run : box12184_5_gram42_left.bind (run row12184Orientation.signs 60 0xb64161b06498b6a78496a675b17561b461a4b183a18381736052653287b086b084b064b032a086b9b6a740b6b986a675b3756375b075b073a253605265325132403186b032a051705130431053b7b6a740b6b0a5a675b3756375a075b365b073a653a253b3a26052653264b032a053702170a25072505310) = box12184_5_gram43_run32 :=
  run_from_eq row12184Orientation.signs 32 28 0xb64161b06498b6a78496a675b17561b461a4b183a18381736052653287b086b084b064b032a086b9b6a740b6b986a675b3756375b075b073a253605265325132403186b032a051705130431053b7b6a740b6b0a5a675b3756375a075b365b073a653a253b3a26052653264b032a053702170a25072505310 box12184_5_gram43_run0_eq (box12184_5_gram43_run32_eq)

def box12184_5_gram43 : Tree 12 := .close 60 0xb64161b06498b6a78496a675b17561b461a4b183a18381736052653287b086b084b064b032a086b9b6a740b6b986a675b3756375b075b073a253605265325132403186b032a051705130431053b7b6a740b6b0a5a675b3756375a075b365b073a653a253b3a26052653264b032a053702170a25072505310
private theorem box12184_5_gram43_checked : box12184_5_gram43.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box12184_5_gram43_run (by decide +kernel)

private def box12184_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram42_right.bind (run row12184Orientation.signs 32 0x304143a040b6b073a05240314310649840b6849686b084b064b086b9b6a740b6b986a675b375b075b073b3a2605265324031a6b086b032a06370a2505310431040b6b2a5b0a5a0756075a0526052653264b032a05170a2505310))).map Grid.toRows)
private def box12184_5_gram44_run0 : Option (Grid 12) := box12184_5_gram44_run0Rows.map Grid.ofRows
private theorem box12184_5_gram44_run0_eq : (box12184_5_gram42_right.bind (run row12184Orientation.signs 32 0x304143a040b6b073a05240314310649840b6849686b084b064b086b9b6a740b6b986a675b375b075b073b3a2605265324031a6b086b032a06370a2505310431040b6b2a5b0a5a0756075a0526052653264b032a05170a2505310)) = box12184_5_gram44_run0 := by decide +kernel

private def box12184_5_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram44_run0.bind (run row12184Orientation.signs 13 0x304143a040b6b073a05240314310649840b6849686b084b064b0))).map Grid.toRows)
private def box12184_5_gram44_run32 : Option (Grid 12) := box12184_5_gram44_run32Rows.map Grid.ofRows
private theorem box12184_5_gram44_run32_eq : (box12184_5_gram44_run0.bind (run row12184Orientation.signs 13 0x304143a040b6b073a05240314310649840b6849686b084b064b0)) = box12184_5_gram44_run32 := by decide +kernel

private theorem box12184_5_gram44_run : box12184_5_gram42_right.bind (run row12184Orientation.signs 45 0x304143a040b6b073a05240314310649840b6849686b084b064b086b9b6a740b6b986a675b375b075b073b3a2605265324031a6b086b032a06370a2505310431040b6b2a5b0a5a0756075a0526052653264b032a05170a2505310) = box12184_5_gram44_run32 :=
  run_from_eq row12184Orientation.signs 32 13 0x304143a040b6b073a05240314310649840b6849686b084b064b086b9b6a740b6b986a675b375b075b073b3a2605265324031a6b086b032a06370a2505310431040b6b2a5b0a5a0756075a0526052653264b032a05170a2505310 box12184_5_gram44_run0_eq (box12184_5_gram44_run32_eq)

def box12184_5_gram44 : Tree 12 := .close 45 0x304143a040b6b073a05240314310649840b6849686b084b064b086b9b6a740b6b986a675b375b075b073b3a2605265324031a6b086b032a06370a2505310431040b6b2a5b0a5a0756075a0526052653264b032a05170a2505310
private theorem box12184_5_gram44_checked : box12184_5_gram44.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box12184_5_gram44_run (by decide +kernel)

def box12184_5_gram42 : Tree 12 := .split 11 0x86b940316370b0a5b075a07560756052437151707130 0 5 (170938071515905) box12184_5_gram43 box12184_5_gram44
private theorem box12184_5_gram42_checked : box12184_5_gram42.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram40_right = true :=
  Tree.checkToFrom_split_eq box12184_5_gram42_run box12184_5_gram42_left_eq box12184_5_gram42_right_eq box12184_5_gram43_checked box12184_5_gram44_checked

def box12184_5_gram40 : Tree 12 := .split 5 0xb0a5a052a250a075a052 0 7 (137568341385063) box12184_5_gram41 box12184_5_gram42
private theorem box12184_5_gram40_checked : box12184_5_gram40.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram39_left = true :=
  Tree.checkToFrom_split_eq box12184_5_gram40_run box12184_5_gram40_left_eq box12184_5_gram40_right_eq box12184_5_gram41_checked box12184_5_gram42_checked

private def box12184_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram39_right.bind (run row12184Orientation.signs 9 0x6130a0526370a250a0756075a05260525120))).map Grid.toRows)
private def box12184_5_gram45_run0 : Option (Grid 12) := box12184_5_gram45_run0Rows.map Grid.ofRows
private theorem box12184_5_gram45_run0_eq : (box12184_5_gram39_right.bind (run row12184Orientation.signs 9 0x6130a0526370a250a0756075a05260525120)) = box12184_5_gram45_run0 := by decide +kernel

private theorem box12184_5_gram45_run : box12184_5_gram39_right.bind (run row12184Orientation.signs 9 0x6130a0526370a250a0756075a05260525120) = box12184_5_gram45_run0 :=
  box12184_5_gram45_run0_eq

private def box12184_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram45_run0 0 0 0 7 (137568341385063) false).map Grid.toRows)
private def box12184_5_gram45_left : Option (Grid 12) := box12184_5_gram45_leftRows.map Grid.ofRows
private theorem box12184_5_gram45_left_eq : splitChild? row12184Orientation.signs box12184_5_gram45_run0 0 0 0 7 (137568341385063) false = box12184_5_gram45_left := by decide +kernel

private def box12184_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram45_run0 0 0 0 7 (137568341385063) true).map Grid.toRows)
private def box12184_5_gram45_right : Option (Grid 12) := box12184_5_gram45_rightRows.map Grid.ofRows
private theorem box12184_5_gram45_right_eq : splitChild? row12184Orientation.signs box12184_5_gram45_run0 0 0 0 7 (137568341385063) true = box12184_5_gram45_right := by decide +kernel

private def box12184_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram45_left.bind (run row12184Orientation.signs 9 0x64b06370605265714031b0a5437161707130))).map Grid.toRows)
private def box12184_5_gram46_run0 : Option (Grid 12) := box12184_5_gram46_run0Rows.map Grid.ofRows
private theorem box12184_5_gram46_run0_eq : (box12184_5_gram45_left.bind (run row12184Orientation.signs 9 0x64b06370605265714031b0a5437161707130)) = box12184_5_gram46_run0 := by decide +kernel

private theorem box12184_5_gram46_run : box12184_5_gram45_left.bind (run row12184Orientation.signs 9 0x64b06370605265714031b0a5437161707130) = box12184_5_gram46_run0 :=
  box12184_5_gram46_run0_eq

private def box12184_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram46_run0 0 0 0 5 (194315689558708) false).map Grid.toRows)
private def box12184_5_gram46_left : Option (Grid 12) := box12184_5_gram46_leftRows.map Grid.ofRows
private theorem box12184_5_gram46_left_eq : splitChild? row12184Orientation.signs box12184_5_gram46_run0 0 0 0 5 (194315689558708) false = box12184_5_gram46_left := by decide +kernel

private def box12184_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram46_run0 0 0 0 5 (194315689558708) true).map Grid.toRows)
private def box12184_5_gram46_right : Option (Grid 12) := box12184_5_gram46_rightRows.map Grid.ofRows
private theorem box12184_5_gram46_right_eq : splitChild? row12184Orientation.signs box12184_5_gram46_run0 0 0 0 5 (194315689558708) true = box12184_5_gram46_right := by decide +kernel

private def box12184_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram46_left.bind (run row12184Orientation.signs 32 0x61a4a16464b061706498a1b7b6a78496a675b1758694605286b084b064b05170652051b740b684966052653264b140b160716370b170617086b9b986637561b461a4b183a1838173807387b0a6b086b064b086b9a3b7a675b375b07560526532403132a06370431053b740b6b3a5b0a56375a0756052653253703270a25072505310))).map Grid.toRows)
private def box12184_5_gram47_run0 : Option (Grid 12) := box12184_5_gram47_run0Rows.map Grid.ofRows
private theorem box12184_5_gram47_run0_eq : (box12184_5_gram46_left.bind (run row12184Orientation.signs 32 0x61a4a16464b061706498a1b7b6a78496a675b1758694605286b084b064b05170652051b740b684966052653264b140b160716370b170617086b9b986637561b461a4b183a1838173807387b0a6b086b064b086b9a3b7a675b375b07560526532403132a06370431053b740b6b3a5b0a56375a0756052653253703270a25072505310)) = box12184_5_gram47_run0 := by decide +kernel

private def box12184_5_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram47_run0.bind (run row12184Orientation.signs 32 0x61a4a16464b061706498a1b7b6a78496a675b1758694605286b084b064b05170652051b740b684966052653264b140b160716370b170617086b9b986637561b461a4))).map Grid.toRows)
private def box12184_5_gram47_run32 : Option (Grid 12) := box12184_5_gram47_run32Rows.map Grid.ofRows
private theorem box12184_5_gram47_run32_eq : (box12184_5_gram47_run0.bind (run row12184Orientation.signs 32 0x61a4a16464b061706498a1b7b6a78496a675b1758694605286b084b064b05170652051b740b684966052653264b140b160716370b170617086b9b986637561b461a4)) = box12184_5_gram47_run32 := by decide +kernel

private def box12184_5_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram47_run32.bind (run row12184Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box12184_5_gram47_run64 : Option (Grid 12) := box12184_5_gram47_run64Rows.map Grid.ofRows
private theorem box12184_5_gram47_run64_eq : (box12184_5_gram47_run32.bind (run row12184Orientation.signs 1 0x61a4)) = box12184_5_gram47_run64 := by decide +kernel

private theorem box12184_5_gram47_run : box12184_5_gram46_left.bind (run row12184Orientation.signs 65 0x61a4a16464b061706498a1b7b6a78496a675b1758694605286b084b064b05170652051b740b684966052653264b140b160716370b170617086b9b986637561b461a4b183a1838173807387b0a6b086b064b086b9a3b7a675b375b07560526532403132a06370431053b740b6b3a5b0a56375a0756052653253703270a25072505310) = box12184_5_gram47_run64 :=
  run_from_eq row12184Orientation.signs 32 33 0x61a4a16464b061706498a1b7b6a78496a675b1758694605286b084b064b05170652051b740b684966052653264b140b160716370b170617086b9b986637561b461a4b183a1838173807387b0a6b086b064b086b9a3b7a675b375b07560526532403132a06370431053b740b6b3a5b0a56375a0756052653253703270a25072505310 box12184_5_gram47_run0_eq (run_from_eq row12184Orientation.signs 32 1 0x61a4a16464b061706498a1b7b6a78496a675b1758694605286b084b064b05170652051b740b684966052653264b140b160716370b170617086b9b986637561b461a4 box12184_5_gram47_run32_eq (box12184_5_gram47_run64_eq))

def box12184_5_gram47 : Tree 12 := .close 65 0x61a4a16464b061706498a1b7b6a78496a675b1758694605286b084b064b05170652051b740b684966052653264b140b160716370b170617086b9b986637561b461a4b183a1838173807387b0a6b086b064b086b9a3b7a675b375b07560526532403132a06370431053b740b6b3a5b0a56375a0756052653253703270a25072505310
private theorem box12184_5_gram47_checked : box12184_5_gram47.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram46_left = true :=
  Tree.checkToFrom_close_eq box12184_5_gram47_run (by decide +kernel)

private def box12184_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram46_right.bind (run row12184Orientation.signs 32 0xa164a142a64161706498a1b742b6849661a486946052b142a14286b084b064b06520b6a742b640b68496a2b5b2a5b0a5a67542a3a0526052403186b064b0b2a065204310421086b9b6a740b6b986a2b5b2a5b0a5a675a05260526071403186b064b06520431086b9b6a740b6a2b5a67561b461a4b1a26052403164b0b2a061702170a1306520431072bab6a740b6b176b2a5b0a5a675a05260524031a6b032a06170a2506520431040b6b0a5b1756175b075a0756075a052605242a065705170a2507250))).map Grid.toRows)
private def box12184_5_gram48_run0 : Option (Grid 12) := box12184_5_gram48_run0Rows.map Grid.ofRows
private theorem box12184_5_gram48_run0_eq : (box12184_5_gram46_right.bind (run row12184Orientation.signs 32 0xa164a142a64161706498a1b742b6849661a486946052b142a14286b084b064b06520b6a742b640b68496a2b5b2a5b0a5a67542a3a0526052403186b064b0b2a065204310421086b9b6a740b6b986a2b5b2a5b0a5a675a05260526071403186b064b06520431086b9b6a740b6a2b5a67561b461a4b1a26052403164b0b2a061702170a1306520431072bab6a740b6b176b2a5b0a5a675a05260524031a6b032a06170a2506520431040b6b0a5b1756175b075a0756075a052605242a065705170a2507250)) = box12184_5_gram48_run0 := by decide +kernel

private def box12184_5_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram48_run0.bind (run row12184Orientation.signs 32 0xa164a142a64161706498a1b742b6849661a486946052b142a14286b084b064b06520b6a742b640b68496a2b5b2a5b0a5a67542a3a0526052403186b064b0b2a065204310421086b9b6a740b6b986a2b5b2a5b0a5a675a05260526071403186b064b06520431086b9b6a740b6a2b5a67561b461a4b1a26052403164b0b2a061702170a130))).map Grid.toRows)
private def box12184_5_gram48_run32 : Option (Grid 12) := box12184_5_gram48_run32Rows.map Grid.ofRows
private theorem box12184_5_gram48_run32_eq : (box12184_5_gram48_run0.bind (run row12184Orientation.signs 32 0xa164a142a64161706498a1b742b6849661a486946052b142a14286b084b064b06520b6a742b640b68496a2b5b2a5b0a5a67542a3a0526052403186b064b0b2a065204310421086b9b6a740b6b986a2b5b2a5b0a5a675a05260526071403186b064b06520431086b9b6a740b6a2b5a67561b461a4b1a26052403164b0b2a061702170a130)) = box12184_5_gram48_run32 := by decide +kernel

private def box12184_5_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram48_run32.bind (run row12184Orientation.signs 32 0xa164a142a64161706498a1b742b6849661a486946052b142a14286b084b064b06520b6a742b640b68496a2b5b2a5b0a5a67542a3a0526052403186b064b0b2a065204310))).map Grid.toRows)
private def box12184_5_gram48_run64 : Option (Grid 12) := box12184_5_gram48_run64Rows.map Grid.ofRows
private theorem box12184_5_gram48_run64_eq : (box12184_5_gram48_run32.bind (run row12184Orientation.signs 32 0xa164a142a64161706498a1b742b6849661a486946052b142a14286b084b064b06520b6a742b640b68496a2b5b2a5b0a5a67542a3a0526052403186b064b0b2a065204310)) = box12184_5_gram48_run64 := by decide +kernel

private def box12184_5_gram48_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram48_run64.bind (run row12184Orientation.signs 2 0xa164a142))).map Grid.toRows)
private def box12184_5_gram48_run96 : Option (Grid 12) := box12184_5_gram48_run96Rows.map Grid.ofRows
private theorem box12184_5_gram48_run96_eq : (box12184_5_gram48_run64.bind (run row12184Orientation.signs 2 0xa164a142)) = box12184_5_gram48_run96 := by decide +kernel

private theorem box12184_5_gram48_run : box12184_5_gram46_right.bind (run row12184Orientation.signs 98 0xa164a142a64161706498a1b742b6849661a486946052b142a14286b084b064b06520b6a742b640b68496a2b5b2a5b0a5a67542a3a0526052403186b064b0b2a065204310421086b9b6a740b6b986a2b5b2a5b0a5a675a05260526071403186b064b06520431086b9b6a740b6a2b5a67561b461a4b1a26052403164b0b2a061702170a1306520431072bab6a740b6b176b2a5b0a5a675a05260524031a6b032a06170a2506520431040b6b0a5b1756175b075a0756075a052605242a065705170a2507250) = box12184_5_gram48_run96 :=
  run_from_eq row12184Orientation.signs 32 66 0xa164a142a64161706498a1b742b6849661a486946052b142a14286b084b064b06520b6a742b640b68496a2b5b2a5b0a5a67542a3a0526052403186b064b0b2a065204310421086b9b6a740b6b986a2b5b2a5b0a5a675a05260526071403186b064b06520431086b9b6a740b6a2b5a67561b461a4b1a26052403164b0b2a061702170a1306520431072bab6a740b6b176b2a5b0a5a675a05260524031a6b032a06170a2506520431040b6b0a5b1756175b075a0756075a052605242a065705170a2507250 box12184_5_gram48_run0_eq (run_from_eq row12184Orientation.signs 32 34 0xa164a142a64161706498a1b742b6849661a486946052b142a14286b084b064b06520b6a742b640b68496a2b5b2a5b0a5a67542a3a0526052403186b064b0b2a065204310421086b9b6a740b6b986a2b5b2a5b0a5a675a05260526071403186b064b06520431086b9b6a740b6a2b5a67561b461a4b1a26052403164b0b2a061702170a130 box12184_5_gram48_run32_eq (run_from_eq row12184Orientation.signs 32 2 0xa164a142a64161706498a1b742b6849661a486946052b142a14286b084b064b06520b6a742b640b68496a2b5b2a5b0a5a67542a3a0526052403186b064b0b2a065204310 box12184_5_gram48_run64_eq (box12184_5_gram48_run96_eq)))

def box12184_5_gram48 : Tree 12 := .close 98 0xa164a142a64161706498a1b742b6849661a486946052b142a14286b084b064b06520b6a742b640b68496a2b5b2a5b0a5a67542a3a0526052403186b064b0b2a065204310421086b9b6a740b6b986a2b5b2a5b0a5a675a05260526071403186b064b06520431086b9b6a740b6a2b5a67561b461a4b1a26052403164b0b2a061702170a1306520431072bab6a740b6b176b2a5b0a5a675a05260524031a6b032a06170a2506520431040b6b0a5b1756175b075a0756075a052605242a065705170a2507250
private theorem box12184_5_gram48_checked : box12184_5_gram48.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram46_right = true :=
  Tree.checkToFrom_close_eq box12184_5_gram48_run (by decide +kernel)

def box12184_5_gram46 : Tree 12 := .split 9 0x64b06370605265714031b0a5437161707130 0 5 (194315689558708) box12184_5_gram47 box12184_5_gram48
private theorem box12184_5_gram46_checked : box12184_5_gram46.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram45_left = true :=
  Tree.checkToFrom_split_eq box12184_5_gram46_run box12184_5_gram46_left_eq box12184_5_gram46_right_eq box12184_5_gram47_checked box12184_5_gram48_checked

private def box12184_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram45_right.bind (run row12184Orientation.signs 32 0x304143a040b6b0a5a07550a26052a041403164b043a0a13065204310b6a740b6a2b5b2a5b0a5a675b075a07550a2a0526052403164b0b2a065204310b6a740b6a2b5b2a5b0a5a675a07550a2a0526052403164b0b2a065204310b6a740b6a2b5b2a5b0a5a675a07550a2a05260524031a6b0b2a0a2506520b0a5b075a0756075a052605243716570a2507130))).map Grid.toRows)
private def box12184_5_gram49_run0 : Option (Grid 12) := box12184_5_gram49_run0Rows.map Grid.ofRows
private theorem box12184_5_gram49_run0_eq : (box12184_5_gram45_right.bind (run row12184Orientation.signs 32 0x304143a040b6b0a5a07550a26052a041403164b043a0a13065204310b6a740b6a2b5b2a5b0a5a675b075a07550a2a0526052403164b0b2a065204310b6a740b6a2b5b2a5b0a5a675a07550a2a0526052403164b0b2a065204310b6a740b6a2b5b2a5b0a5a675a07550a2a05260524031a6b0b2a0a2506520b0a5b075a0756075a052605243716570a2507130)) = box12184_5_gram49_run0 := by decide +kernel

private def box12184_5_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram49_run0.bind (run row12184Orientation.signs 32 0x304143a040b6b0a5a07550a26052a041403164b043a0a13065204310b6a740b6a2b5b2a5b0a5a675b075a07550a2a0526052403164b0b2a065204310b6a740b6a2b5b2a5b0a5a675a07550a2))).map Grid.toRows)
private def box12184_5_gram49_run32 : Option (Grid 12) := box12184_5_gram49_run32Rows.map Grid.ofRows
private theorem box12184_5_gram49_run32_eq : (box12184_5_gram49_run0.bind (run row12184Orientation.signs 32 0x304143a040b6b0a5a07550a26052a041403164b043a0a13065204310b6a740b6a2b5b2a5b0a5a675b075a07550a2a0526052403164b0b2a065204310b6a740b6a2b5b2a5b0a5a675a07550a2)) = box12184_5_gram49_run32 := by decide +kernel

private def box12184_5_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram49_run32.bind (run row12184Orientation.signs 6 0x304143a040b6b0a5a07550a2))).map Grid.toRows)
private def box12184_5_gram49_run64 : Option (Grid 12) := box12184_5_gram49_run64Rows.map Grid.ofRows
private theorem box12184_5_gram49_run64_eq : (box12184_5_gram49_run32.bind (run row12184Orientation.signs 6 0x304143a040b6b0a5a07550a2)) = box12184_5_gram49_run64 := by decide +kernel

private theorem box12184_5_gram49_run : box12184_5_gram45_right.bind (run row12184Orientation.signs 70 0x304143a040b6b0a5a07550a26052a041403164b043a0a13065204310b6a740b6a2b5b2a5b0a5a675b075a07550a2a0526052403164b0b2a065204310b6a740b6a2b5b2a5b0a5a675a07550a2a0526052403164b0b2a065204310b6a740b6a2b5b2a5b0a5a675a07550a2a05260524031a6b0b2a0a2506520b0a5b075a0756075a052605243716570a2507130) = box12184_5_gram49_run64 :=
  run_from_eq row12184Orientation.signs 32 38 0x304143a040b6b0a5a07550a26052a041403164b043a0a13065204310b6a740b6a2b5b2a5b0a5a675b075a07550a2a0526052403164b0b2a065204310b6a740b6a2b5b2a5b0a5a675a07550a2a0526052403164b0b2a065204310b6a740b6a2b5b2a5b0a5a675a07550a2a05260524031a6b0b2a0a2506520b0a5b075a0756075a052605243716570a2507130 box12184_5_gram49_run0_eq (run_from_eq row12184Orientation.signs 32 6 0x304143a040b6b0a5a07550a26052a041403164b043a0a13065204310b6a740b6a2b5b2a5b0a5a675b075a07550a2a0526052403164b0b2a065204310b6a740b6a2b5b2a5b0a5a675a07550a2 box12184_5_gram49_run32_eq (box12184_5_gram49_run64_eq))

def box12184_5_gram49 : Tree 12 := .close 70 0x304143a040b6b0a5a07550a26052a041403164b043a0a13065204310b6a740b6a2b5b2a5b0a5a675b075a07550a2a0526052403164b0b2a065204310b6a740b6a2b5b2a5b0a5a675a07550a2a0526052403164b0b2a065204310b6a740b6a2b5b2a5b0a5a675a07550a2a05260524031a6b0b2a0a2506520b0a5b075a0756075a052605243716570a2507130
private theorem box12184_5_gram49_checked : box12184_5_gram49.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box12184_5_gram49_run (by decide +kernel)

def box12184_5_gram45 : Tree 12 := .split 9 0x6130a0526370a250a0756075a05260525120 0 7 (137568341385063) box12184_5_gram46 box12184_5_gram49
private theorem box12184_5_gram45_checked : box12184_5_gram45.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram39_right = true :=
  Tree.checkToFrom_split_eq box12184_5_gram45_run box12184_5_gram45_left_eq box12184_5_gram45_right_eq box12184_5_gram46_checked box12184_5_gram49_checked

def box12184_5_gram39 : Tree 12 := .split 0 0x0 0 5 (182626880537307) box12184_5_gram40 box12184_5_gram45
private theorem box12184_5_gram39_checked : box12184_5_gram39.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram38_left = true :=
  Tree.checkToFrom_split_eq box12184_5_gram39_run box12184_5_gram39_left_eq box12184_5_gram39_right_eq box12184_5_gram40_checked box12184_5_gram45_checked

private def box12184_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram38_right.bind (run row12184Orientation.signs 5 0xa05260526075a0735170))).map Grid.toRows)
private def box12184_5_gram50_run0 : Option (Grid 12) := box12184_5_gram50_run0Rows.map Grid.ofRows
private theorem box12184_5_gram50_run0_eq : (box12184_5_gram38_right.bind (run row12184Orientation.signs 5 0xa05260526075a0735170)) = box12184_5_gram50_run0 := by decide +kernel

private theorem box12184_5_gram50_run : box12184_5_gram38_right.bind (run row12184Orientation.signs 5 0xa05260526075a0735170) = box12184_5_gram50_run0 :=
  box12184_5_gram50_run0_eq

private def box12184_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram50_run0 0 0 0 5 (182626880537307) false).map Grid.toRows)
private def box12184_5_gram50_left : Option (Grid 12) := box12184_5_gram50_leftRows.map Grid.ofRows
private theorem box12184_5_gram50_left_eq : splitChild? row12184Orientation.signs box12184_5_gram50_run0 0 0 0 5 (182626880537307) false = box12184_5_gram50_left := by decide +kernel

private def box12184_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram50_run0 0 0 0 5 (182626880537307) true).map Grid.toRows)
private def box12184_5_gram50_right : Option (Grid 12) := box12184_5_gram50_rightRows.map Grid.ofRows
private theorem box12184_5_gram50_right_eq : splitChild? row12184Orientation.signs box12184_5_gram50_run0 0 0 0 5 (182626880537307) true = box12184_5_gram50_right := by decide +kernel

private def box12184_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram50_left.bind (run row12184Orientation.signs 32 0x304143a0409890b690a4b980a98090b6904184a0b980b0a591a490a480a39062a052605240a1a980a130652092b8a3b740b6b986b2a5b0a5b37580a3a2539062a052904164b082a032a0536086b992b8a3b7b986b2a5b375637580a3a253a05240a186b082a032a05360a13086b9a3b753b7b6a7b0a5a675b375637580a3a253b3a2a052605232a05360a2506520a6b56375a075a0526052a25065205310))).map Grid.toRows)
private def box12184_5_gram51_run0 : Option (Grid 12) := box12184_5_gram51_run0Rows.map Grid.ofRows
private theorem box12184_5_gram51_run0_eq : (box12184_5_gram50_left.bind (run row12184Orientation.signs 32 0x304143a0409890b690a4b980a98090b6904184a0b980b0a591a490a480a39062a052605240a1a980a130652092b8a3b740b6b986b2a5b0a5b37580a3a2539062a052904164b082a032a0536086b992b8a3b7b986b2a5b375637580a3a253a05240a186b082a032a05360a13086b9a3b753b7b6a7b0a5a675b375637580a3a253b3a2a052605232a05360a2506520a6b56375a075a0526052a25065205310)) = box12184_5_gram51_run0 := by decide +kernel

private def box12184_5_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram51_run0.bind (run row12184Orientation.signs 32 0x304143a0409890b690a4b980a98090b6904184a0b980b0a591a490a480a39062a052605240a1a980a130652092b8a3b740b6b986b2a5b0a5b37580a3a2539062a052904164b082a032a0536086b992b8a3b7b986b2a5b375637580a3a253))).map Grid.toRows)
private def box12184_5_gram51_run32 : Option (Grid 12) := box12184_5_gram51_run32Rows.map Grid.ofRows
private theorem box12184_5_gram51_run32_eq : (box12184_5_gram51_run0.bind (run row12184Orientation.signs 32 0x304143a0409890b690a4b980a98090b6904184a0b980b0a591a490a480a39062a052605240a1a980a130652092b8a3b740b6b986b2a5b0a5b37580a3a2539062a052904164b082a032a0536086b992b8a3b7b986b2a5b375637580a3a253)) = box12184_5_gram51_run32 := by decide +kernel

private def box12184_5_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram51_run32.bind (run row12184Orientation.signs 15 0x304143a0409890b690a4b980a98090b6904184a0b980b0a591a490a480a3))).map Grid.toRows)
private def box12184_5_gram51_run64 : Option (Grid 12) := box12184_5_gram51_run64Rows.map Grid.ofRows
private theorem box12184_5_gram51_run64_eq : (box12184_5_gram51_run32.bind (run row12184Orientation.signs 15 0x304143a0409890b690a4b980a98090b6904184a0b980b0a591a490a480a3)) = box12184_5_gram51_run64 := by decide +kernel

private theorem box12184_5_gram51_run : box12184_5_gram50_left.bind (run row12184Orientation.signs 79 0x304143a0409890b690a4b980a98090b6904184a0b980b0a591a490a480a39062a052605240a1a980a130652092b8a3b740b6b986b2a5b0a5b37580a3a2539062a052904164b082a032a0536086b992b8a3b7b986b2a5b375637580a3a253a05240a186b082a032a05360a13086b9a3b753b7b6a7b0a5a675b375637580a3a253b3a2a052605232a05360a2506520a6b56375a075a0526052a25065205310) = box12184_5_gram51_run64 :=
  run_from_eq row12184Orientation.signs 32 47 0x304143a0409890b690a4b980a98090b6904184a0b980b0a591a490a480a39062a052605240a1a980a130652092b8a3b740b6b986b2a5b0a5b37580a3a2539062a052904164b082a032a0536086b992b8a3b7b986b2a5b375637580a3a253a05240a186b082a032a05360a13086b9a3b753b7b6a7b0a5a675b375637580a3a253b3a2a052605232a05360a2506520a6b56375a075a0526052a25065205310 box12184_5_gram51_run0_eq (run_from_eq row12184Orientation.signs 32 15 0x304143a0409890b690a4b980a98090b6904184a0b980b0a591a490a480a39062a052605240a1a980a130652092b8a3b740b6b986b2a5b0a5b37580a3a2539062a052904164b082a032a0536086b992b8a3b7b986b2a5b375637580a3a253 box12184_5_gram51_run32_eq (box12184_5_gram51_run64_eq))

def box12184_5_gram51 : Tree 12 := .close 79 0x304143a0409890b690a4b980a98090b6904184a0b980b0a591a490a480a39062a052605240a1a980a130652092b8a3b740b6b986b2a5b0a5b37580a3a2539062a052904164b082a032a0536086b992b8a3b7b986b2a5b375637580a3a253a05240a186b082a032a05360a13086b9a3b753b7b6a7b0a5a675b375637580a3a253b3a2a052605232a05360a2506520a6b56375a075a0526052a25065205310
private theorem box12184_5_gram51_checked : box12184_5_gram51.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram50_left = true :=
  Tree.checkToFrom_close_eq box12184_5_gram51_run (by decide +kernel)

private def box12184_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram50_right.bind (run row12184Orientation.signs 3 0x607560526570))).map Grid.toRows)
private def box12184_5_gram52_run0 : Option (Grid 12) := box12184_5_gram52_run0Rows.map Grid.ofRows
private theorem box12184_5_gram52_run0_eq : (box12184_5_gram50_right.bind (run row12184Orientation.signs 3 0x607560526570)) = box12184_5_gram52_run0 := by decide +kernel

private theorem box12184_5_gram52_run : box12184_5_gram50_right.bind (run row12184Orientation.signs 3 0x607560526570) = box12184_5_gram52_run0 :=
  box12184_5_gram52_run0_eq

def box12184_5_gram52 : Tree 12 := .close 3 0x607560526570
private theorem box12184_5_gram52_checked : box12184_5_gram52.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram50_right = true :=
  Tree.checkToFrom_close_eq box12184_5_gram52_run (by decide +kernel)

def box12184_5_gram50 : Tree 12 := .split 5 0xa05260526075a0735170 0 5 (182626880537307) box12184_5_gram51 box12184_5_gram52
private theorem box12184_5_gram50_checked : box12184_5_gram50.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram38_right = true :=
  Tree.checkToFrom_split_eq box12184_5_gram50_run box12184_5_gram50_left_eq box12184_5_gram50_right_eq box12184_5_gram51_checked box12184_5_gram52_checked

def box12184_5_gram38 : Tree 12 := .split 0 0x0 0 7 (160380393783412) box12184_5_gram39 box12184_5_gram50
theorem box12184_5_gram38_checked : box12184_5_gram38.checkToFrom row12184Orientation.signs (fun _ => false) box12184_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box12184_5_gram38_run box12184_5_gram38_left_eq box12184_5_gram38_right_eq box12184_5_gram39_checked box12184_5_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
