module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box11.Bounds

/-! # Gram checks for row 29675 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram2_right.bind (run row29675Orientation.signs 1 0x8740))).map Grid.toRows)
private def box29675_11_gram36_run0 : Option (Grid 12) := box29675_11_gram36_run0Rows.map Grid.ofRows
private theorem box29675_11_gram36_run0_eq : (box29675_11_gram2_right.bind (run row29675Orientation.signs 1 0x8740)) = box29675_11_gram36_run0 := by decide +kernel

private theorem box29675_11_gram36_run : box29675_11_gram2_right.bind (run row29675Orientation.signs 1 0x8740) = box29675_11_gram36_run0 :=
  box29675_11_gram36_run0_eq

private def box29675_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram36_run0 0 0 1 8 (-69936830080711) false).map Grid.toRows)
private def box29675_11_gram36_left : Option (Grid 12) := box29675_11_gram36_leftRows.map Grid.ofRows
private theorem box29675_11_gram36_left_eq : splitChild? row29675Orientation.signs box29675_11_gram36_run0 0 0 1 8 (-69936830080711) false = box29675_11_gram36_left := by decide +kernel

private def box29675_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram36_run0 0 0 1 8 (-69936830080711) true).map Grid.toRows)
private def box29675_11_gram36_right : Option (Grid 12) := box29675_11_gram36_rightRows.map Grid.ofRows
private theorem box29675_11_gram36_right_eq : splitChild? row29675Orientation.signs box29675_11_gram36_run0 0 0 1 8 (-69936830080711) true = box29675_11_gram36_right := by decide +kernel

private def box29675_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram36_left.bind (run row29675Orientation.signs 4 0xb1857184b8919081))).map Grid.toRows)
private def box29675_11_gram37_run0 : Option (Grid 12) := box29675_11_gram37_run0Rows.map Grid.ofRows
private theorem box29675_11_gram37_run0_eq : (box29675_11_gram36_left.bind (run row29675Orientation.signs 4 0xb1857184b8919081)) = box29675_11_gram37_run0 := by decide +kernel

private theorem box29675_11_gram37_run : box29675_11_gram36_left.bind (run row29675Orientation.signs 4 0xb1857184b8919081) = box29675_11_gram37_run0 :=
  box29675_11_gram37_run0_eq

private def box29675_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram37_run0 0 0 0 8 (158435360670376) false).map Grid.toRows)
private def box29675_11_gram37_left : Option (Grid 12) := box29675_11_gram37_leftRows.map Grid.ofRows
private theorem box29675_11_gram37_left_eq : splitChild? row29675Orientation.signs box29675_11_gram37_run0 0 0 0 8 (158435360670376) false = box29675_11_gram37_left := by decide +kernel

private def box29675_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram37_run0 0 0 0 8 (158435360670376) true).map Grid.toRows)
private def box29675_11_gram37_right : Option (Grid 12) := box29675_11_gram37_rightRows.map Grid.ofRows
private theorem box29675_11_gram37_right_eq : splitChild? row29675Orientation.signs box29675_11_gram37_run0 0 0 0 8 (158435360670376) true = box29675_11_gram37_right := by decide +kernel

private def box29675_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram37_left.bind (run row29675Orientation.signs 1 0x7082))).map Grid.toRows)
private def box29675_11_gram38_run0 : Option (Grid 12) := box29675_11_gram38_run0Rows.map Grid.ofRows
private theorem box29675_11_gram38_run0_eq : (box29675_11_gram37_left.bind (run row29675Orientation.signs 1 0x7082)) = box29675_11_gram38_run0 := by decide +kernel

private theorem box29675_11_gram38_run : box29675_11_gram37_left.bind (run row29675Orientation.signs 1 0x7082) = box29675_11_gram38_run0 :=
  box29675_11_gram38_run0_eq

private def box29675_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram38_run0 0 0 0 8 (137061761510885) false).map Grid.toRows)
private def box29675_11_gram38_left : Option (Grid 12) := box29675_11_gram38_leftRows.map Grid.ofRows
private theorem box29675_11_gram38_left_eq : splitChild? row29675Orientation.signs box29675_11_gram38_run0 0 0 0 8 (137061761510885) false = box29675_11_gram38_left := by decide +kernel

private def box29675_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram38_run0 0 0 0 8 (137061761510885) true).map Grid.toRows)
private def box29675_11_gram38_right : Option (Grid 12) := box29675_11_gram38_rightRows.map Grid.ofRows
private theorem box29675_11_gram38_right_eq : splitChild? row29675Orientation.signs box29675_11_gram38_run0 0 0 0 8 (137061761510885) true = box29675_11_gram38_right := by decide +kernel

private theorem box29675_11_gram39_run : box29675_11_gram38_left.bind (run row29675Orientation.signs 0 0x0) = box29675_11_gram38_left :=
  run_from_zero row29675Orientation.signs 0 box29675_11_gram38_left

private def box29675_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram38_left 0 0 1 8 (-87383906424809) false).map Grid.toRows)
private def box29675_11_gram39_left : Option (Grid 12) := box29675_11_gram39_leftRows.map Grid.ofRows
private theorem box29675_11_gram39_left_eq : splitChild? row29675Orientation.signs box29675_11_gram38_left 0 0 1 8 (-87383906424809) false = box29675_11_gram39_left := by decide +kernel

private def box29675_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram38_left 0 0 1 8 (-87383906424809) true).map Grid.toRows)
private def box29675_11_gram39_right : Option (Grid 12) := box29675_11_gram39_rightRows.map Grid.ofRows
private theorem box29675_11_gram39_right_eq : splitChild? row29675Orientation.signs box29675_11_gram38_left 0 0 1 8 (-87383906424809) true = box29675_11_gram39_right := by decide +kernel

private def box29675_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram39_left.bind (run row29675Orientation.signs 1 0x3081))).map Grid.toRows)
private def box29675_11_gram40_run0 : Option (Grid 12) := box29675_11_gram40_run0Rows.map Grid.ofRows
private theorem box29675_11_gram40_run0_eq : (box29675_11_gram39_left.bind (run row29675Orientation.signs 1 0x3081)) = box29675_11_gram40_run0 := by decide +kernel

private theorem box29675_11_gram40_run : box29675_11_gram39_left.bind (run row29675Orientation.signs 1 0x3081) = box29675_11_gram40_run0 :=
  box29675_11_gram40_run0_eq

def box29675_11_gram40 : Tree 12 := .close 1 0x3081
private theorem box29675_11_gram40_checked : box29675_11_gram40.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box29675_11_gram40_run (by decide +kernel)

private def box29675_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram39_right.bind (run row29675Orientation.signs 7 0xa541a174a4704350b48554815081))).map Grid.toRows)
private def box29675_11_gram41_run0 : Option (Grid 12) := box29675_11_gram41_run0Rows.map Grid.ofRows
private theorem box29675_11_gram41_run0_eq : (box29675_11_gram39_right.bind (run row29675Orientation.signs 7 0xa541a174a4704350b48554815081)) = box29675_11_gram41_run0 := by decide +kernel

private theorem box29675_11_gram41_run : box29675_11_gram39_right.bind (run row29675Orientation.signs 7 0xa541a174a4704350b48554815081) = box29675_11_gram41_run0 :=
  box29675_11_gram41_run0_eq

private def box29675_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram41_run0 0 0 0 8 (126374961931139) false).map Grid.toRows)
private def box29675_11_gram41_left : Option (Grid 12) := box29675_11_gram41_leftRows.map Grid.ofRows
private theorem box29675_11_gram41_left_eq : splitChild? row29675Orientation.signs box29675_11_gram41_run0 0 0 0 8 (126374961931139) false = box29675_11_gram41_left := by decide +kernel

private def box29675_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram41_run0 0 0 0 8 (126374961931139) true).map Grid.toRows)
private def box29675_11_gram41_right : Option (Grid 12) := box29675_11_gram41_rightRows.map Grid.ofRows
private theorem box29675_11_gram41_right_eq : splitChild? row29675Orientation.signs box29675_11_gram41_run0 0 0 0 8 (126374961931139) true = box29675_11_gram41_right := by decide +kernel

private def box29675_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram41_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_11_gram42_run0 : Option (Grid 12) := box29675_11_gram42_run0Rows.map Grid.ofRows
private theorem box29675_11_gram42_run0_eq : (box29675_11_gram41_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_11_gram42_run0 := by decide +kernel

private theorem box29675_11_gram42_run : box29675_11_gram41_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_11_gram42_run0 :=
  box29675_11_gram42_run0_eq

private def box29675_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram42_run0 0 0 1 8 (-78660368252760) false).map Grid.toRows)
private def box29675_11_gram42_left : Option (Grid 12) := box29675_11_gram42_leftRows.map Grid.ofRows
private theorem box29675_11_gram42_left_eq : splitChild? row29675Orientation.signs box29675_11_gram42_run0 0 0 1 8 (-78660368252760) false = box29675_11_gram42_left := by decide +kernel

private def box29675_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram42_run0 0 0 1 8 (-78660368252760) true).map Grid.toRows)
private def box29675_11_gram42_right : Option (Grid 12) := box29675_11_gram42_rightRows.map Grid.ofRows
private theorem box29675_11_gram42_right_eq : splitChild? row29675Orientation.signs box29675_11_gram42_run0 0 0 1 8 (-78660368252760) true = box29675_11_gram42_right := by decide +kernel

private def box29675_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram42_left.bind (run row29675Orientation.signs 22 0xb7a6b09471847681ba40874042314031b485b185b094718461832183b8915481438190815081328061808310))).map Grid.toRows)
private def box29675_11_gram43_run0 : Option (Grid 12) := box29675_11_gram43_run0Rows.map Grid.ofRows
private theorem box29675_11_gram43_run0_eq : (box29675_11_gram42_left.bind (run row29675Orientation.signs 22 0xb7a6b09471847681ba40874042314031b485b185b094718461832183b8915481438190815081328061808310)) = box29675_11_gram43_run0 := by decide +kernel

private theorem box29675_11_gram43_run : box29675_11_gram42_left.bind (run row29675Orientation.signs 22 0xb7a6b09471847681ba40874042314031b485b185b094718461832183b8915481438190815081328061808310) = box29675_11_gram43_run0 :=
  box29675_11_gram43_run0_eq

private def box29675_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram43_run0 0 0 0 8 (121031562141266) false).map Grid.toRows)
private def box29675_11_gram43_left : Option (Grid 12) := box29675_11_gram43_leftRows.map Grid.ofRows
private theorem box29675_11_gram43_left_eq : splitChild? row29675Orientation.signs box29675_11_gram43_run0 0 0 0 8 (121031562141266) false = box29675_11_gram43_left := by decide +kernel

private def box29675_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram43_run0 0 0 0 8 (121031562141266) true).map Grid.toRows)
private def box29675_11_gram43_right : Option (Grid 12) := box29675_11_gram43_rightRows.map Grid.ofRows
private theorem box29675_11_gram43_right_eq : splitChild? row29675Orientation.signs box29675_11_gram43_run0 0 0 0 8 (121031562141266) true = box29675_11_gram43_right := by decide +kernel

private def box29675_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram43_left.bind (run row29675Orientation.signs 32 0x21b6b275b17561848672b7a075a076806480b740a54064a7a5b6b485b075758465b260b26572b052b85175b0a4b07680b870a470b2508740b7a6b485b175b0755283b851534140317680b750b7a67584718464326032b781438176804280328087408310))).map Grid.toRows)
private def box29675_11_gram44_run0 : Option (Grid 12) := box29675_11_gram44_run0Rows.map Grid.ofRows
private theorem box29675_11_gram44_run0_eq : (box29675_11_gram43_left.bind (run row29675Orientation.signs 32 0x21b6b275b17561848672b7a075a076806480b740a54064a7a5b6b485b075758465b260b26572b052b85175b0a4b07680b870a470b2508740b7a6b485b175b0755283b851534140317680b750b7a67584718464326032b781438176804280328087408310)) = box29675_11_gram44_run0 := by decide +kernel

private def box29675_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram44_run0.bind (run row29675Orientation.signs 18 0x21b6b275b17561848672b7a075a076806480b740a54064a7a5b6b485b075758465b260b2))).map Grid.toRows)
private def box29675_11_gram44_run32 : Option (Grid 12) := box29675_11_gram44_run32Rows.map Grid.ofRows
private theorem box29675_11_gram44_run32_eq : (box29675_11_gram44_run0.bind (run row29675Orientation.signs 18 0x21b6b275b17561848672b7a075a076806480b740a54064a7a5b6b485b075758465b260b2)) = box29675_11_gram44_run32 := by decide +kernel

private theorem box29675_11_gram44_run : box29675_11_gram43_left.bind (run row29675Orientation.signs 50 0x21b6b275b17561848672b7a075a076806480b740a54064a7a5b6b485b075758465b260b26572b052b85175b0a4b07680b870a470b2508740b7a6b485b175b0755283b851534140317680b750b7a67584718464326032b781438176804280328087408310) = box29675_11_gram44_run32 :=
  run_from_eq row29675Orientation.signs 32 18 0x21b6b275b17561848672b7a075a076806480b740a54064a7a5b6b485b075758465b260b26572b052b85175b0a4b07680b870a470b2508740b7a6b485b175b0755283b851534140317680b750b7a67584718464326032b781438176804280328087408310 box29675_11_gram44_run0_eq (box29675_11_gram44_run32_eq)

def box29675_11_gram44 : Tree 12 := .close 50 0x21b6b275b17561848672b7a075a076806480b740a54064a7a5b6b485b075758465b260b26572b052b85175b0a4b07680b870a470b2508740b7a6b485b175b0755283b851534140317680b750b7a67584718464326032b781438176804280328087408310
private theorem box29675_11_gram44_checked : box29675_11_gram44.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box29675_11_gram44_run (by decide +kernel)

private def box29675_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram43_right.bind (run row29675Orientation.signs 24 0xb275b274b752423175b0b7a0b4a04280a470b750b450b250b075b0947584528390837082b78143815081218087408310))).map Grid.toRows)
private def box29675_11_gram45_run0 : Option (Grid 12) := box29675_11_gram45_run0Rows.map Grid.ofRows
private theorem box29675_11_gram45_run0_eq : (box29675_11_gram43_right.bind (run row29675Orientation.signs 24 0xb275b274b752423175b0b7a0b4a04280a470b750b450b250b075b0947584528390837082b78143815081218087408310)) = box29675_11_gram45_run0 := by decide +kernel

private theorem box29675_11_gram45_run : box29675_11_gram43_right.bind (run row29675Orientation.signs 24 0xb275b274b752423175b0b7a0b4a04280a470b750b450b250b075b0947584528390837082b78143815081218087408310) = box29675_11_gram45_run0 :=
  box29675_11_gram45_run0_eq

def box29675_11_gram45 : Tree 12 := .close 24 0xb275b274b752423175b0b7a0b4a04280a470b750b450b250b075b0947584528390837082b78143815081218087408310
private theorem box29675_11_gram45_checked : box29675_11_gram45.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box29675_11_gram45_run (by decide +kernel)

def box29675_11_gram43 : Tree 12 := .split 22 0xb7a6b09471847681ba40874042314031b485b185b094718461832183b8915481438190815081328061808310 0 8 (121031562141266) box29675_11_gram44 box29675_11_gram45
private theorem box29675_11_gram43_checked : box29675_11_gram43.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box29675_11_gram43_run box29675_11_gram43_left_eq box29675_11_gram43_right_eq box29675_11_gram44_checked box29675_11_gram45_checked

private def box29675_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram42_right.bind (run row29675Orientation.signs 13 0xa5404031a470435053414031435040314350b485548143815081))).map Grid.toRows)
private def box29675_11_gram46_run0 : Option (Grid 12) := box29675_11_gram46_run0Rows.map Grid.ofRows
private theorem box29675_11_gram46_run0_eq : (box29675_11_gram42_right.bind (run row29675Orientation.signs 13 0xa5404031a470435053414031435040314350b485548143815081)) = box29675_11_gram46_run0 := by decide +kernel

private theorem box29675_11_gram46_run : box29675_11_gram42_right.bind (run row29675Orientation.signs 13 0xa5404031a470435053414031435040314350b485548143815081) = box29675_11_gram46_run0 :=
  box29675_11_gram46_run0_eq

private def box29675_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram46_run0 0 0 0 8 (121031562141266) false).map Grid.toRows)
private def box29675_11_gram46_left : Option (Grid 12) := box29675_11_gram46_leftRows.map Grid.ofRows
private theorem box29675_11_gram46_left_eq : splitChild? row29675Orientation.signs box29675_11_gram46_run0 0 0 0 8 (121031562141266) false = box29675_11_gram46_left := by decide +kernel

private def box29675_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram46_run0 0 0 0 8 (121031562141266) true).map Grid.toRows)
private def box29675_11_gram46_right : Option (Grid 12) := box29675_11_gram46_rightRows.map Grid.ofRows
private theorem box29675_11_gram46_right_eq : splitChild? row29675Orientation.signs box29675_11_gram46_run0 0 0 0 8 (121031562141266) true = box29675_11_gram46_right := by decide +kernel

private def box29675_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram46_left.bind (run row29675Orientation.signs 32 0x64a7b17575a0a450a5b6b7a676a2657275a0a275a5b6657276a2ba40a2757584a540a5b6657276804280a470ba408740b0946152403121307584a253425365326032438132808310))).map Grid.toRows)
private def box29675_11_gram47_run0 : Option (Grid 12) := box29675_11_gram47_run0Rows.map Grid.ofRows
private theorem box29675_11_gram47_run0_eq : (box29675_11_gram46_left.bind (run row29675Orientation.signs 32 0x64a7b17575a0a450a5b6b7a676a2657275a0a275a5b6657276a2ba40a2757584a540a5b6657276804280a470ba408740b0946152403121307584a253425365326032438132808310)) = box29675_11_gram47_run0 := by decide +kernel

private def box29675_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram47_run0.bind (run row29675Orientation.signs 4 0x64a7b17575a0a450))).map Grid.toRows)
private def box29675_11_gram47_run32 : Option (Grid 12) := box29675_11_gram47_run32Rows.map Grid.ofRows
private theorem box29675_11_gram47_run32_eq : (box29675_11_gram47_run0.bind (run row29675Orientation.signs 4 0x64a7b17575a0a450)) = box29675_11_gram47_run32 := by decide +kernel

private theorem box29675_11_gram47_run : box29675_11_gram46_left.bind (run row29675Orientation.signs 36 0x64a7b17575a0a450a5b6b7a676a2657275a0a275a5b6657276a2ba40a2757584a540a5b6657276804280a470ba408740b0946152403121307584a253425365326032438132808310) = box29675_11_gram47_run32 :=
  run_from_eq row29675Orientation.signs 32 4 0x64a7b17575a0a450a5b6b7a676a2657275a0a275a5b6657276a2ba40a2757584a540a5b6657276804280a470ba408740b0946152403121307584a253425365326032438132808310 box29675_11_gram47_run0_eq (box29675_11_gram47_run32_eq)

private def box29675_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram47_run32 0 0 1 8 (-74298599166736) false).map Grid.toRows)
private def box29675_11_gram47_left : Option (Grid 12) := box29675_11_gram47_leftRows.map Grid.ofRows
private theorem box29675_11_gram47_left_eq : splitChild? row29675Orientation.signs box29675_11_gram47_run32 0 0 1 8 (-74298599166736) false = box29675_11_gram47_left := by decide +kernel

private def box29675_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram47_run32 0 0 1 8 (-74298599166736) true).map Grid.toRows)
private def box29675_11_gram47_right : Option (Grid 12) := box29675_11_gram47_rightRows.map Grid.ofRows
private theorem box29675_11_gram47_right_eq : splitChild? row29675Orientation.signs box29675_11_gram47_run32 0 0 1 8 (-74298599166736) true = box29675_11_gram47_right := by decide +kernel

private def box29675_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram47_left.bind (run row29675Orientation.signs 25 0x21b6b275b17575847184618421848672647275a064804280b750874075406084508461836432603243815081408132808310))).map Grid.toRows)
private def box29675_11_gram48_run0 : Option (Grid 12) := box29675_11_gram48_run0Rows.map Grid.ofRows
private theorem box29675_11_gram48_run0_eq : (box29675_11_gram47_left.bind (run row29675Orientation.signs 25 0x21b6b275b17575847184618421848672647275a064804280b750874075406084508461836432603243815081408132808310)) = box29675_11_gram48_run0 := by decide +kernel

private theorem box29675_11_gram48_run : box29675_11_gram47_left.bind (run row29675Orientation.signs 25 0x21b6b275b17575847184618421848672647275a064804280b750874075406084508461836432603243815081408132808310) = box29675_11_gram48_run0 :=
  box29675_11_gram48_run0_eq

def box29675_11_gram48 : Tree 12 := .close 25 0x21b6b275b17575847184618421848672647275a064804280b750874075406084508461836432603243815081408132808310
private theorem box29675_11_gram48_checked : box29675_11_gram48.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box29675_11_gram48_run (by decide +kernel)

private def box29675_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram47_right.bind (run row29675Orientation.signs 18 0x40b9b4a6b075b0947584508490836432b781948154814281508140818721328021808310))).map Grid.toRows)
private def box29675_11_gram49_run0 : Option (Grid 12) := box29675_11_gram49_run0Rows.map Grid.ofRows
private theorem box29675_11_gram49_run0_eq : (box29675_11_gram47_right.bind (run row29675Orientation.signs 18 0x40b9b4a6b075b0947584508490836432b781948154814281508140818721328021808310)) = box29675_11_gram49_run0 := by decide +kernel

private theorem box29675_11_gram49_run : box29675_11_gram47_right.bind (run row29675Orientation.signs 18 0x40b9b4a6b075b0947584508490836432b781948154814281508140818721328021808310) = box29675_11_gram49_run0 :=
  box29675_11_gram49_run0_eq

def box29675_11_gram49 : Tree 12 := .close 18 0x40b9b4a6b075b0947584508490836432b781948154814281508140818721328021808310
private theorem box29675_11_gram49_checked : box29675_11_gram49.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box29675_11_gram49_run (by decide +kernel)

def box29675_11_gram47 : Tree 12 := .split 36 0x64a7b17575a0a450a5b6b7a676a2657275a0a275a5b6657276a2ba40a2757584a540a5b6657276804280a470ba408740b0946152403121307584a253425365326032438132808310 1 8 (-74298599166736) box29675_11_gram48 box29675_11_gram49
private theorem box29675_11_gram47_checked : box29675_11_gram47.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box29675_11_gram47_run box29675_11_gram47_left_eq box29675_11_gram47_right_eq box29675_11_gram48_checked box29675_11_gram49_checked

private def box29675_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram46_right.bind (run row29675Orientation.signs 32 0x52b6b275b7a676a2a275657275a0a5b66572b750b7a676a2ba40a275a5b6758465727680a470ba408740a540b094a25353414031a570a4707584708265326032438190815081328087408310))).map Grid.toRows)
private def box29675_11_gram50_run0 : Option (Grid 12) := box29675_11_gram50_run0Rows.map Grid.ofRows
private theorem box29675_11_gram50_run0_eq : (box29675_11_gram46_right.bind (run row29675Orientation.signs 32 0x52b6b275b7a676a2a275657275a0a5b66572b750b7a676a2ba40a275a5b6758465727680a470ba408740a540b094a25353414031a570a4707584708265326032438190815081328087408310)) = box29675_11_gram50_run0 := by decide +kernel

private def box29675_11_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram50_run0.bind (run row29675Orientation.signs 6 0x52b6b275b7a676a2a2756572))).map Grid.toRows)
private def box29675_11_gram50_run32 : Option (Grid 12) := box29675_11_gram50_run32Rows.map Grid.ofRows
private theorem box29675_11_gram50_run32_eq : (box29675_11_gram50_run0.bind (run row29675Orientation.signs 6 0x52b6b275b7a676a2a2756572)) = box29675_11_gram50_run32 := by decide +kernel

private theorem box29675_11_gram50_run : box29675_11_gram46_right.bind (run row29675Orientation.signs 38 0x52b6b275b7a676a2a275657275a0a5b66572b750b7a676a2ba40a275a5b6758465727680a470ba408740a540b094a25353414031a570a4707584708265326032438190815081328087408310) = box29675_11_gram50_run32 :=
  run_from_eq row29675Orientation.signs 32 6 0x52b6b275b7a676a2a275657275a0a5b66572b750b7a676a2ba40a275a5b6758465727680a470ba408740a540b094a25353414031a570a4707584708265326032438190815081328087408310 box29675_11_gram50_run0_eq (box29675_11_gram50_run32_eq)

def box29675_11_gram50 : Tree 12 := .close 38 0x52b6b275b7a676a2a275657275a0a5b66572b750b7a676a2ba40a275a5b6758465727680a470ba408740a540b094a25353414031a570a4707584708265326032438190815081328087408310
private theorem box29675_11_gram50_checked : box29675_11_gram50.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box29675_11_gram50_run (by decide +kernel)

def box29675_11_gram46 : Tree 12 := .split 13 0xa5404031a470435053414031435040314350b485548143815081 0 8 (121031562141266) box29675_11_gram47 box29675_11_gram50
private theorem box29675_11_gram46_checked : box29675_11_gram46.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box29675_11_gram46_run box29675_11_gram46_left_eq box29675_11_gram46_right_eq box29675_11_gram47_checked box29675_11_gram50_checked

def box29675_11_gram42 : Tree 12 := .split 1 0x6082 1 8 (-78660368252760) box29675_11_gram43 box29675_11_gram46
private theorem box29675_11_gram42_checked : box29675_11_gram42.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box29675_11_gram42_run box29675_11_gram42_left_eq box29675_11_gram42_right_eq box29675_11_gram43_checked box29675_11_gram46_checked

private def box29675_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram41_right.bind (run row29675Orientation.signs 10 0xa470b09453414031708243819081328087408310))).map Grid.toRows)
private def box29675_11_gram51_run0 : Option (Grid 12) := box29675_11_gram51_run0Rows.map Grid.ofRows
private theorem box29675_11_gram51_run0_eq : (box29675_11_gram41_right.bind (run row29675Orientation.signs 10 0xa470b09453414031708243819081328087408310)) = box29675_11_gram51_run0 := by decide +kernel

private theorem box29675_11_gram51_run : box29675_11_gram41_right.bind (run row29675Orientation.signs 10 0xa470b09453414031708243819081328087408310) = box29675_11_gram51_run0 :=
  box29675_11_gram51_run0_eq

private def box29675_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram51_run0 0 0 1 8 (-78660368252760) false).map Grid.toRows)
private def box29675_11_gram51_left : Option (Grid 12) := box29675_11_gram51_leftRows.map Grid.ofRows
private theorem box29675_11_gram51_left_eq : splitChild? row29675Orientation.signs box29675_11_gram51_run0 0 0 1 8 (-78660368252760) false = box29675_11_gram51_left := by decide +kernel

private def box29675_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram51_run0 0 0 1 8 (-78660368252760) true).map Grid.toRows)
private def box29675_11_gram51_right : Option (Grid 12) := box29675_11_gram51_rightRows.map Grid.ofRows
private theorem box29675_11_gram51_right_eq : splitChild? row29675Orientation.signs box29675_11_gram51_run0 0 0 1 8 (-78660368252760) true = box29675_11_gram51_right := by decide +kernel

private def box29675_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram51_left.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_11_gram52_run0 : Option (Grid 12) := box29675_11_gram52_run0Rows.map Grid.ofRows
private theorem box29675_11_gram52_run0_eq : (box29675_11_gram51_left.bind (run row29675Orientation.signs 1 0x8210)) = box29675_11_gram52_run0 := by decide +kernel

private theorem box29675_11_gram52_run : box29675_11_gram51_left.bind (run row29675Orientation.signs 1 0x8210) = box29675_11_gram52_run0 :=
  box29675_11_gram52_run0_eq

def box29675_11_gram52 : Tree 12 := .close 1 0x8210
private theorem box29675_11_gram52_checked : box29675_11_gram52.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box29675_11_gram52_run (by decide +kernel)

private def box29675_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram51_right.bind (run row29675Orientation.signs 20 0xa0b4b054b4a0b450b0a7b075b094a470b7507540b7a6763240317350ba407540b485548143815081))).map Grid.toRows)
private def box29675_11_gram53_run0 : Option (Grid 12) := box29675_11_gram53_run0Rows.map Grid.ofRows
private theorem box29675_11_gram53_run0_eq : (box29675_11_gram51_right.bind (run row29675Orientation.signs 20 0xa0b4b054b4a0b450b0a7b075b094a470b7507540b7a6763240317350ba407540b485548143815081)) = box29675_11_gram53_run0 := by decide +kernel

private theorem box29675_11_gram53_run : box29675_11_gram51_right.bind (run row29675Orientation.signs 20 0xa0b4b054b4a0b450b0a7b075b094a470b7507540b7a6763240317350ba407540b485548143815081) = box29675_11_gram53_run0 :=
  box29675_11_gram53_run0_eq

def box29675_11_gram53 : Tree 12 := .close 20 0xa0b4b054b4a0b450b0a7b075b094a470b7507540b7a6763240317350ba407540b485548143815081
private theorem box29675_11_gram53_checked : box29675_11_gram53.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box29675_11_gram53_run (by decide +kernel)

def box29675_11_gram51 : Tree 12 := .split 10 0xa470b09453414031708243819081328087408310 1 8 (-78660368252760) box29675_11_gram52 box29675_11_gram53
private theorem box29675_11_gram51_checked : box29675_11_gram51.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram41_right = true :=
  Tree.checkToFrom_split_eq box29675_11_gram51_run box29675_11_gram51_left_eq box29675_11_gram51_right_eq box29675_11_gram52_checked box29675_11_gram53_checked

def box29675_11_gram41 : Tree 12 := .split 7 0xa541a174a4704350b48554815081 0 8 (126374961931139) box29675_11_gram42 box29675_11_gram51
private theorem box29675_11_gram41_checked : box29675_11_gram41.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box29675_11_gram41_run box29675_11_gram41_left_eq box29675_11_gram41_right_eq box29675_11_gram42_checked box29675_11_gram51_checked

def box29675_11_gram39 : Tree 12 := .split 0 0x0 1 8 (-87383906424809) box29675_11_gram40 box29675_11_gram41
private theorem box29675_11_gram39_checked : box29675_11_gram39.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box29675_11_gram39_run box29675_11_gram39_left_eq box29675_11_gram39_right_eq box29675_11_gram40_checked box29675_11_gram41_checked

private def box29675_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram38_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_11_gram54_run0 : Option (Grid 12) := box29675_11_gram54_run0Rows.map Grid.ofRows
private theorem box29675_11_gram54_run0_eq : (box29675_11_gram38_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_11_gram54_run0 := by decide +kernel

private theorem box29675_11_gram54_run : box29675_11_gram38_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_11_gram54_run0 :=
  box29675_11_gram54_run0_eq

def box29675_11_gram54 : Tree 12 := .close 1 0x8210
private theorem box29675_11_gram54_checked : box29675_11_gram54.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box29675_11_gram54_run (by decide +kernel)

def box29675_11_gram38 : Tree 12 := .split 1 0x7082 0 8 (137061761510885) box29675_11_gram39 box29675_11_gram54
private theorem box29675_11_gram38_checked : box29675_11_gram38.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box29675_11_gram38_run box29675_11_gram38_left_eq box29675_11_gram38_right_eq box29675_11_gram39_checked box29675_11_gram54_checked

private def box29675_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram37_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_11_gram55_run0 : Option (Grid 12) := box29675_11_gram55_run0Rows.map Grid.ofRows
private theorem box29675_11_gram55_run0_eq : (box29675_11_gram37_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_11_gram55_run0 := by decide +kernel

private theorem box29675_11_gram55_run : box29675_11_gram37_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_11_gram55_run0 :=
  box29675_11_gram55_run0_eq

def box29675_11_gram55 : Tree 12 := .close 1 0x8210
private theorem box29675_11_gram55_checked : box29675_11_gram55.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box29675_11_gram55_run (by decide +kernel)

def box29675_11_gram37 : Tree 12 := .split 4 0xb1857184b8919081 0 8 (158435360670376) box29675_11_gram38 box29675_11_gram55
private theorem box29675_11_gram37_checked : box29675_11_gram37.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box29675_11_gram37_run box29675_11_gram37_left_eq box29675_11_gram37_right_eq box29675_11_gram38_checked box29675_11_gram55_checked

private def box29675_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram36_right.bind (run row29675Orientation.signs 4 0x5184548181545481))).map Grid.toRows)
private def box29675_11_gram56_run0 : Option (Grid 12) := box29675_11_gram56_run0Rows.map Grid.ofRows
private theorem box29675_11_gram56_run0_eq : (box29675_11_gram36_right.bind (run row29675Orientation.signs 4 0x5184548181545481)) = box29675_11_gram56_run0 := by decide +kernel

private theorem box29675_11_gram56_run : box29675_11_gram36_right.bind (run row29675Orientation.signs 4 0x5184548181545481) = box29675_11_gram56_run0 :=
  box29675_11_gram56_run0_eq

def box29675_11_gram56 : Tree 12 := .close 4 0x5184548181545481
private theorem box29675_11_gram56_checked : box29675_11_gram56.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box29675_11_gram56_run (by decide +kernel)

def box29675_11_gram36 : Tree 12 := .split 1 0x8740 1 8 (-69936830080711) box29675_11_gram37 box29675_11_gram56
theorem box29675_11_gram36_checked : box29675_11_gram36.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box29675_11_gram36_run box29675_11_gram36_left_eq box29675_11_gram36_right_eq box29675_11_gram37_checked box29675_11_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
