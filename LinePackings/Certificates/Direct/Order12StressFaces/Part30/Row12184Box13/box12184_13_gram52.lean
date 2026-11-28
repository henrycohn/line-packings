module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.Bounds

/-! # Gram checks for row 12184 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_13_gram52_run : box12184_13_gram51_left.bind (run row12184Orientation.signs 0 0x0) = box12184_13_gram51_left :=
  run_from_zero row12184Orientation.signs 0 box12184_13_gram51_left

private def box12184_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram51_left 0 0 0 5 (140980850685605) false).map Grid.toRows)
private def box12184_13_gram52_left : Option (Grid 12) := box12184_13_gram52_leftRows.map Grid.ofRows
private theorem box12184_13_gram52_left_eq : splitChild? row12184Orientation.signs box12184_13_gram51_left 0 0 0 5 (140980850685605) false = box12184_13_gram52_left := by decide +kernel

private def box12184_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram51_left 0 0 0 5 (140980850685605) true).map Grid.toRows)
private def box12184_13_gram52_right : Option (Grid 12) := box12184_13_gram52_rightRows.map Grid.ofRows
private theorem box12184_13_gram52_right_eq : splitChild? row12184Orientation.signs box12184_13_gram51_left 0 0 0 5 (140980850685605) true = box12184_13_gram52_right := by decide +kernel

private def box12184_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram52_left.bind (run row12184Orientation.signs 2 0x53105120))).map Grid.toRows)
private def box12184_13_gram53_run0 : Option (Grid 12) := box12184_13_gram53_run0Rows.map Grid.ofRows
private theorem box12184_13_gram53_run0_eq : (box12184_13_gram52_left.bind (run row12184Orientation.signs 2 0x53105120)) = box12184_13_gram53_run0 := by decide +kernel

private theorem box12184_13_gram53_run : box12184_13_gram52_left.bind (run row12184Orientation.signs 2 0x53105120) = box12184_13_gram53_run0 :=
  box12184_13_gram53_run0_eq

private def box12184_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram53_run0 0 0 0 7 (142481401950508) false).map Grid.toRows)
private def box12184_13_gram53_left : Option (Grid 12) := box12184_13_gram53_leftRows.map Grid.ofRows
private theorem box12184_13_gram53_left_eq : splitChild? row12184Orientation.signs box12184_13_gram53_run0 0 0 0 7 (142481401950508) false = box12184_13_gram53_left := by decide +kernel

private def box12184_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram53_run0 0 0 0 7 (142481401950508) true).map Grid.toRows)
private def box12184_13_gram53_right : Option (Grid 12) := box12184_13_gram53_rightRows.map Grid.ofRows
private theorem box12184_13_gram53_right_eq : splitChild? row12184Orientation.signs box12184_13_gram53_run0 0 0 0 7 (142481401950508) true = box12184_13_gram53_right := by decide +kernel

private def box12184_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram53_left.bind (run row12184Orientation.signs 2 0x70535370))).map Grid.toRows)
private def box12184_13_gram54_run0 : Option (Grid 12) := box12184_13_gram54_run0Rows.map Grid.ofRows
private theorem box12184_13_gram54_run0_eq : (box12184_13_gram53_left.bind (run row12184Orientation.signs 2 0x70535370)) = box12184_13_gram54_run0 := by decide +kernel

private theorem box12184_13_gram54_run : box12184_13_gram53_left.bind (run row12184Orientation.signs 2 0x70535370) = box12184_13_gram54_run0 :=
  box12184_13_gram54_run0_eq

def box12184_13_gram54 : Tree 12 := .close 2 0x70535370
private theorem box12184_13_gram54_checked : box12184_13_gram54.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box12184_13_gram54_run (by decide +kernel)

private def box12184_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram53_right.bind (run row12184Orientation.signs 13 0x1053513232a053705170a25051205310a0755170217072507130))).map Grid.toRows)
private def box12184_13_gram55_run0 : Option (Grid 12) := box12184_13_gram55_run0Rows.map Grid.ofRows
private theorem box12184_13_gram55_run0_eq : (box12184_13_gram53_right.bind (run row12184Orientation.signs 13 0x1053513232a053705170a25051205310a0755170217072507130)) = box12184_13_gram55_run0 := by decide +kernel

private theorem box12184_13_gram55_run : box12184_13_gram53_right.bind (run row12184Orientation.signs 13 0x1053513232a053705170a25051205310a0755170217072507130) = box12184_13_gram55_run0 :=
  box12184_13_gram55_run0_eq

def box12184_13_gram55 : Tree 12 := .close 13 0x1053513232a053705170a25051205310a0755170217072507130
private theorem box12184_13_gram55_checked : box12184_13_gram55.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram55_run (by decide +kernel)

def box12184_13_gram53 : Tree 12 := .split 2 0x53105120 0 7 (142481401950508) box12184_13_gram54 box12184_13_gram55
private theorem box12184_13_gram53_checked : box12184_13_gram53.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram53_run box12184_13_gram53_left_eq box12184_13_gram53_right_eq box12184_13_gram54_checked box12184_13_gram55_checked

private def box12184_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram52_right.bind (run row12184Orientation.signs 4 0xb0a5a075a0526052))).map Grid.toRows)
private def box12184_13_gram56_run0 : Option (Grid 12) := box12184_13_gram56_run0Rows.map Grid.ofRows
private theorem box12184_13_gram56_run0_eq : (box12184_13_gram52_right.bind (run row12184Orientation.signs 4 0xb0a5a075a0526052)) = box12184_13_gram56_run0 := by decide +kernel

private theorem box12184_13_gram56_run : box12184_13_gram52_right.bind (run row12184Orientation.signs 4 0xb0a5a075a0526052) = box12184_13_gram56_run0 :=
  box12184_13_gram56_run0_eq

private def box12184_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram56_run0 0 0 0 7 (142481401950508) false).map Grid.toRows)
private def box12184_13_gram56_left : Option (Grid 12) := box12184_13_gram56_leftRows.map Grid.ofRows
private theorem box12184_13_gram56_left_eq : splitChild? row12184Orientation.signs box12184_13_gram56_run0 0 0 0 7 (142481401950508) false = box12184_13_gram56_left := by decide +kernel

private def box12184_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram56_run0 0 0 0 7 (142481401950508) true).map Grid.toRows)
private def box12184_13_gram56_right : Option (Grid 12) := box12184_13_gram56_rightRows.map Grid.ofRows
private theorem box12184_13_gram56_right_eq : splitChild? row12184Orientation.signs box12184_13_gram56_run0 0 0 0 7 (142481401950508) true = box12184_13_gram56_right := by decide +kernel

private def box12184_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram56_left.bind (run row12184Orientation.signs 32 0xa1b7a675b375b07560b46052653240b1b183507332a063705310b3756375b175b075a0755073531051b7b183b3756075b0735073a25365b2605261b032a0537053b7b3a5b2a5a37581735073a25387b05370b1705310b1a5a175b073b3a232a05170a25061205120b275b075a075217072507130))).map Grid.toRows)
private def box12184_13_gram57_run0 : Option (Grid 12) := box12184_13_gram57_run0Rows.map Grid.ofRows
private theorem box12184_13_gram57_run0_eq : (box12184_13_gram56_left.bind (run row12184Orientation.signs 32 0xa1b7a675b375b07560b46052653240b1b183507332a063705310b3756375b175b075a0755073531051b7b183b3756075b0735073a25365b2605261b032a0537053b7b3a5b2a5a37581735073a25387b05370b1705310b1a5a175b073b3a232a05170a25061205120b275b075a075217072507130)) = box12184_13_gram57_run0 := by decide +kernel

private def box12184_13_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram57_run0.bind (run row12184Orientation.signs 26 0xa1b7a675b375b07560b46052653240b1b183507332a063705310b3756375b175b075a0755073531051b7b183b3756075b0735073))).map Grid.toRows)
private def box12184_13_gram57_run32 : Option (Grid 12) := box12184_13_gram57_run32Rows.map Grid.ofRows
private theorem box12184_13_gram57_run32_eq : (box12184_13_gram57_run0.bind (run row12184Orientation.signs 26 0xa1b7a675b375b07560b46052653240b1b183507332a063705310b3756375b175b075a0755073531051b7b183b3756075b0735073)) = box12184_13_gram57_run32 := by decide +kernel

private theorem box12184_13_gram57_run : box12184_13_gram56_left.bind (run row12184Orientation.signs 58 0xa1b7a675b375b07560b46052653240b1b183507332a063705310b3756375b175b075a0755073531051b7b183b3756075b0735073a25365b2605261b032a0537053b7b3a5b2a5a37581735073a25387b05370b1705310b1a5a175b073b3a232a05170a25061205120b275b075a075217072507130) = box12184_13_gram57_run32 :=
  run_from_eq row12184Orientation.signs 32 26 0xa1b7a675b375b07560b46052653240b1b183507332a063705310b3756375b175b075a0755073531051b7b183b3756075b0735073a25365b2605261b032a0537053b7b3a5b2a5a37581735073a25387b05370b1705310b1a5a175b073b3a232a05170a25061205120b275b075a075217072507130 box12184_13_gram57_run0_eq (box12184_13_gram57_run32_eq)

private def box12184_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram57_run32 0 0 0 7 (131401637969664) false).map Grid.toRows)
private def box12184_13_gram57_left : Option (Grid 12) := box12184_13_gram57_leftRows.map Grid.ofRows
private theorem box12184_13_gram57_left_eq : splitChild? row12184Orientation.signs box12184_13_gram57_run32 0 0 0 7 (131401637969664) false = box12184_13_gram57_left := by decide +kernel

private def box12184_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram57_run32 0 0 0 7 (131401637969664) true).map Grid.toRows)
private def box12184_13_gram57_right : Option (Grid 12) := box12184_13_gram57_rightRows.map Grid.ofRows
private theorem box12184_13_gram57_right_eq : splitChild? row12184Orientation.signs box12184_13_gram57_run32 0 0 0 7 (131401637969664) true = box12184_13_gram57_right := by decide +kernel

private def box12184_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram57_left.bind (run row12184Orientation.signs 21 0x64988496869484b064b0b6708670b07560b4b073807350736072725187b064b053705170217072507130))).map Grid.toRows)
private def box12184_13_gram58_run0 : Option (Grid 12) := box12184_13_gram58_run0Rows.map Grid.ofRows
private theorem box12184_13_gram58_run0_eq : (box12184_13_gram57_left.bind (run row12184Orientation.signs 21 0x64988496869484b064b0b6708670b07560b4b073807350736072725187b064b053705170217072507130)) = box12184_13_gram58_run0 := by decide +kernel

private theorem box12184_13_gram58_run : box12184_13_gram57_left.bind (run row12184Orientation.signs 21 0x64988496869484b064b0b6708670b07560b4b073807350736072725187b064b053705170217072507130) = box12184_13_gram58_run0 :=
  box12184_13_gram58_run0_eq

def box12184_13_gram58 : Tree 12 := .close 21 0x64988496869484b064b0b6708670b07560b4b073807350736072725187b064b053705170217072507130
private theorem box12184_13_gram58_checked : box12184_13_gram58.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram57_left = true :=
  Tree.checkToFrom_close_eq box12184_13_gram58_run (by decide +kernel)

private def box12184_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram57_right.bind (run row12184Orientation.signs 32 0xa16464b0b4a06498a1b7b6a786a78496a6756175607560b4b183653240b187b064b0b4a084a032a086703270725086b9b9a8b3756375b075a07587a3b18380735073a2536072653240b16071a8b087b0a6b0b4a032a053703270a2507250a3b7b3756375b175b075a07561b461a4b183b073807350736532a67187b064b06370537032706170517072507130))).map Grid.toRows)
private def box12184_13_gram59_run0 : Option (Grid 12) := box12184_13_gram59_run0Rows.map Grid.ofRows
private theorem box12184_13_gram59_run0_eq : (box12184_13_gram57_right.bind (run row12184Orientation.signs 32 0xa16464b0b4a06498a1b7b6a786a78496a6756175607560b4b183653240b187b064b0b4a084a032a086703270725086b9b9a8b3756375b075a07587a3b18380735073a2536072653240b16071a8b087b0a6b0b4a032a053703270a2507250a3b7b3756375b175b075a07561b461a4b183b073807350736532a67187b064b06370537032706170517072507130)) = box12184_13_gram59_run0 := by decide +kernel

private def box12184_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram59_run0.bind (run row12184Orientation.signs 32 0xa16464b0b4a06498a1b7b6a786a78496a6756175607560b4b183653240b187b064b0b4a084a032a086703270725086b9b9a8b3756375b075a07587a3b18380735073a2536072653240b16071))).map Grid.toRows)
private def box12184_13_gram59_run32 : Option (Grid 12) := box12184_13_gram59_run32Rows.map Grid.ofRows
private theorem box12184_13_gram59_run32_eq : (box12184_13_gram59_run0.bind (run row12184Orientation.signs 32 0xa16464b0b4a06498a1b7b6a786a78496a6756175607560b4b183653240b187b064b0b4a084a032a086703270725086b9b9a8b3756375b075a07587a3b18380735073a2536072653240b16071)) = box12184_13_gram59_run32 := by decide +kernel

private def box12184_13_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram59_run32.bind (run row12184Orientation.signs 6 0xa16464b0b4a06498a1b7b6a7))).map Grid.toRows)
private def box12184_13_gram59_run64 : Option (Grid 12) := box12184_13_gram59_run64Rows.map Grid.ofRows
private theorem box12184_13_gram59_run64_eq : (box12184_13_gram59_run32.bind (run row12184Orientation.signs 6 0xa16464b0b4a06498a1b7b6a7)) = box12184_13_gram59_run64 := by decide +kernel

private theorem box12184_13_gram59_run : box12184_13_gram57_right.bind (run row12184Orientation.signs 70 0xa16464b0b4a06498a1b7b6a786a78496a6756175607560b4b183653240b187b064b0b4a084a032a086703270725086b9b9a8b3756375b075a07587a3b18380735073a2536072653240b16071a8b087b0a6b0b4a032a053703270a2507250a3b7b3756375b175b075a07561b461a4b183b073807350736532a67187b064b06370537032706170517072507130) = box12184_13_gram59_run64 :=
  run_from_eq row12184Orientation.signs 32 38 0xa16464b0b4a06498a1b7b6a786a78496a6756175607560b4b183653240b187b064b0b4a084a032a086703270725086b9b9a8b3756375b075a07587a3b18380735073a2536072653240b16071a8b087b0a6b0b4a032a053703270a2507250a3b7b3756375b175b075a07561b461a4b183b073807350736532a67187b064b06370537032706170517072507130 box12184_13_gram59_run0_eq (run_from_eq row12184Orientation.signs 32 6 0xa16464b0b4a06498a1b7b6a786a78496a6756175607560b4b183653240b187b064b0b4a084a032a086703270725086b9b9a8b3756375b075a07587a3b18380735073a2536072653240b16071 box12184_13_gram59_run32_eq (box12184_13_gram59_run64_eq))

def box12184_13_gram59 : Tree 12 := .close 70 0xa16464b0b4a06498a1b7b6a786a78496a6756175607560b4b183653240b187b064b0b4a084a032a086703270725086b9b9a8b3756375b075a07587a3b18380735073a2536072653240b16071a8b087b0a6b0b4a032a053703270a2507250a3b7b3756375b175b075a07561b461a4b183b073807350736532a67187b064b06370537032706170517072507130
private theorem box12184_13_gram59_checked : box12184_13_gram59.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram57_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram59_run (by decide +kernel)

def box12184_13_gram57 : Tree 12 := .split 58 0xa1b7a675b375b07560b46052653240b1b183507332a063705310b3756375b175b075a0755073531051b7b183b3756075b0735073a25365b2605261b032a0537053b7b3a5b2a5a37581735073a25387b05370b1705310b1a5a175b073b3a232a05170a25061205120b275b075a075217072507130 0 7 (131401637969664) box12184_13_gram58 box12184_13_gram59
private theorem box12184_13_gram57_checked : box12184_13_gram57.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram57_run box12184_13_gram57_left_eq box12184_13_gram57_right_eq box12184_13_gram58_checked box12184_13_gram59_checked

private def box12184_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram56_right.bind (run row12184Orientation.signs 13 0xb265653232a06370a2505310b0a5a07560755170217072507130))).map Grid.toRows)
private def box12184_13_gram60_run0 : Option (Grid 12) := box12184_13_gram60_run0Rows.map Grid.ofRows
private theorem box12184_13_gram60_run0_eq : (box12184_13_gram56_right.bind (run row12184Orientation.signs 13 0xb265653232a06370a2505310b0a5a07560755170217072507130)) = box12184_13_gram60_run0 := by decide +kernel

private theorem box12184_13_gram60_run : box12184_13_gram56_right.bind (run row12184Orientation.signs 13 0xb265653232a06370a2505310b0a5a07560755170217072507130) = box12184_13_gram60_run0 :=
  box12184_13_gram60_run0_eq

private def box12184_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram60_run0 0 0 0 5 (152310706543933) false).map Grid.toRows)
private def box12184_13_gram60_left : Option (Grid 12) := box12184_13_gram60_leftRows.map Grid.ofRows
private theorem box12184_13_gram60_left_eq : splitChild? row12184Orientation.signs box12184_13_gram60_run0 0 0 0 5 (152310706543933) false = box12184_13_gram60_left := by decide +kernel

private def box12184_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram60_run0 0 0 0 5 (152310706543933) true).map Grid.toRows)
private def box12184_13_gram60_right : Option (Grid 12) := box12184_13_gram60_rightRows.map Grid.ofRows
private theorem box12184_13_gram60_right_eq : splitChild? row12184Orientation.signs box12184_13_gram60_run0 0 0 0 5 (152310706543933) true = box12184_13_gram60_right := by decide +kernel

private def box12184_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram60_left.bind (run row12184Orientation.signs 32 0x409890b6b986607590a4869480a3906265324051a8b086b084b064b0b4a054a051703250713051305310a3b7b6a792b6a675b3756375b075a075607580a3b0735073a053705360536532603240b1a8b0325053106375b175b075b073a65365323250b1305130a3b753b7b3756375b3a2653232a053705170a2505120))).map Grid.toRows)
private def box12184_13_gram61_run0 : Option (Grid 12) := box12184_13_gram61_run0Rows.map Grid.ofRows
private theorem box12184_13_gram61_run0_eq : (box12184_13_gram60_left.bind (run row12184Orientation.signs 32 0x409890b6b986607590a4869480a3906265324051a8b086b084b064b0b4a054a051703250713051305310a3b7b6a792b6a675b3756375b075a075607580a3b0735073a053705360536532603240b1a8b0325053106375b175b075b073a65365323250b1305130a3b753b7b3756375b3a2653232a053705170a2505120)) = box12184_13_gram61_run0 := by decide +kernel

private def box12184_13_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram61_run0.bind (run row12184Orientation.signs 30 0x409890b6b986607590a4869480a3906265324051a8b086b084b064b0b4a054a051703250713051305310a3b7b6a792b6a675b3756375b075a0756075))).map Grid.toRows)
private def box12184_13_gram61_run32 : Option (Grid 12) := box12184_13_gram61_run32Rows.map Grid.ofRows
private theorem box12184_13_gram61_run32_eq : (box12184_13_gram61_run0.bind (run row12184Orientation.signs 30 0x409890b6b986607590a4869480a3906265324051a8b086b084b064b0b4a054a051703250713051305310a3b7b6a792b6a675b3756375b075a0756075)) = box12184_13_gram61_run32 := by decide +kernel

private theorem box12184_13_gram61_run : box12184_13_gram60_left.bind (run row12184Orientation.signs 62 0x409890b6b986607590a4869480a3906265324051a8b086b084b064b0b4a054a051703250713051305310a3b7b6a792b6a675b3756375b075a075607580a3b0735073a053705360536532603240b1a8b0325053106375b175b075b073a65365323250b1305130a3b753b7b3756375b3a2653232a053705170a2505120) = box12184_13_gram61_run32 :=
  run_from_eq row12184Orientation.signs 32 30 0x409890b6b986607590a4869480a3906265324051a8b086b084b064b0b4a054a051703250713051305310a3b7b6a792b6a675b3756375b075a075607580a3b0735073a053705360536532603240b1a8b0325053106375b175b075b073a65365323250b1305130a3b753b7b3756375b3a2653232a053705170a2505120 box12184_13_gram61_run0_eq (box12184_13_gram61_run32_eq)

def box12184_13_gram61 : Tree 12 := .close 62 0x409890b6b986607590a4869480a3906265324051a8b086b084b064b0b4a054a051703250713051305310a3b7b6a792b6a675b3756375b075a075607580a3b0735073a053705360536532603240b1a8b0325053106375b175b075b073a65365323250b1305130a3b753b7b3756375b3a2653232a053705170a2505120
private theorem box12184_13_gram61_checked : box12184_13_gram61.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram60_left = true :=
  Tree.checkToFrom_close_eq box12184_13_gram61_run (by decide +kernel)

private def box12184_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram60_right.bind (run row12184Orientation.signs 32 0x86b9b9866375653286b086b9b6a7a6756375b1838173653240a187b0637587b3b0736532a6b032a0a130a3b7b3756375b073a253653232a06370a250613053b7b3a5a375b075a0756075605253705310))).map Grid.toRows)
private def box12184_13_gram62_run0 : Option (Grid 12) := box12184_13_gram62_run0Rows.map Grid.ofRows
private theorem box12184_13_gram62_run0_eq : (box12184_13_gram60_right.bind (run row12184Orientation.signs 32 0x86b9b9866375653286b086b9b6a7a6756375b1838173653240a187b0637587b3b0736532a6b032a0a130a3b7b3756375b073a253653232a06370a250613053b7b3a5a375b075a0756075605253705310)) = box12184_13_gram62_run0 := by decide +kernel

private def box12184_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram62_run0.bind (run row12184Orientation.signs 8 0x86b9b9866375653286b086b9b6a7a675))).map Grid.toRows)
private def box12184_13_gram62_run32 : Option (Grid 12) := box12184_13_gram62_run32Rows.map Grid.ofRows
private theorem box12184_13_gram62_run32_eq : (box12184_13_gram62_run0.bind (run row12184Orientation.signs 8 0x86b9b9866375653286b086b9b6a7a675)) = box12184_13_gram62_run32 := by decide +kernel

private theorem box12184_13_gram62_run : box12184_13_gram60_right.bind (run row12184Orientation.signs 40 0x86b9b9866375653286b086b9b6a7a6756375b1838173653240a187b0637587b3b0736532a6b032a0a130a3b7b3756375b073a253653232a06370a250613053b7b3a5a375b075a0756075605253705310) = box12184_13_gram62_run32 :=
  run_from_eq row12184Orientation.signs 32 8 0x86b9b9866375653286b086b9b6a7a6756375b1838173653240a187b0637587b3b0736532a6b032a0a130a3b7b3756375b073a253653232a06370a250613053b7b3a5a375b075a0756075605253705310 box12184_13_gram62_run0_eq (box12184_13_gram62_run32_eq)

private def box12184_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram62_run32 0 0 0 7 (153561165931352) false).map Grid.toRows)
private def box12184_13_gram62_left : Option (Grid 12) := box12184_13_gram62_leftRows.map Grid.ofRows
private theorem box12184_13_gram62_left_eq : splitChild? row12184Orientation.signs box12184_13_gram62_run32 0 0 0 7 (153561165931352) false = box12184_13_gram62_left := by decide +kernel

private def box12184_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram62_run32 0 0 0 7 (153561165931352) true).map Grid.toRows)
private def box12184_13_gram62_right : Option (Grid 12) := box12184_13_gram62_rightRows.map Grid.ofRows
private theorem box12184_13_gram62_right_eq : splitChild? row12184Orientation.signs box12184_13_gram62_run32 0 0 0 7 (153561165931352) true = box12184_13_gram62_right := by decide +kernel

private def box12184_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram62_left.bind (run row12184Orientation.signs 32 0xa64164b0b4a06498b6a786a78496a6756175607560b461a4653240b187b064b0b4a084a032a086b96498a1b7b6a786a78496b986a6756375b1838073a253653240b1a8b087b086b084b064b081b0b4a032a0b17086b9a3b7b6a7b986a675b3756375b075a075b0738073a253653240b187b053703270b170517072507130))).map Grid.toRows)
private def box12184_13_gram63_run0 : Option (Grid 12) := box12184_13_gram63_run0Rows.map Grid.ofRows
private theorem box12184_13_gram63_run0_eq : (box12184_13_gram62_left.bind (run row12184Orientation.signs 32 0xa64164b0b4a06498b6a786a78496a6756175607560b461a4653240b187b064b0b4a084a032a086b96498a1b7b6a786a78496b986a6756375b1838073a253653240b1a8b087b086b084b064b081b0b4a032a0b17086b9a3b7b6a7b986a675b3756375b075a075b0738073a253653240b187b053703270b170517072507130)) = box12184_13_gram63_run0 := by decide +kernel

private def box12184_13_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram63_run0.bind (run row12184Orientation.signs 31 0xa64164b0b4a06498b6a786a78496a6756175607560b461a4653240b187b064b0b4a084a032a086b96498a1b7b6a786a78496b986a6756375b1838073a253))).map Grid.toRows)
private def box12184_13_gram63_run32 : Option (Grid 12) := box12184_13_gram63_run32Rows.map Grid.ofRows
private theorem box12184_13_gram63_run32_eq : (box12184_13_gram63_run0.bind (run row12184Orientation.signs 31 0xa64164b0b4a06498b6a786a78496a6756175607560b461a4653240b187b064b0b4a084a032a086b96498a1b7b6a786a78496b986a6756375b1838073a253)) = box12184_13_gram63_run32 := by decide +kernel

private theorem box12184_13_gram63_run : box12184_13_gram62_left.bind (run row12184Orientation.signs 63 0xa64164b0b4a06498b6a786a78496a6756175607560b461a4653240b187b064b0b4a084a032a086b96498a1b7b6a786a78496b986a6756375b1838073a253653240b1a8b087b086b084b064b081b0b4a032a0b17086b9a3b7b6a7b986a675b3756375b075a075b0738073a253653240b187b053703270b170517072507130) = box12184_13_gram63_run32 :=
  run_from_eq row12184Orientation.signs 32 31 0xa64164b0b4a06498b6a786a78496a6756175607560b461a4653240b187b064b0b4a084a032a086b96498a1b7b6a786a78496b986a6756375b1838073a253653240b1a8b087b086b084b064b081b0b4a032a0b17086b9a3b7b6a7b986a675b3756375b075a075b0738073a253653240b187b053703270b170517072507130 box12184_13_gram63_run0_eq (box12184_13_gram63_run32_eq)

def box12184_13_gram63 : Tree 12 := .close 63 0xa64164b0b4a06498b6a786a78496a6756175607560b461a4653240b187b064b0b4a084a032a086b96498a1b7b6a786a78496b986a6756375b1838073a253653240b1a8b087b086b084b064b081b0b4a032a0b17086b9a3b7b6a7b986a675b3756375b075a075b0738073a253653240b187b053703270b170517072507130
private theorem box12184_13_gram63_checked : box12184_13_gram63.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram62_left = true :=
  Tree.checkToFrom_close_eq box12184_13_gram63_run (by decide +kernel)

private def box12184_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram62_right.bind (run row12184Orientation.signs 32 0x61a4a164a1838173a8b087b064b0b4a064988496a67561a4653240b186b064b0b4a084a032a0b17086b9b6a7b986a675637580a3b073a253653240b1a8b086b0b4a032a0b17086b9a3b7b6a7b986a675b3756375b075a0756075a253653240b1637053703270b170617072507130))).map Grid.toRows)
private def box12184_13_gram64_run0 : Option (Grid 12) := box12184_13_gram64_run0Rows.map Grid.ofRows
private theorem box12184_13_gram64_run0_eq : (box12184_13_gram62_right.bind (run row12184Orientation.signs 32 0x61a4a164a1838173a8b087b064b0b4a064988496a67561a4653240b186b064b0b4a084a032a0b17086b9b6a7b986a675637580a3b073a253653240b1a8b086b0b4a032a0b17086b9a3b7b6a7b986a675b3756375b075a0756075a253653240b1637053703270b170617072507130)) = box12184_13_gram64_run0 := by decide +kernel

private def box12184_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram64_run0.bind (run row12184Orientation.signs 23 0x61a4a164a1838173a8b087b064b0b4a064988496a67561a4653240b186b064b0b4a084a032a0b17086b9b6a7b986))).map Grid.toRows)
private def box12184_13_gram64_run32 : Option (Grid 12) := box12184_13_gram64_run32Rows.map Grid.ofRows
private theorem box12184_13_gram64_run32_eq : (box12184_13_gram64_run0.bind (run row12184Orientation.signs 23 0x61a4a164a1838173a8b087b064b0b4a064988496a67561a4653240b186b064b0b4a084a032a0b17086b9b6a7b986)) = box12184_13_gram64_run32 := by decide +kernel

private theorem box12184_13_gram64_run : box12184_13_gram62_right.bind (run row12184Orientation.signs 55 0x61a4a164a1838173a8b087b064b0b4a064988496a67561a4653240b186b064b0b4a084a032a0b17086b9b6a7b986a675637580a3b073a253653240b1a8b086b0b4a032a0b17086b9a3b7b6a7b986a675b3756375b075a0756075a253653240b1637053703270b170617072507130) = box12184_13_gram64_run32 :=
  run_from_eq row12184Orientation.signs 32 23 0x61a4a164a1838173a8b087b064b0b4a064988496a67561a4653240b186b064b0b4a084a032a0b17086b9b6a7b986a675637580a3b073a253653240b1a8b086b0b4a032a0b17086b9a3b7b6a7b986a675b3756375b075a0756075a253653240b1637053703270b170617072507130 box12184_13_gram64_run0_eq (box12184_13_gram64_run32_eq)

def box12184_13_gram64 : Tree 12 := .close 55 0x61a4a164a1838173a8b087b064b0b4a064988496a67561a4653240b186b064b0b4a084a032a0b17086b9b6a7b986a675637580a3b073a253653240b1a8b086b0b4a032a0b17086b9a3b7b6a7b986a675b3756375b075a0756075a253653240b1637053703270b170617072507130
private theorem box12184_13_gram64_checked : box12184_13_gram64.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram64_run (by decide +kernel)

def box12184_13_gram62 : Tree 12 := .split 40 0x86b9b9866375653286b086b9b6a7a6756375b1838173653240a187b0637587b3b0736532a6b032a0a130a3b7b3756375b073a253653232a06370a250613053b7b3a5a375b075a0756075605253705310 0 7 (153561165931352) box12184_13_gram63 box12184_13_gram64
private theorem box12184_13_gram62_checked : box12184_13_gram62.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram60_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram62_run box12184_13_gram62_left_eq box12184_13_gram62_right_eq box12184_13_gram63_checked box12184_13_gram64_checked

def box12184_13_gram60 : Tree 12 := .split 13 0xb265653232a06370a2505310b0a5a07560755170217072507130 0 5 (152310706543933) box12184_13_gram61 box12184_13_gram62
private theorem box12184_13_gram60_checked : box12184_13_gram60.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram60_run box12184_13_gram60_left_eq box12184_13_gram60_right_eq box12184_13_gram61_checked box12184_13_gram62_checked

def box12184_13_gram56 : Tree 12 := .split 4 0xb0a5a075a0526052 0 7 (142481401950508) box12184_13_gram57 box12184_13_gram60
private theorem box12184_13_gram56_checked : box12184_13_gram56.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram56_run box12184_13_gram56_left_eq box12184_13_gram56_right_eq box12184_13_gram57_checked box12184_13_gram60_checked

def box12184_13_gram52 : Tree 12 := .split 0 0x0 0 5 (140980850685605) box12184_13_gram53 box12184_13_gram56
theorem box12184_13_gram52_checked : box12184_13_gram52.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram52_run box12184_13_gram52_left_eq box12184_13_gram52_right_eq box12184_13_gram53_checked box12184_13_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
