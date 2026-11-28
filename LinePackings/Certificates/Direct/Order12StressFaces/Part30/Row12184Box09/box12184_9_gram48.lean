module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box09.Bounds

/-! # Gram checks for row 12184 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram32_right.bind (run row12184Orientation.signs 1 0x6052))).map Grid.toRows)
private def box12184_9_gram48_run0 : Option (Grid 12) := box12184_9_gram48_run0Rows.map Grid.ofRows
private theorem box12184_9_gram48_run0_eq : (box12184_9_gram32_right.bind (run row12184Orientation.signs 1 0x6052)) = box12184_9_gram48_run0 := by decide +kernel

private theorem box12184_9_gram48_run : box12184_9_gram32_right.bind (run row12184Orientation.signs 1 0x6052) = box12184_9_gram48_run0 :=
  box12184_9_gram48_run0_eq

private def box12184_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram48_run0 0 0 0 7 (161857173528437) false).map Grid.toRows)
private def box12184_9_gram48_left : Option (Grid 12) := box12184_9_gram48_leftRows.map Grid.ofRows
private theorem box12184_9_gram48_left_eq : splitChild? row12184Orientation.signs box12184_9_gram48_run0 0 0 0 7 (161857173528437) false = box12184_9_gram48_left := by decide +kernel

private def box12184_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram48_run0 0 0 0 7 (161857173528437) true).map Grid.toRows)
private def box12184_9_gram48_right : Option (Grid 12) := box12184_9_gram48_rightRows.map Grid.ofRows
private theorem box12184_9_gram48_right_eq : splitChild? row12184Orientation.signs box12184_9_gram48_run0 0 0 0 7 (161857173528437) true = box12184_9_gram48_right := by decide +kernel

private theorem box12184_9_gram49_run : box12184_9_gram48_left.bind (run row12184Orientation.signs 0 0x0) = box12184_9_gram48_left :=
  run_from_zero row12184Orientation.signs 0 box12184_9_gram48_left

private def box12184_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram48_left 0 0 0 5 (184461637789600) false).map Grid.toRows)
private def box12184_9_gram49_left : Option (Grid 12) := box12184_9_gram49_leftRows.map Grid.ofRows
private theorem box12184_9_gram49_left_eq : splitChild? row12184Orientation.signs box12184_9_gram48_left 0 0 0 5 (184461637789600) false = box12184_9_gram49_left := by decide +kernel

private def box12184_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram48_left 0 0 0 5 (184461637789600) true).map Grid.toRows)
private def box12184_9_gram49_right : Option (Grid 12) := box12184_9_gram49_rightRows.map Grid.ofRows
private theorem box12184_9_gram49_right_eq : splitChild? row12184Orientation.signs box12184_9_gram48_left 0 0 0 5 (184461637789600) true = box12184_9_gram49_right := by decide +kernel

private def box12184_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram49_left.bind (run row12184Orientation.signs 1 0xa052))).map Grid.toRows)
private def box12184_9_gram50_run0 : Option (Grid 12) := box12184_9_gram50_run0Rows.map Grid.ofRows
private theorem box12184_9_gram50_run0_eq : (box12184_9_gram49_left.bind (run row12184Orientation.signs 1 0xa052)) = box12184_9_gram50_run0 := by decide +kernel

private theorem box12184_9_gram50_run : box12184_9_gram49_left.bind (run row12184Orientation.signs 1 0xa052) = box12184_9_gram50_run0 :=
  box12184_9_gram50_run0_eq

private def box12184_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram50_run0 0 0 0 7 (139692871304202) false).map Grid.toRows)
private def box12184_9_gram50_left : Option (Grid 12) := box12184_9_gram50_leftRows.map Grid.ofRows
private theorem box12184_9_gram50_left_eq : splitChild? row12184Orientation.signs box12184_9_gram50_run0 0 0 0 7 (139692871304202) false = box12184_9_gram50_left := by decide +kernel

private def box12184_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram50_run0 0 0 0 7 (139692871304202) true).map Grid.toRows)
private def box12184_9_gram50_right : Option (Grid 12) := box12184_9_gram50_rightRows.map Grid.ofRows
private theorem box12184_9_gram50_right_eq : splitChild? row12184Orientation.signs box12184_9_gram50_run0 0 0 0 7 (139692871304202) true = box12184_9_gram50_right := by decide +kernel

private def box12184_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram50_left.bind (run row12184Orientation.signs 8 0x61205120b0a5a0756370217072507130))).map Grid.toRows)
private def box12184_9_gram51_run0 : Option (Grid 12) := box12184_9_gram51_run0Rows.map Grid.ofRows
private theorem box12184_9_gram51_run0_eq : (box12184_9_gram50_left.bind (run row12184Orientation.signs 8 0x61205120b0a5a0756370217072507130)) = box12184_9_gram51_run0 := by decide +kernel

private theorem box12184_9_gram51_run : box12184_9_gram50_left.bind (run row12184Orientation.signs 8 0x61205120b0a5a0756370217072507130) = box12184_9_gram51_run0 :=
  box12184_9_gram51_run0_eq

private def box12184_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram51_run0 0 0 0 5 (172951335580479) false).map Grid.toRows)
private def box12184_9_gram51_left : Option (Grid 12) := box12184_9_gram51_leftRows.map Grid.ofRows
private theorem box12184_9_gram51_left_eq : splitChild? row12184Orientation.signs box12184_9_gram51_run0 0 0 0 5 (172951335580479) false = box12184_9_gram51_left := by decide +kernel

private def box12184_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram51_run0 0 0 0 5 (172951335580479) true).map Grid.toRows)
private def box12184_9_gram51_right : Option (Grid 12) := box12184_9_gram51_rightRows.map Grid.ofRows
private theorem box12184_9_gram51_right_eq : splitChild? row12184Orientation.signs box12184_9_gram51_run0 0 0 0 5 (172951335580479) true = box12184_9_gram51_right := by decide +kernel

private def box12184_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram51_left.bind (run row12184Orientation.signs 32 0xa641a621a6b061b02150b6405120649840b68496217661b460b461a48694605286b084b064b065206498a1b740b68496b17560b46052653240b186b084b064b086b951b7b9866375b17560b4b18380736052653240b187b086b086b951b7b986b3756375b175b1838173b07380736052653287b086b032a06370a25053b7b3a7b3a5a3756375b075a0756052653253703270517072505310))).map Grid.toRows)
private def box12184_9_gram52_run0 : Option (Grid 12) := box12184_9_gram52_run0Rows.map Grid.ofRows
private theorem box12184_9_gram52_run0_eq : (box12184_9_gram51_left.bind (run row12184Orientation.signs 32 0xa641a621a6b061b02150b6405120649840b68496217661b460b461a48694605286b084b064b065206498a1b740b68496b17560b46052653240b186b084b064b086b951b7b9866375b17560b4b18380736052653240b187b086b086b951b7b986b3756375b175b1838173b07380736052653287b086b032a06370a25053b7b3a7b3a5a3756375b075a0756052653253703270517072505310)) = box12184_9_gram52_run0 := by decide +kernel

private def box12184_9_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram52_run0.bind (run row12184Orientation.signs 32 0xa641a621a6b061b02150b6405120649840b68496217661b460b461a48694605286b084b064b065206498a1b740b68496b17560b46052653240b186b084b064b086b951b7b9866375b17560b4b18380736052653240b187b0))).map Grid.toRows)
private def box12184_9_gram52_run32 : Option (Grid 12) := box12184_9_gram52_run32Rows.map Grid.ofRows
private theorem box12184_9_gram52_run32_eq : (box12184_9_gram52_run0.bind (run row12184Orientation.signs 32 0xa641a621a6b061b02150b6405120649840b68496217661b460b461a48694605286b084b064b065206498a1b740b68496b17560b46052653240b186b084b064b086b951b7b9866375b17560b4b18380736052653240b187b0)) = box12184_9_gram52_run32 := by decide +kernel

private def box12184_9_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram52_run32.bind (run row12184Orientation.signs 12 0xa641a621a6b061b02150b6405120649840b68496217661b4))).map Grid.toRows)
private def box12184_9_gram52_run64 : Option (Grid 12) := box12184_9_gram52_run64Rows.map Grid.ofRows
private theorem box12184_9_gram52_run64_eq : (box12184_9_gram52_run32.bind (run row12184Orientation.signs 12 0xa641a621a6b061b02150b6405120649840b68496217661b4)) = box12184_9_gram52_run64 := by decide +kernel

private theorem box12184_9_gram52_run : box12184_9_gram51_left.bind (run row12184Orientation.signs 76 0xa641a621a6b061b02150b6405120649840b68496217661b460b461a48694605286b084b064b065206498a1b740b68496b17560b46052653240b186b084b064b086b951b7b9866375b17560b4b18380736052653240b187b086b086b951b7b986b3756375b175b1838173b07380736052653287b086b032a06370a25053b7b3a7b3a5a3756375b075a0756052653253703270517072505310) = box12184_9_gram52_run64 :=
  run_from_eq row12184Orientation.signs 32 44 0xa641a621a6b061b02150b6405120649840b68496217661b460b461a48694605286b084b064b065206498a1b740b68496b17560b46052653240b186b084b064b086b951b7b9866375b17560b4b18380736052653240b187b086b086b951b7b986b3756375b175b1838173b07380736052653287b086b032a06370a25053b7b3a7b3a5a3756375b075a0756052653253703270517072505310 box12184_9_gram52_run0_eq (run_from_eq row12184Orientation.signs 32 12 0xa641a621a6b061b02150b6405120649840b68496217661b460b461a48694605286b084b064b065206498a1b740b68496b17560b46052653240b186b084b064b086b951b7b9866375b17560b4b18380736052653240b187b0 box12184_9_gram52_run32_eq (box12184_9_gram52_run64_eq))

def box12184_9_gram52 : Tree 12 := .close 76 0xa641a621a6b061b02150b6405120649840b68496217661b460b461a48694605286b084b064b065206498a1b740b68496b17560b46052653240b186b084b064b086b951b7b9866375b17560b4b18380736052653240b187b086b086b951b7b986b3756375b175b1838173b07380736052653287b086b032a06370a25053b7b3a7b3a5a3756375b075a0756052653253703270517072505310
private theorem box12184_9_gram52_checked : box12184_9_gram52.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box12184_9_gram52_run (by decide +kernel)

private def box12184_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram51_right.bind (run row12184Orientation.signs 32 0x61b46052653264b0637040b16375b1836052653240a153b7b375b1758173b07387b032a0b37063705370b3105310b1a5b175a1756175b075a07560755170a2505120))).map Grid.toRows)
private def box12184_9_gram53_run0 : Option (Grid 12) := box12184_9_gram53_run0Rows.map Grid.ofRows
private theorem box12184_9_gram53_run0_eq : (box12184_9_gram51_right.bind (run row12184Orientation.signs 32 0x61b46052653264b0637040b16375b1836052653240a153b7b375b1758173b07387b032a0b37063705370b3105310b1a5b175a1756175b075a07560755170a2505120)) = box12184_9_gram53_run0 := by decide +kernel

private def box12184_9_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram53_run0.bind (run row12184Orientation.signs 1 0x61b4))).map Grid.toRows)
private def box12184_9_gram53_run32 : Option (Grid 12) := box12184_9_gram53_run32Rows.map Grid.ofRows
private theorem box12184_9_gram53_run32_eq : (box12184_9_gram53_run0.bind (run row12184Orientation.signs 1 0x61b4)) = box12184_9_gram53_run32 := by decide +kernel

private theorem box12184_9_gram53_run : box12184_9_gram51_right.bind (run row12184Orientation.signs 33 0x61b46052653264b0637040b16375b1836052653240a153b7b375b1758173b07387b032a0b37063705370b3105310b1a5b175a1756175b075a07560755170a2505120) = box12184_9_gram53_run32 :=
  run_from_eq row12184Orientation.signs 32 1 0x61b46052653264b0637040b16375b1836052653240a153b7b375b1758173b07387b032a0b37063705370b3105310b1a5b175a1756175b075a07560755170a2505120 box12184_9_gram53_run0_eq (box12184_9_gram53_run32_eq)

private def box12184_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram53_run32 0 0 0 7 (128610720192085) false).map Grid.toRows)
private def box12184_9_gram53_left : Option (Grid 12) := box12184_9_gram53_leftRows.map Grid.ofRows
private theorem box12184_9_gram53_left_eq : splitChild? row12184Orientation.signs box12184_9_gram53_run32 0 0 0 7 (128610720192085) false = box12184_9_gram53_left := by decide +kernel

private def box12184_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram53_run32 0 0 0 7 (128610720192085) true).map Grid.toRows)
private def box12184_9_gram53_right : Option (Grid 12) := box12184_9_gram53_rightRows.map Grid.ofRows
private theorem box12184_9_gram53_right_eq : splitChild? row12184Orientation.signs box12184_9_gram53_run32 0 0 0 7 (128610720192085) true = box12184_9_gram53_right := by decide +kernel

private def box12184_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram53_left.bind (run row12184Orientation.signs 21 0x649886a78496a67565727261652187b086b084b064b02170b075617260727261a6b05170217072507130))).map Grid.toRows)
private def box12184_9_gram54_run0 : Option (Grid 12) := box12184_9_gram54_run0Rows.map Grid.ofRows
private theorem box12184_9_gram54_run0_eq : (box12184_9_gram53_left.bind (run row12184Orientation.signs 21 0x649886a78496a67565727261652187b086b084b064b02170b075617260727261a6b05170217072507130)) = box12184_9_gram54_run0 := by decide +kernel

private theorem box12184_9_gram54_run : box12184_9_gram53_left.bind (run row12184Orientation.signs 21 0x649886a78496a67565727261652187b086b084b064b02170b075617260727261a6b05170217072507130) = box12184_9_gram54_run0 :=
  box12184_9_gram54_run0_eq

def box12184_9_gram54 : Tree 12 := .close 21 0x649886a78496a67565727261652187b086b084b064b02170b075617260727261a6b05170217072507130
private theorem box12184_9_gram54_checked : box12184_9_gram54.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram53_left = true :=
  Tree.checkToFrom_close_eq box12184_9_gram54_run (by decide +kernel)

private def box12184_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram53_right.bind (run row12184Orientation.signs 32 0xa64164b061706498a1b7b6a78496a67561a4b1836052653240b186b084b064b06370327086b9a1b7b6a740b6b986a675b3756375b175b075a653605265326071726186b063705370327061705170217072507130))).map Grid.toRows)
private def box12184_9_gram55_run0 : Option (Grid 12) := box12184_9_gram55_run0Rows.map Grid.ofRows
private theorem box12184_9_gram55_run0_eq : (box12184_9_gram53_right.bind (run row12184Orientation.signs 32 0xa64164b061706498a1b7b6a78496a67561a4b1836052653240b186b084b064b06370327086b9a1b7b6a740b6b986a675b3756375b175b075a653605265326071726186b063705370327061705170217072507130)) = box12184_9_gram55_run0 := by decide +kernel

private def box12184_9_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram55_run0.bind (run row12184Orientation.signs 10 0xa64164b061706498a1b7b6a78496a67561a4b183))).map Grid.toRows)
private def box12184_9_gram55_run32 : Option (Grid 12) := box12184_9_gram55_run32Rows.map Grid.ofRows
private theorem box12184_9_gram55_run32_eq : (box12184_9_gram55_run0.bind (run row12184Orientation.signs 10 0xa64164b061706498a1b7b6a78496a67561a4b183)) = box12184_9_gram55_run32 := by decide +kernel

private theorem box12184_9_gram55_run : box12184_9_gram53_right.bind (run row12184Orientation.signs 42 0xa64164b061706498a1b7b6a78496a67561a4b1836052653240b186b084b064b06370327086b9a1b7b6a740b6b986a675b3756375b175b075a653605265326071726186b063705370327061705170217072507130) = box12184_9_gram55_run32 :=
  run_from_eq row12184Orientation.signs 32 10 0xa64164b061706498a1b7b6a78496a67561a4b1836052653240b186b084b064b06370327086b9a1b7b6a740b6b986a675b3756375b175b075a653605265326071726186b063705370327061705170217072507130 box12184_9_gram55_run0_eq (box12184_9_gram55_run32_eq)

def box12184_9_gram55 : Tree 12 := .close 42 0xa64164b061706498a1b7b6a78496a67561a4b1836052653240b186b084b064b06370327086b9a1b7b6a740b6b986a675b3756375b175b075a653605265326071726186b063705370327061705170217072507130
private theorem box12184_9_gram55_checked : box12184_9_gram55.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram53_right = true :=
  Tree.checkToFrom_close_eq box12184_9_gram55_run (by decide +kernel)

def box12184_9_gram53 : Tree 12 := .split 33 0x61b46052653264b0637040b16375b1836052653240a153b7b375b1758173b07387b032a0b37063705370b3105310b1a5b175a1756175b075a07560755170a2505120 0 7 (128610720192085) box12184_9_gram54 box12184_9_gram55
private theorem box12184_9_gram53_checked : box12184_9_gram53.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram51_right = true :=
  Tree.checkToFrom_split_eq box12184_9_gram53_run box12184_9_gram53_left_eq box12184_9_gram53_right_eq box12184_9_gram54_checked box12184_9_gram55_checked

def box12184_9_gram51 : Tree 12 := .split 8 0x61205120b0a5a0756370217072507130 0 5 (172951335580479) box12184_9_gram52 box12184_9_gram53
private theorem box12184_9_gram51_checked : box12184_9_gram51.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box12184_9_gram51_run box12184_9_gram51_left_eq box12184_9_gram51_right_eq box12184_9_gram52_checked box12184_9_gram53_checked

private def box12184_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram50_right.bind (run row12184Orientation.signs 7 0xb2a5a052a250a075607551707130))).map Grid.toRows)
private def box12184_9_gram56_run0 : Option (Grid 12) := box12184_9_gram56_run0Rows.map Grid.ofRows
private theorem box12184_9_gram56_run0_eq : (box12184_9_gram50_right.bind (run row12184Orientation.signs 7 0xb2a5a052a250a075607551707130)) = box12184_9_gram56_run0 := by decide +kernel

private theorem box12184_9_gram56_run : box12184_9_gram50_right.bind (run row12184Orientation.signs 7 0xb2a5a052a250a075607551707130) = box12184_9_gram56_run0 :=
  box12184_9_gram56_run0_eq

private def box12184_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram56_run0 0 0 0 5 (172951335580479) false).map Grid.toRows)
private def box12184_9_gram56_left : Option (Grid 12) := box12184_9_gram56_leftRows.map Grid.ofRows
private theorem box12184_9_gram56_left_eq : splitChild? row12184Orientation.signs box12184_9_gram56_run0 0 0 0 5 (172951335580479) false = box12184_9_gram56_left := by decide +kernel

private def box12184_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram56_run0 0 0 0 5 (172951335580479) true).map Grid.toRows)
private def box12184_9_gram56_right : Option (Grid 12) := box12184_9_gram56_rightRows.map Grid.ofRows
private theorem box12184_9_gram56_right_eq : splitChild? row12184Orientation.signs box12184_9_gram56_run0 0 0 0 5 (172951335580479) true = box12184_9_gram56_right := by decide +kernel

private def box12184_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram56_left.bind (run row12184Orientation.signs 32 0x431043b840a840b68496869486b084b064b06498b6a740b68496a675653286b084b064b032a0a253a0526052653240b186b9b6a740b6b986a6756375b1838173653287b086b064b032a0b17086b9b6a7b986b675a675b3756375b07587b3b173b073a653a253a0526052653240a186b032a06370a250a130a3b753b7b0a5b375a075b073b3a2a05232a05370a2505310))).map Grid.toRows)
private def box12184_9_gram57_run0 : Option (Grid 12) := box12184_9_gram57_run0Rows.map Grid.ofRows
private theorem box12184_9_gram57_run0_eq : (box12184_9_gram56_left.bind (run row12184Orientation.signs 32 0x431043b840a840b68496869486b084b064b06498b6a740b68496a675653286b084b064b032a0a253a0526052653240b186b9b6a740b6b986a6756375b1838173653287b086b064b032a0b17086b9b6a7b986b675a675b3756375b07587b3b173b073a653a253a0526052653240a186b032a06370a250a130a3b753b7b0a5b375a075b073b3a2a05232a05370a2505310)) = box12184_9_gram57_run0 := by decide +kernel

private def box12184_9_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram57_run0.bind (run row12184Orientation.signs 32 0x431043b840a840b68496869486b084b064b06498b6a740b68496a675653286b084b064b032a0a253a0526052653240b186b9b6a740b6b986a6756375b1838173653287b086b064b032a0b17086b9b6a7))).map Grid.toRows)
private def box12184_9_gram57_run32 : Option (Grid 12) := box12184_9_gram57_run32Rows.map Grid.ofRows
private theorem box12184_9_gram57_run32_eq : (box12184_9_gram57_run0.bind (run row12184Orientation.signs 32 0x431043b840a840b68496869486b084b064b06498b6a740b68496a675653286b084b064b032a0a253a0526052653240b186b9b6a740b6b986a6756375b1838173653287b086b064b032a0b17086b9b6a7)) = box12184_9_gram57_run32 := by decide +kernel

private def box12184_9_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram57_run32.bind (run row12184Orientation.signs 8 0x431043b840a840b68496869486b084b0))).map Grid.toRows)
private def box12184_9_gram57_run64 : Option (Grid 12) := box12184_9_gram57_run64Rows.map Grid.ofRows
private theorem box12184_9_gram57_run64_eq : (box12184_9_gram57_run32.bind (run row12184Orientation.signs 8 0x431043b840a840b68496869486b084b0)) = box12184_9_gram57_run64 := by decide +kernel

private theorem box12184_9_gram57_run : box12184_9_gram56_left.bind (run row12184Orientation.signs 72 0x431043b840a840b68496869486b084b064b06498b6a740b68496a675653286b084b064b032a0a253a0526052653240b186b9b6a740b6b986a6756375b1838173653287b086b064b032a0b17086b9b6a7b986b675a675b3756375b07587b3b173b073a653a253a0526052653240a186b032a06370a250a130a3b753b7b0a5b375a075b073b3a2a05232a05370a2505310) = box12184_9_gram57_run64 :=
  run_from_eq row12184Orientation.signs 32 40 0x431043b840a840b68496869486b084b064b06498b6a740b68496a675653286b084b064b032a0a253a0526052653240b186b9b6a740b6b986a6756375b1838173653287b086b064b032a0b17086b9b6a7b986b675a675b3756375b07587b3b173b073a653a253a0526052653240a186b032a06370a250a130a3b753b7b0a5b375a075b073b3a2a05232a05370a2505310 box12184_9_gram57_run0_eq (run_from_eq row12184Orientation.signs 32 8 0x431043b840a840b68496869486b084b064b06498b6a740b68496a675653286b084b064b032a0a253a0526052653240b186b9b6a740b6b986a6756375b1838173653287b086b064b032a0b17086b9b6a7 box12184_9_gram57_run32_eq (box12184_9_gram57_run64_eq))

def box12184_9_gram57 : Tree 12 := .close 72 0x431043b840a840b68496869486b084b064b06498b6a740b68496a675653286b084b064b032a0a253a0526052653240b186b9b6a740b6b986a6756375b1838173653287b086b064b032a0b17086b9b6a7b986b675a675b3756375b07587b3b173b073a653a253a0526052653240a186b032a06370a250a130a3b753b7b0a5b375a075b073b3a2a05232a05370a2505310
private theorem box12184_9_gram57_checked : box12184_9_gram57.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram56_left = true :=
  Tree.checkToFrom_close_eq box12184_9_gram57_run (by decide +kernel)

private def box12184_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram56_right.bind (run row12184Orientation.signs 32 0xa196a67591a4a19461946532a94164b091b053a032a0b980a9806370a1306130a3b790b6b0a5b375637591a490a4b1a2a0526052653240a132a0b980a980637021705360a250a13072baa3b7b6a790b6a675b375637560526532a8b053a032a0b9806370a3b7b6a790b6b986b2a5b0a5a675b3759062a0526052653286b032a063705360a25053b7b6a792b6b0a5b675a6756375b173b3a2a05260526532a6b053a0b2a032a06370a250b175b075a0756075a05260525170a2505310))).map Grid.toRows)
private def box12184_9_gram58_run0 : Option (Grid 12) := box12184_9_gram58_run0Rows.map Grid.ofRows
private theorem box12184_9_gram58_run0_eq : (box12184_9_gram56_right.bind (run row12184Orientation.signs 32 0xa196a67591a4a19461946532a94164b091b053a032a0b980a9806370a1306130a3b790b6b0a5b375637591a490a4b1a2a0526052653240a132a0b980a980637021705360a250a13072baa3b7b6a790b6a675b375637560526532a8b053a032a0b9806370a3b7b6a790b6b986b2a5b0a5a675b3759062a0526052653286b032a063705360a25053b7b6a792b6b0a5b675a6756375b173b3a2a05260526532a6b053a0b2a032a06370a250b175b075a0756075a05260525170a2505310)) = box12184_9_gram58_run0 := by decide +kernel

private def box12184_9_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram58_run0.bind (run row12184Orientation.signs 32 0xa196a67591a4a19461946532a94164b091b053a032a0b980a9806370a1306130a3b790b6b0a5b375637591a490a4b1a2a0526052653240a132a0b980a980637021705360a250a13072baa3b7b6a790b6a675b375637560526532a8b053a032a0b9806370a3b7b6a790b6b986b2a5b0a5a675b3759062a05260526532))).map Grid.toRows)
private def box12184_9_gram58_run32 : Option (Grid 12) := box12184_9_gram58_run32Rows.map Grid.ofRows
private theorem box12184_9_gram58_run32_eq : (box12184_9_gram58_run0.bind (run row12184Orientation.signs 32 0xa196a67591a4a19461946532a94164b091b053a032a0b980a9806370a1306130a3b790b6b0a5b375637591a490a4b1a2a0526052653240a132a0b980a980637021705360a250a13072baa3b7b6a790b6a675b375637560526532a8b053a032a0b9806370a3b7b6a790b6b986b2a5b0a5a675b3759062a05260526532)) = box12184_9_gram58_run32 := by decide +kernel

private def box12184_9_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram58_run32.bind (run row12184Orientation.signs 30 0xa196a67591a4a19461946532a94164b091b053a032a0b980a9806370a1306130a3b790b6b0a5b375637591a490a4b1a2a0526052653240a132a0b980))).map Grid.toRows)
private def box12184_9_gram58_run64 : Option (Grid 12) := box12184_9_gram58_run64Rows.map Grid.ofRows
private theorem box12184_9_gram58_run64_eq : (box12184_9_gram58_run32.bind (run row12184Orientation.signs 30 0xa196a67591a4a19461946532a94164b091b053a032a0b980a9806370a1306130a3b790b6b0a5b375637591a490a4b1a2a0526052653240a132a0b980)) = box12184_9_gram58_run64 := by decide +kernel

private theorem box12184_9_gram58_run : box12184_9_gram56_right.bind (run row12184Orientation.signs 94 0xa196a67591a4a19461946532a94164b091b053a032a0b980a9806370a1306130a3b790b6b0a5b375637591a490a4b1a2a0526052653240a132a0b980a980637021705360a250a13072baa3b7b6a790b6a675b375637560526532a8b053a032a0b9806370a3b7b6a790b6b986b2a5b0a5a675b3759062a0526052653286b032a063705360a25053b7b6a792b6b0a5b675a6756375b173b3a2a05260526532a6b053a0b2a032a06370a250b175b075a0756075a05260525170a2505310) = box12184_9_gram58_run64 :=
  run_from_eq row12184Orientation.signs 32 62 0xa196a67591a4a19461946532a94164b091b053a032a0b980a9806370a1306130a3b790b6b0a5b375637591a490a4b1a2a0526052653240a132a0b980a980637021705360a250a13072baa3b7b6a790b6a675b375637560526532a8b053a032a0b9806370a3b7b6a790b6b986b2a5b0a5a675b3759062a0526052653286b032a063705360a25053b7b6a792b6b0a5b675a6756375b173b3a2a05260526532a6b053a0b2a032a06370a250b175b075a0756075a05260525170a2505310 box12184_9_gram58_run0_eq (run_from_eq row12184Orientation.signs 32 30 0xa196a67591a4a19461946532a94164b091b053a032a0b980a9806370a1306130a3b790b6b0a5b375637591a490a4b1a2a0526052653240a132a0b980a980637021705360a250a13072baa3b7b6a790b6a675b375637560526532a8b053a032a0b9806370a3b7b6a790b6b986b2a5b0a5a675b3759062a05260526532 box12184_9_gram58_run32_eq (box12184_9_gram58_run64_eq))

def box12184_9_gram58 : Tree 12 := .close 94 0xa196a67591a4a19461946532a94164b091b053a032a0b980a9806370a1306130a3b790b6b0a5b375637591a490a4b1a2a0526052653240a132a0b980a980637021705360a250a13072baa3b7b6a790b6a675b375637560526532a8b053a032a0b9806370a3b7b6a790b6b986b2a5b0a5a675b3759062a0526052653286b032a063705360a25053b7b6a792b6b0a5b675a6756375b173b3a2a05260526532a6b053a0b2a032a06370a250b175b075a0756075a05260525170a2505310
private theorem box12184_9_gram58_checked : box12184_9_gram58.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram56_right = true :=
  Tree.checkToFrom_close_eq box12184_9_gram58_run (by decide +kernel)

def box12184_9_gram56 : Tree 12 := .split 7 0xb2a5a052a250a075607551707130 0 5 (172951335580479) box12184_9_gram57 box12184_9_gram58
private theorem box12184_9_gram56_checked : box12184_9_gram56.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram50_right = true :=
  Tree.checkToFrom_split_eq box12184_9_gram56_run box12184_9_gram56_left_eq box12184_9_gram56_right_eq box12184_9_gram57_checked box12184_9_gram58_checked

def box12184_9_gram50 : Tree 12 := .split 1 0xa052 0 7 (139692871304202) box12184_9_gram51 box12184_9_gram56
private theorem box12184_9_gram50_checked : box12184_9_gram50.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram49_left = true :=
  Tree.checkToFrom_split_eq box12184_9_gram50_run box12184_9_gram50_left_eq box12184_9_gram50_right_eq box12184_9_gram51_checked box12184_9_gram56_checked

private def box12184_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram49_right.bind (run row12184Orientation.signs 9 0x6130a052605263706520a2b5a0756075b265))).map Grid.toRows)
private def box12184_9_gram59_run0 : Option (Grid 12) := box12184_9_gram59_run0Rows.map Grid.ofRows
private theorem box12184_9_gram59_run0_eq : (box12184_9_gram49_right.bind (run row12184Orientation.signs 9 0x6130a052605263706520a2b5a0756075b265)) = box12184_9_gram59_run0 := by decide +kernel

private theorem box12184_9_gram59_run : box12184_9_gram49_right.bind (run row12184Orientation.signs 9 0x6130a052605263706520a2b5a0756075b265) = box12184_9_gram59_run0 :=
  box12184_9_gram59_run0_eq

private def box12184_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram59_run0 0 0 0 7 (139692871304202) false).map Grid.toRows)
private def box12184_9_gram59_left : Option (Grid 12) := box12184_9_gram59_leftRows.map Grid.ofRows
private theorem box12184_9_gram59_left_eq : splitChild? row12184Orientation.signs box12184_9_gram59_run0 0 0 0 7 (139692871304202) false = box12184_9_gram59_left := by decide +kernel

private def box12184_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram59_run0 0 0 0 7 (139692871304202) true).map Grid.toRows)
private def box12184_9_gram59_right : Option (Grid 12) := box12184_9_gram59_rightRows.map Grid.ofRows
private theorem box12184_9_gram59_right_eq : splitChild? row12184Orientation.signs box12184_9_gram59_run0 0 0 0 7 (139692871304202) true = box12184_9_gram59_right := by decide +kernel

private def box12184_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram59_left.bind (run row12184Orientation.signs 5 0x6175a0525170a2507130))).map Grid.toRows)
private def box12184_9_gram60_run0 : Option (Grid 12) := box12184_9_gram60_run0Rows.map Grid.ofRows
private theorem box12184_9_gram60_run0_eq : (box12184_9_gram59_left.bind (run row12184Orientation.signs 5 0x6175a0525170a2507130)) = box12184_9_gram60_run0 := by decide +kernel

private theorem box12184_9_gram60_run : box12184_9_gram59_left.bind (run row12184Orientation.signs 5 0x6175a0525170a2507130) = box12184_9_gram60_run0 :=
  box12184_9_gram60_run0_eq

private def box12184_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram60_run0 0 0 0 5 (195971939998720) false).map Grid.toRows)
private def box12184_9_gram60_left : Option (Grid 12) := box12184_9_gram60_leftRows.map Grid.ofRows
private theorem box12184_9_gram60_left_eq : splitChild? row12184Orientation.signs box12184_9_gram60_run0 0 0 0 5 (195971939998720) false = box12184_9_gram60_left := by decide +kernel

private def box12184_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram60_run0 0 0 0 5 (195971939998720) true).map Grid.toRows)
private def box12184_9_gram60_right : Option (Grid 12) := box12184_9_gram60_rightRows.map Grid.ofRows
private theorem box12184_9_gram60_right_eq : splitChild? row12184Orientation.signs box12184_9_gram60_run0 0 0 0 5 (195971939998720) true = box12184_9_gram60_right := by decide +kernel

private def box12184_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram60_left.bind (run row12184Orientation.signs 32 0x6375b1a260524031b2a086b9b6a7b986b176b2a5a675a0526170a250a1306520b075a0526052a6b086b0a2506520b0a5b075a075a05260522170a250725065205310))).map Grid.toRows)
private def box12184_9_gram61_run0 : Option (Grid 12) := box12184_9_gram61_run0Rows.map Grid.ofRows
private theorem box12184_9_gram61_run0_eq : (box12184_9_gram60_left.bind (run row12184Orientation.signs 32 0x6375b1a260524031b2a086b9b6a7b986b176b2a5a675a0526170a250a1306520b075a0526052a6b086b0a2506520b0a5b075a075a05260522170a250725065205310)) = box12184_9_gram61_run0 := by decide +kernel

private def box12184_9_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram61_run0.bind (run row12184Orientation.signs 1 0x6375))).map Grid.toRows)
private def box12184_9_gram61_run32 : Option (Grid 12) := box12184_9_gram61_run32Rows.map Grid.ofRows
private theorem box12184_9_gram61_run32_eq : (box12184_9_gram61_run0.bind (run row12184Orientation.signs 1 0x6375)) = box12184_9_gram61_run32 := by decide +kernel

private theorem box12184_9_gram61_run : box12184_9_gram60_left.bind (run row12184Orientation.signs 33 0x6375b1a260524031b2a086b9b6a7b986b176b2a5a675a0526170a250a1306520b075a0526052a6b086b0a2506520b0a5b075a075a05260522170a250725065205310) = box12184_9_gram61_run32 :=
  run_from_eq row12184Orientation.signs 32 1 0x6375b1a260524031b2a086b9b6a7b986b176b2a5a675a0526170a250a1306520b075a0526052a6b086b0a2506520b0a5b075a075a05260522170a250725065205310 box12184_9_gram61_run0_eq (box12184_9_gram61_run32_eq)

private def box12184_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram61_run32 0 0 0 7 (128610720192085) false).map Grid.toRows)
private def box12184_9_gram61_left : Option (Grid 12) := box12184_9_gram61_leftRows.map Grid.ofRows
private theorem box12184_9_gram61_left_eq : splitChild? row12184Orientation.signs box12184_9_gram61_run32 0 0 0 7 (128610720192085) false = box12184_9_gram61_left := by decide +kernel

private def box12184_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_9_gram61_run32 0 0 0 7 (128610720192085) true).map Grid.toRows)
private def box12184_9_gram61_right : Option (Grid 12) := box12184_9_gram61_rightRows.map Grid.ofRows
private theorem box12184_9_gram61_right_eq : splitChild? row12184Orientation.signs box12184_9_gram61_run32 0 0 0 7 (128610720192085) true = box12184_9_gram61_right := by decide +kernel

private def box12184_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram61_left.bind (run row12184Orientation.signs 32 0x217672b5b2a5b275a27561a4b271726164b021706498b6a78496a67561a46052653264b140a1726186b084b0637061705310a1b7b6a740b6a6756375b175b075a07561b461a4a183817380736052653264b140b187b064b0637053703270b17061705170217072507130))).map Grid.toRows)
private def box12184_9_gram62_run0 : Option (Grid 12) := box12184_9_gram62_run0Rows.map Grid.ofRows
private theorem box12184_9_gram62_run0_eq : (box12184_9_gram61_left.bind (run row12184Orientation.signs 32 0x217672b5b2a5b275a27561a4b271726164b021706498b6a78496a67561a46052653264b140a1726186b084b0637061705310a1b7b6a740b6a6756375b175b075a07561b461a4a183817380736052653264b140b187b064b0637053703270b17061705170217072507130)) = box12184_9_gram62_run0 := by decide +kernel

private def box12184_9_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram62_run0.bind (run row12184Orientation.signs 21 0x217672b5b2a5b275a27561a4b271726164b021706498b6a78496a67561a46052653264b140a1726186b0))).map Grid.toRows)
private def box12184_9_gram62_run32 : Option (Grid 12) := box12184_9_gram62_run32Rows.map Grid.ofRows
private theorem box12184_9_gram62_run32_eq : (box12184_9_gram62_run0.bind (run row12184Orientation.signs 21 0x217672b5b2a5b275a27561a4b271726164b021706498b6a78496a67561a46052653264b140a1726186b0)) = box12184_9_gram62_run32 := by decide +kernel

private theorem box12184_9_gram62_run : box12184_9_gram61_left.bind (run row12184Orientation.signs 53 0x217672b5b2a5b275a27561a4b271726164b021706498b6a78496a67561a46052653264b140a1726186b084b0637061705310a1b7b6a740b6a6756375b175b075a07561b461a4a183817380736052653264b140b187b064b0637053703270b17061705170217072507130) = box12184_9_gram62_run32 :=
  run_from_eq row12184Orientation.signs 32 21 0x217672b5b2a5b275a27561a4b271726164b021706498b6a78496a67561a46052653264b140a1726186b084b0637061705310a1b7b6a740b6a6756375b175b075a07561b461a4a183817380736052653264b140b187b064b0637053703270b17061705170217072507130 box12184_9_gram62_run0_eq (box12184_9_gram62_run32_eq)

def box12184_9_gram62 : Tree 12 := .close 53 0x217672b5b2a5b275a27561a4b271726164b021706498b6a78496a67561a46052653264b140a1726186b084b0637061705310a1b7b6a740b6a6756375b175b075a07561b461a4a183817380736052653264b140b187b064b0637053703270b17061705170217072507130
private theorem box12184_9_gram62_checked : box12184_9_gram62.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram61_left = true :=
  Tree.checkToFrom_close_eq box12184_9_gram62_run (by decide +kernel)

private def box12184_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram61_right.bind (run row12184Orientation.signs 30 0xa64164b06498a1b7849661a4b16464b140b186b084b0b1706170a1b7b6a740b6a675b07561b46052653264b140b164b0637053703270b17072507130))).map Grid.toRows)
private def box12184_9_gram63_run0 : Option (Grid 12) := box12184_9_gram63_run0Rows.map Grid.ofRows
private theorem box12184_9_gram63_run0_eq : (box12184_9_gram61_right.bind (run row12184Orientation.signs 30 0xa64164b06498a1b7849661a4b16464b140b186b084b0b1706170a1b7b6a740b6a675b07561b46052653264b140b164b0637053703270b17072507130)) = box12184_9_gram63_run0 := by decide +kernel

private theorem box12184_9_gram63_run : box12184_9_gram61_right.bind (run row12184Orientation.signs 30 0xa64164b06498a1b7849661a4b16464b140b186b084b0b1706170a1b7b6a740b6a675b07561b46052653264b140b164b0637053703270b17072507130) = box12184_9_gram63_run0 :=
  box12184_9_gram63_run0_eq

def box12184_9_gram63 : Tree 12 := .close 30 0xa64164b06498a1b7849661a4b16464b140b186b084b0b1706170a1b7b6a740b6a675b07561b46052653264b140b164b0637053703270b17072507130
private theorem box12184_9_gram63_checked : box12184_9_gram63.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram61_right = true :=
  Tree.checkToFrom_close_eq box12184_9_gram63_run (by decide +kernel)

def box12184_9_gram61 : Tree 12 := .split 33 0x6375b1a260524031b2a086b9b6a7b986b176b2a5a675a0526170a250a1306520b075a0526052a6b086b0a2506520b0a5b075a075a05260522170a250725065205310 0 7 (128610720192085) box12184_9_gram62 box12184_9_gram63
private theorem box12184_9_gram61_checked : box12184_9_gram61.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram60_left = true :=
  Tree.checkToFrom_split_eq box12184_9_gram61_run box12184_9_gram61_left_eq box12184_9_gram61_right_eq box12184_9_gram62_checked box12184_9_gram63_checked

private def box12184_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram60_right.bind (run row12184Orientation.signs 32 0xb196b17591a461a4b1a2a14242a051a0b980a980217042b690b6b980a1306130a2b5b2a59062a0526052a8b064b0b2a06520421072bab6a792b690b640b6b986a2b5b2a5b0a5a675a0526052403186b064b0b2a0637065204310b6a740b6a2b5b2a5b0a5b675a6756375a05260524031a6b0b2a0a25065205310b1766175b075a0756075a052605265705170a250))).map Grid.toRows)
private def box12184_9_gram64_run0 : Option (Grid 12) := box12184_9_gram64_run0Rows.map Grid.ofRows
private theorem box12184_9_gram64_run0_eq : (box12184_9_gram60_right.bind (run row12184Orientation.signs 32 0xb196b17591a461a4b1a2a14242a051a0b980a980217042b690b6b980a1306130a2b5b2a59062a0526052a8b064b0b2a06520421072bab6a792b690b640b6b986a2b5b2a5b0a5a675a0526052403186b064b0b2a0637065204310b6a740b6a2b5b2a5b0a5b675a6756375a05260524031a6b0b2a0a25065205310b1766175b075a0756075a052605265705170a250)) = box12184_9_gram64_run0 := by decide +kernel

private def box12184_9_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram64_run0.bind (run row12184Orientation.signs 32 0xb196b17591a461a4b1a2a14242a051a0b980a980217042b690b6b980a1306130a2b5b2a59062a0526052a8b064b0b2a06520421072bab6a792b690b640b6b986a2b5b2a5b0a5a675a05260524031))).map Grid.toRows)
private def box12184_9_gram64_run32 : Option (Grid 12) := box12184_9_gram64_run32Rows.map Grid.ofRows
private theorem box12184_9_gram64_run32_eq : (box12184_9_gram64_run0.bind (run row12184Orientation.signs 32 0xb196b17591a461a4b1a2a14242a051a0b980a980217042b690b6b980a1306130a2b5b2a59062a0526052a8b064b0b2a06520421072bab6a792b690b640b6b986a2b5b2a5b0a5a675a05260524031)) = box12184_9_gram64_run32 := by decide +kernel

private def box12184_9_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram64_run32.bind (run row12184Orientation.signs 7 0xb196b17591a461a4b1a2a14242a0))).map Grid.toRows)
private def box12184_9_gram64_run64 : Option (Grid 12) := box12184_9_gram64_run64Rows.map Grid.ofRows
private theorem box12184_9_gram64_run64_eq : (box12184_9_gram64_run32.bind (run row12184Orientation.signs 7 0xb196b17591a461a4b1a2a14242a0)) = box12184_9_gram64_run64 := by decide +kernel

private theorem box12184_9_gram64_run : box12184_9_gram60_right.bind (run row12184Orientation.signs 71 0xb196b17591a461a4b1a2a14242a051a0b980a980217042b690b6b980a1306130a2b5b2a59062a0526052a8b064b0b2a06520421072bab6a792b690b640b6b986a2b5b2a5b0a5a675a0526052403186b064b0b2a0637065204310b6a740b6a2b5b2a5b0a5b675a6756375a05260524031a6b0b2a0a25065205310b1766175b075a0756075a052605265705170a250) = box12184_9_gram64_run64 :=
  run_from_eq row12184Orientation.signs 32 39 0xb196b17591a461a4b1a2a14242a051a0b980a980217042b690b6b980a1306130a2b5b2a59062a0526052a8b064b0b2a06520421072bab6a792b690b640b6b986a2b5b2a5b0a5a675a0526052403186b064b0b2a0637065204310b6a740b6a2b5b2a5b0a5b675a6756375a05260524031a6b0b2a0a25065205310b1766175b075a0756075a052605265705170a250 box12184_9_gram64_run0_eq (run_from_eq row12184Orientation.signs 32 7 0xb196b17591a461a4b1a2a14242a051a0b980a980217042b690b6b980a1306130a2b5b2a59062a0526052a8b064b0b2a06520421072bab6a792b690b640b6b986a2b5b2a5b0a5a675a05260524031 box12184_9_gram64_run32_eq (box12184_9_gram64_run64_eq))

def box12184_9_gram64 : Tree 12 := .close 71 0xb196b17591a461a4b1a2a14242a051a0b980a980217042b690b6b980a1306130a2b5b2a59062a0526052a8b064b0b2a06520421072bab6a792b690b640b6b986a2b5b2a5b0a5a675a0526052403186b064b0b2a0637065204310b6a740b6a2b5b2a5b0a5b675a6756375a05260524031a6b0b2a0a25065205310b1766175b075a0756075a052605265705170a250
private theorem box12184_9_gram64_checked : box12184_9_gram64.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram60_right = true :=
  Tree.checkToFrom_close_eq box12184_9_gram64_run (by decide +kernel)

def box12184_9_gram60 : Tree 12 := .split 5 0x6175a0525170a2507130 0 5 (195971939998720) box12184_9_gram61 box12184_9_gram64
private theorem box12184_9_gram60_checked : box12184_9_gram60.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram59_left = true :=
  Tree.checkToFrom_split_eq box12184_9_gram60_run box12184_9_gram60_left_eq box12184_9_gram60_right_eq box12184_9_gram61_checked box12184_9_gram64_checked

private def box12184_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram59_right.bind (run row12184Orientation.signs 26 0x304143a040b6b0a5a07550a2a052605240a164b0a250a1306520b6a7a675a0755062a05260524031a6b0a2506520b0a5a0756075))).map Grid.toRows)
private def box12184_9_gram65_run0 : Option (Grid 12) := box12184_9_gram65_run0Rows.map Grid.ofRows
private theorem box12184_9_gram65_run0_eq : (box12184_9_gram59_right.bind (run row12184Orientation.signs 26 0x304143a040b6b0a5a07550a2a052605240a164b0a250a1306520b6a7a675a0755062a05260524031a6b0a2506520b0a5a0756075)) = box12184_9_gram65_run0 := by decide +kernel

private theorem box12184_9_gram65_run : box12184_9_gram59_right.bind (run row12184Orientation.signs 26 0x304143a040b6b0a5a07550a2a052605240a164b0a250a1306520b6a7a675a0755062a05260524031a6b0a2506520b0a5a0756075) = box12184_9_gram65_run0 :=
  box12184_9_gram65_run0_eq

def box12184_9_gram65 : Tree 12 := .close 26 0x304143a040b6b0a5a07550a2a052605240a164b0a250a1306520b6a7a675a0755062a05260524031a6b0a2506520b0a5a0756075
private theorem box12184_9_gram65_checked : box12184_9_gram65.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram59_right = true :=
  Tree.checkToFrom_close_eq box12184_9_gram65_run (by decide +kernel)

def box12184_9_gram59 : Tree 12 := .split 9 0x6130a052605263706520a2b5a0756075b265 0 7 (139692871304202) box12184_9_gram60 box12184_9_gram65
private theorem box12184_9_gram59_checked : box12184_9_gram59.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram49_right = true :=
  Tree.checkToFrom_split_eq box12184_9_gram59_run box12184_9_gram59_left_eq box12184_9_gram59_right_eq box12184_9_gram60_checked box12184_9_gram65_checked

def box12184_9_gram49 : Tree 12 := .split 0 0x0 0 5 (184461637789600) box12184_9_gram50 box12184_9_gram59
private theorem box12184_9_gram49_checked : box12184_9_gram49.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram48_left = true :=
  Tree.checkToFrom_split_eq box12184_9_gram49_run box12184_9_gram49_left_eq box12184_9_gram49_right_eq box12184_9_gram50_checked box12184_9_gram59_checked

private def box12184_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram48_right.bind (run row12184Orientation.signs 32 0xa094403143a0a980431090b640b6b0a5a07580a350a2a052605265324031a8b064b0b4a043a032a0b98063705360a250431070baa3b7b6a790b640b6b986b0a5a675b375a07580a350a29062a052605240a1a8b086b064b05360a250a1306520b6a792b6b0a5a675a07580a3b3a250a2a052605240a1b2a032a06370a250a1306520b6a7b0a5a6756375a07550a2a0526052a6b0a2506520b0a5a0755062a052a2b56075b265))).map Grid.toRows)
private def box12184_9_gram66_run0 : Option (Grid 12) := box12184_9_gram66_run0Rows.map Grid.ofRows
private theorem box12184_9_gram66_run0_eq : (box12184_9_gram48_right.bind (run row12184Orientation.signs 32 0xa094403143a0a980431090b640b6b0a5a07580a350a2a052605265324031a8b064b0b4a043a032a0b98063705360a250431070baa3b7b6a790b640b6b986b0a5a675b375a07580a350a29062a052605240a1a8b086b064b05360a250a1306520b6a792b6b0a5a675a07580a3b3a250a2a052605240a1b2a032a06370a250a1306520b6a7b0a5a6756375a07550a2a0526052a6b0a2506520b0a5a0755062a052a2b56075b265)) = box12184_9_gram66_run0 := by decide +kernel

private def box12184_9_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram66_run0.bind (run row12184Orientation.signs 32 0xa094403143a0a980431090b640b6b0a5a07580a350a2a052605265324031a8b064b0b4a043a032a0b98063705360a250431070baa3b7b6a790b640b6b986b0a5a675b375a07580a350a29062a052605240a1a8b086b064b05360a250a1306520b6a792b6b0a5))).map Grid.toRows)
private def box12184_9_gram66_run32 : Option (Grid 12) := box12184_9_gram66_run32Rows.map Grid.ofRows
private theorem box12184_9_gram66_run32_eq : (box12184_9_gram66_run0.bind (run row12184Orientation.signs 32 0xa094403143a0a980431090b640b6b0a5a07580a350a2a052605265324031a8b064b0b4a043a032a0b98063705360a250431070baa3b7b6a790b640b6b986b0a5a675b375a07580a350a29062a052605240a1a8b086b064b05360a250a1306520b6a792b6b0a5)) = box12184_9_gram66_run32 := by decide +kernel

private def box12184_9_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_9_gram66_run32.bind (run row12184Orientation.signs 19 0xa094403143a0a980431090b640b6b0a5a07580a350a2a052605265324031a8b064b0b4a043a0))).map Grid.toRows)
private def box12184_9_gram66_run64 : Option (Grid 12) := box12184_9_gram66_run64Rows.map Grid.ofRows
private theorem box12184_9_gram66_run64_eq : (box12184_9_gram66_run32.bind (run row12184Orientation.signs 19 0xa094403143a0a980431090b640b6b0a5a07580a350a2a052605265324031a8b064b0b4a043a0)) = box12184_9_gram66_run64 := by decide +kernel

private theorem box12184_9_gram66_run : box12184_9_gram48_right.bind (run row12184Orientation.signs 83 0xa094403143a0a980431090b640b6b0a5a07580a350a2a052605265324031a8b064b0b4a043a032a0b98063705360a250431070baa3b7b6a790b640b6b986b0a5a675b375a07580a350a29062a052605240a1a8b086b064b05360a250a1306520b6a792b6b0a5a675a07580a3b3a250a2a052605240a1b2a032a06370a250a1306520b6a7b0a5a6756375a07550a2a0526052a6b0a2506520b0a5a0755062a052a2b56075b265) = box12184_9_gram66_run64 :=
  run_from_eq row12184Orientation.signs 32 51 0xa094403143a0a980431090b640b6b0a5a07580a350a2a052605265324031a8b064b0b4a043a032a0b98063705360a250431070baa3b7b6a790b640b6b986b0a5a675b375a07580a350a29062a052605240a1a8b086b064b05360a250a1306520b6a792b6b0a5a675a07580a3b3a250a2a052605240a1b2a032a06370a250a1306520b6a7b0a5a6756375a07550a2a0526052a6b0a2506520b0a5a0755062a052a2b56075b265 box12184_9_gram66_run0_eq (run_from_eq row12184Orientation.signs 32 19 0xa094403143a0a980431090b640b6b0a5a07580a350a2a052605265324031a8b064b0b4a043a032a0b98063705360a250431070baa3b7b6a790b640b6b986b0a5a675b375a07580a350a29062a052605240a1a8b086b064b05360a250a1306520b6a792b6b0a5 box12184_9_gram66_run32_eq (box12184_9_gram66_run64_eq))

def box12184_9_gram66 : Tree 12 := .close 83 0xa094403143a0a980431090b640b6b0a5a07580a350a2a052605265324031a8b064b0b4a043a032a0b98063705360a250431070baa3b7b6a790b640b6b986b0a5a675b375a07580a350a29062a052605240a1a8b086b064b05360a250a1306520b6a792b6b0a5a675a07580a3b3a250a2a052605240a1b2a032a06370a250a1306520b6a7b0a5a6756375a07550a2a0526052a6b0a2506520b0a5a0755062a052a2b56075b265
private theorem box12184_9_gram66_checked : box12184_9_gram66.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram48_right = true :=
  Tree.checkToFrom_close_eq box12184_9_gram66_run (by decide +kernel)

def box12184_9_gram48 : Tree 12 := .split 1 0x6052 0 7 (161857173528437) box12184_9_gram49 box12184_9_gram66
theorem box12184_9_gram48_checked : box12184_9_gram48.checkToFrom row12184Orientation.signs (fun _ => false) box12184_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box12184_9_gram48_run box12184_9_gram48_left_eq box12184_9_gram48_right_eq box12184_9_gram49_checked box12184_9_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
