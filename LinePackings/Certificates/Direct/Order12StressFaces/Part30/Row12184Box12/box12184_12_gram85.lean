module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.Bounds

/-! # Gram checks for row 12184 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram71_right.bind (run row12184Orientation.signs 7 0x6130605263706520a07560756052))).map Grid.toRows)
private def box12184_12_gram85_run0 : Option (Grid 12) := box12184_12_gram85_run0Rows.map Grid.ofRows
private theorem box12184_12_gram85_run0_eq : (box12184_12_gram71_right.bind (run row12184Orientation.signs 7 0x6130605263706520a07560756052)) = box12184_12_gram85_run0 := by decide +kernel

private theorem box12184_12_gram85_run : box12184_12_gram71_right.bind (run row12184Orientation.signs 7 0x6130605263706520a07560756052) = box12184_12_gram85_run0 :=
  box12184_12_gram85_run0_eq

private def box12184_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram85_run0 0 0 0 7 (140689205139607) false).map Grid.toRows)
private def box12184_12_gram85_left : Option (Grid 12) := box12184_12_gram85_leftRows.map Grid.ofRows
private theorem box12184_12_gram85_left_eq : splitChild? row12184Orientation.signs box12184_12_gram85_run0 0 0 0 7 (140689205139607) false = box12184_12_gram85_left := by decide +kernel

private def box12184_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram85_run0 0 0 0 7 (140689205139607) true).map Grid.toRows)
private def box12184_12_gram85_right : Option (Grid 12) := box12184_12_gram85_rightRows.map Grid.ofRows
private theorem box12184_12_gram85_right_eq : splitChild? row12184Orientation.signs box12184_12_gram85_run0 0 0 0 7 (140689205139607) true = box12184_12_gram85_right := by decide +kernel

private def box12184_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram85_left.bind (run row12184Orientation.signs 3 0xa05261707130))).map Grid.toRows)
private def box12184_12_gram86_run0 : Option (Grid 12) := box12184_12_gram86_run0Rows.map Grid.ofRows
private theorem box12184_12_gram86_run0_eq : (box12184_12_gram85_left.bind (run row12184Orientation.signs 3 0xa05261707130)) = box12184_12_gram86_run0 := by decide +kernel

private theorem box12184_12_gram86_run : box12184_12_gram85_left.bind (run row12184Orientation.signs 3 0xa05261707130) = box12184_12_gram86_run0 :=
  box12184_12_gram86_run0_eq

private def box12184_12_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram86_run0 0 0 0 5 (197215400650878) false).map Grid.toRows)
private def box12184_12_gram86_left : Option (Grid 12) := box12184_12_gram86_leftRows.map Grid.ofRows
private theorem box12184_12_gram86_left_eq : splitChild? row12184Orientation.signs box12184_12_gram86_run0 0 0 0 5 (197215400650878) false = box12184_12_gram86_left := by decide +kernel

private def box12184_12_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram86_run0 0 0 0 5 (197215400650878) true).map Grid.toRows)
private def box12184_12_gram86_right : Option (Grid 12) := box12184_12_gram86_rightRows.map Grid.ofRows
private theorem box12184_12_gram86_right_eq : splitChild? row12184Orientation.signs box12184_12_gram86_run0 0 0 0 5 (197215400650878) true = box12184_12_gram86_right := by decide +kernel

private def box12184_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram86_left.bind (run row12184Orientation.signs 31 0x86b992b6b986b1a2a0526052403186b0b2a02170a250a1306520b6a7b2a5b0a5a675a0526052a6b0a2506520b176b0a5b075a075a0526052a25072506520))).map Grid.toRows)
private def box12184_12_gram87_run0 : Option (Grid 12) := box12184_12_gram87_run0Rows.map Grid.ofRows
private theorem box12184_12_gram87_run0_eq : (box12184_12_gram86_left.bind (run row12184Orientation.signs 31 0x86b992b6b986b1a2a0526052403186b0b2a02170a250a1306520b6a7b2a5b0a5a675a0526052a6b0a2506520b176b0a5b075a075a0526052a25072506520)) = box12184_12_gram87_run0 := by decide +kernel

private theorem box12184_12_gram87_run : box12184_12_gram86_left.bind (run row12184Orientation.signs 31 0x86b992b6b986b1a2a0526052403186b0b2a02170a250a1306520b6a7b2a5b0a5a675a0526052a6b0a2506520b176b0a5b075a075a0526052a25072506520) = box12184_12_gram87_run0 :=
  box12184_12_gram87_run0_eq

private def box12184_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram87_run0 0 0 0 7 (130155394428405) false).map Grid.toRows)
private def box12184_12_gram87_left : Option (Grid 12) := box12184_12_gram87_leftRows.map Grid.ofRows
private theorem box12184_12_gram87_left_eq : splitChild? row12184Orientation.signs box12184_12_gram87_run0 0 0 0 7 (130155394428405) false = box12184_12_gram87_left := by decide +kernel

private def box12184_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram87_run0 0 0 0 7 (130155394428405) true).map Grid.toRows)
private def box12184_12_gram87_right : Option (Grid 12) := box12184_12_gram87_rightRows.map Grid.ofRows
private theorem box12184_12_gram87_right_eq : splitChild? row12184Orientation.signs box12184_12_gram87_run0 0 0 0 7 (130155394428405) true = box12184_12_gram87_right := by decide +kernel

private def box12184_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram87_left.bind (run row12184Orientation.signs 32 0xa0949062a052605265326071a9b092a0b980637032706170a94092b690b6a2b572b5b2a5b275a27590b461a4a9646052653290b140a160717261b98063703270b6a791b690b6a67561a4a0526052653260717261904164b091b0b9806370a1b7b6a740b6b986a2b5a675637561a490a490626052653264b140a186b064b0b2a06370b17061705310a1b76375b175b075537032705170217072507130))).map Grid.toRows)
private def box12184_12_gram88_run0 : Option (Grid 12) := box12184_12_gram88_run0Rows.map Grid.ofRows
private theorem box12184_12_gram88_run0_eq : (box12184_12_gram87_left.bind (run row12184Orientation.signs 32 0xa0949062a052605265326071a9b092a0b980637032706170a94092b690b6a2b572b5b2a5b275a27590b461a4a9646052653290b140a160717261b98063703270b6a791b690b6a67561a4a0526052653260717261904164b091b0b9806370a1b7b6a740b6b986a2b5a675637561a490a490626052653264b140a186b064b0b2a06370b17061705310a1b76375b175b075537032705170217072507130)) = box12184_12_gram88_run0 := by decide +kernel

private def box12184_12_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram88_run0.bind (run row12184Orientation.signs 32 0xa0949062a052605265326071a9b092a0b980637032706170a94092b690b6a2b572b5b2a5b275a27590b461a4a9646052653290b140a160717261b98063703270b6a791b690b6a67561a4a0526052653260717261904164b091b0b980))).map Grid.toRows)
private def box12184_12_gram88_run32 : Option (Grid 12) := box12184_12_gram88_run32Rows.map Grid.ofRows
private theorem box12184_12_gram88_run32_eq : (box12184_12_gram88_run0.bind (run row12184Orientation.signs 32 0xa0949062a052605265326071a9b092a0b980637032706170a94092b690b6a2b572b5b2a5b275a27590b461a4a9646052653290b140a160717261b98063703270b6a791b690b6a67561a4a0526052653260717261904164b091b0b980)) = box12184_12_gram88_run32 := by decide +kernel

private def box12184_12_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram88_run32.bind (run row12184Orientation.signs 14 0xa0949062a052605265326071a9b092a0b980637032706170a94092b6))).map Grid.toRows)
private def box12184_12_gram88_run64 : Option (Grid 12) := box12184_12_gram88_run64Rows.map Grid.ofRows
private theorem box12184_12_gram88_run64_eq : (box12184_12_gram88_run32.bind (run row12184Orientation.signs 14 0xa0949062a052605265326071a9b092a0b980637032706170a94092b6)) = box12184_12_gram88_run64 := by decide +kernel

private theorem box12184_12_gram88_run : box12184_12_gram87_left.bind (run row12184Orientation.signs 78 0xa0949062a052605265326071a9b092a0b980637032706170a94092b690b6a2b572b5b2a5b275a27590b461a4a9646052653290b140a160717261b98063703270b6a791b690b6a67561a4a0526052653260717261904164b091b0b9806370a1b7b6a740b6b986a2b5a675637561a490a490626052653264b140a186b064b0b2a06370b17061705310a1b76375b175b075537032705170217072507130) = box12184_12_gram88_run64 :=
  run_from_eq row12184Orientation.signs 32 46 0xa0949062a052605265326071a9b092a0b980637032706170a94092b690b6a2b572b5b2a5b275a27590b461a4a9646052653290b140a160717261b98063703270b6a791b690b6a67561a4a0526052653260717261904164b091b0b9806370a1b7b6a740b6b986a2b5a675637561a490a490626052653264b140a186b064b0b2a06370b17061705310a1b76375b175b075537032705170217072507130 box12184_12_gram88_run0_eq (run_from_eq row12184Orientation.signs 32 14 0xa0949062a052605265326071a9b092a0b980637032706170a94092b690b6a2b572b5b2a5b275a27590b461a4a9646052653290b140a160717261b98063703270b6a791b690b6a67561a4a0526052653260717261904164b091b0b980 box12184_12_gram88_run32_eq (box12184_12_gram88_run64_eq))

def box12184_12_gram88 : Tree 12 := .close 78 0xa0949062a052605265326071a9b092a0b980637032706170a94092b690b6a2b572b5b2a5b275a27590b461a4a9646052653290b140a160717261b98063703270b6a791b690b6a67561a4a0526052653260717261904164b091b0b9806370a1b7b6a740b6b986a2b5a675637561a490a490626052653264b140a186b064b0b2a06370b17061705310a1b76375b175b075537032705170217072507130
private theorem box12184_12_gram88_checked : box12184_12_gram88.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram87_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram88_run (by decide +kernel)

private def box12184_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram87_right.bind (run row12184Orientation.signs 32 0xb460b640649840b68496b0a5869450a2a052605264b140b186b0b4a084a0b17061706520b6a740b68496a2b5b2a5b0a5a675b075a07561a4b16450a2a052605264b140b1a8b086b0b2a0b1706170a250a1306520a1b7b6a7b0a5a675b175b075a075607561b4605264b164b06570b170617051707130))).map Grid.toRows)
private def box12184_12_gram89_run0 : Option (Grid 12) := box12184_12_gram89_run0Rows.map Grid.ofRows
private theorem box12184_12_gram89_run0_eq : (box12184_12_gram87_right.bind (run row12184Orientation.signs 32 0xb460b640649840b68496b0a5869450a2a052605264b140b186b0b4a084a0b17061706520b6a740b68496a2b5b2a5b0a5a675b075a07561a4b16450a2a052605264b140b1a8b086b0b2a0b1706170a250a1306520a1b7b6a7b0a5a675b175b075a075607561b4605264b164b06570b170617051707130)) = box12184_12_gram89_run0 := by decide +kernel

private def box12184_12_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram89_run0.bind (run row12184Orientation.signs 27 0xb460b640649840b68496b0a5869450a2a052605264b140b186b0b4a084a0b17061706520b6a740b68496a2b5b2a5b0a5a675b075a075))).map Grid.toRows)
private def box12184_12_gram89_run32 : Option (Grid 12) := box12184_12_gram89_run32Rows.map Grid.ofRows
private theorem box12184_12_gram89_run32_eq : (box12184_12_gram89_run0.bind (run row12184Orientation.signs 27 0xb460b640649840b68496b0a5869450a2a052605264b140b186b0b4a084a0b17061706520b6a740b68496a2b5b2a5b0a5a675b075a075)) = box12184_12_gram89_run32 := by decide +kernel

private theorem box12184_12_gram89_run : box12184_12_gram87_right.bind (run row12184Orientation.signs 59 0xb460b640649840b68496b0a5869450a2a052605264b140b186b0b4a084a0b17061706520b6a740b68496a2b5b2a5b0a5a675b075a07561a4b16450a2a052605264b140b1a8b086b0b2a0b1706170a250a1306520a1b7b6a7b0a5a675b175b075a075607561b4605264b164b06570b170617051707130) = box12184_12_gram89_run32 :=
  run_from_eq row12184Orientation.signs 32 27 0xb460b640649840b68496b0a5869450a2a052605264b140b186b0b4a084a0b17061706520b6a740b68496a2b5b2a5b0a5a675b075a07561a4b16450a2a052605264b140b1a8b086b0b2a0b1706170a250a1306520a1b7b6a7b0a5a675b175b075a075607561b4605264b164b06570b170617051707130 box12184_12_gram89_run0_eq (box12184_12_gram89_run32_eq)

def box12184_12_gram89 : Tree 12 := .close 59 0xb460b640649840b68496b0a5869450a2a052605264b140b186b0b4a084a0b17061706520b6a740b68496a2b5b2a5b0a5a675b075a07561a4b16450a2a052605264b140b1a8b086b0b2a0b1706170a250a1306520a1b7b6a7b0a5a675b175b075a075607561b4605264b164b06570b170617051707130
private theorem box12184_12_gram89_checked : box12184_12_gram89.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram87_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram89_run (by decide +kernel)

def box12184_12_gram87 : Tree 12 := .split 31 0x86b992b6b986b1a2a0526052403186b0b2a02170a250a1306520b6a7b2a5b0a5a675a0526052a6b0a2506520b176b0a5b075a075a0526052a25072506520 0 7 (130155394428405) box12184_12_gram88 box12184_12_gram89
private theorem box12184_12_gram87_checked : box12184_12_gram87.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram86_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram87_run box12184_12_gram87_left_eq box12184_12_gram87_right_eq box12184_12_gram88_checked box12184_12_gram89_checked

private def box12184_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram86_right.bind (run row12184Orientation.signs 32 0x304143a0a3b740b6b0a5b375a07550a2a052605264b140b1b170b3605360613065205310b6a7a2b5b2a5b0a5a6756375a075b1a250a2a05260524031a6b0b2a06370a250a13065205310b176b075a0756075b265a0526052657051702170a250))).map Grid.toRows)
private def box12184_12_gram90_run0 : Option (Grid 12) := box12184_12_gram90_run0Rows.map Grid.ofRows
private theorem box12184_12_gram90_run0_eq : (box12184_12_gram86_right.bind (run row12184Orientation.signs 32 0x304143a0a3b740b6b0a5b375a07550a2a052605264b140b1b170b3605360613065205310b6a7a2b5b2a5b0a5a6756375a075b1a250a2a05260524031a6b0b2a06370a250a13065205310b176b075a0756075b265a0526052657051702170a250)) = box12184_12_gram90_run0 := by decide +kernel

private def box12184_12_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram90_run0.bind (run row12184Orientation.signs 16 0x304143a0a3b740b6b0a5b375a07550a2a052605264b140b1b170b36053606130))).map Grid.toRows)
private def box12184_12_gram90_run32 : Option (Grid 12) := box12184_12_gram90_run32Rows.map Grid.ofRows
private theorem box12184_12_gram90_run32_eq : (box12184_12_gram90_run0.bind (run row12184Orientation.signs 16 0x304143a0a3b740b6b0a5b375a07550a2a052605264b140b1b170b36053606130)) = box12184_12_gram90_run32 := by decide +kernel

private theorem box12184_12_gram90_run : box12184_12_gram86_right.bind (run row12184Orientation.signs 48 0x304143a0a3b740b6b0a5b375a07550a2a052605264b140b1b170b3605360613065205310b6a7a2b5b2a5b0a5a6756375a075b1a250a2a05260524031a6b0b2a06370a250a13065205310b176b075a0756075b265a0526052657051702170a250) = box12184_12_gram90_run32 :=
  run_from_eq row12184Orientation.signs 32 16 0x304143a0a3b740b6b0a5b375a07550a2a052605264b140b1b170b3605360613065205310b6a7a2b5b2a5b0a5a6756375a075b1a250a2a05260524031a6b0b2a06370a250a13065205310b176b075a0756075b265a0526052657051702170a250 box12184_12_gram90_run0_eq (box12184_12_gram90_run32_eq)

def box12184_12_gram90 : Tree 12 := .close 48 0x304143a0a3b740b6b0a5b375a07550a2a052605264b140b1b170b3605360613065205310b6a7a2b5b2a5b0a5a6756375a075b1a250a2a05260524031a6b0b2a06370a250a13065205310b176b075a0756075b265a0526052657051702170a250
private theorem box12184_12_gram90_checked : box12184_12_gram90.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram86_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram90_run (by decide +kernel)

def box12184_12_gram86 : Tree 12 := .split 3 0xa05261707130 0 5 (197215400650878) box12184_12_gram87 box12184_12_gram90
private theorem box12184_12_gram86_checked : box12184_12_gram86.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram85_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram86_run box12184_12_gram86_left_eq box12184_12_gram86_right_eq box12184_12_gram87_checked box12184_12_gram90_checked

private def box12184_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram85_right.bind (run row12184Orientation.signs 32 0x304143a040b6b0a5a0755062a052605264b140b140a1a250a13061306520b6a7b0a7b176b675a675b1756175b075a0756075a673a052605265706370617051707130))).map Grid.toRows)
private def box12184_12_gram91_run0 : Option (Grid 12) := box12184_12_gram91_run0Rows.map Grid.ofRows
private theorem box12184_12_gram91_run0_eq : (box12184_12_gram85_right.bind (run row12184Orientation.signs 32 0x304143a040b6b0a5a0755062a052605264b140b140a1a250a13061306520b6a7b0a7b176b675a675b1756175b075a0756075a673a052605265706370617051707130)) = box12184_12_gram91_run0 := by decide +kernel

private def box12184_12_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram91_run0.bind (run row12184Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12184_12_gram91_run32 : Option (Grid 12) := box12184_12_gram91_run32Rows.map Grid.ofRows
private theorem box12184_12_gram91_run32_eq : (box12184_12_gram91_run0.bind (run row12184Orientation.signs 1 0x3041)) = box12184_12_gram91_run32 := by decide +kernel

private theorem box12184_12_gram91_run : box12184_12_gram85_right.bind (run row12184Orientation.signs 33 0x304143a040b6b0a5a0755062a052605264b140b140a1a250a13061306520b6a7b0a7b176b675a675b1756175b075a0756075a673a052605265706370617051707130) = box12184_12_gram91_run32 :=
  run_from_eq row12184Orientation.signs 32 1 0x304143a040b6b0a5a0755062a052605264b140b140a1a250a13061306520b6a7b0a7b176b675a675b1756175b075a0756075a673a052605265706370617051707130 box12184_12_gram91_run0_eq (box12184_12_gram91_run32_eq)

def box12184_12_gram91 : Tree 12 := .close 33 0x304143a040b6b0a5a0755062a052605264b140b140a1a250a13061306520b6a7b0a7b176b675a675b1756175b075a0756075a673a052605265706370617051707130
private theorem box12184_12_gram91_checked : box12184_12_gram91.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram85_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram91_run (by decide +kernel)

def box12184_12_gram85 : Tree 12 := .split 7 0x6130605263706520a07560756052 0 7 (140689205139607) box12184_12_gram86 box12184_12_gram91
theorem box12184_12_gram85_checked : box12184_12_gram85.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram71_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram85_run box12184_12_gram85_left_eq box12184_12_gram85_right_eq box12184_12_gram86_checked box12184_12_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
