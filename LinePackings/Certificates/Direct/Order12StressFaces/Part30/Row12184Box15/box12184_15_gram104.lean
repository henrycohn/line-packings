module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds

/-! # Gram checks for row 12184 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram103_left.bind (run row12184Orientation.signs 4 0x61306370a0526052))).map Grid.toRows)
private def box12184_15_gram104_run0 : Option (Grid 12) := box12184_15_gram104_run0Rows.map Grid.ofRows
private theorem box12184_15_gram104_run0_eq : (box12184_15_gram103_left.bind (run row12184Orientation.signs 4 0x61306370a0526052)) = box12184_15_gram104_run0 := by decide +kernel

private theorem box12184_15_gram104_run : box12184_15_gram103_left.bind (run row12184Orientation.signs 4 0x61306370a0526052) = box12184_15_gram104_run0 :=
  box12184_15_gram104_run0_eq

private def box12184_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram104_run0 0 0 0 7 (141664256779339) false).map Grid.toRows)
private def box12184_15_gram104_left : Option (Grid 12) := box12184_15_gram104_leftRows.map Grid.ofRows
private theorem box12184_15_gram104_left_eq : splitChild? row12184Orientation.signs box12184_15_gram104_run0 0 0 0 7 (141664256779339) false = box12184_15_gram104_left := by decide +kernel

private def box12184_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram104_run0 0 0 0 7 (141664256779339) true).map Grid.toRows)
private def box12184_15_gram104_right : Option (Grid 12) := box12184_15_gram104_rightRows.map Grid.ofRows
private theorem box12184_15_gram104_right_eq : splitChild? row12184Orientation.signs box12184_15_gram104_run0 0 0 0 7 (141664256779339) true = box12184_15_gram104_right := by decide +kernel

private def box12184_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram104_left.bind (run row12184Orientation.signs 2 0x51707130))).map Grid.toRows)
private def box12184_15_gram105_run0 : Option (Grid 12) := box12184_15_gram105_run0Rows.map Grid.ofRows
private theorem box12184_15_gram105_run0_eq : (box12184_15_gram104_left.bind (run row12184Orientation.signs 2 0x51707130)) = box12184_15_gram105_run0 := by decide +kernel

private theorem box12184_15_gram105_run : box12184_15_gram104_left.bind (run row12184Orientation.signs 2 0x51707130) = box12184_15_gram105_run0 :=
  box12184_15_gram105_run0_eq

private def box12184_15_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram105_run0 0 0 0 5 (175982141581469) false).map Grid.toRows)
private def box12184_15_gram105_left : Option (Grid 12) := box12184_15_gram105_leftRows.map Grid.ofRows
private theorem box12184_15_gram105_left_eq : splitChild? row12184Orientation.signs box12184_15_gram105_run0 0 0 0 5 (175982141581469) false = box12184_15_gram105_left := by decide +kernel

private def box12184_15_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram105_run0 0 0 0 5 (175982141581469) true).map Grid.toRows)
private def box12184_15_gram105_right : Option (Grid 12) := box12184_15_gram105_rightRows.map Grid.ofRows
private theorem box12184_15_gram105_right_eq : splitChild? row12184Orientation.signs box12184_15_gram105_run0 0 0 0 5 (175982141581469) true = box12184_15_gram105_right := by decide +kernel

private def box12184_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram105_left.bind (run row12184Orientation.signs 8 0xb183b375b075b3a5b0a5a07553705310))).map Grid.toRows)
private def box12184_15_gram106_run0 : Option (Grid 12) := box12184_15_gram106_run0Rows.map Grid.ofRows
private theorem box12184_15_gram106_run0_eq : (box12184_15_gram105_left.bind (run row12184Orientation.signs 8 0xb183b375b075b3a5b0a5a07553705310)) = box12184_15_gram106_run0 := by decide +kernel

private theorem box12184_15_gram106_run : box12184_15_gram105_left.bind (run row12184Orientation.signs 8 0xb183b375b075b3a5b0a5a07553705310) = box12184_15_gram106_run0 :=
  box12184_15_gram106_run0_eq

private def box12184_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram106_run0 0 0 0 7 (131695313696252) false).map Grid.toRows)
private def box12184_15_gram106_left : Option (Grid 12) := box12184_15_gram106_leftRows.map Grid.ofRows
private theorem box12184_15_gram106_left_eq : splitChild? row12184Orientation.signs box12184_15_gram106_run0 0 0 0 7 (131695313696252) false = box12184_15_gram106_left := by decide +kernel

private def box12184_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram106_run0 0 0 0 7 (131695313696252) true).map Grid.toRows)
private def box12184_15_gram106_right : Option (Grid 12) := box12184_15_gram106_rightRows.map Grid.ofRows
private theorem box12184_15_gram106_right_eq : splitChild? row12184Orientation.signs box12184_15_gram106_run0 0 0 0 7 (131695313696252) true = box12184_15_gram106_right := by decide +kernel

private def box12184_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram106_left.bind (run row12184Orientation.signs 31 0x64b06370807340a1a671a8b087b0617086b9b9a8a1b76375b183807360526532b3756375b175b075a0758173653287b0637053703270b170517072507130))).map Grid.toRows)
private def box12184_15_gram107_run0 : Option (Grid 12) := box12184_15_gram107_run0Rows.map Grid.ofRows
private theorem box12184_15_gram107_run0_eq : (box12184_15_gram106_left.bind (run row12184Orientation.signs 31 0x64b06370807340a1a671a8b087b0617086b9b9a8a1b76375b183807360526532b3756375b175b075a0758173653287b0637053703270b170517072507130)) = box12184_15_gram107_run0 := by decide +kernel

private theorem box12184_15_gram107_run : box12184_15_gram106_left.bind (run row12184Orientation.signs 31 0x64b06370807340a1a671a8b087b0617086b9b9a8a1b76375b183807360526532b3756375b175b075a0758173653287b0637053703270b170517072507130) = box12184_15_gram107_run0 :=
  box12184_15_gram107_run0_eq

private def box12184_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram107_run0 0 0 0 5 (170362688903474) false).map Grid.toRows)
private def box12184_15_gram107_left : Option (Grid 12) := box12184_15_gram107_leftRows.map Grid.ofRows
private theorem box12184_15_gram107_left_eq : splitChild? row12184Orientation.signs box12184_15_gram107_run0 0 0 0 5 (170362688903474) false = box12184_15_gram107_left := by decide +kernel

private def box12184_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram107_run0 0 0 0 5 (170362688903474) true).map Grid.toRows)
private def box12184_15_gram107_right : Option (Grid 12) := box12184_15_gram107_rightRows.map Grid.ofRows
private theorem box12184_15_gram107_right_eq : splitChild? row12184Orientation.signs box12184_15_gram107_run0 0 0 0 5 (170362688903474) true = box12184_15_gram107_right := by decide +kernel

private def box12184_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram107_left.bind (run row12184Orientation.signs 20 0x217661a464988496a675653286b064b084a06370b6a740b6a675b075a07560726532327021707250))).map Grid.toRows)
private def box12184_15_gram108_run0 : Option (Grid 12) := box12184_15_gram108_run0Rows.map Grid.ofRows
private theorem box12184_15_gram108_run0_eq : (box12184_15_gram107_left.bind (run row12184Orientation.signs 20 0x217661a464988496a675653286b064b084a06370b6a740b6a675b075a07560726532327021707250)) = box12184_15_gram108_run0 := by decide +kernel

private theorem box12184_15_gram108_run : box12184_15_gram107_left.bind (run row12184Orientation.signs 20 0x217661a464988496a675653286b064b084a06370b6a740b6a675b075a07560726532327021707250) = box12184_15_gram108_run0 :=
  box12184_15_gram108_run0_eq

def box12184_15_gram108 : Tree 12 := .close 20 0x217661a464988496a675653286b064b084a06370b6a740b6a675b075a07560726532327021707250
private theorem box12184_15_gram108_checked : box12184_15_gram108.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram107_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram108_run (by decide +kernel)

private def box12184_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram107_right.bind (run row12184Orientation.signs 32 0xa64164988496a67561a48694652186b064b0b4a084a06498b6a740b68496a67561a48073653240a1a8b087b086b084b064b0b4a063706170a1b7b6a740b6a6756375b175b075a0756075607265323270517021707250))).map Grid.toRows)
private def box12184_15_gram109_run0 : Option (Grid 12) := box12184_15_gram109_run0Rows.map Grid.ofRows
private theorem box12184_15_gram109_run0_eq : (box12184_15_gram107_right.bind (run row12184Orientation.signs 32 0xa64164988496a67561a48694652186b064b0b4a084a06498b6a740b68496a67561a48073653240a1a8b087b086b084b064b0b4a063706170a1b7b6a740b6a6756375b175b075a0756075607265323270517021707250)) = box12184_15_gram109_run0 := by decide +kernel

private def box12184_15_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram109_run0.bind (run row12184Orientation.signs 11 0xa64164988496a67561a48694652186b064b0b4a084a0))).map Grid.toRows)
private def box12184_15_gram109_run32 : Option (Grid 12) := box12184_15_gram109_run32Rows.map Grid.ofRows
private theorem box12184_15_gram109_run32_eq : (box12184_15_gram109_run0.bind (run row12184Orientation.signs 11 0xa64164988496a67561a48694652186b064b0b4a084a0)) = box12184_15_gram109_run32 := by decide +kernel

private theorem box12184_15_gram109_run : box12184_15_gram107_right.bind (run row12184Orientation.signs 43 0xa64164988496a67561a48694652186b064b0b4a084a06498b6a740b68496a67561a48073653240a1a8b087b086b084b064b0b4a063706170a1b7b6a740b6a6756375b175b075a0756075607265323270517021707250) = box12184_15_gram109_run32 :=
  run_from_eq row12184Orientation.signs 32 11 0xa64164988496a67561a48694652186b064b0b4a084a06498b6a740b68496a67561a48073653240a1a8b087b086b084b064b0b4a063706170a1b7b6a740b6a6756375b175b075a0756075607265323270517021707250 box12184_15_gram109_run0_eq (box12184_15_gram109_run32_eq)

def box12184_15_gram109 : Tree 12 := .close 43 0xa64164988496a67561a48694652186b064b0b4a084a06498b6a740b68496a67561a48073653240a1a8b087b086b084b064b0b4a063706170a1b7b6a740b6a6756375b175b075a0756075607265323270517021707250
private theorem box12184_15_gram109_checked : box12184_15_gram109.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram107_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram109_run (by decide +kernel)

def box12184_15_gram107 : Tree 12 := .split 31 0x64b06370807340a1a671a8b087b0617086b9b9a8a1b76375b183807360526532b3756375b175b075a0758173653287b0637053703270b170517072507130 0 5 (170362688903474) box12184_15_gram108 box12184_15_gram109
private theorem box12184_15_gram107_checked : box12184_15_gram107.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram106_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram107_run box12184_15_gram107_left_eq box12184_15_gram107_right_eq box12184_15_gram108_checked box12184_15_gram109_checked

private def box12184_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram106_right.bind (run row12184Orientation.signs 32 0xb98686b9b98686b986b0b6a792b6b986a6756532637086b9b6a7a6756375b183817380736052653287b0a6b086b0b2a06370a250b3756375b075a07560755370327072507130))).map Grid.toRows)
private def box12184_15_gram110_run0 : Option (Grid 12) := box12184_15_gram110_run0Rows.map Grid.ofRows
private theorem box12184_15_gram110_run0_eq : (box12184_15_gram106_right.bind (run row12184Orientation.signs 32 0xb98686b9b98686b986b0b6a792b6b986a6756532637086b9b6a7a6756375b183817380736052653287b0a6b086b0b2a06370a250b3756375b075a07560755370327072507130)) = box12184_15_gram110_run0 := by decide +kernel

private def box12184_15_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram110_run0.bind (run row12184Orientation.signs 3 0xb98686b9b986))).map Grid.toRows)
private def box12184_15_gram110_run32 : Option (Grid 12) := box12184_15_gram110_run32Rows.map Grid.ofRows
private theorem box12184_15_gram110_run32_eq : (box12184_15_gram110_run0.bind (run row12184Orientation.signs 3 0xb98686b9b986)) = box12184_15_gram110_run32 := by decide +kernel

private theorem box12184_15_gram110_run : box12184_15_gram106_right.bind (run row12184Orientation.signs 35 0xb98686b9b98686b986b0b6a792b6b986a6756532637086b9b6a7a6756375b183817380736052653287b0a6b086b0b2a06370a250b3756375b075a07560755370327072507130) = box12184_15_gram110_run32 :=
  run_from_eq row12184Orientation.signs 32 3 0xb98686b9b98686b986b0b6a792b6b986a6756532637086b9b6a7a6756375b183817380736052653287b0a6b086b0b2a06370a250b3756375b075a07560755370327072507130 box12184_15_gram110_run0_eq (box12184_15_gram110_run32_eq)

private def box12184_15_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram110_run32 0 0 0 5 (170362688903474) false).map Grid.toRows)
private def box12184_15_gram110_left : Option (Grid 12) := box12184_15_gram110_leftRows.map Grid.ofRows
private theorem box12184_15_gram110_left_eq : splitChild? row12184Orientation.signs box12184_15_gram110_run32 0 0 0 5 (170362688903474) false = box12184_15_gram110_left := by decide +kernel

private def box12184_15_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram110_run32 0 0 0 5 (170362688903474) true).map Grid.toRows)
private def box12184_15_gram110_right : Option (Grid 12) := box12184_15_gram110_rightRows.map Grid.ofRows
private theorem box12184_15_gram110_right_eq : splitChild? row12184Orientation.signs box12184_15_gram110_run32 0 0 0 5 (170362688903474) true = box12184_15_gram110_right := by decide +kernel

private def box12184_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram110_left.bind (run row12184Orientation.signs 32 0x217661a464988496a675653286b064b0b4a084a086b9b6a7b986a67563758073653240a1a8b087b086b0a1b7b6a7a6756375b175b075a0756072653253703270517021707250))).map Grid.toRows)
private def box12184_15_gram111_run0 : Option (Grid 12) := box12184_15_gram111_run0Rows.map Grid.ofRows
private theorem box12184_15_gram111_run0_eq : (box12184_15_gram110_left.bind (run row12184Orientation.signs 32 0x217661a464988496a675653286b064b0b4a084a086b9b6a7b986a67563758073653240a1a8b087b086b0a1b7b6a7a6756375b175b075a0756072653253703270517021707250)) = box12184_15_gram111_run0 := by decide +kernel

private def box12184_15_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram111_run0.bind (run row12184Orientation.signs 3 0x217661a46498))).map Grid.toRows)
private def box12184_15_gram111_run32 : Option (Grid 12) := box12184_15_gram111_run32Rows.map Grid.ofRows
private theorem box12184_15_gram111_run32_eq : (box12184_15_gram111_run0.bind (run row12184Orientation.signs 3 0x217661a46498)) = box12184_15_gram111_run32 := by decide +kernel

private theorem box12184_15_gram111_run : box12184_15_gram110_left.bind (run row12184Orientation.signs 35 0x217661a464988496a675653286b064b0b4a084a086b9b6a7b986a67563758073653240a1a8b087b086b0a1b7b6a7a6756375b175b075a0756072653253703270517021707250) = box12184_15_gram111_run32 :=
  run_from_eq row12184Orientation.signs 32 3 0x217661a464988496a675653286b064b0b4a084a086b9b6a7b986a67563758073653240a1a8b087b086b0a1b7b6a7a6756375b175b075a0756072653253703270517021707250 box12184_15_gram111_run0_eq (box12184_15_gram111_run32_eq)

def box12184_15_gram111 : Tree 12 := .close 35 0x217661a464988496a675653286b064b0b4a084a086b9b6a7b986a67563758073653240a1a8b087b086b0a1b7b6a7a6756375b175b075a0756072653253703270517021707250
private theorem box12184_15_gram111_checked : box12184_15_gram111.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram110_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram111_run (by decide +kernel)

private def box12184_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram110_right.bind (run row12184Orientation.signs 32 0x521051a7217661a4a16464b0b4a06170649840b6849686b064b0b4a084a086b9b6a7a6756052653240a1a8b0b98063705310a1b790b66375b175b075a075607590626052653253703270517021707250))).map Grid.toRows)
private def box12184_15_gram112_run0 : Option (Grid 12) := box12184_15_gram112_run0Rows.map Grid.ofRows
private theorem box12184_15_gram112_run0_eq : (box12184_15_gram110_right.bind (run row12184Orientation.signs 32 0x521051a7217661a4a16464b0b4a06170649840b6849686b064b0b4a084a086b9b6a7a6756052653240a1a8b0b98063705310a1b790b66375b175b075a075607590626052653253703270517021707250)) = box12184_15_gram112_run0 := by decide +kernel

private def box12184_15_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram112_run0.bind (run row12184Orientation.signs 8 0x521051a7217661a4a16464b0b4a06170))).map Grid.toRows)
private def box12184_15_gram112_run32 : Option (Grid 12) := box12184_15_gram112_run32Rows.map Grid.ofRows
private theorem box12184_15_gram112_run32_eq : (box12184_15_gram112_run0.bind (run row12184Orientation.signs 8 0x521051a7217661a4a16464b0b4a06170)) = box12184_15_gram112_run32 := by decide +kernel

private theorem box12184_15_gram112_run : box12184_15_gram110_right.bind (run row12184Orientation.signs 40 0x521051a7217661a4a16464b0b4a06170649840b6849686b064b0b4a084a086b9b6a7a6756052653240a1a8b0b98063705310a1b790b66375b175b075a075607590626052653253703270517021707250) = box12184_15_gram112_run32 :=
  run_from_eq row12184Orientation.signs 32 8 0x521051a7217661a4a16464b0b4a06170649840b6849686b064b0b4a084a086b9b6a7a6756052653240a1a8b0b98063705310a1b790b66375b175b075a075607590626052653253703270517021707250 box12184_15_gram112_run0_eq (box12184_15_gram112_run32_eq)

def box12184_15_gram112 : Tree 12 := .close 40 0x521051a7217661a4a16464b0b4a06170649840b6849686b064b0b4a084a086b9b6a7a6756052653240a1a8b0b98063705310a1b790b66375b175b075a075607590626052653253703270517021707250
private theorem box12184_15_gram112_checked : box12184_15_gram112.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram110_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram112_run (by decide +kernel)

def box12184_15_gram110 : Tree 12 := .split 35 0xb98686b9b98686b986b0b6a792b6b986a6756532637086b9b6a7a6756375b183817380736052653287b0a6b086b0b2a06370a250b3756375b075a07560755370327072507130 0 5 (170362688903474) box12184_15_gram111 box12184_15_gram112
private theorem box12184_15_gram110_checked : box12184_15_gram110.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram106_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram110_run box12184_15_gram110_left_eq box12184_15_gram110_right_eq box12184_15_gram111_checked box12184_15_gram112_checked

def box12184_15_gram106 : Tree 12 := .split 8 0xb183b375b075b3a5b0a5a07553705310 0 7 (131695313696252) box12184_15_gram107 box12184_15_gram110
private theorem box12184_15_gram106_checked : box12184_15_gram106.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram105_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram106_run box12184_15_gram106_left_eq box12184_15_gram106_right_eq box12184_15_gram107_checked box12184_15_gram110_checked

private def box12184_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram105_right.bind (run row12184Orientation.signs 17 0xb1a2a6b0b1a5a175b075a05260525170a250652051205310b0a5a075607521707250))).map Grid.toRows)
private def box12184_15_gram113_run0 : Option (Grid 12) := box12184_15_gram113_run0Rows.map Grid.ofRows
private theorem box12184_15_gram113_run0_eq : (box12184_15_gram105_right.bind (run row12184Orientation.signs 17 0xb1a2a6b0b1a5a175b075a05260525170a250652051205310b0a5a075607521707250)) = box12184_15_gram113_run0 := by decide +kernel

private theorem box12184_15_gram113_run : box12184_15_gram105_right.bind (run row12184Orientation.signs 17 0xb1a2a6b0b1a5a175b075a05260525170a250652051205310b0a5a075607521707250) = box12184_15_gram113_run0 :=
  box12184_15_gram113_run0_eq

private def box12184_15_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram113_run0 0 0 0 7 (131695313696252) false).map Grid.toRows)
private def box12184_15_gram113_left : Option (Grid 12) := box12184_15_gram113_leftRows.map Grid.ofRows
private theorem box12184_15_gram113_left_eq : splitChild? row12184Orientation.signs box12184_15_gram113_run0 0 0 0 7 (131695313696252) false = box12184_15_gram113_left := by decide +kernel

private def box12184_15_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram113_run0 0 0 0 7 (131695313696252) true).map Grid.toRows)
private def box12184_15_gram113_right : Option (Grid 12) := box12184_15_gram113_rightRows.map Grid.ofRows
private theorem box12184_15_gram113_right_eq : splitChild? row12184Orientation.signs box12184_15_gram113_run0 0 0 0 7 (131695313696252) true = box12184_15_gram113_right := by decide +kernel

private def box12184_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram113_left.bind (run row12184Orientation.signs 32 0xb98686b9b98686b9b98686b086b9b6a792b6b986a675653286b064b0637086b9b6a7a675637590a46052653240a16370a1b7637580736052653287b0b2a06370b170a2506375b175b075a07553703270517072507130))).map Grid.toRows)
private def box12184_15_gram114_run0 : Option (Grid 12) := box12184_15_gram114_run0Rows.map Grid.ofRows
private theorem box12184_15_gram114_run0_eq : (box12184_15_gram113_left.bind (run row12184Orientation.signs 32 0xb98686b9b98686b9b98686b086b9b6a792b6b986a675653286b064b0637086b9b6a7a675637590a46052653240a16370a1b7637580736052653287b0b2a06370b170a2506375b175b075a07553703270517072507130)) = box12184_15_gram114_run0 := by decide +kernel

private def box12184_15_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram114_run0.bind (run row12184Orientation.signs 11 0xb98686b9b98686b9b98686b086b9b6a792b6b986a675))).map Grid.toRows)
private def box12184_15_gram114_run32 : Option (Grid 12) := box12184_15_gram114_run32Rows.map Grid.ofRows
private theorem box12184_15_gram114_run32_eq : (box12184_15_gram114_run0.bind (run row12184Orientation.signs 11 0xb98686b9b98686b9b98686b086b9b6a792b6b986a675)) = box12184_15_gram114_run32 := by decide +kernel

private theorem box12184_15_gram114_run : box12184_15_gram113_left.bind (run row12184Orientation.signs 43 0xb98686b9b98686b9b98686b086b9b6a792b6b986a675653286b064b0637086b9b6a7a675637590a46052653240a16370a1b7637580736052653287b0b2a06370b170a2506375b175b075a07553703270517072507130) = box12184_15_gram114_run32 :=
  run_from_eq row12184Orientation.signs 32 11 0xb98686b9b98686b9b98686b086b9b6a792b6b986a675653286b064b0637086b9b6a7a675637590a46052653240a16370a1b7637580736052653287b0b2a06370b170a2506375b175b075a07553703270517072507130 box12184_15_gram114_run0_eq (box12184_15_gram114_run32_eq)

private def box12184_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram114_run32 0 0 0 5 (181601594259464) false).map Grid.toRows)
private def box12184_15_gram114_left : Option (Grid 12) := box12184_15_gram114_leftRows.map Grid.ofRows
private theorem box12184_15_gram114_left_eq : splitChild? row12184Orientation.signs box12184_15_gram114_run32 0 0 0 5 (181601594259464) false = box12184_15_gram114_left := by decide +kernel

private def box12184_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram114_run32 0 0 0 5 (181601594259464) true).map Grid.toRows)
private def box12184_15_gram114_right : Option (Grid 12) := box12184_15_gram114_rightRows.map Grid.ofRows
private theorem box12184_15_gram114_right_eq : splitChild? row12184Orientation.signs box12184_15_gram114_run32 0 0 0 5 (181601594259464) true = box12184_15_gram114_right := by decide +kernel

private def box12184_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram114_left.bind (run row12184Orientation.signs 32 0x75207210217661a464b06498b6a78496a675653286b064b0b4a084a086b9b6a740b6a675637580736052653240a1a8b087b064b0b4a0b9805310a1b7b6a740b6a6756375b175b075a07590626052653253703270517072505310))).map Grid.toRows)
private def box12184_15_gram115_run0 : Option (Grid 12) := box12184_15_gram115_run0Rows.map Grid.ofRows
private theorem box12184_15_gram115_run0_eq : (box12184_15_gram114_left.bind (run row12184Orientation.signs 32 0x75207210217661a464b06498b6a78496a675653286b064b0b4a084a086b9b6a740b6a675637580736052653240a1a8b087b064b0b4a0b9805310a1b7b6a740b6a6756375b175b075a07590626052653253703270517072505310)) = box12184_15_gram115_run0 := by decide +kernel

private def box12184_15_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram115_run0.bind (run row12184Orientation.signs 13 0x75207210217661a464b06498b6a78496a675653286b064b0b4a0))).map Grid.toRows)
private def box12184_15_gram115_run32 : Option (Grid 12) := box12184_15_gram115_run32Rows.map Grid.ofRows
private theorem box12184_15_gram115_run32_eq : (box12184_15_gram115_run0.bind (run row12184Orientation.signs 13 0x75207210217661a464b06498b6a78496a675653286b064b0b4a0)) = box12184_15_gram115_run32 := by decide +kernel

private theorem box12184_15_gram115_run : box12184_15_gram114_left.bind (run row12184Orientation.signs 45 0x75207210217661a464b06498b6a78496a675653286b064b0b4a084a086b9b6a740b6a675637580736052653240a1a8b087b064b0b4a0b9805310a1b7b6a740b6a6756375b175b075a07590626052653253703270517072505310) = box12184_15_gram115_run32 :=
  run_from_eq row12184Orientation.signs 32 13 0x75207210217661a464b06498b6a78496a675653286b064b0b4a084a086b9b6a740b6a675637580736052653240a1a8b087b064b0b4a0b9805310a1b7b6a740b6a6756375b175b075a07590626052653253703270517072505310 box12184_15_gram115_run0_eq (box12184_15_gram115_run32_eq)

def box12184_15_gram115 : Tree 12 := .close 45 0x75207210217661a464b06498b6a78496a675653286b064b0b4a084a086b9b6a740b6a675637580736052653240a1a8b087b064b0b4a0b9805310a1b7b6a740b6a6756375b175b075a07590626052653253703270517072505310
private theorem box12184_15_gram115_checked : box12184_15_gram115.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram114_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram115_run (by decide +kernel)

private def box12184_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram114_right.bind (run row12184Orientation.signs 32 0xa641617064988496a67561a486946052653286b084b064b0b4a0b6a740b68496a67563756052653240a186b064b0b4a063705310a1b7b6a7a6756375b175b075a075605265325370327051707250))).map Grid.toRows)
private def box12184_15_gram116_run0 : Option (Grid 12) := box12184_15_gram116_run0Rows.map Grid.ofRows
private theorem box12184_15_gram116_run0_eq : (box12184_15_gram114_right.bind (run row12184Orientation.signs 32 0xa641617064988496a67561a486946052653286b084b064b0b4a0b6a740b68496a67563756052653240a186b064b0b4a063705310a1b7b6a7a6756375b175b075a075605265325370327051707250)) = box12184_15_gram116_run0 := by decide +kernel

private def box12184_15_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram116_run0.bind (run row12184Orientation.signs 7 0xa641617064988496a67561a48694))).map Grid.toRows)
private def box12184_15_gram116_run32 : Option (Grid 12) := box12184_15_gram116_run32Rows.map Grid.ofRows
private theorem box12184_15_gram116_run32_eq : (box12184_15_gram116_run0.bind (run row12184Orientation.signs 7 0xa641617064988496a67561a48694)) = box12184_15_gram116_run32 := by decide +kernel

private theorem box12184_15_gram116_run : box12184_15_gram114_right.bind (run row12184Orientation.signs 39 0xa641617064988496a67561a486946052653286b084b064b0b4a0b6a740b68496a67563756052653240a186b064b0b4a063705310a1b7b6a7a6756375b175b075a075605265325370327051707250) = box12184_15_gram116_run32 :=
  run_from_eq row12184Orientation.signs 32 7 0xa641617064988496a67561a486946052653286b084b064b0b4a0b6a740b68496a67563756052653240a186b064b0b4a063705310a1b7b6a7a6756375b175b075a075605265325370327051707250 box12184_15_gram116_run0_eq (box12184_15_gram116_run32_eq)

def box12184_15_gram116 : Tree 12 := .close 39 0xa641617064988496a67561a486946052653286b084b064b0b4a0b6a740b68496a67563756052653240a186b064b0b4a063705310a1b7b6a7a6756375b175b075a075605265325370327051707250
private theorem box12184_15_gram116_checked : box12184_15_gram116.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram114_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram116_run (by decide +kernel)

def box12184_15_gram114 : Tree 12 := .split 43 0xb98686b9b98686b9b98686b086b9b6a792b6b986a675653286b064b0637086b9b6a7a675637590a46052653240a16370a1b7637580736052653287b0b2a06370b170a2506375b175b075a07553703270517072507130 0 5 (181601594259464) box12184_15_gram115 box12184_15_gram116
private theorem box12184_15_gram114_checked : box12184_15_gram114.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram113_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram114_run box12184_15_gram114_left_eq box12184_15_gram114_right_eq box12184_15_gram115_checked box12184_15_gram116_checked

private def box12184_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram113_right.bind (run row12184Orientation.signs 32 0xb19691a4a9b0b98090b690b1b98091b690b661a4605264b091b0b9806170b6a790b6a67590626520a1b7b6a792b6b986a675605240b140a186b0b2a0b170a250652086b9b6a7a675b075a0756075605265707130))).map Grid.toRows)
private def box12184_15_gram117_run0 : Option (Grid 12) := box12184_15_gram117_run0Rows.map Grid.ofRows
private theorem box12184_15_gram117_run0_eq : (box12184_15_gram113_right.bind (run row12184Orientation.signs 32 0xb19691a4a9b0b98090b690b1b98091b690b661a4605264b091b0b9806170b6a790b6a67590626520a1b7b6a792b6b986a675605240b140a186b0b2a0b170a250652086b9b6a7a675b075a0756075605265707130)) = box12184_15_gram117_run0 := by decide +kernel

private def box12184_15_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram117_run0.bind (run row12184Orientation.signs 10 0xb19691a4a9b0b98090b690b1b98091b690b661a4))).map Grid.toRows)
private def box12184_15_gram117_run32 : Option (Grid 12) := box12184_15_gram117_run32Rows.map Grid.ofRows
private theorem box12184_15_gram117_run32_eq : (box12184_15_gram117_run0.bind (run row12184Orientation.signs 10 0xb19691a4a9b0b98090b690b1b98091b690b661a4)) = box12184_15_gram117_run32 := by decide +kernel

private theorem box12184_15_gram117_run : box12184_15_gram113_right.bind (run row12184Orientation.signs 42 0xb19691a4a9b0b98090b690b1b98091b690b661a4605264b091b0b9806170b6a790b6a67590626520a1b7b6a792b6b986a675605240b140a186b0b2a0b170a250652086b9b6a7a675b075a0756075605265707130) = box12184_15_gram117_run32 :=
  run_from_eq row12184Orientation.signs 32 10 0xb19691a4a9b0b98090b690b1b98091b690b661a4605264b091b0b9806170b6a790b6a67590626520a1b7b6a792b6b986a675605240b140a186b0b2a0b170a250652086b9b6a7a675b075a0756075605265707130 box12184_15_gram117_run0_eq (box12184_15_gram117_run32_eq)

def box12184_15_gram117 : Tree 12 := .close 42 0xb19691a4a9b0b98090b690b1b98091b690b661a4605264b091b0b9806170b6a790b6a67590626520a1b7b6a792b6b986a675605240b140a186b0b2a0b170a250652086b9b6a7a675b075a0756075605265707130
private theorem box12184_15_gram117_checked : box12184_15_gram117.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram113_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram117_run (by decide +kernel)

def box12184_15_gram113 : Tree 12 := .split 17 0xb1a2a6b0b1a5a175b075a05260525170a250652051205310b0a5a075607521707250 0 7 (131695313696252) box12184_15_gram114 box12184_15_gram117
private theorem box12184_15_gram113_checked : box12184_15_gram113.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram105_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram113_run box12184_15_gram113_left_eq box12184_15_gram113_right_eq box12184_15_gram114_checked box12184_15_gram117_checked

def box12184_15_gram105 : Tree 12 := .split 2 0x51707130 0 5 (175982141581469) box12184_15_gram106 box12184_15_gram113
private theorem box12184_15_gram105_checked : box12184_15_gram105.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram104_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram105_run box12184_15_gram105_left_eq box12184_15_gram105_right_eq box12184_15_gram106_checked box12184_15_gram113_checked

private def box12184_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram104_right.bind (run row12184Orientation.signs 9 0xa0526052a6b0a2506520b0a5b075a0756075))).map Grid.toRows)
private def box12184_15_gram118_run0 : Option (Grid 12) := box12184_15_gram118_run0Rows.map Grid.ofRows
private theorem box12184_15_gram118_run0_eq : (box12184_15_gram104_right.bind (run row12184Orientation.signs 9 0xa0526052a6b0a2506520b0a5b075a0756075)) = box12184_15_gram118_run0 := by decide +kernel

private theorem box12184_15_gram118_run : box12184_15_gram104_right.bind (run row12184Orientation.signs 9 0xa0526052a6b0a2506520b0a5b075a0756075) = box12184_15_gram118_run0 :=
  box12184_15_gram118_run0_eq

private def box12184_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram118_run0 0 0 0 5 (175982141581469) false).map Grid.toRows)
private def box12184_15_gram118_left : Option (Grid 12) := box12184_15_gram118_leftRows.map Grid.ofRows
private theorem box12184_15_gram118_left_eq : splitChild? row12184Orientation.signs box12184_15_gram118_run0 0 0 0 5 (175982141581469) false = box12184_15_gram118_left := by decide +kernel

private def box12184_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram118_run0 0 0 0 5 (175982141581469) true).map Grid.toRows)
private def box12184_15_gram118_right : Option (Grid 12) := box12184_15_gram118_rightRows.map Grid.ofRows
private theorem box12184_15_gram118_right_eq : splitChild? row12184Orientation.signs box12184_15_gram118_run0 0 0 0 5 (175982141581469) true = box12184_15_gram118_right := by decide +kernel

private def box12184_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram118_left.bind (run row12184Orientation.signs 25 0xb98686b9b98686b986b032a092b6b176a0526052b2a06170b3605360a250a130b6a7b0a5a6756375b075a075a052a2506520))).map Grid.toRows)
private def box12184_15_gram119_run0 : Option (Grid 12) := box12184_15_gram119_run0Rows.map Grid.ofRows
private theorem box12184_15_gram119_run0_eq : (box12184_15_gram118_left.bind (run row12184Orientation.signs 25 0xb98686b9b98686b986b032a092b6b176a0526052b2a06170b3605360a250a130b6a7b0a5a6756375b075a075a052a2506520)) = box12184_15_gram119_run0 := by decide +kernel

private theorem box12184_15_gram119_run : box12184_15_gram118_left.bind (run row12184Orientation.signs 25 0xb98686b9b98686b986b032a092b6b176a0526052b2a06170b3605360a250a130b6a7b0a5a6756375b075a075a052a2506520) = box12184_15_gram119_run0 :=
  box12184_15_gram119_run0_eq

private def box12184_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram119_run0 0 0 0 7 (151633199862426) false).map Grid.toRows)
private def box12184_15_gram119_left : Option (Grid 12) := box12184_15_gram119_leftRows.map Grid.ofRows
private theorem box12184_15_gram119_left_eq : splitChild? row12184Orientation.signs box12184_15_gram119_run0 0 0 0 7 (151633199862426) false = box12184_15_gram119_left := by decide +kernel

private def box12184_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram119_run0 0 0 0 7 (151633199862426) true).map Grid.toRows)
private def box12184_15_gram119_right : Option (Grid 12) := box12184_15_gram119_rightRows.map Grid.ofRows
private theorem box12184_15_gram119_right_eq : splitChild? row12184Orientation.signs box12184_15_gram119_run0 0 0 0 7 (151633199862426) true = box12184_15_gram119_right := by decide +kernel

private def box12184_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram119_left.bind (run row12184Orientation.signs 32 0xb19691a4b980a98090b690a491b0b980a980617090b6b98090b66052a8b0b980b6a790b680739062b980a1b792b690b6b986a675653240b140a187b086b0b2a06370b170b6a7a6756375b075b1a290626052653263705370217072507130))).map Grid.toRows)
private def box12184_15_gram120_run0 : Option (Grid 12) := box12184_15_gram120_run0Rows.map Grid.ofRows
private theorem box12184_15_gram120_run0_eq : (box12184_15_gram119_left.bind (run row12184Orientation.signs 32 0xb19691a4b980a98090b690a491b0b980a980617090b6b98090b66052a8b0b980b6a790b680739062b980a1b792b690b6b986a675653240b140a187b086b0b2a06370b170b6a7a6756375b075b1a290626052653263705370217072507130)) = box12184_15_gram120_run0 := by decide +kernel

private def box12184_15_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram120_run0.bind (run row12184Orientation.signs 15 0xb19691a4b980a98090b690a491b0b980a980617090b6b98090b66052a8b0))).map Grid.toRows)
private def box12184_15_gram120_run32 : Option (Grid 12) := box12184_15_gram120_run32Rows.map Grid.ofRows
private theorem box12184_15_gram120_run32_eq : (box12184_15_gram120_run0.bind (run row12184Orientation.signs 15 0xb19691a4b980a98090b690a491b0b980a980617090b6b98090b66052a8b0)) = box12184_15_gram120_run32 := by decide +kernel

private theorem box12184_15_gram120_run : box12184_15_gram119_left.bind (run row12184Orientation.signs 47 0xb19691a4b980a98090b690a491b0b980a980617090b6b98090b66052a8b0b980b6a790b680739062b980a1b792b690b6b986a675653240b140a187b086b0b2a06370b170b6a7a6756375b075b1a290626052653263705370217072507130) = box12184_15_gram120_run32 :=
  run_from_eq row12184Orientation.signs 32 15 0xb19691a4b980a98090b690a491b0b980a980617090b6b98090b66052a8b0b980b6a790b680739062b980a1b792b690b6b986a675653240b140a187b086b0b2a06370b170b6a7a6756375b075b1a290626052653263705370217072507130 box12184_15_gram120_run0_eq (box12184_15_gram120_run32_eq)

def box12184_15_gram120 : Tree 12 := .close 47 0xb19691a4b980a98090b690a491b0b980a980617090b6b98090b66052a8b0b980b6a790b680739062b980a1b792b690b6b986a675653240b140a187b086b0b2a06370b170b6a7a6756375b075b1a290626052653263705370217072507130
private theorem box12184_15_gram120_checked : box12184_15_gram120.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram119_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram120_run (by decide +kernel)

private def box12184_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram119_right.bind (run row12184Orientation.signs 32 0xb641b4a0b190b98061706498409891b690b68496b19690b491a461a4869440b186b064b0b4a084a0b980a980b170a1306498b6a790b640b68496b0a5a67580a3a052605240b1a8b086b064b0b4a084a0b980652086b9a3b7b6a790b6a2b5b2a5b0a5a675b375b1759062a052605240b140a1a8b0b2a0b980b170a25065205310b6a790b6b1765176b0a5a675b075a0756075906260526570617051707130))).map Grid.toRows)
private def box12184_15_gram121_run0 : Option (Grid 12) := box12184_15_gram121_run0Rows.map Grid.ofRows
private theorem box12184_15_gram121_run0_eq : (box12184_15_gram119_right.bind (run row12184Orientation.signs 32 0xb641b4a0b190b98061706498409891b690b68496b19690b491a461a4869440b186b064b0b4a084a0b980a980b170a1306498b6a790b640b68496b0a5a67580a3a052605240b1a8b086b064b0b4a084a0b980652086b9a3b7b6a790b6a2b5b2a5b0a5a675b375b1759062a052605240b140a1a8b0b2a0b980b170a25065205310b6a790b6b1765176b0a5a675b075a0756075906260526570617051707130)) = box12184_15_gram121_run0 := by decide +kernel

private def box12184_15_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram121_run0.bind (run row12184Orientation.signs 32 0xb641b4a0b190b98061706498409891b690b68496b19690b491a461a4869440b186b064b0b4a084a0b980a980b170a1306498b6a790b640b68496b0a5a67580a3a052605240b1a8b086b064b0b4a084a0b980652086b9a3b7b6a790b6a2b5))).map Grid.toRows)
private def box12184_15_gram121_run32 : Option (Grid 12) := box12184_15_gram121_run32Rows.map Grid.ofRows
private theorem box12184_15_gram121_run32_eq : (box12184_15_gram121_run0.bind (run row12184Orientation.signs 32 0xb641b4a0b190b98061706498409891b690b68496b19690b491a461a4869440b186b064b0b4a084a0b980a980b170a1306498b6a790b640b68496b0a5a67580a3a052605240b1a8b086b064b0b4a084a0b980652086b9a3b7b6a790b6a2b5)) = box12184_15_gram121_run32 := by decide +kernel

private def box12184_15_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram121_run32.bind (run row12184Orientation.signs 15 0xb641b4a0b190b98061706498409891b690b68496b19690b491a461a48694))).map Grid.toRows)
private def box12184_15_gram121_run64 : Option (Grid 12) := box12184_15_gram121_run64Rows.map Grid.ofRows
private theorem box12184_15_gram121_run64_eq : (box12184_15_gram121_run32.bind (run row12184Orientation.signs 15 0xb641b4a0b190b98061706498409891b690b68496b19690b491a461a48694)) = box12184_15_gram121_run64 := by decide +kernel

private theorem box12184_15_gram121_run : box12184_15_gram119_right.bind (run row12184Orientation.signs 79 0xb641b4a0b190b98061706498409891b690b68496b19690b491a461a4869440b186b064b0b4a084a0b980a980b170a1306498b6a790b640b68496b0a5a67580a3a052605240b1a8b086b064b0b4a084a0b980652086b9a3b7b6a790b6a2b5b2a5b0a5a675b375b1759062a052605240b140a1a8b0b2a0b980b170a25065205310b6a790b6b1765176b0a5a675b075a0756075906260526570617051707130) = box12184_15_gram121_run64 :=
  run_from_eq row12184Orientation.signs 32 47 0xb641b4a0b190b98061706498409891b690b68496b19690b491a461a4869440b186b064b0b4a084a0b980a980b170a1306498b6a790b640b68496b0a5a67580a3a052605240b1a8b086b064b0b4a084a0b980652086b9a3b7b6a790b6a2b5b2a5b0a5a675b375b1759062a052605240b140a1a8b0b2a0b980b170a25065205310b6a790b6b1765176b0a5a675b075a0756075906260526570617051707130 box12184_15_gram121_run0_eq (run_from_eq row12184Orientation.signs 32 15 0xb641b4a0b190b98061706498409891b690b68496b19690b491a461a4869440b186b064b0b4a084a0b980a980b170a1306498b6a790b640b68496b0a5a67580a3a052605240b1a8b086b064b0b4a084a0b980652086b9a3b7b6a790b6a2b5 box12184_15_gram121_run32_eq (box12184_15_gram121_run64_eq))

def box12184_15_gram121 : Tree 12 := .close 79 0xb641b4a0b190b98061706498409891b690b68496b19690b491a461a4869440b186b064b0b4a084a0b980a980b170a1306498b6a790b640b68496b0a5a67580a3a052605240b1a8b086b064b0b4a084a0b980652086b9a3b7b6a790b6a2b5b2a5b0a5a675b375b1759062a052605240b140a1a8b0b2a0b980b170a25065205310b6a790b6b1765176b0a5a675b075a0756075906260526570617051707130
private theorem box12184_15_gram121_checked : box12184_15_gram121.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram119_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram121_run (by decide +kernel)

def box12184_15_gram119 : Tree 12 := .split 25 0xb98686b9b98686b986b032a092b6b176a0526052b2a06170b3605360a250a130b6a7b0a5a6756375b075a075a052a2506520 0 7 (151633199862426) box12184_15_gram120 box12184_15_gram121
private theorem box12184_15_gram119_checked : box12184_15_gram119.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram118_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram119_run box12184_15_gram119_left_eq box12184_15_gram119_right_eq box12184_15_gram120_checked box12184_15_gram121_checked

private def box12184_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram118_right.bind (run row12184Orientation.signs 32 0xa0949062a05240a1a9b092a0b980a940a130a3b792b690b640b6a2b5b2a5b0a5b375a07590b4a96450a2a052605240a1b4a0b2a0b9805360a1306520a3b7b6a790b640b6a2b5b2a5b0a5a675b3756375a07550a29062a052605240a164b0b2a05360a1306520b6a792b6b986a2b5b2a5b0a5a6756375a075b3a250a2a052605240a186b0b2a0a250a13065205310b6a7b0a5a675a0756075a052605232a05170a2506520))).map Grid.toRows)
private def box12184_15_gram122_run0 : Option (Grid 12) := box12184_15_gram122_run0Rows.map Grid.ofRows
private theorem box12184_15_gram122_run0_eq : (box12184_15_gram118_right.bind (run row12184Orientation.signs 32 0xa0949062a05240a1a9b092a0b980a940a130a3b792b690b640b6a2b5b2a5b0a5b375a07590b4a96450a2a052605240a1b4a0b2a0b9805360a1306520a3b7b6a790b640b6a2b5b2a5b0a5a675b3756375a07550a29062a052605240a164b0b2a05360a1306520b6a792b6b986a2b5b2a5b0a5a6756375a075b3a250a2a052605240a186b0b2a0a250a13065205310b6a7b0a5a675a0756075a052605232a05170a2506520)) = box12184_15_gram122_run0 := by decide +kernel

private def box12184_15_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram122_run0.bind (run row12184Orientation.signs 32 0xa0949062a05240a1a9b092a0b980a940a130a3b792b690b640b6a2b5b2a5b0a5b375a07590b4a96450a2a052605240a1b4a0b2a0b9805360a1306520a3b7b6a790b640b6a2b5b2a5b0a5a675b3756375a07550a29062a052605240a164b0b2a05360a130))).map Grid.toRows)
private def box12184_15_gram122_run32 : Option (Grid 12) := box12184_15_gram122_run32Rows.map Grid.ofRows
private theorem box12184_15_gram122_run32_eq : (box12184_15_gram122_run0.bind (run row12184Orientation.signs 32 0xa0949062a05240a1a9b092a0b980a940a130a3b792b690b640b6a2b5b2a5b0a5b375a07590b4a96450a2a052605240a1b4a0b2a0b9805360a1306520a3b7b6a790b640b6a2b5b2a5b0a5a675b3756375a07550a29062a052605240a164b0b2a05360a130)) = box12184_15_gram122_run32 := by decide +kernel

private def box12184_15_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram122_run32.bind (run row12184Orientation.signs 18 0xa0949062a05240a1a9b092a0b980a940a130a3b792b690b640b6a2b5b2a5b0a5b375a075))).map Grid.toRows)
private def box12184_15_gram122_run64 : Option (Grid 12) := box12184_15_gram122_run64Rows.map Grid.ofRows
private theorem box12184_15_gram122_run64_eq : (box12184_15_gram122_run32.bind (run row12184Orientation.signs 18 0xa0949062a05240a1a9b092a0b980a940a130a3b792b690b640b6a2b5b2a5b0a5b375a075)) = box12184_15_gram122_run64 := by decide +kernel

private theorem box12184_15_gram122_run : box12184_15_gram118_right.bind (run row12184Orientation.signs 82 0xa0949062a05240a1a9b092a0b980a940a130a3b792b690b640b6a2b5b2a5b0a5b375a07590b4a96450a2a052605240a1b4a0b2a0b9805360a1306520a3b7b6a790b640b6a2b5b2a5b0a5a675b3756375a07550a29062a052605240a164b0b2a05360a1306520b6a792b6b986a2b5b2a5b0a5a6756375a075b3a250a2a052605240a186b0b2a0a250a13065205310b6a7b0a5a675a0756075a052605232a05170a2506520) = box12184_15_gram122_run64 :=
  run_from_eq row12184Orientation.signs 32 50 0xa0949062a05240a1a9b092a0b980a940a130a3b792b690b640b6a2b5b2a5b0a5b375a07590b4a96450a2a052605240a1b4a0b2a0b9805360a1306520a3b7b6a790b640b6a2b5b2a5b0a5a675b3756375a07550a29062a052605240a164b0b2a05360a1306520b6a792b6b986a2b5b2a5b0a5a6756375a075b3a250a2a052605240a186b0b2a0a250a13065205310b6a7b0a5a675a0756075a052605232a05170a2506520 box12184_15_gram122_run0_eq (run_from_eq row12184Orientation.signs 32 18 0xa0949062a05240a1a9b092a0b980a940a130a3b792b690b640b6a2b5b2a5b0a5b375a07590b4a96450a2a052605240a1b4a0b2a0b9805360a1306520a3b7b6a790b640b6a2b5b2a5b0a5a675b3756375a07550a29062a052605240a164b0b2a05360a130 box12184_15_gram122_run32_eq (box12184_15_gram122_run64_eq))

def box12184_15_gram122 : Tree 12 := .close 82 0xa0949062a05240a1a9b092a0b980a940a130a3b792b690b640b6a2b5b2a5b0a5b375a07590b4a96450a2a052605240a1b4a0b2a0b9805360a1306520a3b7b6a790b640b6a2b5b2a5b0a5a675b3756375a07550a29062a052605240a164b0b2a05360a1306520b6a792b6b986a2b5b2a5b0a5a6756375a075b3a250a2a052605240a186b0b2a0a250a13065205310b6a7b0a5a675a0756075a052605232a05170a2506520
private theorem box12184_15_gram122_checked : box12184_15_gram122.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram118_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram122_run (by decide +kernel)

def box12184_15_gram118 : Tree 12 := .split 9 0xa0526052a6b0a2506520b0a5b075a0756075 0 5 (175982141581469) box12184_15_gram119 box12184_15_gram122
private theorem box12184_15_gram118_checked : box12184_15_gram118.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram104_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram118_run box12184_15_gram118_left_eq box12184_15_gram118_right_eq box12184_15_gram119_checked box12184_15_gram122_checked

def box12184_15_gram104 : Tree 12 := .split 4 0x61306370a0526052 0 7 (141664256779339) box12184_15_gram105 box12184_15_gram118
theorem box12184_15_gram104_checked : box12184_15_gram104.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram103_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram104_run box12184_15_gram104_left_eq box12184_15_gram104_right_eq box12184_15_gram105_checked box12184_15_gram118_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
