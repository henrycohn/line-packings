module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15.Bounds

/-! # Gram checks for row 28422 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram41_right.bind (run row28422Orientation.signs 1 0x7320))).map Grid.toRows)
private def box28422_15_gram49_run0 : Option (Grid 12) := box28422_15_gram49_run0Rows.map Grid.ofRows
private theorem box28422_15_gram49_run0_eq : (box28422_15_gram41_right.bind (run row28422Orientation.signs 1 0x7320)) = box28422_15_gram49_run0 := by decide +kernel

private theorem box28422_15_gram49_run : box28422_15_gram41_right.bind (run row28422Orientation.signs 1 0x7320) = box28422_15_gram49_run0 :=
  box28422_15_gram49_run0_eq

private def box28422_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram49_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box28422_15_gram49_left : Option (Grid 12) := box28422_15_gram49_leftRows.map Grid.ofRows
private theorem box28422_15_gram49_left_eq : splitChild? row28422Orientation.signs box28422_15_gram49_run0 0 0 4 7 (-97309804089542) false = box28422_15_gram49_left := by decide +kernel

private def box28422_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram49_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box28422_15_gram49_right : Option (Grid 12) := box28422_15_gram49_rightRows.map Grid.ofRows
private theorem box28422_15_gram49_right_eq : splitChild? row28422Orientation.signs box28422_15_gram49_run0 0 0 4 7 (-97309804089542) true = box28422_15_gram49_right := by decide +kernel

private def box28422_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram49_left.bind (run row28422Orientation.signs 4 0x4231213032707340))).map Grid.toRows)
private def box28422_15_gram50_run0 : Option (Grid 12) := box28422_15_gram50_run0Rows.map Grid.ofRows
private theorem box28422_15_gram50_run0_eq : (box28422_15_gram49_left.bind (run row28422Orientation.signs 4 0x4231213032707340)) = box28422_15_gram50_run0 := by decide +kernel

private theorem box28422_15_gram50_run : box28422_15_gram49_left.bind (run row28422Orientation.signs 4 0x4231213032707340) = box28422_15_gram50_run0 :=
  box28422_15_gram50_run0_eq

private def box28422_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram50_run0 0 0 0 7 (198459952293449) false).map Grid.toRows)
private def box28422_15_gram50_left : Option (Grid 12) := box28422_15_gram50_leftRows.map Grid.ofRows
private theorem box28422_15_gram50_left_eq : splitChild? row28422Orientation.signs box28422_15_gram50_run0 0 0 0 7 (198459952293449) false = box28422_15_gram50_left := by decide +kernel

private def box28422_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram50_run0 0 0 0 7 (198459952293449) true).map Grid.toRows)
private def box28422_15_gram50_right : Option (Grid 12) := box28422_15_gram50_rightRows.map Grid.ofRows
private theorem box28422_15_gram50_right_eq : splitChild? row28422Orientation.signs box28422_15_gram50_run0 0 0 0 7 (198459952293449) true = box28422_15_gram50_right := by decide +kernel

private def box28422_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram50_left.bind (run row28422Orientation.signs 32 0x63a9a69761977621a9406197a0977621a9406197a09761935091a94063a9a697a09795a3a940a074769263902130a097a97492832173719092708270327097407340))).map Grid.toRows)
private def box28422_15_gram51_run0 : Option (Grid 12) := box28422_15_gram51_run0Rows.map Grid.ofRows
private theorem box28422_15_gram51_run0_eq : (box28422_15_gram50_left.bind (run row28422Orientation.signs 32 0x63a9a69761977621a9406197a0977621a9406197a09761935091a94063a9a697a09795a3a940a074769263902130a097a97492832173719092708270327097407340)) = box28422_15_gram51_run0 := by decide +kernel

private def box28422_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram51_run0.bind (run row28422Orientation.signs 1 0x63a9))).map Grid.toRows)
private def box28422_15_gram51_run32 : Option (Grid 12) := box28422_15_gram51_run32Rows.map Grid.ofRows
private theorem box28422_15_gram51_run32_eq : (box28422_15_gram51_run0.bind (run row28422Orientation.signs 1 0x63a9)) = box28422_15_gram51_run32 := by decide +kernel

private theorem box28422_15_gram51_run : box28422_15_gram50_left.bind (run row28422Orientation.signs 33 0x63a9a69761977621a9406197a0977621a9406197a09761935091a94063a9a697a09795a3a940a074769263902130a097a97492832173719092708270327097407340) = box28422_15_gram51_run32 :=
  run_from_eq row28422Orientation.signs 32 1 0x63a9a69761977621a9406197a0977621a9406197a09761935091a94063a9a697a09795a3a940a074769263902130a097a97492832173719092708270327097407340 box28422_15_gram51_run0_eq (box28422_15_gram51_run32_eq)

private def box28422_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram51_run32 0 0 4 7 (-108548709445532) false).map Grid.toRows)
private def box28422_15_gram51_left : Option (Grid 12) := box28422_15_gram51_leftRows.map Grid.ofRows
private theorem box28422_15_gram51_left_eq : splitChild? row28422Orientation.signs box28422_15_gram51_run32 0 0 4 7 (-108548709445532) false = box28422_15_gram51_left := by decide +kernel

private def box28422_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram51_run32 0 0 4 7 (-108548709445532) true).map Grid.toRows)
private def box28422_15_gram51_right : Option (Grid 12) := box28422_15_gram51_rightRows.map Grid.ofRows
private theorem box28422_15_gram51_right_eq : splitChild? row28422Orientation.signs box28422_15_gram51_run32 0 0 4 7 (-108548709445532) true = box28422_15_gram51_right := by decide +kernel

private def box28422_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram51_left.bind (run row28422Orientation.signs 32 0xb162b281827121b8b2969276b1a582b1b971ba51ba90b296b1a5b062b091b781b971ba906097b796b1a57632b061b9a0ba90639761976072b0627632b061639761976097b1a5607276328271ba90a190a94021306397b084a0748493217380737632b4329871b471b0517621927042703270974073407140))).map Grid.toRows)
private def box28422_15_gram52_run0 : Option (Grid 12) := box28422_15_gram52_run0Rows.map Grid.ofRows
private theorem box28422_15_gram52_run0_eq : (box28422_15_gram51_left.bind (run row28422Orientation.signs 32 0xb162b281827121b8b2969276b1a582b1b971ba51ba90b296b1a5b062b091b781b971ba906097b796b1a57632b061b9a0ba90639761976072b0627632b061639761976097b1a5607276328271ba90a190a94021306397b084a0748493217380737632b4329871b471b0517621927042703270974073407140)) = box28422_15_gram52_run0 := by decide +kernel

private def box28422_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram52_run0.bind (run row28422Orientation.signs 28 0xb162b281827121b8b2969276b1a582b1b971ba51ba90b296b1a5b062b091b781b971ba906097b796b1a57632b061b9a0ba90639761976072))).map Grid.toRows)
private def box28422_15_gram52_run32 : Option (Grid 12) := box28422_15_gram52_run32Rows.map Grid.ofRows
private theorem box28422_15_gram52_run32_eq : (box28422_15_gram52_run0.bind (run row28422Orientation.signs 28 0xb162b281827121b8b2969276b1a582b1b971ba51ba90b296b1a5b062b091b781b971ba906097b796b1a57632b061b9a0ba90639761976072)) = box28422_15_gram52_run32 := by decide +kernel

private theorem box28422_15_gram52_run : box28422_15_gram51_left.bind (run row28422Orientation.signs 60 0xb162b281827121b8b2969276b1a582b1b971ba51ba90b296b1a5b062b091b781b971ba906097b796b1a57632b061b9a0ba90639761976072b0627632b061639761976097b1a5607276328271ba90a190a94021306397b084a0748493217380737632b4329871b471b0517621927042703270974073407140) = box28422_15_gram52_run32 :=
  run_from_eq row28422Orientation.signs 32 28 0xb162b281827121b8b2969276b1a582b1b971ba51ba90b296b1a5b062b091b781b971ba906097b796b1a57632b061b9a0ba90639761976072b0627632b061639761976097b1a5607276328271ba90a190a94021306397b084a0748493217380737632b4329871b471b0517621927042703270974073407140 box28422_15_gram52_run0_eq (box28422_15_gram52_run32_eq)

def box28422_15_gram52 : Tree 12 := .close 60 0xb162b281827121b8b2969276b1a582b1b971ba51ba90b296b1a5b062b091b781b971ba906097b796b1a57632b061b9a0ba90639761976072b0627632b061639761976097b1a5607276328271ba90a190a94021306397b084a0748493217380737632b4329871b471b0517621927042703270974073407140
private theorem box28422_15_gram52_checked : box28422_15_gram52.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box28422_15_gram52_run (by decide +kernel)

private def box28422_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram51_right.bind (run row28422Orientation.signs 32 0x32b7b387b796b2969276b981b781b971b1a5ba90b0616197b16565a36072b0627632a690a69763976197609760727632a190a9406397a07476329871762171909270327097407340))).map Grid.toRows)
private def box28422_15_gram53_run0 : Option (Grid 12) := box28422_15_gram53_run0Rows.map Grid.ofRows
private theorem box28422_15_gram53_run0_eq : (box28422_15_gram51_right.bind (run row28422Orientation.signs 32 0x32b7b387b796b2969276b981b781b971b1a5ba90b0616197b16565a36072b0627632a690a69763976197609760727632a190a9406397a07476329871762171909270327097407340)) = box28422_15_gram53_run0 := by decide +kernel

private def box28422_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram53_run0.bind (run row28422Orientation.signs 4 0x32b7b387b796b296))).map Grid.toRows)
private def box28422_15_gram53_run32 : Option (Grid 12) := box28422_15_gram53_run32Rows.map Grid.ofRows
private theorem box28422_15_gram53_run32_eq : (box28422_15_gram53_run0.bind (run row28422Orientation.signs 4 0x32b7b387b796b296)) = box28422_15_gram53_run32 := by decide +kernel

private theorem box28422_15_gram53_run : box28422_15_gram51_right.bind (run row28422Orientation.signs 36 0x32b7b387b796b2969276b981b781b971b1a5ba90b0616197b16565a36072b0627632a690a69763976197609760727632a190a9406397a07476329871762171909270327097407340) = box28422_15_gram53_run32 :=
  run_from_eq row28422Orientation.signs 32 4 0x32b7b387b796b2969276b981b781b971b1a5ba90b0616197b16565a36072b0627632a690a69763976197609760727632a190a9406397a07476329871762171909270327097407340 box28422_15_gram53_run0_eq (box28422_15_gram53_run32_eq)

def box28422_15_gram53 : Tree 12 := .close 36 0x32b7b387b796b2969276b981b781b971b1a5ba90b0616197b16565a36072b0627632a690a69763976197609760727632a190a9406397a07476329871762171909270327097407340
private theorem box28422_15_gram53_checked : box28422_15_gram53.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box28422_15_gram53_run (by decide +kernel)

def box28422_15_gram51 : Tree 12 := .split 33 0x63a9a69761977621a9406197a0977621a9406197a09761935091a94063a9a697a09795a3a940a074769263902130a097a97492832173719092708270327097407340 4 7 (-108548709445532) box28422_15_gram52 box28422_15_gram53
private theorem box28422_15_gram51_checked : box28422_15_gram51.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram50_left = true :=
  Tree.checkToFrom_split_eq box28422_15_gram51_run box28422_15_gram51_left_eq box28422_15_gram51_right_eq box28422_15_gram52_checked box28422_15_gram53_checked

private def box28422_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram50_right.bind (run row28422Orientation.signs 7 0x6120a097a9749731974071307320))).map Grid.toRows)
private def box28422_15_gram54_run0 : Option (Grid 12) := box28422_15_gram54_run0Rows.map Grid.ofRows
private theorem box28422_15_gram54_run0_eq : (box28422_15_gram50_right.bind (run row28422Orientation.signs 7 0x6120a097a9749731974071307320)) = box28422_15_gram54_run0 := by decide +kernel

private theorem box28422_15_gram54_run : box28422_15_gram50_right.bind (run row28422Orientation.signs 7 0x6120a097a9749731974071307320) = box28422_15_gram54_run0 :=
  box28422_15_gram54_run0_eq

private def box28422_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram54_run0 0 0 4 7 (-108548709445532) false).map Grid.toRows)
private def box28422_15_gram54_left : Option (Grid 12) := box28422_15_gram54_leftRows.map Grid.ofRows
private theorem box28422_15_gram54_left_eq : splitChild? row28422Orientation.signs box28422_15_gram54_run0 0 0 4 7 (-108548709445532) false = box28422_15_gram54_left := by decide +kernel

private def box28422_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram54_run0 0 0 4 7 (-108548709445532) true).map Grid.toRows)
private def box28422_15_gram54_right : Option (Grid 12) := box28422_15_gram54_rightRows.map Grid.ofRows
private theorem box28422_15_gram54_right_eq : splitChild? row28422Orientation.signs box28422_15_gram54_run0 0 0 4 7 (-108548709445532) true = box28422_15_gram54_right := by decide +kernel

private def box28422_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram54_left.bind (run row28422Orientation.signs 32 0xb296b1a56072b06276326371b061b921ba9061976097b296b1a56072b06276326371b061b921ba9061976097b296b1a5b061b921ba90b1a592836072b06276326371b261b061ba90b9a0ba90321061976097b1a582736072b062763263719271b061ba90213061976097b1a56072b06276326371b061ba90321061976097b1a5b0846072b0627632b4326371ba9021304210321061976097b084b0627632b4326371213042103210619760977642649021304210321064976097a174a07421736072764271907130213042106497a097a194a9748074849321738073974376929871b4719731927042703270974073407140))).map Grid.toRows)
private def box28422_15_gram55_run0 : Option (Grid 12) := box28422_15_gram55_run0Rows.map Grid.ofRows
private theorem box28422_15_gram55_run0_eq : (box28422_15_gram54_left.bind (run row28422Orientation.signs 32 0xb296b1a56072b06276326371b061b921ba9061976097b296b1a56072b06276326371b061b921ba9061976097b296b1a5b061b921ba90b1a592836072b06276326371b261b061ba90b9a0ba90321061976097b1a582736072b062763263719271b061ba90213061976097b1a56072b06276326371b061ba90321061976097b1a5b0846072b0627632b4326371ba9021304210321061976097b084b0627632b4326371213042103210619760977642649021304210321064976097a174a07421736072764271907130213042106497a097a194a9748074849321738073974376929871b4719731927042703270974073407140)) = box28422_15_gram55_run0 := by decide +kernel

private def box28422_15_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram55_run0.bind (run row28422Orientation.signs 32 0xb296b1a56072b06276326371b061b921ba9061976097b296b1a56072b06276326371b061b921ba9061976097b296b1a5b061b921ba90b1a592836072b06276326371b261b061ba90b9a0ba90321061976097b1a582736072b062763263719271b061ba90213061976097b1a56072b06276326371b061ba90321061976097b1a5b0846072b0627632b4326371ba9021304210321061976097b084b0627632b432637121304210321061976097764264902130))).map Grid.toRows)
private def box28422_15_gram55_run32 : Option (Grid 12) := box28422_15_gram55_run32Rows.map Grid.ofRows
private theorem box28422_15_gram55_run32_eq : (box28422_15_gram55_run0.bind (run row28422Orientation.signs 32 0xb296b1a56072b06276326371b061b921ba9061976097b296b1a56072b06276326371b061b921ba9061976097b296b1a5b061b921ba90b1a592836072b06276326371b261b061ba90b9a0ba90321061976097b1a582736072b062763263719271b061ba90213061976097b1a56072b06276326371b061ba90321061976097b1a5b0846072b0627632b4326371ba9021304210321061976097b084b0627632b432637121304210321061976097764264902130)) = box28422_15_gram55_run32 := by decide +kernel

private def box28422_15_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram55_run32.bind (run row28422Orientation.signs 32 0xb296b1a56072b06276326371b061b921ba9061976097b296b1a56072b06276326371b061b921ba9061976097b296b1a5b061b921ba90b1a592836072b06276326371b261b061ba90b9a0ba90321061976097b1a582736072b062763263719271b061ba90213061976097b1a56072b0627632))).map Grid.toRows)
private def box28422_15_gram55_run64 : Option (Grid 12) := box28422_15_gram55_run64Rows.map Grid.ofRows
private theorem box28422_15_gram55_run64_eq : (box28422_15_gram55_run32.bind (run row28422Orientation.signs 32 0xb296b1a56072b06276326371b061b921ba9061976097b296b1a56072b06276326371b061b921ba9061976097b296b1a5b061b921ba90b1a592836072b06276326371b261b061ba90b9a0ba90321061976097b1a582736072b062763263719271b061ba90213061976097b1a56072b0627632)) = box28422_15_gram55_run64 := by decide +kernel

private def box28422_15_gram55_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram55_run64.bind (run row28422Orientation.signs 25 0xb296b1a56072b06276326371b061b921ba9061976097b296b1a56072b06276326371b061b921ba9061976097b296b1a5b061))).map Grid.toRows)
private def box28422_15_gram55_run96 : Option (Grid 12) := box28422_15_gram55_run96Rows.map Grid.ofRows
private theorem box28422_15_gram55_run96_eq : (box28422_15_gram55_run64.bind (run row28422Orientation.signs 25 0xb296b1a56072b06276326371b061b921ba9061976097b296b1a56072b06276326371b061b921ba9061976097b296b1a5b061)) = box28422_15_gram55_run96 := by decide +kernel

private theorem box28422_15_gram55_run : box28422_15_gram54_left.bind (run row28422Orientation.signs 121 0xb296b1a56072b06276326371b061b921ba9061976097b296b1a56072b06276326371b061b921ba9061976097b296b1a5b061b921ba90b1a592836072b06276326371b261b061ba90b9a0ba90321061976097b1a582736072b062763263719271b061ba90213061976097b1a56072b06276326371b061ba90321061976097b1a5b0846072b0627632b4326371ba9021304210321061976097b084b0627632b4326371213042103210619760977642649021304210321064976097a174a07421736072764271907130213042106497a097a194a9748074849321738073974376929871b4719731927042703270974073407140) = box28422_15_gram55_run96 :=
  run_from_eq row28422Orientation.signs 32 89 0xb296b1a56072b06276326371b061b921ba9061976097b296b1a56072b06276326371b061b921ba9061976097b296b1a5b061b921ba90b1a592836072b06276326371b261b061ba90b9a0ba90321061976097b1a582736072b062763263719271b061ba90213061976097b1a56072b06276326371b061ba90321061976097b1a5b0846072b0627632b4326371ba9021304210321061976097b084b0627632b4326371213042103210619760977642649021304210321064976097a174a07421736072764271907130213042106497a097a194a9748074849321738073974376929871b4719731927042703270974073407140 box28422_15_gram55_run0_eq (run_from_eq row28422Orientation.signs 32 57 0xb296b1a56072b06276326371b061b921ba9061976097b296b1a56072b06276326371b061b921ba9061976097b296b1a5b061b921ba90b1a592836072b06276326371b261b061ba90b9a0ba90321061976097b1a582736072b062763263719271b061ba90213061976097b1a56072b06276326371b061ba90321061976097b1a5b0846072b0627632b4326371ba9021304210321061976097b084b0627632b432637121304210321061976097764264902130 box28422_15_gram55_run32_eq (run_from_eq row28422Orientation.signs 32 25 0xb296b1a56072b06276326371b061b921ba9061976097b296b1a56072b06276326371b061b921ba9061976097b296b1a5b061b921ba90b1a592836072b06276326371b261b061ba90b9a0ba90321061976097b1a582736072b062763263719271b061ba90213061976097b1a56072b0627632 box28422_15_gram55_run64_eq (box28422_15_gram55_run96_eq)))

private def box28422_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram55_run96 0 0 0 7 (204079404971444) false).map Grid.toRows)
private def box28422_15_gram55_left : Option (Grid 12) := box28422_15_gram55_leftRows.map Grid.ofRows
private theorem box28422_15_gram55_left_eq : splitChild? row28422Orientation.signs box28422_15_gram55_run96 0 0 0 7 (204079404971444) false = box28422_15_gram55_left := by decide +kernel

private def box28422_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram55_run96 0 0 0 7 (204079404971444) true).map Grid.toRows)
private def box28422_15_gram55_right : Option (Grid 12) := box28422_15_gram55_rightRows.map Grid.ofRows
private theorem box28422_15_gram55_right_eq : splitChild? row28422Orientation.signs box28422_15_gram55_run96 0 0 0 7 (204079404971444) true = box28422_15_gram55_right := by decide +kernel

private def box28422_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram55_left.bind (run row28422Orientation.signs 32 0x21b8b296b1a5a1748193b98321739271b321ba907190a940984097302130b296b1a5a174a07492839873827321738073b061b921ba9092703270974073407140))).map Grid.toRows)
private def box28422_15_gram56_run0 : Option (Grid 12) := box28422_15_gram56_run0Rows.map Grid.ofRows
private theorem box28422_15_gram56_run0_eq : (box28422_15_gram55_left.bind (run row28422Orientation.signs 32 0x21b8b296b1a5a1748193b98321739271b321ba907190a940984097302130b296b1a5a174a07492839873827321738073b061b921ba9092703270974073407140)) = box28422_15_gram56_run0 := by decide +kernel

private theorem box28422_15_gram56_run : box28422_15_gram55_left.bind (run row28422Orientation.signs 32 0x21b8b296b1a5a1748193b98321739271b321ba907190a940984097302130b296b1a5a174a07492839873827321738073b061b921ba9092703270974073407140) = box28422_15_gram56_run0 :=
  box28422_15_gram56_run0_eq

def box28422_15_gram56 : Tree 12 := .close 32 0x21b8b296b1a5a1748193b98321739271b321ba907190a940984097302130b296b1a5a174a07492839873827321738073b061b921ba9092703270974073407140
private theorem box28422_15_gram56_checked : box28422_15_gram56.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box28422_15_gram56_run (by decide +kernel)

private def box28422_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram55_right.bind (run row28422Orientation.signs 2 0x70437320))).map Grid.toRows)
private def box28422_15_gram57_run0 : Option (Grid 12) := box28422_15_gram57_run0Rows.map Grid.ofRows
private theorem box28422_15_gram57_run0_eq : (box28422_15_gram55_right.bind (run row28422Orientation.signs 2 0x70437320)) = box28422_15_gram57_run0 := by decide +kernel

private theorem box28422_15_gram57_run : box28422_15_gram55_right.bind (run row28422Orientation.signs 2 0x70437320) = box28422_15_gram57_run0 :=
  box28422_15_gram57_run0_eq

def box28422_15_gram57 : Tree 12 := .close 2 0x70437320
private theorem box28422_15_gram57_checked : box28422_15_gram57.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box28422_15_gram57_run (by decide +kernel)

def box28422_15_gram55 : Tree 12 := .split 121 0xb296b1a56072b06276326371b061b921ba9061976097b296b1a56072b06276326371b061b921ba9061976097b296b1a5b061b921ba90b1a592836072b06276326371b261b061ba90b9a0ba90321061976097b1a582736072b062763263719271b061ba90213061976097b1a56072b06276326371b061ba90321061976097b1a5b0846072b0627632b4326371ba9021304210321061976097b084b0627632b4326371213042103210619760977642649021304210321064976097a174a07421736072764271907130213042106497a097a194a9748074849321738073974376929871b4719731927042703270974073407140 0 7 (204079404971444) box28422_15_gram56 box28422_15_gram57
private theorem box28422_15_gram55_checked : box28422_15_gram55.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box28422_15_gram55_run box28422_15_gram55_left_eq box28422_15_gram55_right_eq box28422_15_gram56_checked box28422_15_gram57_checked

private def box28422_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram54_right.bind (run row28422Orientation.signs 18 0x649060976072b06276426490609760727642649060727642a19064977692927042709740))).map Grid.toRows)
private def box28422_15_gram58_run0 : Option (Grid 12) := box28422_15_gram58_run0Rows.map Grid.ofRows
private theorem box28422_15_gram58_run0_eq : (box28422_15_gram54_right.bind (run row28422Orientation.signs 18 0x649060976072b06276426490609760727642649060727642a19064977692927042709740)) = box28422_15_gram58_run0 := by decide +kernel

private theorem box28422_15_gram58_run : box28422_15_gram54_right.bind (run row28422Orientation.signs 18 0x649060976072b06276426490609760727642649060727642a19064977692927042709740) = box28422_15_gram58_run0 :=
  box28422_15_gram58_run0_eq

private def box28422_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram58_run0 0 0 0 7 (204079404971444) false).map Grid.toRows)
private def box28422_15_gram58_left : Option (Grid 12) := box28422_15_gram58_leftRows.map Grid.ofRows
private theorem box28422_15_gram58_left_eq : splitChild? row28422Orientation.signs box28422_15_gram58_run0 0 0 0 7 (204079404971444) false = box28422_15_gram58_left := by decide +kernel

private def box28422_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram58_run0 0 0 0 7 (204079404971444) true).map Grid.toRows)
private def box28422_15_gram58_right : Option (Grid 12) := box28422_15_gram58_rightRows.map Grid.ofRows
private theorem box28422_15_gram58_right_eq : splitChild? row28422Orientation.signs box28422_15_gram58_run0 0 0 0 7 (204079404971444) true = box28422_15_gram58_right := by decide +kernel

private def box28422_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram58_left.bind (run row28422Orientation.signs 32 0xb2818271b2617190972071206120921021b821b6b296b1a5b9836072b352b26152615321ba906197b1a552a3b062764282715261b061ba906490a190a940a340213061976097b1a5b084a274a174a07484932173807360727642b4329871b471719092704270327097407340))).map Grid.toRows)
private def box28422_15_gram59_run0 : Option (Grid 12) := box28422_15_gram59_run0Rows.map Grid.ofRows
private theorem box28422_15_gram59_run0_eq : (box28422_15_gram58_left.bind (run row28422Orientation.signs 32 0xb2818271b2617190972071206120921021b821b6b296b1a5b9836072b352b26152615321ba906197b1a552a3b062764282715261b061ba906490a190a940a340213061976097b1a5b084a274a174a07484932173807360727642b4329871b471719092704270327097407340)) = box28422_15_gram59_run0 := by decide +kernel

private def box28422_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram59_run0.bind (run row28422Orientation.signs 22 0xb2818271b2617190972071206120921021b821b6b296b1a5b9836072b352b26152615321ba906197b1a552a3))).map Grid.toRows)
private def box28422_15_gram59_run32 : Option (Grid 12) := box28422_15_gram59_run32Rows.map Grid.ofRows
private theorem box28422_15_gram59_run32_eq : (box28422_15_gram59_run0.bind (run row28422Orientation.signs 22 0xb2818271b2617190972071206120921021b821b6b296b1a5b9836072b352b26152615321ba906197b1a552a3)) = box28422_15_gram59_run32 := by decide +kernel

private theorem box28422_15_gram59_run : box28422_15_gram58_left.bind (run row28422Orientation.signs 54 0xb2818271b2617190972071206120921021b821b6b296b1a5b9836072b352b26152615321ba906197b1a552a3b062764282715261b061ba906490a190a940a340213061976097b1a5b084a274a174a07484932173807360727642b4329871b471719092704270327097407340) = box28422_15_gram59_run32 :=
  run_from_eq row28422Orientation.signs 32 22 0xb2818271b2617190972071206120921021b821b6b296b1a5b9836072b352b26152615321ba906197b1a552a3b062764282715261b061ba906490a190a940a340213061976097b1a5b084a274a174a07484932173807360727642b4329871b471719092704270327097407340 box28422_15_gram59_run0_eq (box28422_15_gram59_run32_eq)

def box28422_15_gram59 : Tree 12 := .close 54 0xb2818271b2617190972071206120921021b821b6b296b1a5b9836072b352b26152615321ba906197b1a552a3b062764282715261b061ba906490a190a940a340213061976097b1a5b084a274a174a07484932173807360727642b4329871b471719092704270327097407340
private theorem box28422_15_gram59_checked : box28422_15_gram59.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box28422_15_gram59_run (by decide +kernel)

private def box28422_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram58_right.bind (run row28422Orientation.signs 32 0x21b8b2969276b1a5b983b352b26152615321ba906197b1a552a35261b061ba9071909270a9409840a340973021306197b1a5b084a274a174a074987382732173807360727642b432b471719042703270974073407320))).map Grid.toRows)
private def box28422_15_gram60_run0 : Option (Grid 12) := box28422_15_gram60_run0Rows.map Grid.ofRows
private theorem box28422_15_gram60_run0_eq : (box28422_15_gram58_right.bind (run row28422Orientation.signs 32 0x21b8b2969276b1a5b983b352b26152615321ba906197b1a552a35261b061ba9071909270a9409840a340973021306197b1a5b084a274a174a074987382732173807360727642b432b471719042703270974073407320)) = box28422_15_gram60_run0 := by decide +kernel

private def box28422_15_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram60_run0.bind (run row28422Orientation.signs 11 0x21b8b2969276b1a5b983b352b26152615321ba906197))).map Grid.toRows)
private def box28422_15_gram60_run32 : Option (Grid 12) := box28422_15_gram60_run32Rows.map Grid.ofRows
private theorem box28422_15_gram60_run32_eq : (box28422_15_gram60_run0.bind (run row28422Orientation.signs 11 0x21b8b2969276b1a5b983b352b26152615321ba906197)) = box28422_15_gram60_run32 := by decide +kernel

private theorem box28422_15_gram60_run : box28422_15_gram58_right.bind (run row28422Orientation.signs 43 0x21b8b2969276b1a5b983b352b26152615321ba906197b1a552a35261b061ba9071909270a9409840a340973021306197b1a5b084a274a174a074987382732173807360727642b432b471719042703270974073407320) = box28422_15_gram60_run32 :=
  run_from_eq row28422Orientation.signs 32 11 0x21b8b2969276b1a5b983b352b26152615321ba906197b1a552a35261b061ba9071909270a9409840a340973021306197b1a5b084a274a174a074987382732173807360727642b432b471719042703270974073407320 box28422_15_gram60_run0_eq (box28422_15_gram60_run32_eq)

def box28422_15_gram60 : Tree 12 := .close 43 0x21b8b2969276b1a5b983b352b26152615321ba906197b1a552a35261b061ba9071909270a9409840a340973021306197b1a5b084a274a174a074987382732173807360727642b432b471719042703270974073407320
private theorem box28422_15_gram60_checked : box28422_15_gram60.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box28422_15_gram60_run (by decide +kernel)

def box28422_15_gram58 : Tree 12 := .split 18 0x649060976072b06276426490609760727642649060727642a19064977692927042709740 0 7 (204079404971444) box28422_15_gram59 box28422_15_gram60
private theorem box28422_15_gram58_checked : box28422_15_gram58.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box28422_15_gram58_run box28422_15_gram58_left_eq box28422_15_gram58_right_eq box28422_15_gram59_checked box28422_15_gram60_checked

def box28422_15_gram54 : Tree 12 := .split 7 0x6120a097a9749731974071307320 4 7 (-108548709445532) box28422_15_gram55 box28422_15_gram58
private theorem box28422_15_gram54_checked : box28422_15_gram54.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram50_right = true :=
  Tree.checkToFrom_split_eq box28422_15_gram54_run box28422_15_gram54_left_eq box28422_15_gram54_right_eq box28422_15_gram55_checked box28422_15_gram58_checked

def box28422_15_gram50 : Tree 12 := .split 4 0x4231213032707340 0 7 (198459952293449) box28422_15_gram51 box28422_15_gram54
private theorem box28422_15_gram50_checked : box28422_15_gram50.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box28422_15_gram50_run box28422_15_gram50_left_eq box28422_15_gram50_right_eq box28422_15_gram51_checked box28422_15_gram54_checked

private def box28422_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram49_right.bind (run row28422Orientation.signs 17 0x6493619363a9a6976390a9409276a074769242312130a097a9749270327097407340))).map Grid.toRows)
private def box28422_15_gram61_run0 : Option (Grid 12) := box28422_15_gram61_run0Rows.map Grid.ofRows
private theorem box28422_15_gram61_run0_eq : (box28422_15_gram49_right.bind (run row28422Orientation.signs 17 0x6493619363a9a6976390a9409276a074769242312130a097a9749270327097407340)) = box28422_15_gram61_run0 := by decide +kernel

private theorem box28422_15_gram61_run : box28422_15_gram49_right.bind (run row28422Orientation.signs 17 0x6493619363a9a6976390a9409276a074769242312130a097a9749270327097407340) = box28422_15_gram61_run0 :=
  box28422_15_gram61_run0_eq

private def box28422_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram61_run0 0 0 0 7 (198459952293449) false).map Grid.toRows)
private def box28422_15_gram61_left : Option (Grid 12) := box28422_15_gram61_leftRows.map Grid.ofRows
private theorem box28422_15_gram61_left_eq : splitChild? row28422Orientation.signs box28422_15_gram61_run0 0 0 0 7 (198459952293449) false = box28422_15_gram61_left := by decide +kernel

private def box28422_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram61_run0 0 0 0 7 (198459952293449) true).map Grid.toRows)
private def box28422_15_gram61_right : Option (Grid 12) := box28422_15_gram61_rightRows.map Grid.ofRows
private theorem box28422_15_gram61_right_eq : splitChild? row28422Orientation.signs box28422_15_gram61_run0 0 0 0 7 (198459952293449) true = box28422_15_gram61_right := by decide +kernel

private def box28422_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram61_left.bind (run row28422Orientation.signs 32 0x21b821b6b296b1a5819398718271b9a0ba90a1907190219092709760a9406197a097927681936072b0629871b061769071909760a9406197a0976097b16565a3819360729871a69076907190976063a9a69761976072769071909760a9407620a09760976072763263a9a697762161902190a940619760979276a0748193607276429871719092704270327097407340))).map Grid.toRows)
private def box28422_15_gram62_run0 : Option (Grid 12) := box28422_15_gram62_run0Rows.map Grid.ofRows
private theorem box28422_15_gram62_run0_eq : (box28422_15_gram61_left.bind (run row28422Orientation.signs 32 0x21b821b6b296b1a5819398718271b9a0ba90a1907190219092709760a9406197a097927681936072b0629871b061769071909760a9406197a0976097b16565a3819360729871a69076907190976063a9a69761976072769071909760a9407620a09760976072763263a9a697762161902190a940619760979276a0748193607276429871719092704270327097407340)) = box28422_15_gram62_run0 := by decide +kernel

private def box28422_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram62_run0.bind (run row28422Orientation.signs 32 0x21b821b6b296b1a5819398718271b9a0ba90a1907190219092709760a9406197a097927681936072b0629871b061769071909760a9406197a0976097b16565a3819360729871a69076907190976063a9))).map Grid.toRows)
private def box28422_15_gram62_run32 : Option (Grid 12) := box28422_15_gram62_run32Rows.map Grid.ofRows
private theorem box28422_15_gram62_run32_eq : (box28422_15_gram62_run0.bind (run row28422Orientation.signs 32 0x21b821b6b296b1a5819398718271b9a0ba90a1907190219092709760a9406197a097927681936072b0629871b061769071909760a9406197a0976097b16565a3819360729871a69076907190976063a9)) = box28422_15_gram62_run32 := by decide +kernel

private def box28422_15_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram62_run32.bind (run row28422Orientation.signs 8 0x21b821b6b296b1a5819398718271b9a0))).map Grid.toRows)
private def box28422_15_gram62_run64 : Option (Grid 12) := box28422_15_gram62_run64Rows.map Grid.ofRows
private theorem box28422_15_gram62_run64_eq : (box28422_15_gram62_run32.bind (run row28422Orientation.signs 8 0x21b821b6b296b1a5819398718271b9a0)) = box28422_15_gram62_run64 := by decide +kernel

private theorem box28422_15_gram62_run : box28422_15_gram61_left.bind (run row28422Orientation.signs 72 0x21b821b6b296b1a5819398718271b9a0ba90a1907190219092709760a9406197a097927681936072b0629871b061769071909760a9406197a0976097b16565a3819360729871a69076907190976063a9a69761976072769071909760a9407620a09760976072763263a9a697762161902190a940619760979276a0748193607276429871719092704270327097407340) = box28422_15_gram62_run64 :=
  run_from_eq row28422Orientation.signs 32 40 0x21b821b6b296b1a5819398718271b9a0ba90a1907190219092709760a9406197a097927681936072b0629871b061769071909760a9406197a0976097b16565a3819360729871a69076907190976063a9a69761976072769071909760a9407620a09760976072763263a9a697762161902190a940619760979276a0748193607276429871719092704270327097407340 box28422_15_gram62_run0_eq (run_from_eq row28422Orientation.signs 32 8 0x21b821b6b296b1a5819398718271b9a0ba90a1907190219092709760a9406197a097927681936072b0629871b061769071909760a9406197a0976097b16565a3819360729871a69076907190976063a9 box28422_15_gram62_run32_eq (box28422_15_gram62_run64_eq))

def box28422_15_gram62 : Tree 12 := .close 72 0x21b821b6b296b1a5819398718271b9a0ba90a1907190219092709760a9406197a097927681936072b0629871b061769071909760a9406197a0976097b16565a3819360729871a69076907190976063a9a69761976072769071909760a9407620a09760976072763263a9a697762161902190a940619760979276a0748193607276429871719092704270327097407340
private theorem box28422_15_gram62_checked : box28422_15_gram62.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box28422_15_gram62_run (by decide +kernel)

private def box28422_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram61_right.bind (run row28422Orientation.signs 15 0x649060976072764264906497607276426497764264977692927042709740))).map Grid.toRows)
private def box28422_15_gram63_run0 : Option (Grid 12) := box28422_15_gram63_run0Rows.map Grid.ofRows
private theorem box28422_15_gram63_run0_eq : (box28422_15_gram61_right.bind (run row28422Orientation.signs 15 0x649060976072764264906497607276426497764264977692927042709740)) = box28422_15_gram63_run0 := by decide +kernel

private theorem box28422_15_gram63_run : box28422_15_gram61_right.bind (run row28422Orientation.signs 15 0x649060976072764264906497607276426497764264977692927042709740) = box28422_15_gram63_run0 :=
  box28422_15_gram63_run0_eq

private def box28422_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram63_run0 0 0 4 7 (-86070898733552) false).map Grid.toRows)
private def box28422_15_gram63_left : Option (Grid 12) := box28422_15_gram63_leftRows.map Grid.ofRows
private theorem box28422_15_gram63_left_eq : splitChild? row28422Orientation.signs box28422_15_gram63_run0 0 0 4 7 (-86070898733552) false = box28422_15_gram63_left := by decide +kernel

private def box28422_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_15_gram63_run0 0 0 4 7 (-86070898733552) true).map Grid.toRows)
private def box28422_15_gram63_right : Option (Grid 12) := box28422_15_gram63_rightRows.map Grid.ofRows
private theorem box28422_15_gram63_right_eq : splitChild? row28422Orientation.signs box28422_15_gram63_run0 0 0 4 7 (-86070898733552) true = box28422_15_gram63_right := by decide +kernel

private def box28422_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram63_left.bind (run row28422Orientation.signs 22 0x706276b1b781b1a5ba90b061b1a5ba90b062b061a94061976097b1a5a174a07460727642a190719042709740))).map Grid.toRows)
private def box28422_15_gram64_run0 : Option (Grid 12) := box28422_15_gram64_run0Rows.map Grid.ofRows
private theorem box28422_15_gram64_run0_eq : (box28422_15_gram63_left.bind (run row28422Orientation.signs 22 0x706276b1b781b1a5ba90b061b1a5ba90b062b061a94061976097b1a5a174a07460727642a190719042709740)) = box28422_15_gram64_run0 := by decide +kernel

private theorem box28422_15_gram64_run : box28422_15_gram63_left.bind (run row28422Orientation.signs 22 0x706276b1b781b1a5ba90b061b1a5ba90b062b061a94061976097b1a5a174a07460727642a190719042709740) = box28422_15_gram64_run0 :=
  box28422_15_gram64_run0_eq

def box28422_15_gram64 : Tree 12 := .close 22 0x706276b1b781b1a5ba90b061b1a5ba90b062b061a94061976097b1a5a174a07460727642a190719042709740
private theorem box28422_15_gram64_checked : box28422_15_gram64.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box28422_15_gram64_run (by decide +kernel)

private def box28422_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram63_right.bind (run row28422Orientation.signs 32 0x706276b1b78161976097b187b796b1a5ba61b761a6907690719097606197b16565a3819360729871a6907690a940a340a69763976197a174a07460727690a1907190974076407340))).map Grid.toRows)
private def box28422_15_gram65_run0 : Option (Grid 12) := box28422_15_gram65_run0Rows.map Grid.ofRows
private theorem box28422_15_gram65_run0_eq : (box28422_15_gram63_right.bind (run row28422Orientation.signs 32 0x706276b1b78161976097b187b796b1a5ba61b761a6907690719097606197b16565a3819360729871a6907690a940a340a69763976197a174a07460727690a1907190974076407340)) = box28422_15_gram65_run0 := by decide +kernel

private def box28422_15_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_15_gram65_run0.bind (run row28422Orientation.signs 4 0x706276b1b7816197))).map Grid.toRows)
private def box28422_15_gram65_run32 : Option (Grid 12) := box28422_15_gram65_run32Rows.map Grid.ofRows
private theorem box28422_15_gram65_run32_eq : (box28422_15_gram65_run0.bind (run row28422Orientation.signs 4 0x706276b1b7816197)) = box28422_15_gram65_run32 := by decide +kernel

private theorem box28422_15_gram65_run : box28422_15_gram63_right.bind (run row28422Orientation.signs 36 0x706276b1b78161976097b187b796b1a5ba61b761a6907690719097606197b16565a3819360729871a6907690a940a340a69763976197a174a07460727690a1907190974076407340) = box28422_15_gram65_run32 :=
  run_from_eq row28422Orientation.signs 32 4 0x706276b1b78161976097b187b796b1a5ba61b761a6907690719097606197b16565a3819360729871a6907690a940a340a69763976197a174a07460727690a1907190974076407340 box28422_15_gram65_run0_eq (box28422_15_gram65_run32_eq)

def box28422_15_gram65 : Tree 12 := .close 36 0x706276b1b78161976097b187b796b1a5ba61b761a6907690719097606197b16565a3819360729871a6907690a940a340a69763976197a174a07460727690a1907190974076407340
private theorem box28422_15_gram65_checked : box28422_15_gram65.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box28422_15_gram65_run (by decide +kernel)

def box28422_15_gram63 : Tree 12 := .split 15 0x649060976072764264906497607276426497764264977692927042709740 4 7 (-86070898733552) box28422_15_gram64 box28422_15_gram65
private theorem box28422_15_gram63_checked : box28422_15_gram63.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box28422_15_gram63_run box28422_15_gram63_left_eq box28422_15_gram63_right_eq box28422_15_gram64_checked box28422_15_gram65_checked

def box28422_15_gram61 : Tree 12 := .split 17 0x6493619363a9a6976390a9409276a074769242312130a097a9749270327097407340 0 7 (198459952293449) box28422_15_gram62 box28422_15_gram63
private theorem box28422_15_gram61_checked : box28422_15_gram61.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box28422_15_gram61_run box28422_15_gram61_left_eq box28422_15_gram61_right_eq box28422_15_gram62_checked box28422_15_gram63_checked

def box28422_15_gram49 : Tree 12 := .split 1 0x7320 4 7 (-97309804089542) box28422_15_gram50 box28422_15_gram61
theorem box28422_15_gram49_checked : box28422_15_gram49.checkToFrom row28422Orientation.signs (fun _ => false) box28422_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box28422_15_gram49_run box28422_15_gram49_left_eq box28422_15_gram49_right_eq box28422_15_gram50_checked box28422_15_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
