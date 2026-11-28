module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box15.Bounds

/-! # Gram checks for row 30485 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30485_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram5_left.bind (run row30485Orientation.signs 3 0xb26570655062))).map Grid.toRows)
private def box30485_15_gram6_run0 : Option (Grid 12) := box30485_15_gram6_run0Rows.map Grid.ofRows
private theorem box30485_15_gram6_run0_eq : (box30485_15_gram5_left.bind (run row30485Orientation.signs 3 0xb26570655062)) = box30485_15_gram6_run0 := by decide +kernel

private theorem box30485_15_gram6_run : box30485_15_gram5_left.bind (run row30485Orientation.signs 3 0xb26570655062) = box30485_15_gram6_run0 :=
  box30485_15_gram6_run0_eq

private def box30485_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram6_run0 0 0 4 5 (46196566651278) false).map Grid.toRows)
private def box30485_15_gram6_left : Option (Grid 12) := box30485_15_gram6_leftRows.map Grid.ofRows
private theorem box30485_15_gram6_left_eq : splitChild? row30485Orientation.signs box30485_15_gram6_run0 0 0 4 5 (46196566651278) false = box30485_15_gram6_left := by decide +kernel

private def box30485_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram6_run0 0 0 4 5 (46196566651278) true).map Grid.toRows)
private def box30485_15_gram6_right : Option (Grid 12) := box30485_15_gram6_rightRows.map Grid.ofRows
private theorem box30485_15_gram6_right_eq : splitChild? row30485Orientation.signs box30485_15_gram6_run0 0 0 4 5 (46196566651278) true = box30485_15_gram6_right := by decide +kernel

private def box30485_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram6_left.bind (run row30485Orientation.signs 1 0xa564))).map Grid.toRows)
private def box30485_15_gram7_run0 : Option (Grid 12) := box30485_15_gram7_run0Rows.map Grid.ofRows
private theorem box30485_15_gram7_run0_eq : (box30485_15_gram6_left.bind (run row30485Orientation.signs 1 0xa564)) = box30485_15_gram7_run0 := by decide +kernel

private theorem box30485_15_gram7_run : box30485_15_gram6_left.bind (run row30485Orientation.signs 1 0xa564) = box30485_15_gram7_run0 :=
  box30485_15_gram7_run0_eq

private def box30485_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram7_run0 0 0 5 6 (81586043256748) false).map Grid.toRows)
private def box30485_15_gram7_left : Option (Grid 12) := box30485_15_gram7_leftRows.map Grid.ofRows
private theorem box30485_15_gram7_left_eq : splitChild? row30485Orientation.signs box30485_15_gram7_run0 0 0 5 6 (81586043256748) false = box30485_15_gram7_left := by decide +kernel

private def box30485_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram7_run0 0 0 5 6 (81586043256748) true).map Grid.toRows)
private def box30485_15_gram7_right : Option (Grid 12) := box30485_15_gram7_rightRows.map Grid.ofRows
private theorem box30485_15_gram7_right_eq : splitChild? row30485Orientation.signs box30485_15_gram7_run0 0 0 5 6 (81586043256748) true = box30485_15_gram7_right := by decide +kernel

private def box30485_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram7_left.bind (run row30485Orientation.signs 6 0xa465a57474a5746575a4a564))).map Grid.toRows)
private def box30485_15_gram8_run0 : Option (Grid 12) := box30485_15_gram8_run0Rows.map Grid.ofRows
private theorem box30485_15_gram8_run0_eq : (box30485_15_gram7_left.bind (run row30485Orientation.signs 6 0xa465a57474a5746575a4a564)) = box30485_15_gram8_run0 := by decide +kernel

private theorem box30485_15_gram8_run : box30485_15_gram7_left.bind (run row30485Orientation.signs 6 0xa465a57474a5746575a4a564) = box30485_15_gram8_run0 :=
  box30485_15_gram8_run0_eq

def box30485_15_gram8 : Tree 12 := .close 6 0xa465a57474a5746575a4a564
private theorem box30485_15_gram8_checked : box30485_15_gram8.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box30485_15_gram8_run (by decide +kernel)

private def box30485_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram7_right.bind (run row30485Orientation.signs 20 0x9574a274927495b784a574a5b794a574754292ba42b674a5a574ba64b497b762754242b6b465b265))).map Grid.toRows)
private def box30485_15_gram9_run0 : Option (Grid 12) := box30485_15_gram9_run0Rows.map Grid.ofRows
private theorem box30485_15_gram9_run0_eq : (box30485_15_gram7_right.bind (run row30485Orientation.signs 20 0x9574a274927495b784a574a5b794a574754292ba42b674a5a574ba64b497b762754242b6b465b265)) = box30485_15_gram9_run0 := by decide +kernel

private theorem box30485_15_gram9_run : box30485_15_gram7_right.bind (run row30485Orientation.signs 20 0x9574a274927495b784a574a5b794a574754292ba42b674a5a574ba64b497b762754242b6b465b265) = box30485_15_gram9_run0 :=
  box30485_15_gram9_run0_eq

private def box30485_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram9_run0 0 0 4 5 (38036469302440) false).map Grid.toRows)
private def box30485_15_gram9_left : Option (Grid 12) := box30485_15_gram9_leftRows.map Grid.ofRows
private theorem box30485_15_gram9_left_eq : splitChild? row30485Orientation.signs box30485_15_gram9_run0 0 0 4 5 (38036469302440) false = box30485_15_gram9_left := by decide +kernel

private def box30485_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram9_run0 0 0 4 5 (38036469302440) true).map Grid.toRows)
private def box30485_15_gram9_right : Option (Grid 12) := box30485_15_gram9_rightRows.map Grid.ofRows
private theorem box30485_15_gram9_right_eq : splitChild? row30485Orientation.signs box30485_15_gram9_run0 0 0 4 5 (38036469302440) true = box30485_15_gram9_right := by decide +kernel

private def box30485_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram9_left.bind (run row30485Orientation.signs 15 0x96b596749574975497839842874284a574a5967575a4a574a56492548254))).map Grid.toRows)
private def box30485_15_gram10_run0 : Option (Grid 12) := box30485_15_gram10_run0Rows.map Grid.ofRows
private theorem box30485_15_gram10_run0_eq : (box30485_15_gram9_left.bind (run row30485Orientation.signs 15 0x96b596749574975497839842874284a574a5967575a4a574a56492548254)) = box30485_15_gram10_run0 := by decide +kernel

private theorem box30485_15_gram10_run : box30485_15_gram9_left.bind (run row30485Orientation.signs 15 0x96b596749574975497839842874284a574a5967575a4a574a56492548254) = box30485_15_gram10_run0 :=
  box30485_15_gram10_run0_eq

def box30485_15_gram10 : Tree 12 := .close 15 0x96b596749574975497839842874284a574a5967575a4a574a56492548254
private theorem box30485_15_gram10_checked : box30485_15_gram10.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box30485_15_gram10_run (by decide +kernel)

private def box30485_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram9_right.bind (run row30485Orientation.signs 32 0xb794b75497839842754274b9b49742b692b595749274875482549783984292ba95b7b49784a5b794a574a2749274ba64a96487549654a2548254978398428742754292ba42b684a574a5b465a5749574a964a5649654a25482547542))).map Grid.toRows)
private def box30485_15_gram11_run0 : Option (Grid 12) := box30485_15_gram11_run0Rows.map Grid.ofRows
private theorem box30485_15_gram11_run0_eq : (box30485_15_gram9_right.bind (run row30485Orientation.signs 32 0xb794b75497839842754274b9b49742b692b595749274875482549783984292ba95b7b49784a5b794a574a2749274ba64a96487549654a2548254978398428742754292ba42b684a574a5b465a5749574a964a5649654a25482547542)) = box30485_15_gram11_run0 := by decide +kernel

private def box30485_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram11_run0.bind (run row30485Orientation.signs 14 0xb794b75497839842754274b9b49742b692b595749274875482549783))).map Grid.toRows)
private def box30485_15_gram11_run32 : Option (Grid 12) := box30485_15_gram11_run32Rows.map Grid.ofRows
private theorem box30485_15_gram11_run32_eq : (box30485_15_gram11_run0.bind (run row30485Orientation.signs 14 0xb794b75497839842754274b9b49742b692b595749274875482549783)) = box30485_15_gram11_run32 := by decide +kernel

private theorem box30485_15_gram11_run : box30485_15_gram9_right.bind (run row30485Orientation.signs 46 0xb794b75497839842754274b9b49742b692b595749274875482549783984292ba95b7b49784a5b794a574a2749274ba64a96487549654a2548254978398428742754292ba42b684a574a5b465a5749574a964a5649654a25482547542) = box30485_15_gram11_run32 :=
  run_from_eq row30485Orientation.signs 32 14 0xb794b75497839842754274b9b49742b692b595749274875482549783984292ba95b7b49784a5b794a574a2749274ba64a96487549654a2548254978398428742754292ba42b684a574a5b465a5749574a964a5649654a25482547542 box30485_15_gram11_run0_eq (box30485_15_gram11_run32_eq)

def box30485_15_gram11 : Tree 12 := .close 46 0xb794b75497839842754274b9b49742b692b595749274875482549783984292ba95b7b49784a5b794a574a2749274ba64a96487549654a2548254978398428742754292ba42b684a574a5b465a5749574a964a5649654a25482547542
private theorem box30485_15_gram11_checked : box30485_15_gram11.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box30485_15_gram11_run (by decide +kernel)

def box30485_15_gram9 : Tree 12 := .split 20 0x9574a274927495b784a574a5b794a574754292ba42b674a5a574ba64b497b762754242b6b465b265 4 5 (38036469302440) box30485_15_gram10 box30485_15_gram11
private theorem box30485_15_gram9_checked : box30485_15_gram9.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box30485_15_gram9_run box30485_15_gram9_left_eq box30485_15_gram9_right_eq box30485_15_gram10_checked box30485_15_gram11_checked

def box30485_15_gram7 : Tree 12 := .split 1 0xa564 5 6 (81586043256748) box30485_15_gram8 box30485_15_gram9
private theorem box30485_15_gram7_checked : box30485_15_gram7.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box30485_15_gram7_run box30485_15_gram7_left_eq box30485_15_gram7_right_eq box30485_15_gram8_checked box30485_15_gram9_checked

private def box30485_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram6_right.bind (run row30485Orientation.signs 3 0xb86021b6b052))).map Grid.toRows)
private def box30485_15_gram12_run0 : Option (Grid 12) := box30485_15_gram12_run0Rows.map Grid.ofRows
private theorem box30485_15_gram12_run0_eq : (box30485_15_gram6_right.bind (run row30485Orientation.signs 3 0xb86021b6b052)) = box30485_15_gram12_run0 := by decide +kernel

private theorem box30485_15_gram12_run : box30485_15_gram6_right.bind (run row30485Orientation.signs 3 0xb86021b6b052) = box30485_15_gram12_run0 :=
  box30485_15_gram12_run0_eq

private def box30485_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram12_run0 0 0 5 6 (81586043256748) false).map Grid.toRows)
private def box30485_15_gram12_left : Option (Grid 12) := box30485_15_gram12_leftRows.map Grid.ofRows
private theorem box30485_15_gram12_left_eq : splitChild? row30485Orientation.signs box30485_15_gram12_run0 0 0 5 6 (81586043256748) false = box30485_15_gram12_left := by decide +kernel

private def box30485_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram12_run0 0 0 5 6 (81586043256748) true).map Grid.toRows)
private def box30485_15_gram12_right : Option (Grid 12) := box30485_15_gram12_rightRows.map Grid.ofRows
private theorem box30485_15_gram12_right_eq : splitChild? row30485Orientation.signs box30485_15_gram12_run0 0 0 5 6 (81586043256748) true = box30485_15_gram12_right := by decide +kernel

private def box30485_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram12_left.bind (run row30485Orientation.signs 21 0x95b774a57542506174a561a4a574a2749274a154b76292ba42b682b5b7a574a5b865b465b265a5645062))).map Grid.toRows)
private def box30485_15_gram13_run0 : Option (Grid 12) := box30485_15_gram13_run0Rows.map Grid.ofRows
private theorem box30485_15_gram13_run0_eq : (box30485_15_gram12_left.bind (run row30485Orientation.signs 21 0x95b774a57542506174a561a4a574a2749274a154b76292ba42b682b5b7a574a5b865b465b265a5645062)) = box30485_15_gram13_run0 := by decide +kernel

private theorem box30485_15_gram13_run : box30485_15_gram12_left.bind (run row30485Orientation.signs 21 0x95b774a57542506174a561a4a574a2749274a154b76292ba42b682b5b7a574a5b865b465b265a5645062) = box30485_15_gram13_run0 :=
  box30485_15_gram13_run0_eq

private def box30485_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram13_run0 0 0 4 5 (54356664000116) false).map Grid.toRows)
private def box30485_15_gram13_left : Option (Grid 12) := box30485_15_gram13_leftRows.map Grid.ofRows
private theorem box30485_15_gram13_left_eq : splitChild? row30485Orientation.signs box30485_15_gram13_run0 0 0 4 5 (54356664000116) false = box30485_15_gram13_left := by decide +kernel

private def box30485_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram13_run0 0 0 4 5 (54356664000116) true).map Grid.toRows)
private def box30485_15_gram13_right : Option (Grid 12) := box30485_15_gram13_rightRows.map Grid.ofRows
private theorem box30485_15_gram13_right_eq : splitChild? row30485Orientation.signs box30485_15_gram13_run0 0 0 4 5 (54356664000116) true = box30485_15_gram13_right := by decide +kernel

private def box30485_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram13_left.bind (run row30485Orientation.signs 32 0xb254b49742b69783984292bab49784a5a574a2749274ba64a96487549654a2548254978398428742754292ba95b742b6b7a584a574a5ba759675b465a26575a4a5749574a964a564965476547542))).map Grid.toRows)
private def box30485_15_gram14_run0 : Option (Grid 12) := box30485_15_gram14_run0Rows.map Grid.ofRows
private theorem box30485_15_gram14_run0_eq : (box30485_15_gram13_left.bind (run row30485Orientation.signs 32 0xb254b49742b69783984292bab49784a5a574a2749274ba64a96487549654a2548254978398428742754292ba95b742b6b7a584a574a5ba759675b465a26575a4a5749574a964a564965476547542)) = box30485_15_gram14_run0 := by decide +kernel

private def box30485_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram14_run0.bind (run row30485Orientation.signs 7 0xb254b49742b69783984292bab497))).map Grid.toRows)
private def box30485_15_gram14_run32 : Option (Grid 12) := box30485_15_gram14_run32Rows.map Grid.ofRows
private theorem box30485_15_gram14_run32_eq : (box30485_15_gram14_run0.bind (run row30485Orientation.signs 7 0xb254b49742b69783984292bab497)) = box30485_15_gram14_run32 := by decide +kernel

private theorem box30485_15_gram14_run : box30485_15_gram13_left.bind (run row30485Orientation.signs 39 0xb254b49742b69783984292bab49784a5a574a2749274ba64a96487549654a2548254978398428742754292ba95b742b6b7a584a574a5ba759675b465a26575a4a5749574a964a564965476547542) = box30485_15_gram14_run32 :=
  run_from_eq row30485Orientation.signs 32 7 0xb254b49742b69783984292bab49784a5a574a2749274ba64a96487549654a2548254978398428742754292ba95b742b6b7a584a574a5ba759675b465a26575a4a5749574a964a564965476547542 box30485_15_gram14_run0_eq (box30485_15_gram14_run32_eq)

def box30485_15_gram14 : Tree 12 := .close 39 0xb254b49742b69783984292bab49784a5a574a2749274ba64a96487549654a2548254978398428742754292ba95b742b6b7a584a574a5ba759675b465a26575a4a5749574a964a564965476547542
private theorem box30485_15_gram14_checked : box30485_15_gram14.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box30485_15_gram14_run (by decide +kernel)

private def box30485_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram13_right.bind (run row30485Orientation.signs 4 0x5064547050644051))).map Grid.toRows)
private def box30485_15_gram15_run0 : Option (Grid 12) := box30485_15_gram15_run0Rows.map Grid.ofRows
private theorem box30485_15_gram15_run0_eq : (box30485_15_gram13_right.bind (run row30485Orientation.signs 4 0x5064547050644051)) = box30485_15_gram15_run0 := by decide +kernel

private theorem box30485_15_gram15_run : box30485_15_gram13_right.bind (run row30485Orientation.signs 4 0x5064547050644051) = box30485_15_gram15_run0 :=
  box30485_15_gram15_run0_eq

def box30485_15_gram15 : Tree 12 := .close 4 0x5064547050644051
private theorem box30485_15_gram15_checked : box30485_15_gram15.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box30485_15_gram15_run (by decide +kernel)

def box30485_15_gram13 : Tree 12 := .split 21 0x95b774a57542506174a561a4a574a2749274a154b76292ba42b682b5b7a574a5b865b465b265a5645062 4 5 (54356664000116) box30485_15_gram14 box30485_15_gram15
private theorem box30485_15_gram13_checked : box30485_15_gram13.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box30485_15_gram13_run box30485_15_gram13_left_eq box30485_15_gram13_right_eq box30485_15_gram14_checked box30485_15_gram15_checked

private def box30485_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram12_right.bind (run row30485Orientation.signs 13 0x7120b762706260525041ba644072b465b2654265216576546154))).map Grid.toRows)
private def box30485_15_gram16_run0 : Option (Grid 12) := box30485_15_gram16_run0Rows.map Grid.ofRows
private theorem box30485_15_gram16_run0_eq : (box30485_15_gram12_right.bind (run row30485Orientation.signs 13 0x7120b762706260525041ba644072b465b2654265216576546154)) = box30485_15_gram16_run0 := by decide +kernel

private theorem box30485_15_gram16_run : box30485_15_gram12_right.bind (run row30485Orientation.signs 13 0x7120b762706260525041ba644072b465b2654265216576546154) = box30485_15_gram16_run0 :=
  box30485_15_gram16_run0_eq

private def box30485_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram16_run0 0 0 4 5 (54356664000116) false).map Grid.toRows)
private def box30485_15_gram16_left : Option (Grid 12) := box30485_15_gram16_leftRows.map Grid.ofRows
private theorem box30485_15_gram16_left_eq : splitChild? row30485Orientation.signs box30485_15_gram16_run0 0 0 4 5 (54356664000116) false = box30485_15_gram16_left := by decide +kernel

private def box30485_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram16_run0 0 0 4 5 (54356664000116) true).map Grid.toRows)
private def box30485_15_gram16_right : Option (Grid 12) := box30485_15_gram16_rightRows.map Grid.ofRows
private theorem box30485_15_gram16_right_eq : splitChild? row30485Orientation.signs box30485_15_gram16_run0 0 0 4 5 (54356664000116) true = box30485_15_gram16_right := by decide +kernel

private def box30485_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram16_left.bind (run row30485Orientation.signs 32 0x43b953a8437553743274a3546354b3713260316043b953a8a3546354b3713160312043b953a853743274a3546354b371316043b953a85374a3546354b371316043b953a8a37553746354b3713260316043b953a8a3755374a96496546354b371316043b953a8a375b17595745374a2746354b3716371316043b9635471547542b371316043b974a56354b3713160712043b9b175927463547154706260527542b371506131603140712092ba43b9b3a774a5b175216596b461a4ba646354a254a154715421547542637143b953a8b3a742b6b7a574a5a375b465a564))).map Grid.toRows)
private def box30485_15_gram17_run0 : Option (Grid 12) := box30485_15_gram17_run0Rows.map Grid.ofRows
private theorem box30485_15_gram17_run0_eq : (box30485_15_gram16_left.bind (run row30485Orientation.signs 32 0x43b953a8437553743274a3546354b3713260316043b953a8a3546354b3713160312043b953a853743274a3546354b371316043b953a85374a3546354b371316043b953a8a37553746354b3713260316043b953a8a3755374a96496546354b371316043b953a8a375b17595745374a2746354b3716371316043b9635471547542b371316043b974a56354b3713160712043b9b175927463547154706260527542b371506131603140712092ba43b9b3a774a5b175216596b461a4ba646354a254a154715421547542637143b953a8b3a742b6b7a574a5a375b465a564)) = box30485_15_gram17_run0 := by decide +kernel

private def box30485_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram17_run0.bind (run row30485Orientation.signs 32 0x43b953a8437553743274a3546354b3713260316043b953a8a3546354b3713160312043b953a853743274a3546354b371316043b953a85374a3546354b371316043b953a8a37553746354b3713260316043b953a8a3755374a96496546354b371316043b953a8a375b17595745374a2746354b3716371316043b9635471547542b371316043b974a56354b3713160712043b9b1759274635471547062))).map Grid.toRows)
private def box30485_15_gram17_run32 : Option (Grid 12) := box30485_15_gram17_run32Rows.map Grid.ofRows
private theorem box30485_15_gram17_run32_eq : (box30485_15_gram17_run0.bind (run row30485Orientation.signs 32 0x43b953a8437553743274a3546354b3713260316043b953a8a3546354b3713160312043b953a853743274a3546354b371316043b953a85374a3546354b371316043b953a8a37553746354b3713260316043b953a8a3755374a96496546354b371316043b953a8a375b17595745374a2746354b3716371316043b9635471547542b371316043b974a56354b3713160712043b9b1759274635471547062)) = box30485_15_gram17_run32 := by decide +kernel

private def box30485_15_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram17_run32.bind (run row30485Orientation.signs 32 0x43b953a8437553743274a3546354b3713260316043b953a8a3546354b3713160312043b953a853743274a3546354b371316043b953a85374a3546354b371316043b953a8a37553746354b3713260316043b953a8a3755374a9649654))).map Grid.toRows)
private def box30485_15_gram17_run64 : Option (Grid 12) := box30485_15_gram17_run64Rows.map Grid.ofRows
private theorem box30485_15_gram17_run64_eq : (box30485_15_gram17_run32.bind (run row30485Orientation.signs 32 0x43b953a8437553743274a3546354b3713260316043b953a8a3546354b3713160312043b953a853743274a3546354b371316043b953a85374a3546354b371316043b953a8a37553746354b3713260316043b953a8a3755374a9649654)) = box30485_15_gram17_run64 := by decide +kernel

private def box30485_15_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram17_run64.bind (run row30485Orientation.signs 14 0x43b953a8437553743274a3546354b3713260316043b953a8a3546354))).map Grid.toRows)
private def box30485_15_gram17_run96 : Option (Grid 12) := box30485_15_gram17_run96Rows.map Grid.ofRows
private theorem box30485_15_gram17_run96_eq : (box30485_15_gram17_run64.bind (run row30485Orientation.signs 14 0x43b953a8437553743274a3546354b3713260316043b953a8a3546354)) = box30485_15_gram17_run96 := by decide +kernel

private theorem box30485_15_gram17_run : box30485_15_gram16_left.bind (run row30485Orientation.signs 110 0x43b953a8437553743274a3546354b3713260316043b953a8a3546354b3713160312043b953a853743274a3546354b371316043b953a85374a3546354b371316043b953a8a37553746354b3713260316043b953a8a3755374a96496546354b371316043b953a8a375b17595745374a2746354b3716371316043b9635471547542b371316043b974a56354b3713160712043b9b175927463547154706260527542b371506131603140712092ba43b9b3a774a5b175216596b461a4ba646354a254a154715421547542637143b953a8b3a742b6b7a574a5a375b465a564) = box30485_15_gram17_run96 :=
  run_from_eq row30485Orientation.signs 32 78 0x43b953a8437553743274a3546354b3713260316043b953a8a3546354b3713160312043b953a853743274a3546354b371316043b953a85374a3546354b371316043b953a8a37553746354b3713260316043b953a8a3755374a96496546354b371316043b953a8a375b17595745374a2746354b3716371316043b9635471547542b371316043b974a56354b3713160712043b9b175927463547154706260527542b371506131603140712092ba43b9b3a774a5b175216596b461a4ba646354a254a154715421547542637143b953a8b3a742b6b7a574a5a375b465a564 box30485_15_gram17_run0_eq (run_from_eq row30485Orientation.signs 32 46 0x43b953a8437553743274a3546354b3713260316043b953a8a3546354b3713160312043b953a853743274a3546354b371316043b953a85374a3546354b371316043b953a8a37553746354b3713260316043b953a8a3755374a96496546354b371316043b953a8a375b17595745374a2746354b3716371316043b9635471547542b371316043b974a56354b3713160712043b9b1759274635471547062 box30485_15_gram17_run32_eq (run_from_eq row30485Orientation.signs 32 14 0x43b953a8437553743274a3546354b3713260316043b953a8a3546354b3713160312043b953a853743274a3546354b371316043b953a85374a3546354b371316043b953a8a37553746354b3713260316043b953a8a3755374a9649654 box30485_15_gram17_run64_eq (box30485_15_gram17_run96_eq)))

private def box30485_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram17_run96 0 0 5 6 (86369259224733) false).map Grid.toRows)
private def box30485_15_gram17_left : Option (Grid 12) := box30485_15_gram17_leftRows.map Grid.ofRows
private theorem box30485_15_gram17_left_eq : splitChild? row30485Orientation.signs box30485_15_gram17_run96 0 0 5 6 (86369259224733) false = box30485_15_gram17_left := by decide +kernel

private def box30485_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram17_run96 0 0 5 6 (86369259224733) true).map Grid.toRows)
private def box30485_15_gram17_right : Option (Grid 12) := box30485_15_gram17_rightRows.map Grid.ofRows
private theorem box30485_15_gram17_right_eq : splitChild? row30485Orientation.signs box30485_15_gram17_run96 0 0 5 6 (86369259224733) true = box30485_15_gram17_right := by decide +kernel

private def box30485_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram17_left.bind (run row30485Orientation.signs 32 0xa584a56484735473875387437542534274b943b953a8b3a7b7943274a3549783b7629842874253428432326092ba43b953a842b682b584a574a54375b865b465b265a2653274a564a35463546052b37131603120))).map Grid.toRows)
private def box30485_15_gram18_run0 : Option (Grid 12) := box30485_15_gram18_run0Rows.map Grid.ofRows
private theorem box30485_15_gram18_run0_eq : (box30485_15_gram17_left.bind (run row30485Orientation.signs 32 0xa584a56484735473875387437542534274b943b953a8b3a7b7943274a3549783b7629842874253428432326092ba43b953a842b682b584a574a54375b865b465b265a2653274a564a35463546052b37131603120)) = box30485_15_gram18_run0 := by decide +kernel

private def box30485_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram18_run0.bind (run row30485Orientation.signs 10 0xa584a56484735473875387437542534274b943b9))).map Grid.toRows)
private def box30485_15_gram18_run32 : Option (Grid 12) := box30485_15_gram18_run32Rows.map Grid.ofRows
private theorem box30485_15_gram18_run32_eq : (box30485_15_gram18_run0.bind (run row30485Orientation.signs 10 0xa584a56484735473875387437542534274b943b9)) = box30485_15_gram18_run32 := by decide +kernel

private theorem box30485_15_gram18_run : box30485_15_gram17_left.bind (run row30485Orientation.signs 42 0xa584a56484735473875387437542534274b943b953a8b3a7b7943274a3549783b7629842874253428432326092ba43b953a842b682b584a574a54375b865b465b265a2653274a564a35463546052b37131603120) = box30485_15_gram18_run32 :=
  run_from_eq row30485Orientation.signs 32 10 0xa584a56484735473875387437542534274b943b953a8b3a7b7943274a3549783b7629842874253428432326092ba43b953a842b682b584a574a54375b865b465b265a2653274a564a35463546052b37131603120 box30485_15_gram18_run0_eq (box30485_15_gram18_run32_eq)

def box30485_15_gram18 : Tree 12 := .close 42 0xa584a56484735473875387437542534274b943b953a8b3a7b7943274a3549783b7629842874253428432326092ba43b953a842b682b584a574a54375b865b465b265a2653274a564a35463546052b37131603120
private theorem box30485_15_gram18_checked : box30485_15_gram18.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box30485_15_gram18_run (by decide +kernel)

private def box30485_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram17_right.bind (run row30485Orientation.signs 18 0xb654b4979783b76298428742843292ba43b942b682b584a574a5b865b465b2653274a564))).map Grid.toRows)
private def box30485_15_gram19_run0 : Option (Grid 12) := box30485_15_gram19_run0Rows.map Grid.ofRows
private theorem box30485_15_gram19_run0_eq : (box30485_15_gram17_right.bind (run row30485Orientation.signs 18 0xb654b4979783b76298428742843292ba43b942b682b584a574a5b865b465b2653274a564)) = box30485_15_gram19_run0 := by decide +kernel

private theorem box30485_15_gram19_run : box30485_15_gram17_right.bind (run row30485Orientation.signs 18 0xb654b4979783b76298428742843292ba43b942b682b584a574a5b865b465b2653274a564) = box30485_15_gram19_run0 :=
  box30485_15_gram19_run0_eq

def box30485_15_gram19 : Tree 12 := .close 18 0xb654b4979783b76298428742843292ba43b942b682b584a574a5b865b465b2653274a564
private theorem box30485_15_gram19_checked : box30485_15_gram19.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box30485_15_gram19_run (by decide +kernel)

def box30485_15_gram17 : Tree 12 := .split 110 0x43b953a8437553743274a3546354b3713260316043b953a8a3546354b3713160312043b953a853743274a3546354b371316043b953a85374a3546354b371316043b953a8a37553746354b3713260316043b953a8a3755374a96496546354b371316043b953a8a375b17595745374a2746354b3716371316043b9635471547542b371316043b974a56354b3713160712043b9b175927463547154706260527542b371506131603140712092ba43b9b3a774a5b175216596b461a4ba646354a254a154715421547542637143b953a8b3a742b6b7a574a5a375b465a564 5 6 (86369259224733) box30485_15_gram18 box30485_15_gram19
private theorem box30485_15_gram17_checked : box30485_15_gram17.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box30485_15_gram17_run box30485_15_gram17_left_eq box30485_15_gram17_right_eq box30485_15_gram18_checked box30485_15_gram19_checked

private def box30485_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram16_right.bind (run row30485Orientation.signs 32 0x43b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b9327431748073b3713240312043b953a8537432743174a354b371312043b93274317487547542b37174513240314043b97154b371314043b9a0b7b175b7627542b3717451534031407620712043b971547062b05260527542b3717451a04150413140712043b9b175216596b461a49574a2749274ba64a254a15471542154407275427042b371745175413140712092ba43b9b3a742b6b7a584a5a375b175b4652165a5647154615421544072706260527542745140515041))).map Grid.toRows)
private def box30485_15_gram20_run0 : Option (Grid 12) := box30485_15_gram20_run0Rows.map Grid.ofRows
private theorem box30485_15_gram20_run0_eq : (box30485_15_gram16_right.bind (run row30485Orientation.signs 32 0x43b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b9327431748073b3713240312043b953a8537432743174a354b371312043b93274317487547542b37174513240314043b97154b371314043b9a0b7b175b7627542b3717451534031407620712043b971547062b05260527542b3717451a04150413140712043b9b175216596b461a49574a2749274ba64a254a15471542154407275427042b371745175413140712092ba43b9b3a742b6b7a584a5a375b175b4652165a5647154615421544072706260527542745140515041)) = box30485_15_gram20_run0 := by decide +kernel

private def box30485_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram20_run0.bind (run row30485Orientation.signs 32 0x43b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b9327431748073b3713240312043b953a8537432743174a354b371312043b93274317487547542b37174513240314043b97154b371314043b9a0b7b175b7627542b3717451534031407620712043b971547062b05260527542b3717451a04150413140712043b9b175216596b461a49574a2749274ba64a254))).map Grid.toRows)
private def box30485_15_gram20_run32 : Option (Grid 12) := box30485_15_gram20_run32Rows.map Grid.ofRows
private theorem box30485_15_gram20_run32_eq : (box30485_15_gram20_run0.bind (run row30485Orientation.signs 32 0x43b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b9327431748073b3713240312043b953a8537432743174a354b371312043b93274317487547542b37174513240314043b97154b371314043b9a0b7b175b7627542b3717451534031407620712043b971547062b05260527542b3717451a04150413140712043b9b175216596b461a49574a2749274ba64a254)) = box30485_15_gram20_run32 := by decide +kernel

private def box30485_15_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram20_run32.bind (run row30485Orientation.signs 32 0x43b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b9327431748073b3713240312043b953a8537432743174a354b371312043b93274317487547542b37174513240314043b97154b371314043b9))).map Grid.toRows)
private def box30485_15_gram20_run64 : Option (Grid 12) := box30485_15_gram20_run64Rows.map Grid.ofRows
private theorem box30485_15_gram20_run64_eq : (box30485_15_gram20_run32.bind (run row30485Orientation.signs 32 0x43b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b9327431748073b3713240312043b953a8537432743174a354b371312043b93274317487547542b37174513240314043b97154b371314043b9)) = box30485_15_gram20_run64 := by decide +kernel

private def box30485_15_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram20_run64.bind (run row30485Orientation.signs 32 0x43b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b371))).map Grid.toRows)
private def box30485_15_gram20_run96 : Option (Grid 12) := box30485_15_gram20_run96Rows.map Grid.ofRows
private theorem box30485_15_gram20_run96_eq : (box30485_15_gram20_run64.bind (run row30485Orientation.signs 32 0x43b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b371)) = box30485_15_gram20_run96 := by decide +kernel

private def box30485_15_gram20_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram20_run96.bind (run row30485Orientation.signs 9 0x43b953a8537432743174a3548073b3713240))).map Grid.toRows)
private def box30485_15_gram20_run128 : Option (Grid 12) := box30485_15_gram20_run128Rows.map Grid.ofRows
private theorem box30485_15_gram20_run128_eq : (box30485_15_gram20_run96.bind (run row30485Orientation.signs 9 0x43b953a8537432743174a3548073b3713240)) = box30485_15_gram20_run128 := by decide +kernel

private theorem box30485_15_gram20_run : box30485_15_gram16_right.bind (run row30485Orientation.signs 137 0x43b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b9327431748073b3713240312043b953a8537432743174a354b371312043b93274317487547542b37174513240314043b97154b371314043b9a0b7b175b7627542b3717451534031407620712043b971547062b05260527542b3717451a04150413140712043b9b175216596b461a49574a2749274ba64a254a15471542154407275427042b371745175413140712092ba43b9b3a742b6b7a584a5a375b175b4652165a5647154615421544072706260527542745140515041) = box30485_15_gram20_run128 :=
  run_from_eq row30485Orientation.signs 32 105 0x43b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b9327431748073b3713240312043b953a8537432743174a354b371312043b93274317487547542b37174513240314043b97154b371314043b9a0b7b175b7627542b3717451534031407620712043b971547062b05260527542b3717451a04150413140712043b9b175216596b461a49574a2749274ba64a254a15471542154407275427042b371745175413140712092ba43b9b3a742b6b7a584a5a375b175b4652165a5647154615421544072706260527542745140515041 box30485_15_gram20_run0_eq (run_from_eq row30485Orientation.signs 32 73 0x43b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b9327431748073b3713240312043b953a8537432743174a354b371312043b93274317487547542b37174513240314043b97154b371314043b9a0b7b175b7627542b3717451534031407620712043b971547062b05260527542b3717451a04150413140712043b9b175216596b461a49574a2749274ba64a254 box30485_15_gram20_run32_eq (run_from_eq row30485Orientation.signs 32 41 0x43b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b9327431748073b3713240312043b953a8537432743174a354b371312043b93274317487547542b37174513240314043b97154b371314043b9 box30485_15_gram20_run64_eq (run_from_eq row30485Orientation.signs 32 9 0x43b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b371 box30485_15_gram20_run96_eq (box30485_15_gram20_run128_eq))))

private def box30485_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram20_run128 0 0 5 6 (86369259224733) false).map Grid.toRows)
private def box30485_15_gram20_left : Option (Grid 12) := box30485_15_gram20_leftRows.map Grid.ofRows
private theorem box30485_15_gram20_left_eq : splitChild? row30485Orientation.signs box30485_15_gram20_run128 0 0 5 6 (86369259224733) false = box30485_15_gram20_left := by decide +kernel

private def box30485_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram20_run128 0 0 5 6 (86369259224733) true).map Grid.toRows)
private def box30485_15_gram20_right : Option (Grid 12) := box30485_15_gram20_rightRows.map Grid.ofRows
private theorem box30485_15_gram20_right_eq : splitChild? row30485Orientation.signs box30485_15_gram20_run128 0 0 5 6 (86369259224733) true = box30485_15_gram20_right := by decide +kernel

private def box30485_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram20_left.bind (run row30485Orientation.signs 32 0x816586a465a481a461a4a584a184a174815484735473875374538743754253427430712043b953a8b3a7a3743274743043b9b3a74375ba64a3544072b762754253427042745140517620712043b953a842b684a5b465b26521653274a564a354706250626052b371))).map Grid.toRows)
private def box30485_15_gram21_run0 : Option (Grid 12) := box30485_15_gram21_run0Rows.map Grid.ofRows
private theorem box30485_15_gram21_run0_eq : (box30485_15_gram20_left.bind (run row30485Orientation.signs 32 0x816586a465a481a461a4a584a184a174815484735473875374538743754253427430712043b953a8b3a7a3743274743043b9b3a74375ba64a3544072b762754253427042745140517620712043b953a842b684a5b465b26521653274a564a354706250626052b371)) = box30485_15_gram21_run0 := by decide +kernel

private def box30485_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram21_run0.bind (run row30485Orientation.signs 20 0x816586a465a481a461a4a584a184a174815484735473875374538743754253427430712043b953a8))).map Grid.toRows)
private def box30485_15_gram21_run32 : Option (Grid 12) := box30485_15_gram21_run32Rows.map Grid.ofRows
private theorem box30485_15_gram21_run32_eq : (box30485_15_gram21_run0.bind (run row30485Orientation.signs 20 0x816586a465a481a461a4a584a184a174815484735473875374538743754253427430712043b953a8)) = box30485_15_gram21_run32 := by decide +kernel

private theorem box30485_15_gram21_run : box30485_15_gram20_left.bind (run row30485Orientation.signs 52 0x816586a465a481a461a4a584a184a174815484735473875374538743754253427430712043b953a8b3a7a3743274743043b9b3a74375ba64a3544072b762754253427042745140517620712043b953a842b684a5b465b26521653274a564a354706250626052b371) = box30485_15_gram21_run32 :=
  run_from_eq row30485Orientation.signs 32 20 0x816586a465a481a461a4a584a184a174815484735473875374538743754253427430712043b953a8b3a7a3743274743043b9b3a74375ba64a3544072b762754253427042745140517620712043b953a842b684a5b465b26521653274a564a354706250626052b371 box30485_15_gram21_run0_eq (box30485_15_gram21_run32_eq)

def box30485_15_gram21 : Tree 12 := .close 52 0x816586a465a481a461a4a584a184a174815484735473875374538743754253427430712043b953a8b3a7a3743274743043b9b3a74375ba64a3544072b762754253427042745140517620712043b953a842b684a5b465b26521653274a564a354706250626052b371
private theorem box30485_15_gram21_checked : box30485_15_gram21.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box30485_15_gram21_run (by decide +kernel)

private def box30485_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram20_right.bind (run row30485Orientation.signs 32 0xa86486548473547387538743754253427431312043b953a8b3a742b632743174a3547154534243717451324031407120312043b953a8b3a7b4974375b7943274ba64a3547154978387434072b762984287427542534270428432745175413240712092ba43b953a842b682b584a5b865b465b26521653274a964a5649654a3546154b37186a03120))).map Grid.toRows)
private def box30485_15_gram22_run0 : Option (Grid 12) := box30485_15_gram22_run0Rows.map Grid.ofRows
private theorem box30485_15_gram22_run0_eq : (box30485_15_gram20_right.bind (run row30485Orientation.signs 32 0xa86486548473547387538743754253427431312043b953a8b3a742b632743174a3547154534243717451324031407120312043b953a8b3a7b4974375b7943274ba64a3547154978387434072b762984287427542534270428432745175413240712092ba43b953a842b682b584a5b865b465b26521653274a964a5649654a3546154b37186a03120)) = box30485_15_gram22_run0 := by decide +kernel

private def box30485_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram22_run0.bind (run row30485Orientation.signs 32 0xa86486548473547387538743754253427431312043b953a8b3a742b632743174a3547154534243717451324031407120312043b953a8b3a7b4974375b7943274ba64a35471549783))).map Grid.toRows)
private def box30485_15_gram22_run32 : Option (Grid 12) := box30485_15_gram22_run32Rows.map Grid.ofRows
private theorem box30485_15_gram22_run32_eq : (box30485_15_gram22_run0.bind (run row30485Orientation.signs 32 0xa86486548473547387538743754253427431312043b953a8b3a742b632743174a3547154534243717451324031407120312043b953a8b3a7b4974375b7943274ba64a35471549783)) = box30485_15_gram22_run32 := by decide +kernel

private def box30485_15_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram22_run32.bind (run row30485Orientation.signs 4 0xa864865484735473))).map Grid.toRows)
private def box30485_15_gram22_run64 : Option (Grid 12) := box30485_15_gram22_run64Rows.map Grid.ofRows
private theorem box30485_15_gram22_run64_eq : (box30485_15_gram22_run32.bind (run row30485Orientation.signs 4 0xa864865484735473)) = box30485_15_gram22_run64 := by decide +kernel

private theorem box30485_15_gram22_run : box30485_15_gram20_right.bind (run row30485Orientation.signs 68 0xa86486548473547387538743754253427431312043b953a8b3a742b632743174a3547154534243717451324031407120312043b953a8b3a7b4974375b7943274ba64a3547154978387434072b762984287427542534270428432745175413240712092ba43b953a842b682b584a5b865b465b26521653274a964a5649654a3546154b37186a03120) = box30485_15_gram22_run64 :=
  run_from_eq row30485Orientation.signs 32 36 0xa86486548473547387538743754253427431312043b953a8b3a742b632743174a3547154534243717451324031407120312043b953a8b3a7b4974375b7943274ba64a3547154978387434072b762984287427542534270428432745175413240712092ba43b953a842b682b584a5b865b465b26521653274a964a5649654a3546154b37186a03120 box30485_15_gram22_run0_eq (run_from_eq row30485Orientation.signs 32 4 0xa86486548473547387538743754253427431312043b953a8b3a742b632743174a3547154534243717451324031407120312043b953a8b3a7b4974375b7943274ba64a35471549783 box30485_15_gram22_run32_eq (box30485_15_gram22_run64_eq))

def box30485_15_gram22 : Tree 12 := .close 68 0xa86486548473547387538743754253427431312043b953a8b3a742b632743174a3547154534243717451324031407120312043b953a8b3a7b4974375b7943274ba64a3547154978387434072b762984287427542534270428432745175413240712092ba43b953a842b682b584a5b865b465b26521653274a964a5649654a3546154b37186a03120
private theorem box30485_15_gram22_checked : box30485_15_gram22.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box30485_15_gram22_run (by decide +kernel)

def box30485_15_gram20 : Tree 12 := .split 137 0x43b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b953a8537432743174a3548073b3713240312043b953a887b5b865537432743174a354b37186a03240312043b9327431748073b3713240312043b953a8537432743174a354b371312043b93274317487547542b37174513240314043b97154b371314043b9a0b7b175b7627542b3717451534031407620712043b971547062b05260527542b3717451a04150413140712043b9b175216596b461a49574a2749274ba64a254a15471542154407275427042b371745175413140712092ba43b9b3a742b6b7a584a5a375b175b4652165a5647154615421544072706260527542745140515041 5 6 (86369259224733) box30485_15_gram21 box30485_15_gram22
private theorem box30485_15_gram20_checked : box30485_15_gram20.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box30485_15_gram20_run box30485_15_gram20_left_eq box30485_15_gram20_right_eq box30485_15_gram21_checked box30485_15_gram22_checked

def box30485_15_gram16 : Tree 12 := .split 13 0x7120b762706260525041ba644072b465b2654265216576546154 4 5 (54356664000116) box30485_15_gram17 box30485_15_gram20
private theorem box30485_15_gram16_checked : box30485_15_gram16.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box30485_15_gram16_run box30485_15_gram16_left_eq box30485_15_gram16_right_eq box30485_15_gram17_checked box30485_15_gram20_checked

def box30485_15_gram12 : Tree 12 := .split 3 0xb86021b6b052 5 6 (81586043256748) box30485_15_gram13 box30485_15_gram16
private theorem box30485_15_gram12_checked : box30485_15_gram12.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box30485_15_gram12_run box30485_15_gram12_left_eq box30485_15_gram12_right_eq box30485_15_gram13_checked box30485_15_gram16_checked

def box30485_15_gram6 : Tree 12 := .split 3 0xb26570655062 4 5 (46196566651278) box30485_15_gram7 box30485_15_gram12
theorem box30485_15_gram6_checked : box30485_15_gram6.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box30485_15_gram6_run box30485_15_gram6_left_eq box30485_15_gram6_right_eq box30485_15_gram7_checked box30485_15_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
