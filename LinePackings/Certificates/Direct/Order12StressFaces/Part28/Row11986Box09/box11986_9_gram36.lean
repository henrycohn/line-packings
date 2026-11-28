module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box09.Bounds

/-! # Gram checks for row 11986 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11986_9_gram36_run : box11986_9_gram16_right.bind (run row11986Orientation.signs 0 0x0) = box11986_9_gram16_right :=
  run_from_zero row11986Orientation.signs 0 box11986_9_gram16_right

private def box11986_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram16_right 0 0 0 10 (171002046963911) false).map Grid.toRows)
private def box11986_9_gram36_left : Option (Grid 12) := box11986_9_gram36_leftRows.map Grid.ofRows
private theorem box11986_9_gram36_left_eq : splitChild? row11986Orientation.signs box11986_9_gram16_right 0 0 0 10 (171002046963911) false = box11986_9_gram36_left := by decide +kernel

private def box11986_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram16_right 0 0 0 10 (171002046963911) true).map Grid.toRows)
private def box11986_9_gram36_right : Option (Grid 12) := box11986_9_gram36_rightRows.map Grid.ofRows
private theorem box11986_9_gram36_right_eq : splitChild? row11986Orientation.signs box11986_9_gram16_right 0 0 0 10 (171002046963911) true = box11986_9_gram36_right := by decide +kernel

private theorem box11986_9_gram37_run : box11986_9_gram36_left.bind (run row11986Orientation.signs 0 0x0) = box11986_9_gram36_left :=
  run_from_zero row11986Orientation.signs 0 box11986_9_gram36_left

private def box11986_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram36_left 0 0 0 5 (138957876023300) false).map Grid.toRows)
private def box11986_9_gram37_left : Option (Grid 12) := box11986_9_gram37_leftRows.map Grid.ofRows
private theorem box11986_9_gram37_left_eq : splitChild? row11986Orientation.signs box11986_9_gram36_left 0 0 0 5 (138957876023300) false = box11986_9_gram37_left := by decide +kernel

private def box11986_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram36_left 0 0 0 5 (138957876023300) true).map Grid.toRows)
private def box11986_9_gram37_right : Option (Grid 12) := box11986_9_gram37_rightRows.map Grid.ofRows
private theorem box11986_9_gram37_right_eq : splitChild? row11986Orientation.signs box11986_9_gram36_left 0 0 0 5 (138957876023300) true = box11986_9_gram37_right := by decide +kernel

private def box11986_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram37_left.bind (run row11986Orientation.signs 20 0x40a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a554a04031a150))).map Grid.toRows)
private def box11986_9_gram38_run0 : Option (Grid 12) := box11986_9_gram38_run0Rows.map Grid.ofRows
private theorem box11986_9_gram38_run0_eq : (box11986_9_gram37_left.bind (run row11986Orientation.signs 20 0x40a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a554a04031a150)) = box11986_9_gram38_run0 := by decide +kernel

private theorem box11986_9_gram38_run : box11986_9_gram37_left.bind (run row11986Orientation.signs 20 0x40a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a554a04031a150) = box11986_9_gram38_run0 :=
  box11986_9_gram38_run0_eq

private def box11986_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram38_run0 0 0 0 10 (152761949341946) false).map Grid.toRows)
private def box11986_9_gram38_left : Option (Grid 12) := box11986_9_gram38_leftRows.map Grid.ofRows
private theorem box11986_9_gram38_left_eq : splitChild? row11986Orientation.signs box11986_9_gram38_run0 0 0 0 10 (152761949341946) false = box11986_9_gram38_left := by decide +kernel

private def box11986_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram38_run0 0 0 0 10 (152761949341946) true).map Grid.toRows)
private def box11986_9_gram38_right : Option (Grid 12) := box11986_9_gram38_rightRows.map Grid.ofRows
private theorem box11986_9_gram38_right_eq : splitChild? row11986Orientation.signs box11986_9_gram38_run0 0 0 0 10 (152761949341946) true = box11986_9_gram38_right := by decide +kernel

private def box11986_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram38_left.bind (run row11986Orientation.signs 18 0x4031a130431040a5403154a0431040a5403154a0431040a5403154a0431040a554a0a310))).map Grid.toRows)
private def box11986_9_gram39_run0 : Option (Grid 12) := box11986_9_gram39_run0Rows.map Grid.ofRows
private theorem box11986_9_gram39_run0_eq : (box11986_9_gram38_left.bind (run row11986Orientation.signs 18 0x4031a130431040a5403154a0431040a5403154a0431040a5403154a0431040a554a0a310)) = box11986_9_gram39_run0 := by decide +kernel

private theorem box11986_9_gram39_run : box11986_9_gram38_left.bind (run row11986Orientation.signs 18 0x4031a130431040a5403154a0431040a5403154a0431040a5403154a0431040a554a0a310) = box11986_9_gram39_run0 :=
  box11986_9_gram39_run0_eq

private def box11986_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram39_run0 0 0 0 5 (121287025409118) false).map Grid.toRows)
private def box11986_9_gram39_left : Option (Grid 12) := box11986_9_gram39_leftRows.map Grid.ofRows
private theorem box11986_9_gram39_left_eq : splitChild? row11986Orientation.signs box11986_9_gram39_run0 0 0 0 5 (121287025409118) false = box11986_9_gram39_left := by decide +kernel

private def box11986_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram39_run0 0 0 0 5 (121287025409118) true).map Grid.toRows)
private def box11986_9_gram39_right : Option (Grid 12) := box11986_9_gram39_rightRows.map Grid.ofRows
private theorem box11986_9_gram39_right_eq : splitChild? row11986Orientation.signs box11986_9_gram39_run0 0 0 0 5 (121287025409118) true = box11986_9_gram39_right := by decide +kernel

private def box11986_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram39_left.bind (run row11986Orientation.signs 25 0x4031435054305410431040a554a351838153408184a081a051a0a380a8508130a310431040a5a15484538053435154a051a0))).map Grid.toRows)
private def box11986_9_gram40_run0 : Option (Grid 12) := box11986_9_gram40_run0Rows.map Grid.ofRows
private theorem box11986_9_gram40_run0_eq : (box11986_9_gram39_left.bind (run row11986Orientation.signs 25 0x4031435054305410431040a554a351838153408184a081a051a0a380a8508130a310431040a5a15484538053435154a051a0)) = box11986_9_gram40_run0 := by decide +kernel

private theorem box11986_9_gram40_run : box11986_9_gram39_left.bind (run row11986Orientation.signs 25 0x4031435054305410431040a554a351838153408184a081a051a0a380a8508130a310431040a5a15484538053435154a051a0) = box11986_9_gram40_run0 :=
  box11986_9_gram40_run0_eq

def box11986_9_gram40 : Tree 12 := .close 25 0x4031435054305410431040a554a351838153408184a081a051a0a380a8508130a310431040a5a15484538053435154a051a0
private theorem box11986_9_gram40_checked : box11986_9_gram40.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box11986_9_gram40_run (by decide +kernel)

private def box11986_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram39_right.bind (run row11986Orientation.signs 32 0x40a5917451747183745381539172907292719071407154a0431040a591745174718374538153917290729271407154a0431040a55174718374538153407154a0431040a5517471837453815354a0431040a551747453407154a0431074ba40a5407154a0b47074ba40a57453407154a0b470431074ba40a57453407154a0b4807410431084ba74ba40a574838453407154a0b480431074bab0a840a5a8757483a7538453403184a054a0b4804310b0a840a5a875a375a7538453403184a054a0a7808170431082a540a57053403154a051a021a0a2504310))).map Grid.toRows)
private def box11986_9_gram41_run0 : Option (Grid 12) := box11986_9_gram41_run0Rows.map Grid.ofRows
private theorem box11986_9_gram41_run0_eq : (box11986_9_gram39_right.bind (run row11986Orientation.signs 32 0x40a5917451747183745381539172907292719071407154a0431040a591745174718374538153917290729271407154a0431040a55174718374538153407154a0431040a5517471837453815354a0431040a551747453407154a0431074ba40a5407154a0b47074ba40a57453407154a0b470431074ba40a57453407154a0b4807410431084ba74ba40a574838453407154a0b480431074bab0a840a5a8757483a7538453403184a054a0b4804310b0a840a5a875a375a7538453403184a054a0a7808170431082a540a57053403154a051a021a0a2504310)) = box11986_9_gram41_run0 := by decide +kernel

private def box11986_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram41_run0.bind (run row11986Orientation.signs 32 0x40a5917451747183745381539172907292719071407154a0431040a591745174718374538153917290729271407154a0431040a55174718374538153407154a0431040a5517471837453815354a0431040a551747453407154a0431074ba40a5407154a0b47074ba40a57453407154a0b470431074ba40a57453407154a0b4807410431084ba74ba40a574838453407154a0b480431074ba))).map Grid.toRows)
private def box11986_9_gram41_run32 : Option (Grid 12) := box11986_9_gram41_run32Rows.map Grid.ofRows
private theorem box11986_9_gram41_run32_eq : (box11986_9_gram41_run0.bind (run row11986Orientation.signs 32 0x40a5917451747183745381539172907292719071407154a0431040a591745174718374538153917290729271407154a0431040a55174718374538153407154a0431040a5517471837453815354a0431040a551747453407154a0431074ba40a5407154a0b47074ba40a57453407154a0b470431074ba40a57453407154a0b4807410431084ba74ba40a574838453407154a0b480431074ba)) = box11986_9_gram41_run32 := by decide +kernel

private def box11986_9_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram41_run32.bind (run row11986Orientation.signs 32 0x40a5917451747183745381539172907292719071407154a0431040a591745174718374538153917290729271407154a0431040a55174718374538153407154a0431040a5517471837453815354a0431040a5517474534071))).map Grid.toRows)
private def box11986_9_gram41_run64 : Option (Grid 12) := box11986_9_gram41_run64Rows.map Grid.ofRows
private theorem box11986_9_gram41_run64_eq : (box11986_9_gram41_run32.bind (run row11986Orientation.signs 32 0x40a5917451747183745381539172907292719071407154a0431040a591745174718374538153917290729271407154a0431040a55174718374538153407154a0431040a5517471837453815354a0431040a5517474534071)) = box11986_9_gram41_run64 := by decide +kernel

private def box11986_9_gram41_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram41_run64.bind (run row11986Orientation.signs 12 0x40a5917451747183745381539172907292719071407154a0))).map Grid.toRows)
private def box11986_9_gram41_run96 : Option (Grid 12) := box11986_9_gram41_run96Rows.map Grid.ofRows
private theorem box11986_9_gram41_run96_eq : (box11986_9_gram41_run64.bind (run row11986Orientation.signs 12 0x40a5917451747183745381539172907292719071407154a0)) = box11986_9_gram41_run96 := by decide +kernel

private theorem box11986_9_gram41_run : box11986_9_gram39_right.bind (run row11986Orientation.signs 108 0x40a5917451747183745381539172907292719071407154a0431040a591745174718374538153917290729271407154a0431040a55174718374538153407154a0431040a5517471837453815354a0431040a551747453407154a0431074ba40a5407154a0b47074ba40a57453407154a0b470431074ba40a57453407154a0b4807410431084ba74ba40a574838453407154a0b480431074bab0a840a5a8757483a7538453403184a054a0b4804310b0a840a5a875a375a7538453403184a054a0a7808170431082a540a57053403154a051a021a0a2504310) = box11986_9_gram41_run96 :=
  run_from_eq row11986Orientation.signs 32 76 0x40a5917451747183745381539172907292719071407154a0431040a591745174718374538153917290729271407154a0431040a55174718374538153407154a0431040a5517471837453815354a0431040a551747453407154a0431074ba40a5407154a0b47074ba40a57453407154a0b470431074ba40a57453407154a0b4807410431084ba74ba40a574838453407154a0b480431074bab0a840a5a8757483a7538453403184a054a0b4804310b0a840a5a875a375a7538453403184a054a0a7808170431082a540a57053403154a051a021a0a2504310 box11986_9_gram41_run0_eq (run_from_eq row11986Orientation.signs 32 44 0x40a5917451747183745381539172907292719071407154a0431040a591745174718374538153917290729271407154a0431040a55174718374538153407154a0431040a5517471837453815354a0431040a551747453407154a0431074ba40a5407154a0b47074ba40a57453407154a0b470431074ba40a57453407154a0b4807410431084ba74ba40a574838453407154a0b480431074ba box11986_9_gram41_run32_eq (run_from_eq row11986Orientation.signs 32 12 0x40a5917451747183745381539172907292719071407154a0431040a591745174718374538153917290729271407154a0431040a55174718374538153407154a0431040a5517471837453815354a0431040a5517474534071 box11986_9_gram41_run64_eq (box11986_9_gram41_run96_eq)))

private def box11986_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram41_run96 0 0 0 10 (143641900530964) false).map Grid.toRows)
private def box11986_9_gram41_left : Option (Grid 12) := box11986_9_gram41_leftRows.map Grid.ofRows
private theorem box11986_9_gram41_left_eq : splitChild? row11986Orientation.signs box11986_9_gram41_run96 0 0 0 10 (143641900530964) false = box11986_9_gram41_left := by decide +kernel

private def box11986_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram41_run96 0 0 0 10 (143641900530964) true).map Grid.toRows)
private def box11986_9_gram41_right : Option (Grid 12) := box11986_9_gram41_rightRows.map Grid.ofRows
private theorem box11986_9_gram41_right_eq : splitChild? row11986Orientation.signs box11986_9_gram41_run96 0 0 0 10 (143641900530964) true = box11986_9_gram41_right := by decide +kernel

private def box11986_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram41_left.bind (run row11986Orientation.signs 32 0xa042407174ba42b7429792b6b29672857183a75374538153b962b271927121a0b970a140a3104310b29682a540a57285b1a491745174a154718381539071407154a082a042a051a0b970b470a250a140a130))).map Grid.toRows)
private def box11986_9_gram42_run0 : Option (Grid 12) := box11986_9_gram42_run0Rows.map Grid.ofRows
private theorem box11986_9_gram42_run0_eq : (box11986_9_gram41_left.bind (run row11986Orientation.signs 32 0xa042407174ba42b7429792b6b29672857183a75374538153b962b271927121a0b970a140a3104310b29682a540a57285b1a491745174a154718381539071407154a082a042a051a0b970b470a250a140a130)) = box11986_9_gram42_run0 := by decide +kernel

private def box11986_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram42_run0.bind (run row11986Orientation.signs 9 0xa042407174ba42b7429792b6b29672857183))).map Grid.toRows)
private def box11986_9_gram42_run32 : Option (Grid 12) := box11986_9_gram42_run32Rows.map Grid.ofRows
private theorem box11986_9_gram42_run32_eq : (box11986_9_gram42_run0.bind (run row11986Orientation.signs 9 0xa042407174ba42b7429792b6b29672857183)) = box11986_9_gram42_run32 := by decide +kernel

private theorem box11986_9_gram42_run : box11986_9_gram41_left.bind (run row11986Orientation.signs 41 0xa042407174ba42b7429792b6b29672857183a75374538153b962b271927121a0b970a140a3104310b29682a540a57285b1a491745174a154718381539071407154a082a042a051a0b970b470a250a140a130) = box11986_9_gram42_run32 :=
  run_from_eq row11986Orientation.signs 32 9 0xa042407174ba42b7429792b6b29672857183a75374538153b962b271927121a0b970a140a3104310b29682a540a57285b1a491745174a154718381539071407154a082a042a051a0b970b470a250a140a130 box11986_9_gram42_run0_eq (box11986_9_gram42_run32_eq)

def box11986_9_gram42 : Tree 12 := .close 41 0xa042407174ba42b7429792b6b29672857183a75374538153b962b271927121a0b970a140a3104310b29682a540a57285b1a491745174a154718381539071407154a082a042a051a0b970b470a250a140a130
private theorem box11986_9_gram42_checked : box11986_9_gram42.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box11986_9_gram42_run (by decide +kernel)

private def box11986_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram41_right.bind (run row11986Orientation.signs 32 0x21b7b296b1a4a174a154718374538153b962b2719271725154a051a021a0b970b470a140431074bab0a8b29640a5a875b1a491745174a1547183a753745381539172907292719071407154a051a021a0b970b470a250a150a3104310))).map Grid.toRows)
private def box11986_9_gram43_run0 : Option (Grid 12) := box11986_9_gram43_run0Rows.map Grid.ofRows
private theorem box11986_9_gram43_run0_eq : (box11986_9_gram41_right.bind (run row11986Orientation.signs 32 0x21b7b296b1a4a174a154718374538153b962b2719271725154a051a021a0b970b470a140431074bab0a8b29640a5a875b1a491745174a1547183a753745381539172907292719071407154a051a021a0b970b470a250a150a3104310)) = box11986_9_gram43_run0 := by decide +kernel

private def box11986_9_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram43_run0.bind (run row11986Orientation.signs 14 0x21b7b296b1a4a174a154718374538153b962b2719271725154a051a0))).map Grid.toRows)
private def box11986_9_gram43_run32 : Option (Grid 12) := box11986_9_gram43_run32Rows.map Grid.ofRows
private theorem box11986_9_gram43_run32_eq : (box11986_9_gram43_run0.bind (run row11986Orientation.signs 14 0x21b7b296b1a4a174a154718374538153b962b2719271725154a051a0)) = box11986_9_gram43_run32 := by decide +kernel

private theorem box11986_9_gram43_run : box11986_9_gram41_right.bind (run row11986Orientation.signs 46 0x21b7b296b1a4a174a154718374538153b962b2719271725154a051a021a0b970b470a140431074bab0a8b29640a5a875b1a491745174a1547183a753745381539172907292719071407154a051a021a0b970b470a250a150a3104310) = box11986_9_gram43_run32 :=
  run_from_eq row11986Orientation.signs 32 14 0x21b7b296b1a4a174a154718374538153b962b2719271725154a051a021a0b970b470a140431074bab0a8b29640a5a875b1a491745174a1547183a753745381539172907292719071407154a051a021a0b970b470a250a150a3104310 box11986_9_gram43_run0_eq (box11986_9_gram43_run32_eq)

def box11986_9_gram43 : Tree 12 := .close 46 0x21b7b296b1a4a174a154718374538153b962b2719271725154a051a021a0b970b470a140431074bab0a8b29640a5a875b1a491745174a1547183a753745381539172907292719071407154a051a021a0b970b470a250a150a3104310
private theorem box11986_9_gram43_checked : box11986_9_gram43.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box11986_9_gram43_run (by decide +kernel)

def box11986_9_gram41 : Tree 12 := .split 108 0x40a5917451747183745381539172907292719071407154a0431040a591745174718374538153917290729271407154a0431040a55174718374538153407154a0431040a5517471837453815354a0431040a551747453407154a0431074ba40a5407154a0b47074ba40a57453407154a0b470431074ba40a57453407154a0b4807410431084ba74ba40a574838453407154a0b480431074bab0a840a5a8757483a7538453403184a054a0b4804310b0a840a5a875a375a7538453403184a054a0a7808170431082a540a57053403154a051a021a0a2504310 0 10 (143641900530964) box11986_9_gram42 box11986_9_gram43
private theorem box11986_9_gram41_checked : box11986_9_gram41.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram39_right = true :=
  Tree.checkToFrom_split_eq box11986_9_gram41_run box11986_9_gram41_left_eq box11986_9_gram41_right_eq box11986_9_gram42_checked box11986_9_gram43_checked

def box11986_9_gram39 : Tree 12 := .split 18 0x4031a130431040a5403154a0431040a5403154a0431040a5403154a0431040a554a0a310 0 5 (121287025409118) box11986_9_gram40 box11986_9_gram41
private theorem box11986_9_gram39_checked : box11986_9_gram39.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box11986_9_gram39_run box11986_9_gram39_left_eq box11986_9_gram39_right_eq box11986_9_gram40_checked box11986_9_gram41_checked

private def box11986_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram38_right.bind (run row11986Orientation.signs 32 0x50bab574b074547374537043b57140717041b470b17071405140b130431074bab3a8b5a740a5b1a450a45174b0745473a753745340717041b470a310431074ba40a5a15454a3a7534071704151a0a310431074ba40a5a15454a3a783407151a0a310431074ba40a5a15451a0b480a15454a3a783403151a0a310431040a5a15454a384537453403151a0a310431040a5a15454a340317410431040a554a37483845340314310b0a840a5403154a051a0a3104310))).map Grid.toRows)
private def box11986_9_gram44_run0 : Option (Grid 12) := box11986_9_gram44_run0Rows.map Grid.ofRows
private theorem box11986_9_gram44_run0_eq : (box11986_9_gram38_right.bind (run row11986Orientation.signs 32 0x50bab574b074547374537043b57140717041b470b17071405140b130431074bab3a8b5a740a5b1a450a45174b0745473a753745340717041b470a310431074ba40a5a15454a3a7534071704151a0a310431074ba40a5a15454a3a783407151a0a310431074ba40a5a15451a0b480a15454a3a783403151a0a310431040a5a15454a384537453403151a0a310431040a5a15454a340317410431040a554a37483845340314310b0a840a5403154a051a0a3104310)) = box11986_9_gram44_run0 := by decide +kernel

private def box11986_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram44_run0.bind (run row11986Orientation.signs 32 0x50bab574b074547374537043b57140717041b470b17071405140b130431074bab3a8b5a740a5b1a450a45174b0745473a753745340717041b470a310431074ba40a5a15454a3a7534071704151a0a310431074ba40a5a15454a3a783407151a0a310431074ba40a5a15451a0b480a15454a3a783))).map Grid.toRows)
private def box11986_9_gram44_run32 : Option (Grid 12) := box11986_9_gram44_run32Rows.map Grid.ofRows
private theorem box11986_9_gram44_run32_eq : (box11986_9_gram44_run0.bind (run row11986Orientation.signs 32 0x50bab574b074547374537043b57140717041b470b17071405140b130431074bab3a8b5a740a5b1a450a45174b0745473a753745340717041b470a310431074ba40a5a15454a3a7534071704151a0a310431074ba40a5a15454a3a783407151a0a310431074ba40a5a15451a0b480a15454a3a783)) = box11986_9_gram44_run32 := by decide +kernel

private def box11986_9_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram44_run32.bind (run row11986Orientation.signs 26 0x50bab574b074547374537043b57140717041b470b17071405140b130431074bab3a8b5a740a5b1a450a45174b0745473a7537453))).map Grid.toRows)
private def box11986_9_gram44_run64 : Option (Grid 12) := box11986_9_gram44_run64Rows.map Grid.ofRows
private theorem box11986_9_gram44_run64_eq : (box11986_9_gram44_run32.bind (run row11986Orientation.signs 26 0x50bab574b074547374537043b57140717041b470b17071405140b130431074bab3a8b5a740a5b1a450a45174b0745473a7537453)) = box11986_9_gram44_run64 := by decide +kernel

private theorem box11986_9_gram44_run : box11986_9_gram38_right.bind (run row11986Orientation.signs 90 0x50bab574b074547374537043b57140717041b470b17071405140b130431074bab3a8b5a740a5b1a450a45174b0745473a753745340717041b470a310431074ba40a5a15454a3a7534071704151a0a310431074ba40a5a15454a3a783407151a0a310431074ba40a5a15451a0b480a15454a3a783403151a0a310431040a5a15454a384537453403151a0a310431040a5a15454a340317410431040a554a37483845340314310b0a840a5403154a051a0a3104310) = box11986_9_gram44_run64 :=
  run_from_eq row11986Orientation.signs 32 58 0x50bab574b074547374537043b57140717041b470b17071405140b130431074bab3a8b5a740a5b1a450a45174b0745473a753745340717041b470a310431074ba40a5a15454a3a7534071704151a0a310431074ba40a5a15454a3a783407151a0a310431074ba40a5a15451a0b480a15454a3a783403151a0a310431040a5a15454a384537453403151a0a310431040a5a15454a340317410431040a554a37483845340314310b0a840a5403154a051a0a3104310 box11986_9_gram44_run0_eq (run_from_eq row11986Orientation.signs 32 26 0x50bab574b074547374537043b57140717041b470b17071405140b130431074bab3a8b5a740a5b1a450a45174b0745473a753745340717041b470a310431074ba40a5a15454a3a7534071704151a0a310431074ba40a5a15454a3a783407151a0a310431074ba40a5a15451a0b480a15454a3a783 box11986_9_gram44_run32_eq (box11986_9_gram44_run64_eq))

def box11986_9_gram44 : Tree 12 := .close 90 0x50bab574b074547374537043b57140717041b470b17071405140b130431074bab3a8b5a740a5b1a450a45174b0745473a753745340717041b470a310431074ba40a5a15454a3a7534071704151a0a310431074ba40a5a15454a3a783407151a0a310431074ba40a5a15451a0b480a15454a3a783403151a0a310431040a5a15454a384537453403151a0a310431040a5a15454a340317410431040a554a37483845340314310b0a840a5403154a051a0a3104310
private theorem box11986_9_gram44_checked : box11986_9_gram44.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box11986_9_gram44_run (by decide +kernel)

def box11986_9_gram38 : Tree 12 := .split 20 0x40a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a554a04031a150 0 10 (152761949341946) box11986_9_gram39 box11986_9_gram44
private theorem box11986_9_gram38_checked : box11986_9_gram38.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box11986_9_gram38_run box11986_9_gram38_left_eq box11986_9_gram38_right_eq box11986_9_gram39_checked box11986_9_gram44_checked

private def box11986_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram37_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_9_gram45_run0 : Option (Grid 12) := box11986_9_gram45_run0Rows.map Grid.ofRows
private theorem box11986_9_gram45_run0_eq : (box11986_9_gram37_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_9_gram45_run0 := by decide +kernel

private theorem box11986_9_gram45_run : box11986_9_gram37_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_9_gram45_run0 :=
  box11986_9_gram45_run0_eq

def box11986_9_gram45 : Tree 12 := .close 1 0x5130
private theorem box11986_9_gram45_checked : box11986_9_gram45.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box11986_9_gram45_run (by decide +kernel)

def box11986_9_gram37 : Tree 12 := .split 0 0x0 0 5 (138957876023300) box11986_9_gram38 box11986_9_gram45
private theorem box11986_9_gram37_checked : box11986_9_gram37.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box11986_9_gram37_run box11986_9_gram37_left_eq box11986_9_gram37_right_eq box11986_9_gram38_checked box11986_9_gram45_checked

private def box11986_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram36_right.bind (run row11986Orientation.signs 5 0x403143104031b0a840a5))).map Grid.toRows)
private def box11986_9_gram46_run0 : Option (Grid 12) := box11986_9_gram46_run0Rows.map Grid.ofRows
private theorem box11986_9_gram46_run0_eq : (box11986_9_gram36_right.bind (run row11986Orientation.signs 5 0x403143104031b0a840a5)) = box11986_9_gram46_run0 := by decide +kernel

private theorem box11986_9_gram46_run : box11986_9_gram36_right.bind (run row11986Orientation.signs 5 0x403143104031b0a840a5) = box11986_9_gram46_run0 :=
  box11986_9_gram46_run0_eq

private def box11986_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram46_run0 0 0 0 5 (138957876023300) false).map Grid.toRows)
private def box11986_9_gram46_left : Option (Grid 12) := box11986_9_gram46_leftRows.map Grid.ofRows
private theorem box11986_9_gram46_left_eq : splitChild? row11986Orientation.signs box11986_9_gram46_run0 0 0 0 5 (138957876023300) false = box11986_9_gram46_left := by decide +kernel

private def box11986_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram46_run0 0 0 0 5 (138957876023300) true).map Grid.toRows)
private def box11986_9_gram46_right : Option (Grid 12) := box11986_9_gram46_rightRows.map Grid.ofRows
private theorem box11986_9_gram46_right_eq : splitChild? row11986Orientation.signs box11986_9_gram46_run0 0 0 0 5 (138957876023300) true = box11986_9_gram46_right := by decide +kernel

private def box11986_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram46_left.bind (run row11986Orientation.signs 32 0x84ba40a54031b480431054ba40a54031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba84534031b4804310845340314310403143104031431040a54031a1504310))).map Grid.toRows)
private def box11986_9_gram47_run0 : Option (Grid 12) := box11986_9_gram47_run0Rows.map Grid.ofRows
private theorem box11986_9_gram47_run0_eq : (box11986_9_gram46_left.bind (run row11986Orientation.signs 32 0x84ba40a54031b480431054ba40a54031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba84534031b4804310845340314310403143104031431040a54031a1504310)) = box11986_9_gram47_run0 := by decide +kernel

private def box11986_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram47_run0.bind (run row11986Orientation.signs 26 0x84ba40a54031b480431054ba40a54031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a5))).map Grid.toRows)
private def box11986_9_gram47_run32 : Option (Grid 12) := box11986_9_gram47_run32Rows.map Grid.ofRows
private theorem box11986_9_gram47_run32_eq : (box11986_9_gram47_run0.bind (run row11986Orientation.signs 26 0x84ba40a54031b480431054ba40a54031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a5)) = box11986_9_gram47_run32 := by decide +kernel

private theorem box11986_9_gram47_run : box11986_9_gram46_left.bind (run row11986Orientation.signs 58 0x84ba40a54031b480431054ba40a54031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba84534031b4804310845340314310403143104031431040a54031a1504310) = box11986_9_gram47_run32 :=
  run_from_eq row11986Orientation.signs 32 26 0x84ba40a54031b480431054ba40a54031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba84534031b4804310845340314310403143104031431040a54031a1504310 box11986_9_gram47_run0_eq (box11986_9_gram47_run32_eq)

private def box11986_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram47_run32 0 0 0 10 (189242144585876) false).map Grid.toRows)
private def box11986_9_gram47_left : Option (Grid 12) := box11986_9_gram47_leftRows.map Grid.ofRows
private theorem box11986_9_gram47_left_eq : splitChild? row11986Orientation.signs box11986_9_gram47_run32 0 0 0 10 (189242144585876) false = box11986_9_gram47_left := by decide +kernel

private def box11986_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram47_run32 0 0 0 10 (189242144585876) true).map Grid.toRows)
private def box11986_9_gram47_right : Option (Grid 12) := box11986_9_gram47_rightRows.map Grid.ofRows
private theorem box11986_9_gram47_right_eq : splitChild? row11986Orientation.signs box11986_9_gram47_run32 0 0 0 10 (189242144585876) true = box11986_9_gram47_right := by decide +kernel

private def box11986_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram47_left.bind (run row11986Orientation.signs 32 0x50bab0747453b57170414031b52174b021a0b480a250a1405140b120431074bab0a840a5b1a450a4b084a15454a3a7837183518370838453815381438043403121a0b480a1405140a310431084ba40a5a15454a38453403151a0b480a3104310b0a840a5a15454a374838453403151a0a3104310))).map Grid.toRows)
private def box11986_9_gram48_run0 : Option (Grid 12) := box11986_9_gram48_run0Rows.map Grid.ofRows
private theorem box11986_9_gram48_run0_eq : (box11986_9_gram47_left.bind (run row11986Orientation.signs 32 0x50bab0747453b57170414031b52174b021a0b480a250a1405140b120431074bab0a840a5b1a450a4b084a15454a3a7837183518370838453815381438043403121a0b480a1405140a310431084ba40a5a15454a38453403151a0b480a3104310b0a840a5a15454a374838453403151a0a3104310)) = box11986_9_gram48_run0 := by decide +kernel

private def box11986_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram48_run0.bind (run row11986Orientation.signs 26 0x50bab0747453b57170414031b52174b021a0b480a250a1405140b120431074bab0a840a5b1a450a4b084a15454a3a78371835183))).map Grid.toRows)
private def box11986_9_gram48_run32 : Option (Grid 12) := box11986_9_gram48_run32Rows.map Grid.ofRows
private theorem box11986_9_gram48_run32_eq : (box11986_9_gram48_run0.bind (run row11986Orientation.signs 26 0x50bab0747453b57170414031b52174b021a0b480a250a1405140b120431074bab0a840a5b1a450a4b084a15454a3a78371835183)) = box11986_9_gram48_run32 := by decide +kernel

private theorem box11986_9_gram48_run : box11986_9_gram47_left.bind (run row11986Orientation.signs 58 0x50bab0747453b57170414031b52174b021a0b480a250a1405140b120431074bab0a840a5b1a450a4b084a15454a3a7837183518370838453815381438043403121a0b480a1405140a310431084ba40a5a15454a38453403151a0b480a3104310b0a840a5a15454a374838453403151a0a3104310) = box11986_9_gram48_run32 :=
  run_from_eq row11986Orientation.signs 32 26 0x50bab0747453b57170414031b52174b021a0b480a250a1405140b120431074bab0a840a5b1a450a4b084a15454a3a7837183518370838453815381438043403121a0b480a1405140a310431084ba40a5a15454a38453403151a0b480a3104310b0a840a5a15454a374838453403151a0a3104310 box11986_9_gram48_run0_eq (box11986_9_gram48_run32_eq)

def box11986_9_gram48 : Tree 12 := .close 58 0x50bab0747453b57170414031b52174b021a0b480a250a1405140b120431074bab0a840a5b1a450a4b084a15454a3a7837183518370838453815381438043403121a0b480a1405140a310431084ba40a5a15454a38453403151a0b480a3104310b0a840a5a15454a374838453403151a0a3104310
private theorem box11986_9_gram48_checked : box11986_9_gram48.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box11986_9_gram48_run (by decide +kernel)

private def box11986_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram47_right.bind (run row11986Orientation.signs 14 0x304140a550a454a34031a310431040a554a354834031a150a3104310))).map Grid.toRows)
private def box11986_9_gram49_run0 : Option (Grid 12) := box11986_9_gram49_run0Rows.map Grid.ofRows
private theorem box11986_9_gram49_run0_eq : (box11986_9_gram47_right.bind (run row11986Orientation.signs 14 0x304140a550a454a34031a310431040a554a354834031a150a3104310)) = box11986_9_gram49_run0 := by decide +kernel

private theorem box11986_9_gram49_run : box11986_9_gram47_right.bind (run row11986Orientation.signs 14 0x304140a550a454a34031a310431040a554a354834031a150a3104310) = box11986_9_gram49_run0 :=
  box11986_9_gram49_run0_eq

def box11986_9_gram49 : Tree 12 := .close 14 0x304140a550a454a34031a310431040a554a354834031a150a3104310
private theorem box11986_9_gram49_checked : box11986_9_gram49.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box11986_9_gram49_run (by decide +kernel)

def box11986_9_gram47 : Tree 12 := .split 58 0x84ba40a54031b480431054ba40a54031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba84534031b4804310845340314310403143104031431040a54031a1504310 0 10 (189242144585876) box11986_9_gram48 box11986_9_gram49
private theorem box11986_9_gram47_checked : box11986_9_gram47.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box11986_9_gram47_run box11986_9_gram47_left_eq box11986_9_gram47_right_eq box11986_9_gram48_checked box11986_9_gram49_checked

private def box11986_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram46_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_9_gram50_run0 : Option (Grid 12) := box11986_9_gram50_run0Rows.map Grid.ofRows
private theorem box11986_9_gram50_run0_eq : (box11986_9_gram46_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_9_gram50_run0 := by decide +kernel

private theorem box11986_9_gram50_run : box11986_9_gram46_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_9_gram50_run0 :=
  box11986_9_gram50_run0_eq

def box11986_9_gram50 : Tree 12 := .close 1 0x5130
private theorem box11986_9_gram50_checked : box11986_9_gram50.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box11986_9_gram50_run (by decide +kernel)

def box11986_9_gram46 : Tree 12 := .split 5 0x403143104031b0a840a5 0 5 (138957876023300) box11986_9_gram47 box11986_9_gram50
private theorem box11986_9_gram46_checked : box11986_9_gram46.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box11986_9_gram46_run box11986_9_gram46_left_eq box11986_9_gram46_right_eq box11986_9_gram47_checked box11986_9_gram50_checked

def box11986_9_gram36 : Tree 12 := .split 0 0x0 0 10 (171002046963911) box11986_9_gram37 box11986_9_gram46
theorem box11986_9_gram36_checked : box11986_9_gram36.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box11986_9_gram36_run box11986_9_gram36_left_eq box11986_9_gram36_right_eq box11986_9_gram37_checked box11986_9_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
