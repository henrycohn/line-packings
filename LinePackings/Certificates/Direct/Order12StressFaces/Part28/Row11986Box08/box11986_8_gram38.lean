module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box08.Bounds

/-! # Gram checks for row 11986 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11986_8_gram38_run : box11986_8_gram18_right.bind (run row11986Orientation.signs 0 0x0) = box11986_8_gram18_right :=
  run_from_zero row11986Orientation.signs 0 box11986_8_gram18_right

private def box11986_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram18_right 0 0 0 10 (170445152931747) false).map Grid.toRows)
private def box11986_8_gram38_left : Option (Grid 12) := box11986_8_gram38_leftRows.map Grid.ofRows
private theorem box11986_8_gram38_left_eq : splitChild? row11986Orientation.signs box11986_8_gram18_right 0 0 0 10 (170445152931747) false = box11986_8_gram38_left := by decide +kernel

private def box11986_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram18_right 0 0 0 10 (170445152931747) true).map Grid.toRows)
private def box11986_8_gram38_right : Option (Grid 12) := box11986_8_gram38_rightRows.map Grid.ofRows
private theorem box11986_8_gram38_right_eq : splitChild? row11986Orientation.signs box11986_8_gram18_right 0 0 0 10 (170445152931747) true = box11986_8_gram38_right := by decide +kernel

private theorem box11986_8_gram39_run : box11986_8_gram38_left.bind (run row11986Orientation.signs 0 0x0) = box11986_8_gram38_left :=
  run_from_zero row11986Orientation.signs 0 box11986_8_gram38_left

private def box11986_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram38_left 0 0 0 5 (139948943295066) false).map Grid.toRows)
private def box11986_8_gram39_left : Option (Grid 12) := box11986_8_gram39_leftRows.map Grid.ofRows
private theorem box11986_8_gram39_left_eq : splitChild? row11986Orientation.signs box11986_8_gram38_left 0 0 0 5 (139948943295066) false = box11986_8_gram39_left := by decide +kernel

private def box11986_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram38_left 0 0 0 5 (139948943295066) true).map Grid.toRows)
private def box11986_8_gram39_right : Option (Grid 12) := box11986_8_gram39_rightRows.map Grid.ofRows
private theorem box11986_8_gram39_right_eq : splitChild? row11986Orientation.signs box11986_8_gram38_left 0 0 0 5 (139948943295066) true = box11986_8_gram39_right := by decide +kernel

private def box11986_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram39_left.bind (run row11986Orientation.signs 17 0x40a5403154a0431040a5403154a0431040a5403154a043104031431040a554a04031))).map Grid.toRows)
private def box11986_8_gram40_run0 : Option (Grid 12) := box11986_8_gram40_run0Rows.map Grid.ofRows
private theorem box11986_8_gram40_run0_eq : (box11986_8_gram39_left.bind (run row11986Orientation.signs 17 0x40a5403154a0431040a5403154a0431040a5403154a043104031431040a554a04031)) = box11986_8_gram40_run0 := by decide +kernel

private theorem box11986_8_gram40_run : box11986_8_gram39_left.bind (run row11986Orientation.signs 17 0x40a5403154a0431040a5403154a0431040a5403154a043104031431040a554a04031) = box11986_8_gram40_run0 :=
  box11986_8_gram40_run0_eq

private def box11986_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram40_run0 0 0 0 10 (152111326247166) false).map Grid.toRows)
private def box11986_8_gram40_left : Option (Grid 12) := box11986_8_gram40_leftRows.map Grid.ofRows
private theorem box11986_8_gram40_left_eq : splitChild? row11986Orientation.signs box11986_8_gram40_run0 0 0 0 10 (152111326247166) false = box11986_8_gram40_left := by decide +kernel

private def box11986_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram40_run0 0 0 0 10 (152111326247166) true).map Grid.toRows)
private def box11986_8_gram40_right : Option (Grid 12) := box11986_8_gram40_rightRows.map Grid.ofRows
private theorem box11986_8_gram40_right_eq : splitChild? row11986Orientation.signs box11986_8_gram40_run0 0 0 0 10 (152111326247166) true = box11986_8_gram40_right := by decide +kernel

private def box11986_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram40_left.bind (run row11986Orientation.signs 18 0x40a5403154a0431040314310b0a890a840a5a875a753403154a0431040a5a78354a0a310))).map Grid.toRows)
private def box11986_8_gram41_run0 : Option (Grid 12) := box11986_8_gram41_run0Rows.map Grid.ofRows
private theorem box11986_8_gram41_run0_eq : (box11986_8_gram40_left.bind (run row11986Orientation.signs 18 0x40a5403154a0431040314310b0a890a840a5a875a753403154a0431040a5a78354a0a310)) = box11986_8_gram41_run0 := by decide +kernel

private theorem box11986_8_gram41_run : box11986_8_gram40_left.bind (run row11986Orientation.signs 18 0x40a5403154a0431040314310b0a890a840a5a875a753403154a0431040a5a78354a0a310) = box11986_8_gram41_run0 :=
  box11986_8_gram41_run0_eq

private def box11986_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram41_run0 0 0 0 5 (121874990520226) false).map Grid.toRows)
private def box11986_8_gram41_left : Option (Grid 12) := box11986_8_gram41_leftRows.map Grid.ofRows
private theorem box11986_8_gram41_left_eq : splitChild? row11986Orientation.signs box11986_8_gram41_run0 0 0 0 5 (121874990520226) false = box11986_8_gram41_left := by decide +kernel

private def box11986_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram41_run0 0 0 0 5 (121874990520226) true).map Grid.toRows)
private def box11986_8_gram41_right : Option (Grid 12) := box11986_8_gram41_rightRows.map Grid.ofRows
private theorem box11986_8_gram41_right_eq : splitChild? row11986Orientation.signs box11986_8_gram41_run0 0 0 0 5 (121874990520226) true = box11986_8_gram41_right := by decide +kernel

private def box11986_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram41_left.bind (run row11986Orientation.signs 22 0x4031435054305410431040a551838153408184a054a081a051a0813040a5a15454a384538053435154a051a0))).map Grid.toRows)
private def box11986_8_gram42_run0 : Option (Grid 12) := box11986_8_gram42_run0Rows.map Grid.ofRows
private theorem box11986_8_gram42_run0_eq : (box11986_8_gram41_left.bind (run row11986Orientation.signs 22 0x4031435054305410431040a551838153408184a054a081a051a0813040a5a15454a384538053435154a051a0)) = box11986_8_gram42_run0 := by decide +kernel

private theorem box11986_8_gram42_run : box11986_8_gram41_left.bind (run row11986Orientation.signs 22 0x4031435054305410431040a551838153408184a054a081a051a0813040a5a15454a384538053435154a051a0) = box11986_8_gram42_run0 :=
  box11986_8_gram42_run0_eq

def box11986_8_gram42 : Tree 12 := .close 22 0x4031435054305410431040a551838153408184a054a081a051a0813040a5a15454a384538053435154a051a0
private theorem box11986_8_gram42_checked : box11986_8_gram42.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box11986_8_gram42_run (by decide +kernel)

private def box11986_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram41_right.bind (run row11986Orientation.signs 32 0xb0a8b29640a5a875b1a4a1547183a753815392719071407154a0b970b470a150a3405140431040a5917451747183745381539071407154a0517471838153917290729271407191745174718374538153431040a551747453407154a0431074ba40a5407154a0b47074ba74534071b4807410431074ba40a574838453407154a0b480431074ba40a5407154a0b48074ba748384534031b480431040a58453403184a054a08170431082a540a57053403154a051a021a0a2504310))).map Grid.toRows)
private def box11986_8_gram43_run0 : Option (Grid 12) := box11986_8_gram43_run0Rows.map Grid.ofRows
private theorem box11986_8_gram43_run0_eq : (box11986_8_gram41_right.bind (run row11986Orientation.signs 32 0xb0a8b29640a5a875b1a4a1547183a753815392719071407154a0b970b470a150a3405140431040a5917451747183745381539071407154a0517471838153917290729271407191745174718374538153431040a551747453407154a0431074ba40a5407154a0b47074ba74534071b4807410431074ba40a574838453407154a0b480431074ba40a5407154a0b48074ba748384534031b480431040a58453403184a054a08170431082a540a57053403154a051a021a0a2504310)) = box11986_8_gram43_run0 := by decide +kernel

private def box11986_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram43_run0.bind (run row11986Orientation.signs 32 0xb0a8b29640a5a875b1a4a1547183a753815392719071407154a0b970b470a150a3405140431040a5917451747183745381539071407154a0517471838153917290729271407191745174718374538153431040a551747453407154a0431074ba40a5407154a0b47074ba74534071b4807410431074ba40a57483))).map Grid.toRows)
private def box11986_8_gram43_run32 : Option (Grid 12) := box11986_8_gram43_run32Rows.map Grid.ofRows
private theorem box11986_8_gram43_run32_eq : (box11986_8_gram43_run0.bind (run row11986Orientation.signs 32 0xb0a8b29640a5a875b1a4a1547183a753815392719071407154a0b970b470a150a3405140431040a5917451747183745381539071407154a0517471838153917290729271407191745174718374538153431040a551747453407154a0431074ba40a5407154a0b47074ba74534071b4807410431074ba40a57483)) = box11986_8_gram43_run32 := by decide +kernel

private def box11986_8_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram43_run32.bind (run row11986Orientation.signs 29 0xb0a8b29640a5a875b1a4a1547183a753815392719071407154a0b970b470a150a3405140431040a5917451747183745381539071407154a05174))).map Grid.toRows)
private def box11986_8_gram43_run64 : Option (Grid 12) := box11986_8_gram43_run64Rows.map Grid.ofRows
private theorem box11986_8_gram43_run64_eq : (box11986_8_gram43_run32.bind (run row11986Orientation.signs 29 0xb0a8b29640a5a875b1a4a1547183a753815392719071407154a0b970b470a150a3405140431040a5917451747183745381539071407154a05174)) = box11986_8_gram43_run64 := by decide +kernel

private theorem box11986_8_gram43_run : box11986_8_gram41_right.bind (run row11986Orientation.signs 93 0xb0a8b29640a5a875b1a4a1547183a753815392719071407154a0b970b470a150a3405140431040a5917451747183745381539071407154a0517471838153917290729271407191745174718374538153431040a551747453407154a0431074ba40a5407154a0b47074ba74534071b4807410431074ba40a574838453407154a0b480431074ba40a5407154a0b48074ba748384534031b480431040a58453403184a054a08170431082a540a57053403154a051a021a0a2504310) = box11986_8_gram43_run64 :=
  run_from_eq row11986Orientation.signs 32 61 0xb0a8b29640a5a875b1a4a1547183a753815392719071407154a0b970b470a150a3405140431040a5917451747183745381539071407154a0517471838153917290729271407191745174718374538153431040a551747453407154a0431074ba40a5407154a0b47074ba74534071b4807410431074ba40a574838453407154a0b480431074ba40a5407154a0b48074ba748384534031b480431040a58453403184a054a08170431082a540a57053403154a051a021a0a2504310 box11986_8_gram43_run0_eq (run_from_eq row11986Orientation.signs 32 29 0xb0a8b29640a5a875b1a4a1547183a753815392719071407154a0b970b470a150a3405140431040a5917451747183745381539071407154a0517471838153917290729271407191745174718374538153431040a551747453407154a0431074ba40a5407154a0b47074ba74534071b4807410431074ba40a57483 box11986_8_gram43_run32_eq (box11986_8_gram43_run64_eq))

private def box11986_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram43_run64 0 0 0 10 (142944412904876) false).map Grid.toRows)
private def box11986_8_gram43_left : Option (Grid 12) := box11986_8_gram43_leftRows.map Grid.ofRows
private theorem box11986_8_gram43_left_eq : splitChild? row11986Orientation.signs box11986_8_gram43_run64 0 0 0 10 (142944412904876) false = box11986_8_gram43_left := by decide +kernel

private def box11986_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram43_run64 0 0 0 10 (142944412904876) true).map Grid.toRows)
private def box11986_8_gram43_right : Option (Grid 12) := box11986_8_gram43_rightRows.map Grid.ofRows
private theorem box11986_8_gram43_right_eq : splitChild? row11986Orientation.signs box11986_8_gram43_run64 0 0 0 10 (142944412904876) true = box11986_8_gram43_right := by decide +kernel

private def box11986_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram43_left.bind (run row11986Orientation.signs 13 0x42b74297b2967453b962b271927154a042a021a0b970a250a140))).map Grid.toRows)
private def box11986_8_gram44_run0 : Option (Grid 12) := box11986_8_gram44_run0Rows.map Grid.ofRows
private theorem box11986_8_gram44_run0_eq : (box11986_8_gram43_left.bind (run row11986Orientation.signs 13 0x42b74297b2967453b962b271927154a042a021a0b970a250a140)) = box11986_8_gram44_run0 := by decide +kernel

private theorem box11986_8_gram44_run : box11986_8_gram43_left.bind (run row11986Orientation.signs 13 0x42b74297b2967453b962b271927154a042a021a0b970a250a140) = box11986_8_gram44_run0 :=
  box11986_8_gram44_run0_eq

def box11986_8_gram44 : Tree 12 := .close 13 0x42b74297b2967453b962b271927154a042a021a0b970a250a140
private theorem box11986_8_gram44_checked : box11986_8_gram44.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box11986_8_gram44_run (by decide +kernel)

private def box11986_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram43_right.bind (run row11986Orientation.signs 16 0x42b74297b29672857453b962b271927154a082a042a021a0b970a250a1404310))).map Grid.toRows)
private def box11986_8_gram45_run0 : Option (Grid 12) := box11986_8_gram45_run0Rows.map Grid.ofRows
private theorem box11986_8_gram45_run0_eq : (box11986_8_gram43_right.bind (run row11986Orientation.signs 16 0x42b74297b29672857453b962b271927154a082a042a021a0b970a250a1404310)) = box11986_8_gram45_run0 := by decide +kernel

private theorem box11986_8_gram45_run : box11986_8_gram43_right.bind (run row11986Orientation.signs 16 0x42b74297b29672857453b962b271927154a082a042a021a0b970a250a1404310) = box11986_8_gram45_run0 :=
  box11986_8_gram45_run0_eq

def box11986_8_gram45 : Tree 12 := .close 16 0x42b74297b29672857453b962b271927154a082a042a021a0b970a250a1404310
private theorem box11986_8_gram45_checked : box11986_8_gram45.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box11986_8_gram45_run (by decide +kernel)

def box11986_8_gram43 : Tree 12 := .split 93 0xb0a8b29640a5a875b1a4a1547183a753815392719071407154a0b970b470a150a3405140431040a5917451747183745381539071407154a0517471838153917290729271407191745174718374538153431040a551747453407154a0431074ba40a5407154a0b47074ba74534071b4807410431074ba40a574838453407154a0b480431074ba40a5407154a0b48074ba748384534031b480431040a58453403184a054a08170431082a540a57053403154a051a021a0a2504310 0 10 (142944412904876) box11986_8_gram44 box11986_8_gram45
private theorem box11986_8_gram43_checked : box11986_8_gram43.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box11986_8_gram43_run box11986_8_gram43_left_eq box11986_8_gram43_right_eq box11986_8_gram44_checked box11986_8_gram45_checked

def box11986_8_gram41 : Tree 12 := .split 18 0x40a5403154a0431040314310b0a890a840a5a875a753403154a0431040a5a78354a0a310 0 5 (121874990520226) box11986_8_gram42 box11986_8_gram43
private theorem box11986_8_gram41_checked : box11986_8_gram41.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box11986_8_gram41_run box11986_8_gram41_left_eq box11986_8_gram41_right_eq box11986_8_gram42_checked box11986_8_gram43_checked

private def box11986_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram40_right.bind (run row11986Orientation.signs 32 0xba74a7537453b470a340431074bab0a840a5a875437550a4b0745473a7537453804340717041a310431084ba74ba40a5a875a15454a3a753407170415140a310431074ba40a5a375a15454a3a783407170415140a310431074ba40a5a15454a3a7837453407151a0a310431074ba40a5a15454a3a783407151a0b480a310431074ba40a5a15454a3a783403151a0b480a310431084ba40a554a3748384534031b480431040a554a3845340314310b0a840a5403154a0a150a3104310))).map Grid.toRows)
private def box11986_8_gram46_run0 : Option (Grid 12) := box11986_8_gram46_run0Rows.map Grid.ofRows
private theorem box11986_8_gram46_run0_eq : (box11986_8_gram40_right.bind (run row11986Orientation.signs 32 0xba74a7537453b470a340431074bab0a840a5a875437550a4b0745473a7537453804340717041a310431084ba74ba40a5a875a15454a3a753407170415140a310431074ba40a5a375a15454a3a783407170415140a310431074ba40a5a15454a3a7837453407151a0a310431074ba40a5a15454a3a783407151a0b480a310431074ba40a5a15454a3a783403151a0b480a310431084ba40a554a3748384534031b480431040a554a3845340314310b0a840a5403154a0a150a3104310)) = box11986_8_gram46_run0 := by decide +kernel

private def box11986_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram46_run0.bind (run row11986Orientation.signs 32 0xba74a7537453b470a340431074bab0a840a5a875437550a4b0745473a7537453804340717041a310431084ba74ba40a5a875a15454a3a753407170415140a310431074ba40a5a375a15454a3a783407170415140a310431074ba40a5a15454a3a7837453407151a0a310431074ba40a5a15454a3a783407151a0b480))).map Grid.toRows)
private def box11986_8_gram46_run32 : Option (Grid 12) := box11986_8_gram46_run32Rows.map Grid.ofRows
private theorem box11986_8_gram46_run32_eq : (box11986_8_gram46_run0.bind (run row11986Orientation.signs 32 0xba74a7537453b470a340431074bab0a840a5a875437550a4b0745473a7537453804340717041a310431084ba74ba40a5a875a15454a3a753407170415140a310431074ba40a5a375a15454a3a783407170415140a310431074ba40a5a15454a3a7837453407151a0a310431074ba40a5a15454a3a783407151a0b480)) = box11986_8_gram46_run32 := by decide +kernel

private def box11986_8_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram46_run32.bind (run row11986Orientation.signs 30 0xba74a7537453b470a340431074bab0a840a5a875437550a4b0745473a7537453804340717041a310431084ba74ba40a5a875a15454a3a75340717041))).map Grid.toRows)
private def box11986_8_gram46_run64 : Option (Grid 12) := box11986_8_gram46_run64Rows.map Grid.ofRows
private theorem box11986_8_gram46_run64_eq : (box11986_8_gram46_run32.bind (run row11986Orientation.signs 30 0xba74a7537453b470a340431074bab0a840a5a875437550a4b0745473a7537453804340717041a310431084ba74ba40a5a875a15454a3a75340717041)) = box11986_8_gram46_run64 := by decide +kernel

private theorem box11986_8_gram46_run : box11986_8_gram40_right.bind (run row11986Orientation.signs 94 0xba74a7537453b470a340431074bab0a840a5a875437550a4b0745473a7537453804340717041a310431084ba74ba40a5a875a15454a3a753407170415140a310431074ba40a5a375a15454a3a783407170415140a310431074ba40a5a15454a3a7837453407151a0a310431074ba40a5a15454a3a783407151a0b480a310431074ba40a5a15454a3a783403151a0b480a310431084ba40a554a3748384534031b480431040a554a3845340314310b0a840a5403154a0a150a3104310) = box11986_8_gram46_run64 :=
  run_from_eq row11986Orientation.signs 32 62 0xba74a7537453b470a340431074bab0a840a5a875437550a4b0745473a7537453804340717041a310431084ba74ba40a5a875a15454a3a753407170415140a310431074ba40a5a375a15454a3a783407170415140a310431074ba40a5a15454a3a7837453407151a0a310431074ba40a5a15454a3a783407151a0b480a310431074ba40a5a15454a3a783403151a0b480a310431084ba40a554a3748384534031b480431040a554a3845340314310b0a840a5403154a0a150a3104310 box11986_8_gram46_run0_eq (run_from_eq row11986Orientation.signs 32 30 0xba74a7537453b470a340431074bab0a840a5a875437550a4b0745473a7537453804340717041a310431084ba74ba40a5a875a15454a3a753407170415140a310431074ba40a5a375a15454a3a783407170415140a310431074ba40a5a15454a3a7837453407151a0a310431074ba40a5a15454a3a783407151a0b480 box11986_8_gram46_run32_eq (box11986_8_gram46_run64_eq))

def box11986_8_gram46 : Tree 12 := .close 94 0xba74a7537453b470a340431074bab0a840a5a875437550a4b0745473a7537453804340717041a310431084ba74ba40a5a875a15454a3a753407170415140a310431074ba40a5a375a15454a3a783407170415140a310431074ba40a5a15454a3a7837453407151a0a310431074ba40a5a15454a3a783407151a0b480a310431074ba40a5a15454a3a783403151a0b480a310431084ba40a554a3748384534031b480431040a554a3845340314310b0a840a5403154a0a150a3104310
private theorem box11986_8_gram46_checked : box11986_8_gram46.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box11986_8_gram46_run (by decide +kernel)

def box11986_8_gram40 : Tree 12 := .split 17 0x40a5403154a0431040a5403154a0431040a5403154a043104031431040a554a04031 0 10 (152111326247166) box11986_8_gram41 box11986_8_gram46
private theorem box11986_8_gram40_checked : box11986_8_gram40.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box11986_8_gram40_run box11986_8_gram40_left_eq box11986_8_gram40_right_eq box11986_8_gram41_checked box11986_8_gram46_checked

private def box11986_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram39_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_8_gram47_run0 : Option (Grid 12) := box11986_8_gram47_run0Rows.map Grid.ofRows
private theorem box11986_8_gram47_run0_eq : (box11986_8_gram39_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_8_gram47_run0 := by decide +kernel

private theorem box11986_8_gram47_run : box11986_8_gram39_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_8_gram47_run0 :=
  box11986_8_gram47_run0_eq

def box11986_8_gram47 : Tree 12 := .close 1 0x5130
private theorem box11986_8_gram47_checked : box11986_8_gram47.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box11986_8_gram47_run (by decide +kernel)

def box11986_8_gram39 : Tree 12 := .split 0 0x0 0 5 (139948943295066) box11986_8_gram40 box11986_8_gram47
private theorem box11986_8_gram39_checked : box11986_8_gram39.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram38_left = true :=
  Tree.checkToFrom_split_eq box11986_8_gram39_run box11986_8_gram39_left_eq box11986_8_gram39_right_eq box11986_8_gram40_checked box11986_8_gram47_checked

private def box11986_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram38_right.bind (run row11986Orientation.signs 3 0x4031b0a840a5))).map Grid.toRows)
private def box11986_8_gram48_run0 : Option (Grid 12) := box11986_8_gram48_run0Rows.map Grid.ofRows
private theorem box11986_8_gram48_run0_eq : (box11986_8_gram38_right.bind (run row11986Orientation.signs 3 0x4031b0a840a5)) = box11986_8_gram48_run0 := by decide +kernel

private theorem box11986_8_gram48_run : box11986_8_gram38_right.bind (run row11986Orientation.signs 3 0x4031b0a840a5) = box11986_8_gram48_run0 :=
  box11986_8_gram48_run0_eq

private def box11986_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram48_run0 0 0 0 5 (139948943295066) false).map Grid.toRows)
private def box11986_8_gram48_left : Option (Grid 12) := box11986_8_gram48_leftRows.map Grid.ofRows
private theorem box11986_8_gram48_left_eq : splitChild? row11986Orientation.signs box11986_8_gram48_run0 0 0 0 5 (139948943295066) false = box11986_8_gram48_left := by decide +kernel

private def box11986_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram48_run0 0 0 0 5 (139948943295066) true).map Grid.toRows)
private def box11986_8_gram48_right : Option (Grid 12) := box11986_8_gram48_rightRows.map Grid.ofRows
private theorem box11986_8_gram48_right_eq : splitChild? row11986Orientation.signs box11986_8_gram48_run0 0 0 0 5 (139948943295066) true = box11986_8_gram48_right := by decide +kernel

private def box11986_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram48_left.bind (run row11986Orientation.signs 32 0x84ba40a554a3548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba40a58453b480431054ba84534031b4804310845340314310403143104031a310431040a54031a1504310))).map Grid.toRows)
private def box11986_8_gram49_run0 : Option (Grid 12) := box11986_8_gram49_run0Rows.map Grid.ofRows
private theorem box11986_8_gram49_run0_eq : (box11986_8_gram48_left.bind (run row11986Orientation.signs 32 0x84ba40a554a3548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba40a58453b480431054ba84534031b4804310845340314310403143104031a310431040a54031a1504310)) = box11986_8_gram49_run0 := by decide +kernel

private def box11986_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram49_run0.bind (run row11986Orientation.signs 31 0x84ba40a554a3548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a5))).map Grid.toRows)
private def box11986_8_gram49_run32 : Option (Grid 12) := box11986_8_gram49_run32Rows.map Grid.ofRows
private theorem box11986_8_gram49_run32_eq : (box11986_8_gram49_run0.bind (run row11986Orientation.signs 31 0x84ba40a554a3548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a5)) = box11986_8_gram49_run32 := by decide +kernel

private theorem box11986_8_gram49_run : box11986_8_gram48_left.bind (run row11986Orientation.signs 63 0x84ba40a554a3548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba40a58453b480431054ba84534031b4804310845340314310403143104031a310431040a54031a1504310) = box11986_8_gram49_run32 :=
  run_from_eq row11986Orientation.signs 32 31 0x84ba40a554a3548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba40a58453b480431054ba84534031b4804310845340314310403143104031a310431040a54031a1504310 box11986_8_gram49_run0_eq (box11986_8_gram49_run32_eq)

private def box11986_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram49_run32 0 0 0 10 (188778979616327) false).map Grid.toRows)
private def box11986_8_gram49_left : Option (Grid 12) := box11986_8_gram49_leftRows.map Grid.ofRows
private theorem box11986_8_gram49_left_eq : splitChild? row11986Orientation.signs box11986_8_gram49_run32 0 0 0 10 (188778979616327) false = box11986_8_gram49_left := by decide +kernel

private def box11986_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram49_run32 0 0 0 10 (188778979616327) true).map Grid.toRows)
private def box11986_8_gram49_right : Option (Grid 12) := box11986_8_gram49_rightRows.map Grid.ofRows
private theorem box11986_8_gram49_right_eq : splitChild? row11986Orientation.signs box11986_8_gram49_run32 0 0 0 10 (188778979616327) true = box11986_8_gram49_right := by decide +kernel

private def box11986_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram49_left.bind (run row11986Orientation.signs 32 0x704174b0b0a840a550a4b08454a371837083845380434031b480a340431084ba74bab0a840a554a3a783815380434031b48081405140a310431040a5a15454a3403151a0a3104310))).map Grid.toRows)
private def box11986_8_gram50_run0 : Option (Grid 12) := box11986_8_gram50_run0Rows.map Grid.ofRows
private theorem box11986_8_gram50_run0_eq : (box11986_8_gram49_left.bind (run row11986Orientation.signs 32 0x704174b0b0a840a550a4b08454a371837083845380434031b480a340431084ba74bab0a840a554a3a783815380434031b48081405140a310431040a5a15454a3403151a0a3104310)) = box11986_8_gram50_run0 := by decide +kernel

private def box11986_8_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram50_run0.bind (run row11986Orientation.signs 4 0x704174b0b0a840a5))).map Grid.toRows)
private def box11986_8_gram50_run32 : Option (Grid 12) := box11986_8_gram50_run32Rows.map Grid.ofRows
private theorem box11986_8_gram50_run32_eq : (box11986_8_gram50_run0.bind (run row11986Orientation.signs 4 0x704174b0b0a840a5)) = box11986_8_gram50_run32 := by decide +kernel

private theorem box11986_8_gram50_run : box11986_8_gram49_left.bind (run row11986Orientation.signs 36 0x704174b0b0a840a550a4b08454a371837083845380434031b480a340431084ba74bab0a840a554a3a783815380434031b48081405140a310431040a5a15454a3403151a0a3104310) = box11986_8_gram50_run32 :=
  run_from_eq row11986Orientation.signs 32 4 0x704174b0b0a840a550a4b08454a371837083845380434031b480a340431084ba74bab0a840a554a3a783815380434031b48081405140a310431040a5a15454a3403151a0a3104310 box11986_8_gram50_run0_eq (box11986_8_gram50_run32_eq)

def box11986_8_gram50 : Tree 12 := .close 36 0x704174b0b0a840a550a4b08454a371837083845380434031b480a340431084ba74bab0a840a554a3a783815380434031b48081405140a310431040a5a15454a3403151a0a3104310
private theorem box11986_8_gram50_checked : box11986_8_gram50.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box11986_8_gram50_run (by decide +kernel)

private def box11986_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram49_right.bind (run row11986Orientation.signs 12 0x40a550a454834031431084ba40a554a34031b480a3104310))).map Grid.toRows)
private def box11986_8_gram51_run0 : Option (Grid 12) := box11986_8_gram51_run0Rows.map Grid.ofRows
private theorem box11986_8_gram51_run0_eq : (box11986_8_gram49_right.bind (run row11986Orientation.signs 12 0x40a550a454834031431084ba40a554a34031b480a3104310)) = box11986_8_gram51_run0 := by decide +kernel

private theorem box11986_8_gram51_run : box11986_8_gram49_right.bind (run row11986Orientation.signs 12 0x40a550a454834031431084ba40a554a34031b480a3104310) = box11986_8_gram51_run0 :=
  box11986_8_gram51_run0_eq

def box11986_8_gram51 : Tree 12 := .close 12 0x40a550a454834031431084ba40a554a34031b480a3104310
private theorem box11986_8_gram51_checked : box11986_8_gram51.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box11986_8_gram51_run (by decide +kernel)

def box11986_8_gram49 : Tree 12 := .split 63 0x84ba40a554a3548384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba40a58453b480431054ba84534031b4804310845340314310403143104031a310431040a54031a1504310 0 10 (188778979616327) box11986_8_gram50 box11986_8_gram51
private theorem box11986_8_gram49_checked : box11986_8_gram49.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box11986_8_gram49_run box11986_8_gram49_left_eq box11986_8_gram49_right_eq box11986_8_gram50_checked box11986_8_gram51_checked

private def box11986_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram48_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_8_gram52_run0 : Option (Grid 12) := box11986_8_gram52_run0Rows.map Grid.ofRows
private theorem box11986_8_gram52_run0_eq : (box11986_8_gram48_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_8_gram52_run0 := by decide +kernel

private theorem box11986_8_gram52_run : box11986_8_gram48_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_8_gram52_run0 :=
  box11986_8_gram52_run0_eq

def box11986_8_gram52 : Tree 12 := .close 1 0x5130
private theorem box11986_8_gram52_checked : box11986_8_gram52.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box11986_8_gram52_run (by decide +kernel)

def box11986_8_gram48 : Tree 12 := .split 3 0x4031b0a840a5 0 5 (139948943295066) box11986_8_gram49 box11986_8_gram52
private theorem box11986_8_gram48_checked : box11986_8_gram48.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box11986_8_gram48_run box11986_8_gram48_left_eq box11986_8_gram48_right_eq box11986_8_gram49_checked box11986_8_gram52_checked

def box11986_8_gram38 : Tree 12 := .split 0 0x0 0 10 (170445152931747) box11986_8_gram39 box11986_8_gram48
theorem box11986_8_gram38_checked : box11986_8_gram38.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box11986_8_gram38_run box11986_8_gram38_left_eq box11986_8_gram38_right_eq box11986_8_gram39_checked box11986_8_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
