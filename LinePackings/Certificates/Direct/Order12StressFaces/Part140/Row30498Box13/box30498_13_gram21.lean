module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds

/-! # Gram checks for row 30498 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram13_right.bind (run row30498Orientation.signs 4 0xb7628762b2a582a5))).map Grid.toRows)
private def box30498_13_gram21_run0 : Option (Grid 12) := box30498_13_gram21_run0Rows.map Grid.ofRows
private theorem box30498_13_gram21_run0_eq : (box30498_13_gram13_right.bind (run row30498Orientation.signs 4 0xb7628762b2a582a5)) = box30498_13_gram21_run0 := by decide +kernel

private theorem box30498_13_gram21_run : box30498_13_gram13_right.bind (run row30498Orientation.signs 4 0xb7628762b2a582a5) = box30498_13_gram21_run0 :=
  box30498_13_gram21_run0_eq

private def box30498_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram21_run0 0 0 2 10 (-82387224324217) false).map Grid.toRows)
private def box30498_13_gram21_left : Option (Grid 12) := box30498_13_gram21_leftRows.map Grid.ofRows
private theorem box30498_13_gram21_left_eq : splitChild? row30498Orientation.signs box30498_13_gram21_run0 0 0 2 10 (-82387224324217) false = box30498_13_gram21_left := by decide +kernel

private def box30498_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram21_run0 0 0 2 10 (-82387224324217) true).map Grid.toRows)
private def box30498_13_gram21_right : Option (Grid 12) := box30498_13_gram21_rightRows.map Grid.ofRows
private theorem box30498_13_gram21_right_eq : splitChild? row30498Orientation.signs box30498_13_gram21_run0 0 0 2 10 (-82387224324217) true = box30498_13_gram21_right := by decide +kernel

private def box30498_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram21_left.bind (run row30498Orientation.signs 32 0x547174a581735471316063a774a5a3825471b76132a0712074a5a3826152547132a02150712087a570a250a2a382a082608260727562215082a587a276a265a250a2a072))).map Grid.toRows)
private def box30498_13_gram22_run0 : Option (Grid 12) := box30498_13_gram22_run0Rows.map Grid.ofRows
private theorem box30498_13_gram22_run0_eq : (box30498_13_gram21_left.bind (run row30498Orientation.signs 32 0x547174a581735471316063a774a5a3825471b76132a0712074a5a3826152547132a02150712087a570a250a2a382a082608260727562215082a587a276a265a250a2a072)) = box30498_13_gram22_run0 := by decide +kernel

private def box30498_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram22_run0.bind (run row30498Orientation.signs 2 0x547174a5))).map Grid.toRows)
private def box30498_13_gram22_run32 : Option (Grid 12) := box30498_13_gram22_run32Rows.map Grid.ofRows
private theorem box30498_13_gram22_run32_eq : (box30498_13_gram22_run0.bind (run row30498Orientation.signs 2 0x547174a5)) = box30498_13_gram22_run32 := by decide +kernel

private theorem box30498_13_gram22_run : box30498_13_gram21_left.bind (run row30498Orientation.signs 34 0x547174a581735471316063a774a5a3825471b76132a0712074a5a3826152547132a02150712087a570a250a2a382a082608260727562215082a587a276a265a250a2a072) = box30498_13_gram22_run32 :=
  run_from_eq row30498Orientation.signs 32 2 0x547174a581735471316063a774a5a3825471b76132a0712074a5a3826152547132a02150712087a570a250a2a382a082608260727562215082a587a276a265a250a2a072 box30498_13_gram22_run0_eq (box30498_13_gram22_run32_eq)

private def box30498_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram22_run32 0 0 5 10 (53689941840589) false).map Grid.toRows)
private def box30498_13_gram22_left : Option (Grid 12) := box30498_13_gram22_leftRows.map Grid.ofRows
private theorem box30498_13_gram22_left_eq : splitChild? row30498Orientation.signs box30498_13_gram22_run32 0 0 5 10 (53689941840589) false = box30498_13_gram22_left := by decide +kernel

private def box30498_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram22_run32 0 0 5 10 (53689941840589) true).map Grid.toRows)
private def box30498_13_gram22_right : Option (Grid 12) := box30498_13_gram22_rightRows.map Grid.ofRows
private theorem box30498_13_gram22_right_eq : splitChild? row30498Orientation.signs box30498_13_gram22_run32 0 0 5 10 (53689941840589) true = box30498_13_gram22_right := by decide +kernel

private def box30498_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram22_left.bind (run row30498Orientation.signs 32 0x524154b7b4974297b7a692a696b597a574a521a5ba75a975b7949574a954a1549672b762547142519280ba60b0a995b754b7b497b2a692a690a696b597a574a5b2a571a5ba75a975b475b794a1949574a954b0a2b76254719680b0a995b754b7b49798a574a5b2a5ba75a975b4759175b794a954b762547195b754b7b49774a5b2a5ba75b475b7945471549774a571a590a5a185a975b475b7949873817380735471712095b787a574a571a5a185b475b7659574817370a2a08275625471b7616150712050a887a574a582a521a5a185b175b765b26565a2))).map Grid.toRows)
private def box30498_13_gram23_run0 : Option (Grid 12) := box30498_13_gram23_run0Rows.map Grid.ofRows
private theorem box30498_13_gram23_run0_eq : (box30498_13_gram22_left.bind (run row30498Orientation.signs 32 0x524154b7b4974297b7a692a696b597a574a521a5ba75a975b7949574a954a1549672b762547142519280ba60b0a995b754b7b497b2a692a690a696b597a574a5b2a571a5ba75a975b475b794a1949574a954b0a2b76254719680b0a995b754b7b49798a574a5b2a5ba75a975b4759175b794a954b762547195b754b7b49774a5b2a5ba75b475b7945471549774a571a590a5a185a975b475b7949873817380735471712095b787a574a571a5a185b475b7659574817370a2a08275625471b7616150712050a887a574a582a521a5a185b175b765b26565a2)) = box30498_13_gram23_run0 := by decide +kernel

private def box30498_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram23_run0.bind (run row30498Orientation.signs 32 0x524154b7b4974297b7a692a696b597a574a521a5ba75a975b7949574a954a1549672b762547142519280ba60b0a995b754b7b497b2a692a690a696b597a574a5b2a571a5ba75a975b475b794a1949574a954b0a2b76254719680b0a995b754b7b49798a574a5b2a5ba75a975b4759175b794a954b762547195b754b7b49774a5b2a5ba75b475b7945471549774a571a590a5a185a975b475))).map Grid.toRows)
private def box30498_13_gram23_run32 : Option (Grid 12) := box30498_13_gram23_run32Rows.map Grid.ofRows
private theorem box30498_13_gram23_run32_eq : (box30498_13_gram23_run0.bind (run row30498Orientation.signs 32 0x524154b7b4974297b7a692a696b597a574a521a5ba75a975b7949574a954a1549672b762547142519280ba60b0a995b754b7b497b2a692a690a696b597a574a5b2a571a5ba75a975b475b794a1949574a954b0a2b76254719680b0a995b754b7b49798a574a5b2a5ba75a975b4759175b794a954b762547195b754b7b49774a5b2a5ba75b475b7945471549774a571a590a5a185a975b475)) = box30498_13_gram23_run32 := by decide +kernel

private def box30498_13_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram23_run32.bind (run row30498Orientation.signs 32 0x524154b7b4974297b7a692a696b597a574a521a5ba75a975b7949574a954a1549672b762547142519280ba60b0a995b754b7b497b2a692a690a696b597a574a5b2a571a5ba75a975b475b794a1949574a954b0a2b7625471))).map Grid.toRows)
private def box30498_13_gram23_run64 : Option (Grid 12) := box30498_13_gram23_run64Rows.map Grid.ofRows
private theorem box30498_13_gram23_run64_eq : (box30498_13_gram23_run32.bind (run row30498Orientation.signs 32 0x524154b7b4974297b7a692a696b597a574a521a5ba75a975b7949574a954a1549672b762547142519280ba60b0a995b754b7b497b2a692a690a696b597a574a5b2a571a5ba75a975b475b794a1949574a954b0a2b7625471)) = box30498_13_gram23_run64 := by decide +kernel

private def box30498_13_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram23_run64.bind (run row30498Orientation.signs 12 0x524154b7b4974297b7a692a696b597a574a521a5ba75a975))).map Grid.toRows)
private def box30498_13_gram23_run96 : Option (Grid 12) := box30498_13_gram23_run96Rows.map Grid.ofRows
private theorem box30498_13_gram23_run96_eq : (box30498_13_gram23_run64.bind (run row30498Orientation.signs 12 0x524154b7b4974297b7a692a696b597a574a521a5ba75a975)) = box30498_13_gram23_run96 := by decide +kernel

private theorem box30498_13_gram23_run : box30498_13_gram22_left.bind (run row30498Orientation.signs 108 0x524154b7b4974297b7a692a696b597a574a521a5ba75a975b7949574a954a1549672b762547142519280ba60b0a995b754b7b497b2a692a690a696b597a574a5b2a571a5ba75a975b475b794a1949574a954b0a2b76254719680b0a995b754b7b49798a574a5b2a5ba75a975b4759175b794a954b762547195b754b7b49774a5b2a5ba75b475b7945471549774a571a590a5a185a975b475b7949873817380735471712095b787a574a571a5a185b475b7659574817370a2a08275625471b7616150712050a887a574a582a521a5a185b175b765b26565a2) = box30498_13_gram23_run96 :=
  run_from_eq row30498Orientation.signs 32 76 0x524154b7b4974297b7a692a696b597a574a521a5ba75a975b7949574a954a1549672b762547142519280ba60b0a995b754b7b497b2a692a690a696b597a574a5b2a571a5ba75a975b475b794a1949574a954b0a2b76254719680b0a995b754b7b49798a574a5b2a5ba75a975b4759175b794a954b762547195b754b7b49774a5b2a5ba75b475b7945471549774a571a590a5a185a975b475b7949873817380735471712095b787a574a571a5a185b475b7659574817370a2a08275625471b7616150712050a887a574a582a521a5a185b175b765b26565a2 box30498_13_gram23_run0_eq (run_from_eq row30498Orientation.signs 32 44 0x524154b7b4974297b7a692a696b597a574a521a5ba75a975b7949574a954a1549672b762547142519280ba60b0a995b754b7b497b2a692a690a696b597a574a5b2a571a5ba75a975b475b794a1949574a954b0a2b76254719680b0a995b754b7b49798a574a5b2a5ba75a975b4759175b794a954b762547195b754b7b49774a5b2a5ba75b475b7945471549774a571a590a5a185a975b475 box30498_13_gram23_run32_eq (run_from_eq row30498Orientation.signs 32 12 0x524154b7b4974297b7a692a696b597a574a521a5ba75a975b7949574a954a1549672b762547142519280ba60b0a995b754b7b497b2a692a690a696b597a574a5b2a571a5ba75a975b475b794a1949574a954b0a2b7625471 box30498_13_gram23_run64_eq (box30498_13_gram23_run96_eq)))

def box30498_13_gram23 : Tree 12 := .close 108 0x524154b7b4974297b7a692a696b597a574a521a5ba75a975b7949574a954a1549672b762547142519280ba60b0a995b754b7b497b2a692a690a696b597a574a5b2a571a5ba75a975b475b794a1949574a954b0a2b76254719680b0a995b754b7b49798a574a5b2a5ba75a975b4759175b794a954b762547195b754b7b49774a5b2a5ba75b475b7945471549774a571a590a5a185a975b475b7949873817380735471712095b787a574a571a5a185b475b7659574817370a2a08275625471b7616150712050a887a574a582a521a5a185b175b765b26565a2
private theorem box30498_13_gram23_checked : box30498_13_gram23.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram23_run (by decide +kernel)

private def box30498_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram22_right.bind (run row30498Orientation.signs 32 0x549774a571a5a975b475b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471712095b7549774a521a5a185a975b4759175b794817354713160712095b7549774a521a5a185b475b79495b75497b475b7948173615254713160712095b774a521a5a185b475b7949574817361525471712074a521a5a185b4755471b761712087a574a5b765817370a2a082608275626152547187a574a582a5b175b76565a2))).map Grid.toRows)
private def box30498_13_gram24_run0 : Option (Grid 12) := box30498_13_gram24_run0Rows.map Grid.ofRows
private theorem box30498_13_gram24_run0_eq : (box30498_13_gram22_right.bind (run row30498Orientation.signs 32 0x549774a571a5a975b475b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471712095b7549774a521a5a185a975b4759175b794817354713160712095b7549774a521a5a185b475b79495b75497b475b7948173615254713160712095b774a521a5a185b475b7949574817361525471712074a521a5a185b4755471b761712087a574a5b765817370a2a082608275626152547187a574a582a5b175b76565a2)) = box30498_13_gram24_run0 := by decide +kernel

private def box30498_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram24_run0.bind (run row30498Orientation.signs 32 0x549774a571a5a975b475b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471712095b7549774a521a5a185a975b4759175b794817354713160712095b7549774a521a5a185b475b79495b75497b475b7948173615254713160712095b774a5))).map Grid.toRows)
private def box30498_13_gram24_run32 : Option (Grid 12) := box30498_13_gram24_run32Rows.map Grid.ofRows
private theorem box30498_13_gram24_run32_eq : (box30498_13_gram24_run0.bind (run row30498Orientation.signs 32 0x549774a571a5a975b475b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471712095b7549774a521a5a185a975b4759175b794817354713160712095b7549774a521a5a185b475b79495b75497b475b7948173615254713160712095b774a5)) = box30498_13_gram24_run32 := by decide +kernel

private def box30498_13_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram24_run32.bind (run row30498Orientation.signs 32 0x549774a571a5a975b475b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471))).map Grid.toRows)
private def box30498_13_gram24_run64 : Option (Grid 12) := box30498_13_gram24_run64Rows.map Grid.ofRows
private theorem box30498_13_gram24_run64_eq : (box30498_13_gram24_run32.bind (run row30498Orientation.signs 32 0x549774a571a5a975b475b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471)) = box30498_13_gram24_run64 := by decide +kernel

private def box30498_13_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram24_run64.bind (run row30498Orientation.signs 17 0x549774a571a5a975b475b794a194547195b7549774a571a5a975b4759175b794a194))).map Grid.toRows)
private def box30498_13_gram24_run96 : Option (Grid 12) := box30498_13_gram24_run96Rows.map Grid.ofRows
private theorem box30498_13_gram24_run96_eq : (box30498_13_gram24_run64.bind (run row30498Orientation.signs 17 0x549774a571a5a975b475b794a194547195b7549774a571a5a975b4759175b794a194)) = box30498_13_gram24_run96 := by decide +kernel

private theorem box30498_13_gram24_run : box30498_13_gram22_right.bind (run row30498Orientation.signs 113 0x549774a571a5a975b475b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471712095b7549774a521a5a185a975b4759175b794817354713160712095b7549774a521a5a185b475b79495b75497b475b7948173615254713160712095b774a521a5a185b475b7949574817361525471712074a521a5a185b4755471b761712087a574a5b765817370a2a082608275626152547187a574a582a5b175b76565a2) = box30498_13_gram24_run96 :=
  run_from_eq row30498Orientation.signs 32 81 0x549774a571a5a975b475b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471712095b7549774a521a5a185a975b4759175b794817354713160712095b7549774a521a5a185b475b79495b75497b475b7948173615254713160712095b774a521a5a185b475b7949574817361525471712074a521a5a185b4755471b761712087a574a5b765817370a2a082608275626152547187a574a582a5b175b76565a2 box30498_13_gram24_run0_eq (run_from_eq row30498Orientation.signs 32 49 0x549774a571a5a975b475b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471712095b7549774a521a5a185a975b4759175b794817354713160712095b7549774a521a5a185b475b79495b75497b475b7948173615254713160712095b774a5 box30498_13_gram24_run32_eq (run_from_eq row30498Orientation.signs 32 17 0x549774a571a5a975b475b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471 box30498_13_gram24_run64_eq (box30498_13_gram24_run96_eq)))

private def box30498_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram24_run96 0 0 2 10 (-87857717546406) false).map Grid.toRows)
private def box30498_13_gram24_left : Option (Grid 12) := box30498_13_gram24_leftRows.map Grid.ofRows
private theorem box30498_13_gram24_left_eq : splitChild? row30498Orientation.signs box30498_13_gram24_run96 0 0 2 10 (-87857717546406) false = box30498_13_gram24_left := by decide +kernel

private def box30498_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram24_run96 0 0 2 10 (-87857717546406) true).map Grid.toRows)
private def box30498_13_gram24_right : Option (Grid 12) := box30498_13_gram24_rightRows.map Grid.ofRows
private theorem box30498_13_gram24_right_eq : splitChild? row30498Orientation.signs box30498_13_gram24_run96 0 0 2 10 (-87857717546406) true = box30498_13_gram24_right := by decide +kernel

private def box30498_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram24_left.bind (run row30498Orientation.signs 9 0x754171b954b7b497b175b765917476a265a2))).map Grid.toRows)
private def box30498_13_gram25_run0 : Option (Grid 12) := box30498_13_gram25_run0Rows.map Grid.ofRows
private theorem box30498_13_gram25_run0_eq : (box30498_13_gram24_left.bind (run row30498Orientation.signs 9 0x754171b954b7b497b175b765917476a265a2)) = box30498_13_gram25_run0 := by decide +kernel

private theorem box30498_13_gram25_run : box30498_13_gram24_left.bind (run row30498Orientation.signs 9 0x754171b954b7b497b175b765917476a265a2) = box30498_13_gram25_run0 :=
  box30498_13_gram25_run0_eq

def box30498_13_gram25 : Tree 12 := .close 9 0x754171b954b7b497b175b765917476a265a2
private theorem box30498_13_gram25_checked : box30498_13_gram25.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram25_run (by decide +kernel)

private def box30498_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram24_right.bind (run row30498Orientation.signs 26 0xa9b5a975957454a2756274514251ba4171b995b754b7b49797b574a5ba75b475b175b76591a4b794957476a275a265a2a1525471))).map Grid.toRows)
private def box30498_13_gram26_run0 : Option (Grid 12) := box30498_13_gram26_run0Rows.map Grid.ofRows
private theorem box30498_13_gram26_run0_eq : (box30498_13_gram24_right.bind (run row30498Orientation.signs 26 0xa9b5a975957454a2756274514251ba4171b995b754b7b49797b574a5ba75b475b175b76591a4b794957476a275a265a2a1525471)) = box30498_13_gram26_run0 := by decide +kernel

private theorem box30498_13_gram26_run : box30498_13_gram24_right.bind (run row30498Orientation.signs 26 0xa9b5a975957454a2756274514251ba4171b995b754b7b49797b574a5ba75b475b175b76591a4b794957476a275a265a2a1525471) = box30498_13_gram26_run0 :=
  box30498_13_gram26_run0_eq

def box30498_13_gram26 : Tree 12 := .close 26 0xa9b5a975957454a2756274514251ba4171b995b754b7b49797b574a5ba75b475b175b76591a4b794957476a275a265a2a1525471
private theorem box30498_13_gram26_checked : box30498_13_gram26.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram26_run (by decide +kernel)

def box30498_13_gram24 : Tree 12 := .split 113 0x549774a571a5a975b475b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a1945471712095b7549774a521a5a975b4759175b794a1945471712095b7549774a521a5a185a975b4759175b794817354713160712095b7549774a521a5a185b475b79495b75497b475b7948173615254713160712095b774a521a5a185b475b7949574817361525471712074a521a5a185b4755471b761712087a574a5b765817370a2a082608275626152547187a574a582a5b175b76565a2 2 10 (-87857717546406) box30498_13_gram25 box30498_13_gram26
private theorem box30498_13_gram24_checked : box30498_13_gram24.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram24_run box30498_13_gram24_left_eq box30498_13_gram24_right_eq box30498_13_gram25_checked box30498_13_gram26_checked

def box30498_13_gram22 : Tree 12 := .split 34 0x547174a581735471316063a774a5a3825471b76132a0712074a5a3826152547132a02150712087a570a250a2a382a082608260727562215082a587a276a265a250a2a072 5 10 (53689941840589) box30498_13_gram23 box30498_13_gram24
private theorem box30498_13_gram22_checked : box30498_13_gram22.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram22_run box30498_13_gram22_left_eq box30498_13_gram22_right_eq box30498_13_gram23_checked box30498_13_gram24_checked

private def box30498_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram21_right.bind (run row30498Orientation.signs 5 0x215087a276a250a2a072))).map Grid.toRows)
private def box30498_13_gram27_run0 : Option (Grid 12) := box30498_13_gram27_run0Rows.map Grid.ofRows
private theorem box30498_13_gram27_run0_eq : (box30498_13_gram21_right.bind (run row30498Orientation.signs 5 0x215087a276a250a2a072)) = box30498_13_gram27_run0 := by decide +kernel

private theorem box30498_13_gram27_run : box30498_13_gram21_right.bind (run row30498Orientation.signs 5 0x215087a276a250a2a072) = box30498_13_gram27_run0 :=
  box30498_13_gram27_run0_eq

private def box30498_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram27_run0 0 0 5 10 (53689941840589) false).map Grid.toRows)
private def box30498_13_gram27_left : Option (Grid 12) := box30498_13_gram27_leftRows.map Grid.ofRows
private theorem box30498_13_gram27_left_eq : splitChild? row30498Orientation.signs box30498_13_gram27_run0 0 0 5 10 (53689941840589) false = box30498_13_gram27_left := by decide +kernel

private def box30498_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram27_run0 0 0 5 10 (53689941840589) true).map Grid.toRows)
private def box30498_13_gram27_right : Option (Grid 12) := box30498_13_gram27_rightRows.map Grid.ofRows
private theorem box30498_13_gram27_right_eq : splitChild? row30498Orientation.signs box30498_13_gram27_run0 0 0 5 10 (53689941840589) true = box30498_13_gram27_right := by decide +kernel

private def box30498_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram27_left.bind (run row30498Orientation.signs 25 0xa975547195b774a55471b76174a571a5a185b1759574817354713160712063a787a5b76570a2a382a0827562615282a565a2))).map Grid.toRows)
private def box30498_13_gram28_run0 : Option (Grid 12) := box30498_13_gram28_run0Rows.map Grid.ofRows
private theorem box30498_13_gram28_run0_eq : (box30498_13_gram27_left.bind (run row30498Orientation.signs 25 0xa975547195b774a55471b76174a571a5a185b1759574817354713160712063a787a5b76570a2a382a0827562615282a565a2)) = box30498_13_gram28_run0 := by decide +kernel

private theorem box30498_13_gram28_run : box30498_13_gram27_left.bind (run row30498Orientation.signs 25 0xa975547195b774a55471b76174a571a5a185b1759574817354713160712063a787a5b76570a2a382a0827562615282a565a2) = box30498_13_gram28_run0 :=
  box30498_13_gram28_run0_eq

private def box30498_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram28_run0 0 0 2 10 (-76916731102028) false).map Grid.toRows)
private def box30498_13_gram28_left : Option (Grid 12) := box30498_13_gram28_leftRows.map Grid.ofRows
private theorem box30498_13_gram28_left_eq : splitChild? row30498Orientation.signs box30498_13_gram28_run0 0 0 2 10 (-76916731102028) false = box30498_13_gram28_left := by decide +kernel

private def box30498_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram28_run0 0 0 2 10 (-76916731102028) true).map Grid.toRows)
private def box30498_13_gram28_right : Option (Grid 12) := box30498_13_gram28_rightRows.map Grid.ofRows
private theorem box30498_13_gram28_right_eq : splitChild? row30498Orientation.signs box30498_13_gram28_run0 0 0 2 10 (-76916731102028) true = box30498_13_gram28_right := by decide +kernel

private def box30498_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram28_left.bind (run row30498Orientation.signs 32 0xb19797b571b5b7a5b795b17591b471b4b1a491a4b7949574b7a25471ba41712095b7b49774a521a5a975b475b175917570a2a082ba62b76275625471b761712095b754b7b49774a582a571a5b765b26576a275a265a270a2a082a152))).map Grid.toRows)
private def box30498_13_gram29_run0 : Option (Grid 12) := box30498_13_gram29_run0Rows.map Grid.ofRows
private theorem box30498_13_gram29_run0_eq : (box30498_13_gram28_left.bind (run row30498Orientation.signs 32 0xb19797b571b5b7a5b795b17591b471b4b1a491a4b7949574b7a25471ba41712095b7b49774a521a5a975b475b175917570a2a082ba62b76275625471b761712095b754b7b49774a582a571a5b765b26576a275a265a270a2a082a152)) = box30498_13_gram29_run0 := by decide +kernel

private def box30498_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram29_run0.bind (run row30498Orientation.signs 14 0xb19797b571b5b7a5b795b17591b471b4b1a491a4b7949574b7a25471))).map Grid.toRows)
private def box30498_13_gram29_run32 : Option (Grid 12) := box30498_13_gram29_run32Rows.map Grid.ofRows
private theorem box30498_13_gram29_run32_eq : (box30498_13_gram29_run0.bind (run row30498Orientation.signs 14 0xb19797b571b5b7a5b795b17591b471b4b1a491a4b7949574b7a25471)) = box30498_13_gram29_run32 := by decide +kernel

private theorem box30498_13_gram29_run : box30498_13_gram28_left.bind (run row30498Orientation.signs 46 0xb19797b571b5b7a5b795b17591b471b4b1a491a4b7949574b7a25471ba41712095b7b49774a521a5a975b475b175917570a2a082ba62b76275625471b761712095b754b7b49774a582a571a5b765b26576a275a265a270a2a082a152) = box30498_13_gram29_run32 :=
  run_from_eq row30498Orientation.signs 32 14 0xb19797b571b5b7a5b795b17591b471b4b1a491a4b7949574b7a25471ba41712095b7b49774a521a5a975b475b175917570a2a082ba62b76275625471b761712095b754b7b49774a582a571a5b765b26576a275a265a270a2a082a152 box30498_13_gram29_run0_eq (box30498_13_gram29_run32_eq)

def box30498_13_gram29 : Tree 12 := .close 46 0xb19797b571b5b7a5b795b17591b471b4b1a491a4b7949574b7a25471ba41712095b7b49774a521a5a975b475b175917570a2a082ba62b76275625471b761712095b754b7b49774a582a571a5b765b26576a275a265a270a2a082a152
private theorem box30498_13_gram29_checked : box30498_13_gram29.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram29_run (by decide +kernel)

private def box30498_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram28_right.bind (run row30498Orientation.signs 32 0xb175b1a4b794b75454a2a1524251ba41a54171b954b7b49774a5b475b175b765ba62756254a1b791712054b791b7b49721a5b175b765b26591a476a265a270a2a152))).map Grid.toRows)
private def box30498_13_gram30_run0 : Option (Grid 12) := box30498_13_gram30_run0Rows.map Grid.ofRows
private theorem box30498_13_gram30_run0_eq : (box30498_13_gram28_right.bind (run row30498Orientation.signs 32 0xb175b1a4b794b75454a2a1524251ba41a54171b954b7b49774a5b475b175b765ba62756254a1b791712054b791b7b49721a5b175b765b26591a476a265a270a2a152)) = box30498_13_gram30_run0 := by decide +kernel

private def box30498_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram30_run0.bind (run row30498Orientation.signs 1 0xb175))).map Grid.toRows)
private def box30498_13_gram30_run32 : Option (Grid 12) := box30498_13_gram30_run32Rows.map Grid.ofRows
private theorem box30498_13_gram30_run32_eq : (box30498_13_gram30_run0.bind (run row30498Orientation.signs 1 0xb175)) = box30498_13_gram30_run32 := by decide +kernel

private theorem box30498_13_gram30_run : box30498_13_gram28_right.bind (run row30498Orientation.signs 33 0xb175b1a4b794b75454a2a1524251ba41a54171b954b7b49774a5b475b175b765ba62756254a1b791712054b791b7b49721a5b175b765b26591a476a265a270a2a152) = box30498_13_gram30_run32 :=
  run_from_eq row30498Orientation.signs 32 1 0xb175b1a4b794b75454a2a1524251ba41a54171b954b7b49774a5b475b175b765ba62756254a1b791712054b791b7b49721a5b175b765b26591a476a265a270a2a152 box30498_13_gram30_run0_eq (box30498_13_gram30_run32_eq)

def box30498_13_gram30 : Tree 12 := .close 33 0xb175b1a4b794b75454a2a1524251ba41a54171b954b7b49774a5b475b175b765ba62756254a1b791712054b791b7b49721a5b175b765b26591a476a265a270a2a152
private theorem box30498_13_gram30_checked : box30498_13_gram30.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram30_run (by decide +kernel)

def box30498_13_gram28 : Tree 12 := .split 25 0xa975547195b774a55471b76174a571a5a185b1759574817354713160712063a787a5b76570a2a382a0827562615282a565a2 2 10 (-76916731102028) box30498_13_gram29 box30498_13_gram30
private theorem box30498_13_gram28_checked : box30498_13_gram28.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram28_run box30498_13_gram28_left_eq box30498_13_gram28_right_eq box30498_13_gram29_checked box30498_13_gram30_checked

private def box30498_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram27_right.bind (run row30498Orientation.signs 24 0x74a521a5a185817361525471712021a5a185b17581733160712063a7a38787a570a2a082b7627562615282a5b26565a2))).map Grid.toRows)
private def box30498_13_gram31_run0 : Option (Grid 12) := box30498_13_gram31_run0Rows.map Grid.ofRows
private theorem box30498_13_gram31_run0_eq : (box30498_13_gram27_right.bind (run row30498Orientation.signs 24 0x74a521a5a185817361525471712021a5a185b17581733160712063a7a38787a570a2a082b7627562615282a5b26565a2)) = box30498_13_gram31_run0 := by decide +kernel

private theorem box30498_13_gram31_run : box30498_13_gram27_right.bind (run row30498Orientation.signs 24 0x74a521a5a185817361525471712021a5a185b17581733160712063a7a38787a570a2a082b7627562615282a5b26565a2) = box30498_13_gram31_run0 :=
  box30498_13_gram31_run0_eq

private def box30498_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram31_run0 0 0 2 10 (-76916731102028) false).map Grid.toRows)
private def box30498_13_gram31_left : Option (Grid 12) := box30498_13_gram31_leftRows.map Grid.ofRows
private theorem box30498_13_gram31_left_eq : splitChild? row30498Orientation.signs box30498_13_gram31_run0 0 0 2 10 (-76916731102028) false = box30498_13_gram31_left := by decide +kernel

private def box30498_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram31_run0 0 0 2 10 (-76916731102028) true).map Grid.toRows)
private def box30498_13_gram31_right : Option (Grid 12) := box30498_13_gram31_rightRows.map Grid.ofRows
private theorem box30498_13_gram31_right_eq : splitChild? row30498Orientation.signs box30498_13_gram31_run0 0 0 2 10 (-76916731102028) true = box30498_13_gram31_right := by decide +kernel

private def box30498_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram31_left.bind (run row30498Orientation.signs 32 0xb754b791547171b9b49797a574a571a5b1759175a1b471b491a4b794a9545471712095b7b497549774a521a5a185a975b475b175817370a2a082ba62b76275625471b7613160712095b754b763a7b49774a582a521a5a185b175b765b265817376a275a265a270a2a082a15261525471b76131607120))).map Grid.toRows)
private def box30498_13_gram32_run0 : Option (Grid 12) := box30498_13_gram32_run0Rows.map Grid.ofRows
private theorem box30498_13_gram32_run0_eq : (box30498_13_gram31_left.bind (run row30498Orientation.signs 32 0xb754b791547171b9b49797a574a571a5b1759175a1b471b491a4b794a9545471712095b7b497549774a521a5a185a975b475b175817370a2a082ba62b76275625471b7613160712095b754b763a7b49774a582a521a5a185b175b765b265817376a275a265a270a2a082a15261525471b76131607120)) = box30498_13_gram32_run0 := by decide +kernel

private def box30498_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram32_run0.bind (run row30498Orientation.signs 27 0xb754b791547171b9b49797a574a571a5b1759175a1b471b491a4b794a9545471712095b7b497549774a521a5a185a975b475b1758173))).map Grid.toRows)
private def box30498_13_gram32_run32 : Option (Grid 12) := box30498_13_gram32_run32Rows.map Grid.ofRows
private theorem box30498_13_gram32_run32_eq : (box30498_13_gram32_run0.bind (run row30498Orientation.signs 27 0xb754b791547171b9b49797a574a571a5b1759175a1b471b491a4b794a9545471712095b7b497549774a521a5a185a975b475b1758173)) = box30498_13_gram32_run32 := by decide +kernel

private theorem box30498_13_gram32_run : box30498_13_gram31_left.bind (run row30498Orientation.signs 59 0xb754b791547171b9b49797a574a571a5b1759175a1b471b491a4b794a9545471712095b7b497549774a521a5a185a975b475b175817370a2a082ba62b76275625471b7613160712095b754b763a7b49774a582a521a5a185b175b765b265817376a275a265a270a2a082a15261525471b76131607120) = box30498_13_gram32_run32 :=
  run_from_eq row30498Orientation.signs 32 27 0xb754b791547171b9b49797a574a571a5b1759175a1b471b491a4b794a9545471712095b7b497549774a521a5a185a975b475b175817370a2a082ba62b76275625471b7613160712095b754b763a7b49774a582a521a5a185b175b765b265817376a275a265a270a2a082a15261525471b76131607120 box30498_13_gram32_run0_eq (box30498_13_gram32_run32_eq)

def box30498_13_gram32 : Tree 12 := .close 59 0xb754b791547171b9b49797a574a571a5b1759175a1b471b491a4b794a9545471712095b7b497549774a521a5a185a975b475b175817370a2a082ba62b76275625471b7613160712095b754b763a7b49774a582a521a5a185b175b765b265817376a275a265a270a2a082a15261525471b76131607120
private theorem box30498_13_gram32_checked : box30498_13_gram32.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram32_run (by decide +kernel)

private def box30498_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram31_right.bind (run row30498Orientation.signs 32 0xb391b371b741316071b963a7b49774a571a59175a1b471b491a4a194a38261525471b761712095b754b791b732a7b497a38787a574a521a5a185a975b475b1758173ba62b76275625471b7613160712095b763a7b765b26576a265a270a2a152))).map Grid.toRows)
private def box30498_13_gram33_run0 : Option (Grid 12) := box30498_13_gram33_run0Rows.map Grid.ofRows
private theorem box30498_13_gram33_run0_eq : (box30498_13_gram31_right.bind (run row30498Orientation.signs 32 0xb391b371b741316071b963a7b49774a571a59175a1b471b491a4a194a38261525471b761712095b754b791b732a7b497a38787a574a521a5a185a975b475b1758173ba62b76275625471b7613160712095b763a7b765b26576a265a270a2a152)) = box30498_13_gram33_run0 := by decide +kernel

private def box30498_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram33_run0.bind (run row30498Orientation.signs 16 0xb391b371b741316071b963a7b49774a571a59175a1b471b491a4a194a3826152))).map Grid.toRows)
private def box30498_13_gram33_run32 : Option (Grid 12) := box30498_13_gram33_run32Rows.map Grid.ofRows
private theorem box30498_13_gram33_run32_eq : (box30498_13_gram33_run0.bind (run row30498Orientation.signs 16 0xb391b371b741316071b963a7b49774a571a59175a1b471b491a4a194a3826152)) = box30498_13_gram33_run32 := by decide +kernel

private theorem box30498_13_gram33_run : box30498_13_gram31_right.bind (run row30498Orientation.signs 48 0xb391b371b741316071b963a7b49774a571a59175a1b471b491a4a194a38261525471b761712095b754b791b732a7b497a38787a574a521a5a185a975b475b1758173ba62b76275625471b7613160712095b763a7b765b26576a265a270a2a152) = box30498_13_gram33_run32 :=
  run_from_eq row30498Orientation.signs 32 16 0xb391b371b741316071b963a7b49774a571a59175a1b471b491a4a194a38261525471b761712095b754b791b732a7b497a38787a574a521a5a185a975b475b1758173ba62b76275625471b7613160712095b763a7b765b26576a265a270a2a152 box30498_13_gram33_run0_eq (box30498_13_gram33_run32_eq)

def box30498_13_gram33 : Tree 12 := .close 48 0xb391b371b741316071b963a7b49774a571a59175a1b471b491a4a194a38261525471b761712095b754b791b732a7b497a38787a574a521a5a185a975b475b1758173ba62b76275625471b7613160712095b763a7b765b26576a265a270a2a152
private theorem box30498_13_gram33_checked : box30498_13_gram33.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram33_run (by decide +kernel)

def box30498_13_gram31 : Tree 12 := .split 24 0x74a521a5a185817361525471712021a5a185b17581733160712063a7a38787a570a2a082b7627562615282a5b26565a2 2 10 (-76916731102028) box30498_13_gram32 box30498_13_gram33
private theorem box30498_13_gram31_checked : box30498_13_gram31.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram31_run box30498_13_gram31_left_eq box30498_13_gram31_right_eq box30498_13_gram32_checked box30498_13_gram33_checked

def box30498_13_gram27 : Tree 12 := .split 5 0x215087a276a250a2a072 5 10 (53689941840589) box30498_13_gram28 box30498_13_gram31
private theorem box30498_13_gram27_checked : box30498_13_gram27.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram27_run box30498_13_gram27_left_eq box30498_13_gram27_right_eq box30498_13_gram28_checked box30498_13_gram31_checked

def box30498_13_gram21 : Tree 12 := .split 4 0xb7628762b2a582a5 2 10 (-82387224324217) box30498_13_gram22 box30498_13_gram27
theorem box30498_13_gram21_checked : box30498_13_gram21.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram21_run box30498_13_gram21_left_eq box30498_13_gram21_right_eq box30498_13_gram22_checked box30498_13_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
