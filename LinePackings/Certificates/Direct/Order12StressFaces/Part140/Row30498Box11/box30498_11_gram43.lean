module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.Bounds

/-! # Gram checks for row 30498 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram42_left.bind (run row30498Orientation.signs 5 0x8762b05265a775a250a2))).map Grid.toRows)
private def box30498_11_gram43_run0 : Option (Grid 12) := box30498_11_gram43_run0Rows.map Grid.ofRows
private theorem box30498_11_gram43_run0_eq : (box30498_11_gram42_left.bind (run row30498Orientation.signs 5 0x8762b05265a775a250a2)) = box30498_11_gram43_run0 := by decide +kernel

private theorem box30498_11_gram43_run : box30498_11_gram42_left.bind (run row30498Orientation.signs 5 0x8762b05265a775a250a2) = box30498_11_gram43_run0 :=
  box30498_11_gram43_run0_eq

private def box30498_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram43_run0 0 0 2 10 (-81468816110441) false).map Grid.toRows)
private def box30498_11_gram43_left : Option (Grid 12) := box30498_11_gram43_leftRows.map Grid.ofRows
private theorem box30498_11_gram43_left_eq : splitChild? row30498Orientation.signs box30498_11_gram43_run0 0 0 2 10 (-81468816110441) false = box30498_11_gram43_left := by decide +kernel

private def box30498_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram43_run0 0 0 2 10 (-81468816110441) true).map Grid.toRows)
private def box30498_11_gram43_right : Option (Grid 12) := box30498_11_gram43_rightRows.map Grid.ofRows
private theorem box30498_11_gram43_right_eq : splitChild? row30498Orientation.signs box30498_11_gram43_run0 0 0 2 10 (-81468816110441) true = box30498_11_gram43_right := by decide +kernel

private def box30498_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram43_left.bind (run row30498Orientation.signs 16 0x547174a554717120215070a250a2a0826072b7627562b2a582a576a265a2a072))).map Grid.toRows)
private def box30498_11_gram44_run0 : Option (Grid 12) := box30498_11_gram44_run0Rows.map Grid.ofRows
private theorem box30498_11_gram44_run0_eq : (box30498_11_gram43_left.bind (run row30498Orientation.signs 16 0x547174a554717120215070a250a2a0826072b7627562b2a582a576a265a2a072)) = box30498_11_gram44_run0 := by decide +kernel

private theorem box30498_11_gram44_run : box30498_11_gram43_left.bind (run row30498Orientation.signs 16 0x547174a554717120215070a250a2a0826072b7627562b2a582a576a265a2a072) = box30498_11_gram44_run0 :=
  box30498_11_gram44_run0_eq

private def box30498_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram44_run0 0 0 5 10 (70895121175413) false).map Grid.toRows)
private def box30498_11_gram44_left : Option (Grid 12) := box30498_11_gram44_leftRows.map Grid.ofRows
private theorem box30498_11_gram44_left_eq : splitChild? row30498Orientation.signs box30498_11_gram44_run0 0 0 5 10 (70895121175413) false = box30498_11_gram44_left := by decide +kernel

private def box30498_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram44_run0 0 0 5 10 (70895121175413) true).map Grid.toRows)
private def box30498_11_gram44_right : Option (Grid 12) := box30498_11_gram44_rightRows.map Grid.ofRows
private theorem box30498_11_gram44_right_eq : splitChild? row30498Orientation.signs box30498_11_gram44_run0 0 0 5 10 (70895121175413) true = box30498_11_gram44_right := by decide +kernel

private def box30498_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram44_left.bind (run row30498Orientation.signs 32 0x60b5b09590a450a49574a954a0549073407254717451425140515041b0a995b754b7b4974297b7a692a696b597a574a571a540a5b795ba75a975b475b7949574a954a154b762547142515041ba60b0a995b754b796a792a7b49797a574a5b2a592a571a540a5ba75a975b475b794a194a95454714051ba60b0a995b754b7b49774a5ba75a975b475917571b4b794a954547195b7b497549774a571a5b475b175b794a1945471712095b7549774a521a5a975b47591759075b794a194b0a25471b061712095b7549774a521a5ba75a975b4759175b765a15470a250a2a082756261525471712095b7b7a574a582a521a5a175b765b265a15465a2))).map Grid.toRows)
private def box30498_11_gram45_run0 : Option (Grid 12) := box30498_11_gram45_run0Rows.map Grid.ofRows
private theorem box30498_11_gram45_run0_eq : (box30498_11_gram44_left.bind (run row30498Orientation.signs 32 0x60b5b09590a450a49574a954a0549073407254717451425140515041b0a995b754b7b4974297b7a692a696b597a574a571a540a5b795ba75a975b475b7949574a954a154b762547142515041ba60b0a995b754b796a792a7b49797a574a5b2a592a571a540a5ba75a975b475b794a194a95454714051ba60b0a995b754b7b49774a5ba75a975b475917571b4b794a954547195b7b497549774a571a5b475b175b794a1945471712095b7549774a521a5a975b47591759075b794a194b0a25471b061712095b7549774a521a5ba75a975b4759175b765a15470a250a2a082756261525471712095b7b7a574a582a521a5a175b765b265a15465a2)) = box30498_11_gram45_run0 := by decide +kernel

private def box30498_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram45_run0.bind (run row30498Orientation.signs 32 0x60b5b09590a450a49574a954a0549073407254717451425140515041b0a995b754b7b4974297b7a692a696b597a574a571a540a5b795ba75a975b475b7949574a954a154b762547142515041ba60b0a995b754b796a792a7b49797a574a5b2a592a571a540a5ba75a975b475b794a194a95454714051ba60b0a995b754b7b49774a5ba75a975b475917571b4b794a954547195b7b497549774a571a5b475b175b794a1945471712095b7549774a521a5a975b47591759075b794))).map Grid.toRows)
private def box30498_11_gram45_run32 : Option (Grid 12) := box30498_11_gram45_run32Rows.map Grid.ofRows
private theorem box30498_11_gram45_run32_eq : (box30498_11_gram45_run0.bind (run row30498Orientation.signs 32 0x60b5b09590a450a49574a954a0549073407254717451425140515041b0a995b754b7b4974297b7a692a696b597a574a571a540a5b795ba75a975b475b7949574a954a154b762547142515041ba60b0a995b754b796a792a7b49797a574a5b2a592a571a540a5ba75a975b475b794a194a95454714051ba60b0a995b754b7b49774a5ba75a975b475917571b4b794a954547195b7b497549774a571a5b475b175b794a1945471712095b7549774a521a5a975b47591759075b794)) = box30498_11_gram45_run32 := by decide +kernel

private def box30498_11_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram45_run32.bind (run row30498Orientation.signs 32 0x60b5b09590a450a49574a954a0549073407254717451425140515041b0a995b754b7b4974297b7a692a696b597a574a571a540a5b795ba75a975b475b7949574a954a154b762547142515041ba60b0a995b754b796a792a7b49797a574a5b2a592a571a540a5ba75a975b475b794a194a95454714051ba60b0a9))).map Grid.toRows)
private def box30498_11_gram45_run64 : Option (Grid 12) := box30498_11_gram45_run64Rows.map Grid.ofRows
private theorem box30498_11_gram45_run64_eq : (box30498_11_gram45_run32.bind (run row30498Orientation.signs 32 0x60b5b09590a450a49574a954a0549073407254717451425140515041b0a995b754b7b4974297b7a692a696b597a574a571a540a5b795ba75a975b475b7949574a954a154b762547142515041ba60b0a995b754b796a792a7b49797a574a5b2a592a571a540a5ba75a975b475b794a194a95454714051ba60b0a9)) = box30498_11_gram45_run64 := by decide +kernel

private def box30498_11_gram45_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram45_run64.bind (run row30498Orientation.signs 29 0x60b5b09590a450a49574a954a0549073407254717451425140515041b0a995b754b7b4974297b7a692a696b597a574a571a540a5b795ba75a975))).map Grid.toRows)
private def box30498_11_gram45_run96 : Option (Grid 12) := box30498_11_gram45_run96Rows.map Grid.ofRows
private theorem box30498_11_gram45_run96_eq : (box30498_11_gram45_run64.bind (run row30498Orientation.signs 29 0x60b5b09590a450a49574a954a0549073407254717451425140515041b0a995b754b7b4974297b7a692a696b597a574a571a540a5b795ba75a975)) = box30498_11_gram45_run96 := by decide +kernel

private theorem box30498_11_gram45_run : box30498_11_gram44_left.bind (run row30498Orientation.signs 125 0x60b5b09590a450a49574a954a0549073407254717451425140515041b0a995b754b7b4974297b7a692a696b597a574a571a540a5b795ba75a975b475b7949574a954a154b762547142515041ba60b0a995b754b796a792a7b49797a574a5b2a592a571a540a5ba75a975b475b794a194a95454714051ba60b0a995b754b7b49774a5ba75a975b475917571b4b794a954547195b7b497549774a571a5b475b175b794a1945471712095b7549774a521a5a975b47591759075b794a194b0a25471b061712095b7549774a521a5ba75a975b4759175b765a15470a250a2a082756261525471712095b7b7a574a582a521a5a175b765b265a15465a2) = box30498_11_gram45_run96 :=
  run_from_eq row30498Orientation.signs 32 93 0x60b5b09590a450a49574a954a0549073407254717451425140515041b0a995b754b7b4974297b7a692a696b597a574a571a540a5b795ba75a975b475b7949574a954a154b762547142515041ba60b0a995b754b796a792a7b49797a574a5b2a592a571a540a5ba75a975b475b794a194a95454714051ba60b0a995b754b7b49774a5ba75a975b475917571b4b794a954547195b7b497549774a571a5b475b175b794a1945471712095b7549774a521a5a975b47591759075b794a194b0a25471b061712095b7549774a521a5ba75a975b4759175b765a15470a250a2a082756261525471712095b7b7a574a582a521a5a175b765b265a15465a2 box30498_11_gram45_run0_eq (run_from_eq row30498Orientation.signs 32 61 0x60b5b09590a450a49574a954a0549073407254717451425140515041b0a995b754b7b4974297b7a692a696b597a574a571a540a5b795ba75a975b475b7949574a954a154b762547142515041ba60b0a995b754b796a792a7b49797a574a5b2a592a571a540a5ba75a975b475b794a194a95454714051ba60b0a995b754b7b49774a5ba75a975b475917571b4b794a954547195b7b497549774a571a5b475b175b794a1945471712095b7549774a521a5a975b47591759075b794 box30498_11_gram45_run32_eq (run_from_eq row30498Orientation.signs 32 29 0x60b5b09590a450a49574a954a0549073407254717451425140515041b0a995b754b7b4974297b7a692a696b597a574a571a540a5b795ba75a975b475b7949574a954a154b762547142515041ba60b0a995b754b796a792a7b49797a574a5b2a592a571a540a5ba75a975b475b794a194a95454714051ba60b0a9 box30498_11_gram45_run64_eq (box30498_11_gram45_run96_eq)))

def box30498_11_gram45 : Tree 12 := .close 125 0x60b5b09590a450a49574a954a0549073407254717451425140515041b0a995b754b7b4974297b7a692a696b597a574a571a540a5b795ba75a975b475b7949574a954a154b762547142515041ba60b0a995b754b796a792a7b49797a574a5b2a592a571a540a5ba75a975b475b794a194a95454714051ba60b0a995b754b7b49774a5ba75a975b475917571b4b794a954547195b7b497549774a571a5b475b175b794a1945471712095b7549774a521a5a975b47591759075b794a194b0a25471b061712095b7549774a521a5ba75a975b4759175b765a15470a250a2a082756261525471712095b7b7a574a582a521a5a175b765b265a15465a2
private theorem box30498_11_gram45_checked : box30498_11_gram45.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram45_run (by decide +kernel)

private def box30498_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram44_right.bind (run row30498Orientation.signs 28 0x74a521a5a194547174a591755471712074a521a5a975a175a1545471712095b770a2a082b76275622150b7a574a5b2a582a5b26565a250a2))).map Grid.toRows)
private def box30498_11_gram46_run0 : Option (Grid 12) := box30498_11_gram46_run0Rows.map Grid.ofRows
private theorem box30498_11_gram46_run0_eq : (box30498_11_gram44_right.bind (run row30498Orientation.signs 28 0x74a521a5a194547174a591755471712074a521a5a975a175a1545471712095b770a2a082b76275622150b7a574a5b2a582a5b26565a250a2)) = box30498_11_gram46_run0 := by decide +kernel

private theorem box30498_11_gram46_run : box30498_11_gram44_right.bind (run row30498Orientation.signs 28 0x74a521a5a194547174a591755471712074a521a5a975a175a1545471712095b770a2a082b76275622150b7a574a5b2a582a5b26565a250a2) = box30498_11_gram46_run0 :=
  box30498_11_gram46_run0_eq

private def box30498_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram46_run0 0 0 2 10 (-87066100680975) false).map Grid.toRows)
private def box30498_11_gram46_left : Option (Grid 12) := box30498_11_gram46_leftRows.map Grid.ofRows
private theorem box30498_11_gram46_left_eq : splitChild? row30498Orientation.signs box30498_11_gram46_run0 0 0 2 10 (-87066100680975) false = box30498_11_gram46_left := by decide +kernel

private def box30498_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram46_run0 0 0 2 10 (-87066100680975) true).map Grid.toRows)
private def box30498_11_gram46_right : Option (Grid 12) := box30498_11_gram46_rightRows.map Grid.ofRows
private theorem box30498_11_gram46_right_eq : splitChild? row30498Orientation.signs box30498_11_gram46_run0 0 0 2 10 (-87066100680975) true = box30498_11_gram46_right := by decide +kernel

private def box30498_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram46_left.bind (run row30498Orientation.signs 32 0x9083907398a2a9b197b18051ba41b741504140bab0a991b792a7b497549798a597a574a592a581a571a5a975b175a1759075a1b471b49174a954a154b7627562b05254714051ba41712095b754b7b49774a582a5ba75b475b175a175b765b26576a275a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_11_gram47_run0 : Option (Grid 12) := box30498_11_gram47_run0Rows.map Grid.ofRows
private theorem box30498_11_gram47_run0_eq : (box30498_11_gram46_left.bind (run row30498Orientation.signs 32 0x9083907398a2a9b197b18051ba41b741504140bab0a991b792a7b497549798a597a574a592a581a571a5a975b175a1759075a1b471b49174a954a154b7627562b05254714051ba41712095b754b7b49774a582a5ba75b475b175a175b765b26576a275a265a270a250a2a082a072)) = box30498_11_gram47_run0 := by decide +kernel

private def box30498_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram47_run0.bind (run row30498Orientation.signs 23 0x9083907398a2a9b197b18051ba41b741504140bab0a991b792a7b497549798a597a574a592a581a571a5a975b175))).map Grid.toRows)
private def box30498_11_gram47_run32 : Option (Grid 12) := box30498_11_gram47_run32Rows.map Grid.ofRows
private theorem box30498_11_gram47_run32_eq : (box30498_11_gram47_run0.bind (run row30498Orientation.signs 23 0x9083907398a2a9b197b18051ba41b741504140bab0a991b792a7b497549798a597a574a592a581a571a5a975b175)) = box30498_11_gram47_run32 := by decide +kernel

private theorem box30498_11_gram47_run : box30498_11_gram46_left.bind (run row30498Orientation.signs 55 0x9083907398a2a9b197b18051ba41b741504140bab0a991b792a7b497549798a597a574a592a581a571a5a975b175a1759075a1b471b49174a954a154b7627562b05254714051ba41712095b754b7b49774a582a5ba75b475b175a175b765b26576a275a265a270a250a2a082a072) = box30498_11_gram47_run32 :=
  run_from_eq row30498Orientation.signs 32 23 0x9083907398a2a9b197b18051ba41b741504140bab0a991b792a7b497549798a597a574a592a581a571a5a975b175a1759075a1b471b49174a954a154b7627562b05254714051ba41712095b754b7b49774a582a5ba75b475b175a175b765b26576a275a265a270a250a2a082a072 box30498_11_gram47_run0_eq (box30498_11_gram47_run32_eq)

def box30498_11_gram47 : Tree 12 := .close 55 0x9083907398a2a9b197b18051ba41b741504140bab0a991b792a7b497549798a597a574a592a581a571a5a975b175a1759075a1b471b49174a954a154b7627562b05254714051ba41712095b754b7b49774a582a5ba75b475b175a175b765b26576a275a265a270a250a2a082a072
private theorem box30498_11_gram47_checked : box30498_11_gram47.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram47_run (by decide +kernel)

private def box30498_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram46_right.bind (run row30498Orientation.signs 32 0x7195917571b495a491a4b79497545471b741712095b7b497549797a574a571a5a975b475b175a175a1b4a954a15470a2a082ba62b76275625471712095b754b7b49774a582a521a5b475b175b765b26576a275a265a270a254717120))).map Grid.toRows)
private def box30498_11_gram48_run0 : Option (Grid 12) := box30498_11_gram48_run0Rows.map Grid.ofRows
private theorem box30498_11_gram48_run0_eq : (box30498_11_gram46_right.bind (run row30498Orientation.signs 32 0x7195917571b495a491a4b79497545471b741712095b7b497549797a574a571a5a975b475b175a175a1b4a954a15470a2a082ba62b76275625471712095b754b7b49774a582a521a5b475b175b765b26576a275a265a270a254717120)) = box30498_11_gram48_run0 := by decide +kernel

private def box30498_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram48_run0.bind (run row30498Orientation.signs 14 0x7195917571b495a491a4b79497545471b741712095b7b497549797a5))).map Grid.toRows)
private def box30498_11_gram48_run32 : Option (Grid 12) := box30498_11_gram48_run32Rows.map Grid.ofRows
private theorem box30498_11_gram48_run32_eq : (box30498_11_gram48_run0.bind (run row30498Orientation.signs 14 0x7195917571b495a491a4b79497545471b741712095b7b497549797a5)) = box30498_11_gram48_run32 := by decide +kernel

private theorem box30498_11_gram48_run : box30498_11_gram46_right.bind (run row30498Orientation.signs 46 0x7195917571b495a491a4b79497545471b741712095b7b497549797a574a571a5a975b475b175a175a1b4a954a15470a2a082ba62b76275625471712095b754b7b49774a582a521a5b475b175b765b26576a275a265a270a254717120) = box30498_11_gram48_run32 :=
  run_from_eq row30498Orientation.signs 32 14 0x7195917571b495a491a4b79497545471b741712095b7b497549797a574a571a5a975b475b175a175a1b4a954a15470a2a082ba62b76275625471712095b754b7b49774a582a521a5b475b175b765b26576a275a265a270a254717120 box30498_11_gram48_run0_eq (box30498_11_gram48_run32_eq)

def box30498_11_gram48 : Tree 12 := .close 46 0x7195917571b495a491a4b79497545471b741712095b7b497549797a574a571a5a975b475b175a175a1b4a954a15470a2a082ba62b76275625471712095b754b7b49774a582a521a5b475b175b765b26576a275a265a270a254717120
private theorem box30498_11_gram48_checked : box30498_11_gram48.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram48_run (by decide +kernel)

def box30498_11_gram46 : Tree 12 := .split 28 0x74a521a5a194547174a591755471712074a521a5a975a175a1545471712095b770a2a082b76275622150b7a574a5b2a582a5b26565a250a2 2 10 (-87066100680975) box30498_11_gram47 box30498_11_gram48
private theorem box30498_11_gram46_checked : box30498_11_gram46.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram46_run box30498_11_gram46_left_eq box30498_11_gram46_right_eq box30498_11_gram47_checked box30498_11_gram48_checked

def box30498_11_gram44 : Tree 12 := .split 16 0x547174a554717120215070a250a2a0826072b7627562b2a582a576a265a2a072 5 10 (70895121175413) box30498_11_gram45 box30498_11_gram46
private theorem box30498_11_gram44_checked : box30498_11_gram44.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram44_run box30498_11_gram44_left_eq box30498_11_gram44_right_eq box30498_11_gram45_checked box30498_11_gram46_checked

private def box30498_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram43_right.bind (run row30498Orientation.signs 2 0x215050a2))).map Grid.toRows)
private def box30498_11_gram49_run0 : Option (Grid 12) := box30498_11_gram49_run0Rows.map Grid.ofRows
private theorem box30498_11_gram49_run0_eq : (box30498_11_gram43_right.bind (run row30498Orientation.signs 2 0x215050a2)) = box30498_11_gram49_run0 := by decide +kernel

private theorem box30498_11_gram49_run : box30498_11_gram43_right.bind (run row30498Orientation.signs 2 0x215050a2) = box30498_11_gram49_run0 :=
  box30498_11_gram49_run0_eq

private def box30498_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram49_run0 0 0 5 10 (70895121175413) false).map Grid.toRows)
private def box30498_11_gram49_left : Option (Grid 12) := box30498_11_gram49_leftRows.map Grid.ofRows
private theorem box30498_11_gram49_left_eq : splitChild? row30498Orientation.signs box30498_11_gram49_run0 0 0 5 10 (70895121175413) false = box30498_11_gram49_left := by decide +kernel

private def box30498_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram49_run0 0 0 5 10 (70895121175413) true).map Grid.toRows)
private def box30498_11_gram49_right : Option (Grid 12) := box30498_11_gram49_rightRows.map Grid.ofRows
private theorem box30498_11_gram49_right_eq : splitChild? row30498Orientation.signs box30498_11_gram49_run0 0 0 5 10 (70895121175413) true = box30498_11_gram49_right := by decide +kernel

private def box30498_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram49_left.bind (run row30498Orientation.signs 7 0x5471712070a2b7627562b26565a2))).map Grid.toRows)
private def box30498_11_gram50_run0 : Option (Grid 12) := box30498_11_gram50_run0Rows.map Grid.ofRows
private theorem box30498_11_gram50_run0_eq : (box30498_11_gram49_left.bind (run row30498Orientation.signs 7 0x5471712070a2b7627562b26565a2)) = box30498_11_gram50_run0 := by decide +kernel

private theorem box30498_11_gram50_run : box30498_11_gram49_left.bind (run row30498Orientation.signs 7 0x5471712070a2b7627562b26565a2) = box30498_11_gram50_run0 :=
  box30498_11_gram50_run0_eq

private def box30498_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram50_run0 0 0 2 10 (-75871531539907) false).map Grid.toRows)
private def box30498_11_gram50_left : Option (Grid 12) := box30498_11_gram50_leftRows.map Grid.ofRows
private theorem box30498_11_gram50_left_eq : splitChild? row30498Orientation.signs box30498_11_gram50_run0 0 0 2 10 (-75871531539907) false = box30498_11_gram50_left := by decide +kernel

private def box30498_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram50_run0 0 0 2 10 (-75871531539907) true).map Grid.toRows)
private def box30498_11_gram50_right : Option (Grid 12) := box30498_11_gram50_rightRows.map Grid.ofRows
private theorem box30498_11_gram50_right_eq : splitChild? row30498Orientation.signs box30498_11_gram50_run0 0 0 2 10 (-75871531539907) true = box30498_11_gram50_right := by decide +kernel

private def box30498_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram50_left.bind (run row30498Orientation.signs 32 0x719591b471b495a491a4b794a19497545471712095b7b49774a5a975b475b175917571b470a2a082b76275625471712095b754b7b49774a582a5b175b765b26576a275a265a270a2a082a152))).map Grid.toRows)
private def box30498_11_gram51_run0 : Option (Grid 12) := box30498_11_gram51_run0Rows.map Grid.ofRows
private theorem box30498_11_gram51_run0_eq : (box30498_11_gram50_left.bind (run row30498Orientation.signs 32 0x719591b471b495a491a4b794a19497545471712095b7b49774a5a975b475b175917571b470a2a082b76275625471712095b754b7b49774a582a5b175b765b26576a275a265a270a2a082a152)) = box30498_11_gram51_run0 := by decide +kernel

private def box30498_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram51_run0.bind (run row30498Orientation.signs 6 0x719591b471b495a491a4b794))).map Grid.toRows)
private def box30498_11_gram51_run32 : Option (Grid 12) := box30498_11_gram51_run32Rows.map Grid.ofRows
private theorem box30498_11_gram51_run32_eq : (box30498_11_gram51_run0.bind (run row30498Orientation.signs 6 0x719591b471b495a491a4b794)) = box30498_11_gram51_run32 := by decide +kernel

private theorem box30498_11_gram51_run : box30498_11_gram50_left.bind (run row30498Orientation.signs 38 0x719591b471b495a491a4b794a19497545471712095b7b49774a5a975b475b175917571b470a2a082b76275625471712095b754b7b49774a582a5b175b765b26576a275a265a270a2a082a152) = box30498_11_gram51_run32 :=
  run_from_eq row30498Orientation.signs 32 6 0x719591b471b495a491a4b794a19497545471712095b7b49774a5a975b475b175917571b470a2a082b76275625471712095b754b7b49774a582a5b175b765b26576a275a265a270a2a082a152 box30498_11_gram51_run0_eq (box30498_11_gram51_run32_eq)

def box30498_11_gram51 : Tree 12 := .close 38 0x719591b471b495a491a4b794a19497545471712095b7b49774a5a975b475b175917571b470a2a082b76275625471712095b754b7b49774a582a5b175b765b26576a275a265a270a2a082a152
private theorem box30498_11_gram51_checked : box30498_11_gram51.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram51_run (by decide +kernel)

private def box30498_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram50_right.bind (run row30498Orientation.signs 28 0x7195917591a4a15471545471712095b7549774a5a975b762756254712150712095b754b7b49774a5b765b26576a275a265a270a250a2a152))).map Grid.toRows)
private def box30498_11_gram52_run0 : Option (Grid 12) := box30498_11_gram52_run0Rows.map Grid.ofRows
private theorem box30498_11_gram52_run0_eq : (box30498_11_gram50_right.bind (run row30498Orientation.signs 28 0x7195917591a4a15471545471712095b7549774a5a975b762756254712150712095b754b7b49774a5b765b26576a275a265a270a250a2a152)) = box30498_11_gram52_run0 := by decide +kernel

private theorem box30498_11_gram52_run : box30498_11_gram50_right.bind (run row30498Orientation.signs 28 0x7195917591a4a15471545471712095b7549774a5a975b762756254712150712095b754b7b49774a5b765b26576a275a265a270a250a2a152) = box30498_11_gram52_run0 :=
  box30498_11_gram52_run0_eq

def box30498_11_gram52 : Tree 12 := .close 28 0x7195917591a4a15471545471712095b7549774a5a975b762756254712150712095b754b7b49774a5b765b26576a275a265a270a250a2a152
private theorem box30498_11_gram52_checked : box30498_11_gram52.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram52_run (by decide +kernel)

def box30498_11_gram50 : Tree 12 := .split 7 0x5471712070a2b7627562b26565a2 2 10 (-75871531539907) box30498_11_gram51 box30498_11_gram52
private theorem box30498_11_gram50_checked : box30498_11_gram50.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram49_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram50_run box30498_11_gram50_left_eq box30498_11_gram50_right_eq box30498_11_gram51_checked box30498_11_gram52_checked

private def box30498_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram49_right.bind (run row30498Orientation.signs 15 0x5471712074a521a5a1545471712070a2a082b762756282a5b26565a2a152))).map Grid.toRows)
private def box30498_11_gram53_run0 : Option (Grid 12) := box30498_11_gram53_run0Rows.map Grid.ofRows
private theorem box30498_11_gram53_run0_eq : (box30498_11_gram49_right.bind (run row30498Orientation.signs 15 0x5471712074a521a5a1545471712070a2a082b762756282a5b26565a2a152)) = box30498_11_gram53_run0 := by decide +kernel

private theorem box30498_11_gram53_run : box30498_11_gram49_right.bind (run row30498Orientation.signs 15 0x5471712074a521a5a1545471712070a2a082b762756282a5b26565a2a152) = box30498_11_gram53_run0 :=
  box30498_11_gram53_run0_eq

private def box30498_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram53_run0 0 0 2 10 (-75871531539907) false).map Grid.toRows)
private def box30498_11_gram53_left : Option (Grid 12) := box30498_11_gram53_leftRows.map Grid.ofRows
private theorem box30498_11_gram53_left_eq : splitChild? row30498Orientation.signs box30498_11_gram53_run0 0 0 2 10 (-75871531539907) false = box30498_11_gram53_left := by decide +kernel

private def box30498_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram53_run0 0 0 2 10 (-75871531539907) true).map Grid.toRows)
private def box30498_11_gram53_right : Option (Grid 12) := box30498_11_gram53_rightRows.map Grid.ofRows
private theorem box30498_11_gram53_right_eq : splitChild? row30498Orientation.signs box30498_11_gram53_run0 0 0 2 10 (-75871531539907) true = box30498_11_gram53_right := by decide +kernel

private def box30498_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram53_left.bind (run row30498Orientation.signs 32 0xa08550a4a054547140515041712050a854b7b49774a571a540a5b795b4759574a154a05470a2b7915471a0514051504195b7549797a574a571a540a5a1b491a4a954a1545471405195b7b497549774a5a975b475b17571b4807387a2ba62b7625471712095b754b7b49774a582a5b175b765b26576a275a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_11_gram54_run0 : Option (Grid 12) := box30498_11_gram54_run0Rows.map Grid.ofRows
private theorem box30498_11_gram54_run0_eq : (box30498_11_gram53_left.bind (run row30498Orientation.signs 32 0xa08550a4a054547140515041712050a854b7b49774a571a540a5b795b4759574a154a05470a2b7915471a0514051504195b7549797a574a571a540a5a1b491a4a954a1545471405195b7b497549774a5a975b475b17571b4807387a2ba62b7625471712095b754b7b49774a582a5b175b765b26576a275a265a270a250a2a082a072)) = box30498_11_gram54_run0 := by decide +kernel

private def box30498_11_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram54_run0.bind (run row30498Orientation.signs 32 0xa08550a4a054547140515041712050a854b7b49774a571a540a5b795b4759574a154a05470a2b7915471a0514051504195b7549797a574a571a540a5a1b491a4a954))).map Grid.toRows)
private def box30498_11_gram54_run32 : Option (Grid 12) := box30498_11_gram54_run32Rows.map Grid.ofRows
private theorem box30498_11_gram54_run32_eq : (box30498_11_gram54_run0.bind (run row30498Orientation.signs 32 0xa08550a4a054547140515041712050a854b7b49774a571a540a5b795b4759574a154a05470a2b7915471a0514051504195b7549797a574a571a540a5a1b491a4a954)) = box30498_11_gram54_run32 := by decide +kernel

private def box30498_11_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram54_run32.bind (run row30498Orientation.signs 1 0xa085))).map Grid.toRows)
private def box30498_11_gram54_run64 : Option (Grid 12) := box30498_11_gram54_run64Rows.map Grid.ofRows
private theorem box30498_11_gram54_run64_eq : (box30498_11_gram54_run32.bind (run row30498Orientation.signs 1 0xa085)) = box30498_11_gram54_run64 := by decide +kernel

private theorem box30498_11_gram54_run : box30498_11_gram53_left.bind (run row30498Orientation.signs 65 0xa08550a4a054547140515041712050a854b7b49774a571a540a5b795b4759574a154a05470a2b7915471a0514051504195b7549797a574a571a540a5a1b491a4a954a1545471405195b7b497549774a5a975b475b17571b4807387a2ba62b7625471712095b754b7b49774a582a5b175b765b26576a275a265a270a250a2a082a072) = box30498_11_gram54_run64 :=
  run_from_eq row30498Orientation.signs 32 33 0xa08550a4a054547140515041712050a854b7b49774a571a540a5b795b4759574a154a05470a2b7915471a0514051504195b7549797a574a571a540a5a1b491a4a954a1545471405195b7b497549774a5a975b475b17571b4807387a2ba62b7625471712095b754b7b49774a582a5b175b765b26576a275a265a270a250a2a082a072 box30498_11_gram54_run0_eq (run_from_eq row30498Orientation.signs 32 1 0xa08550a4a054547140515041712050a854b7b49774a571a540a5b795b4759574a154a05470a2b7915471a0514051504195b7549797a574a571a540a5a1b491a4a954 box30498_11_gram54_run32_eq (box30498_11_gram54_run64_eq))

def box30498_11_gram54 : Tree 12 := .close 65 0xa08550a4a054547140515041712050a854b7b49774a571a540a5b795b4759574a154a05470a2b7915471a0514051504195b7549797a574a571a540a5a1b491a4a954a1545471405195b7b497549774a5a975b475b17571b4807387a2ba62b7625471712095b754b7b49774a582a5b175b765b26576a275a265a270a250a2a082a072
private theorem box30498_11_gram54_checked : box30498_11_gram54.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram54_run (by decide +kernel)

private def box30498_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram53_right.bind (run row30498Orientation.signs 32 0x321031b932a831a8b3a7ba97a39797a696b581a521a5ba95b7959675b17595a491a4a194a954915495715471812071b995b7549797a574a571a521a5a975b175a1b491a4a194a9545471712095b7b4975497a38774a5a975b175917571b470a2a082ba62b76275625471712095b754b7b49774a582a521a5b475b175b765b265807387a276a275a265a270a2a152))).map Grid.toRows)
private def box30498_11_gram55_run0 : Option (Grid 12) := box30498_11_gram55_run0Rows.map Grid.ofRows
private theorem box30498_11_gram55_run0_eq : (box30498_11_gram53_right.bind (run row30498Orientation.signs 32 0x321031b932a831a8b3a7ba97a39797a696b581a521a5ba95b7959675b17595a491a4a194a954915495715471812071b995b7549797a574a571a521a5a975b175a1b491a4a194a9545471712095b7b4975497a38774a5a975b175917571b470a2a082ba62b76275625471712095b754b7b49774a582a521a5b475b175b765b265807387a276a275a265a270a2a152)) = box30498_11_gram55_run0 := by decide +kernel

private def box30498_11_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram55_run0.bind (run row30498Orientation.signs 32 0x321031b932a831a8b3a7ba97a39797a696b581a521a5ba95b7959675b17595a491a4a194a954915495715471812071b995b7549797a574a571a521a5a975b175a1b491a4a194a9545471712095b7))).map Grid.toRows)
private def box30498_11_gram55_run32 : Option (Grid 12) := box30498_11_gram55_run32Rows.map Grid.ofRows
private theorem box30498_11_gram55_run32_eq : (box30498_11_gram55_run0.bind (run row30498Orientation.signs 32 0x321031b932a831a8b3a7ba97a39797a696b581a521a5ba95b7959675b17595a491a4a194a954915495715471812071b995b7549797a574a571a521a5a975b175a1b491a4a194a9545471712095b7)) = box30498_11_gram55_run32 := by decide +kernel

private def box30498_11_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram55_run32.bind (run row30498Orientation.signs 7 0x321031b932a831a8b3a7ba97a397))).map Grid.toRows)
private def box30498_11_gram55_run64 : Option (Grid 12) := box30498_11_gram55_run64Rows.map Grid.ofRows
private theorem box30498_11_gram55_run64_eq : (box30498_11_gram55_run32.bind (run row30498Orientation.signs 7 0x321031b932a831a8b3a7ba97a397)) = box30498_11_gram55_run64 := by decide +kernel

private theorem box30498_11_gram55_run : box30498_11_gram53_right.bind (run row30498Orientation.signs 71 0x321031b932a831a8b3a7ba97a39797a696b581a521a5ba95b7959675b17595a491a4a194a954915495715471812071b995b7549797a574a571a521a5a975b175a1b491a4a194a9545471712095b7b4975497a38774a5a975b175917571b470a2a082ba62b76275625471712095b754b7b49774a582a521a5b475b175b765b265807387a276a275a265a270a2a152) = box30498_11_gram55_run64 :=
  run_from_eq row30498Orientation.signs 32 39 0x321031b932a831a8b3a7ba97a39797a696b581a521a5ba95b7959675b17595a491a4a194a954915495715471812071b995b7549797a574a571a521a5a975b175a1b491a4a194a9545471712095b7b4975497a38774a5a975b175917571b470a2a082ba62b76275625471712095b754b7b49774a582a521a5b475b175b765b265807387a276a275a265a270a2a152 box30498_11_gram55_run0_eq (run_from_eq row30498Orientation.signs 32 7 0x321031b932a831a8b3a7ba97a39797a696b581a521a5ba95b7959675b17595a491a4a194a954915495715471812071b995b7549797a574a571a521a5a975b175a1b491a4a194a9545471712095b7 box30498_11_gram55_run32_eq (box30498_11_gram55_run64_eq))

def box30498_11_gram55 : Tree 12 := .close 71 0x321031b932a831a8b3a7ba97a39797a696b581a521a5ba95b7959675b17595a491a4a194a954915495715471812071b995b7549797a574a571a521a5a975b175a1b491a4a194a9545471712095b7b4975497a38774a5a975b175917571b470a2a082ba62b76275625471712095b754b7b49774a582a521a5b475b175b765b265807387a276a275a265a270a2a152
private theorem box30498_11_gram55_checked : box30498_11_gram55.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram53_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram55_run (by decide +kernel)

def box30498_11_gram53 : Tree 12 := .split 15 0x5471712074a521a5a1545471712070a2a082b762756282a5b26565a2a152 2 10 (-75871531539907) box30498_11_gram54 box30498_11_gram55
private theorem box30498_11_gram53_checked : box30498_11_gram53.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram49_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram53_run box30498_11_gram53_left_eq box30498_11_gram53_right_eq box30498_11_gram54_checked box30498_11_gram55_checked

def box30498_11_gram49 : Tree 12 := .split 2 0x215050a2 5 10 (70895121175413) box30498_11_gram50 box30498_11_gram53
private theorem box30498_11_gram49_checked : box30498_11_gram49.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram49_run box30498_11_gram49_left_eq box30498_11_gram49_right_eq box30498_11_gram50_checked box30498_11_gram53_checked

def box30498_11_gram43 : Tree 12 := .split 5 0x8762b05265a775a250a2 2 10 (-81468816110441) box30498_11_gram44 box30498_11_gram49
theorem box30498_11_gram43_checked : box30498_11_gram43.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram43_run box30498_11_gram43_left_eq box30498_11_gram43_right_eq box30498_11_gram44_checked box30498_11_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
