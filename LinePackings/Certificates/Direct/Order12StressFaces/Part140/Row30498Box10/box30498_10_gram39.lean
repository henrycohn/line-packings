module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.Bounds

/-! # Gram checks for row 30498 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram38_left.bind (run row30498Orientation.signs 3 0x876265a775a2))).map Grid.toRows)
private def box30498_10_gram39_run0 : Option (Grid 12) := box30498_10_gram39_run0Rows.map Grid.ofRows
private theorem box30498_10_gram39_run0_eq : (box30498_10_gram38_left.bind (run row30498Orientation.signs 3 0x876265a775a2)) = box30498_10_gram39_run0 := by decide +kernel

private theorem box30498_10_gram39_run : box30498_10_gram38_left.bind (run row30498Orientation.signs 3 0x876265a775a2) = box30498_10_gram39_run0 :=
  box30498_10_gram39_run0_eq

private def box30498_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram39_run0 0 0 2 10 (-81005383912853) false).map Grid.toRows)
private def box30498_10_gram39_left : Option (Grid 12) := box30498_10_gram39_leftRows.map Grid.ofRows
private theorem box30498_10_gram39_left_eq : splitChild? row30498Orientation.signs box30498_10_gram39_run0 0 0 2 10 (-81005383912853) false = box30498_10_gram39_left := by decide +kernel

private def box30498_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram39_run0 0 0 2 10 (-81005383912853) true).map Grid.toRows)
private def box30498_10_gram39_right : Option (Grid 12) := box30498_10_gram39_rightRows.map Grid.ofRows
private theorem box30498_10_gram39_right_eq : splitChild? row30498Orientation.signs box30498_10_gram39_run0 0 0 2 10 (-81005383912853) true = box30498_10_gram39_right := by decide +kernel

private def box30498_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram39_left.bind (run row30498Orientation.signs 14 0x54717120215070a250a2a0826072b7627562b2a582a576a265a2a072))).map Grid.toRows)
private def box30498_10_gram40_run0 : Option (Grid 12) := box30498_10_gram40_run0Rows.map Grid.ofRows
private theorem box30498_10_gram40_run0_eq : (box30498_10_gram39_left.bind (run row30498Orientation.signs 14 0x54717120215070a250a2a0826072b7627562b2a582a576a265a2a072)) = box30498_10_gram40_run0 := by decide +kernel

private theorem box30498_10_gram40_run : box30498_10_gram39_left.bind (run row30498Orientation.signs 14 0x54717120215070a250a2a0826072b7627562b2a582a576a265a2a072) = box30498_10_gram40_run0 :=
  box30498_10_gram40_run0_eq

private def box30498_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram40_run0 0 0 5 10 (70799353198144) false).map Grid.toRows)
private def box30498_10_gram40_left : Option (Grid 12) := box30498_10_gram40_leftRows.map Grid.ofRows
private theorem box30498_10_gram40_left_eq : splitChild? row30498Orientation.signs box30498_10_gram40_run0 0 0 5 10 (70799353198144) false = box30498_10_gram40_left := by decide +kernel

private def box30498_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram40_run0 0 0 5 10 (70799353198144) true).map Grid.toRows)
private def box30498_10_gram40_right : Option (Grid 12) := box30498_10_gram40_rightRows.map Grid.ofRows
private theorem box30498_10_gram40_right_eq : splitChild? row30498Orientation.signs box30498_10_gram40_run0 0 0 5 10 (70799353198144) true = box30498_10_gram40_right := by decide +kernel

private def box30498_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram40_left.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a6ba7676b5ba95b795ba75a975b17595749174a954547195b774a571a5b794a1945471549774a5a975b4759175b76575625471712095b7b7a574a521a5a175b765a15465a2))).map Grid.toRows)
private def box30498_10_gram41_run0 : Option (Grid 12) := box30498_10_gram41_run0Rows.map Grid.ofRows
private theorem box30498_10_gram41_run0_eq : (box30498_10_gram40_left.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a6ba7676b5ba95b795ba75a975b17595749174a954547195b774a571a5b794a1945471549774a5a975b4759175b76575625471712095b7b7a574a521a5a175b765a15465a2)) = box30498_10_gram41_run0 := by decide +kernel

private def box30498_10_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram41_run0.bind (run row30498Orientation.signs 7 0x754171b954b7b497b7a6ba7676b5))).map Grid.toRows)
private def box30498_10_gram41_run32 : Option (Grid 12) := box30498_10_gram41_run32Rows.map Grid.ofRows
private theorem box30498_10_gram41_run32_eq : (box30498_10_gram41_run0.bind (run row30498Orientation.signs 7 0x754171b954b7b497b7a6ba7676b5)) = box30498_10_gram41_run32 := by decide +kernel

private theorem box30498_10_gram41_run : box30498_10_gram40_left.bind (run row30498Orientation.signs 39 0x754171b954b7b497b7a6ba7676b5ba95b795ba75a975b17595749174a954547195b774a571a5b794a1945471549774a5a975b4759175b76575625471712095b7b7a574a521a5a175b765a15465a2) = box30498_10_gram41_run32 :=
  run_from_eq row30498Orientation.signs 32 7 0x754171b954b7b497b7a6ba7676b5ba95b795ba75a975b17595749174a954547195b774a571a5b794a1945471549774a5a975b4759175b76575625471712095b7b7a574a521a5a175b765a15465a2 box30498_10_gram41_run0_eq (box30498_10_gram41_run32_eq)

def box30498_10_gram41 : Tree 12 := .close 39 0x754171b954b7b497b7a6ba7676b5ba95b795ba75a975b17595749174a954547195b774a571a5b794a1945471549774a5a975b4759175b76575625471712095b7b7a574a521a5a175b765a15465a2
private theorem box30498_10_gram41_checked : box30498_10_gram41.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram41_run (by decide +kernel)

private def box30498_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram40_right.bind (run row30498Orientation.signs 32 0xa69797a696b576b5b795a9759574a95497839672b7629842547142517120b2a995b754b792a7b49792a696b597a584a574a542a571a5b795a975a1949574a95470a2b76254714251a0517120b2a995b792a7549792a696b597a574a592a571a59175b794a19471949574a95470a25471a051ba60b0a995b7549797a574a571a521a5a975b4759175b065b794a19471949574a95454715041ba60b0a995b7549774a571a590a540a5a975b4759175a1b4b794a19471949574a9545471405195b7b497549774a5b4759175b79471949574547195b7549774a571a5b475b1759175b794a1947194547195b7549774a571a5b4759175b794a19471945471549774a571a5b4759175a194719454717120549774a521a5a975a1759175a15454712150712095b7549787a574a570a250a2a082ba62b7627562b0525471215095b7b7a574a5b2a582a5b765b26565a250a2))).map Grid.toRows)
private def box30498_10_gram42_run0 : Option (Grid 12) := box30498_10_gram42_run0Rows.map Grid.ofRows
private theorem box30498_10_gram42_run0_eq : (box30498_10_gram40_right.bind (run row30498Orientation.signs 32 0xa69797a696b576b5b795a9759574a95497839672b7629842547142517120b2a995b754b792a7b49792a696b597a584a574a542a571a5b795a975a1949574a95470a2b76254714251a0517120b2a995b792a7549792a696b597a574a592a571a59175b794a19471949574a95470a25471a051ba60b0a995b7549797a574a571a521a5a975b4759175b065b794a19471949574a95454715041ba60b0a995b7549774a571a590a540a5a975b4759175a1b4b794a19471949574a9545471405195b7b497549774a5b4759175b79471949574547195b7549774a571a5b475b1759175b794a1947194547195b7549774a571a5b4759175b794a19471945471549774a571a5b4759175a194719454717120549774a521a5a975a1759175a15454712150712095b7549787a574a570a250a2a082ba62b7627562b0525471215095b7b7a574a5b2a582a5b765b26565a250a2)) = box30498_10_gram42_run0 := by decide +kernel

private def box30498_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram42_run0.bind (run row30498Orientation.signs 32 0xa69797a696b576b5b795a9759574a95497839672b7629842547142517120b2a995b754b792a7b49792a696b597a584a574a542a571a5b795a975a1949574a95470a2b76254714251a0517120b2a995b792a7549792a696b597a574a592a571a59175b794a19471949574a95470a25471a051ba60b0a995b7549797a574a571a521a5a975b4759175b065b794a19471949574a95454715041ba60b0a995b7549774a571a590a540a5a975b4759175a1b4b794a19471949574a9545471405195b7b497549774a5b4759175b79471949574547195b7549774a571a5b475b1759175b794a1947194547195b7549774a571a5b4759175b794a19471945471549774a571a5b4759175a194719454717120))).map Grid.toRows)
private def box30498_10_gram42_run32 : Option (Grid 12) := box30498_10_gram42_run32Rows.map Grid.ofRows
private theorem box30498_10_gram42_run32_eq : (box30498_10_gram42_run0.bind (run row30498Orientation.signs 32 0xa69797a696b576b5b795a9759574a95497839672b7629842547142517120b2a995b754b792a7b49792a696b597a584a574a542a571a5b795a975a1949574a95470a2b76254714251a0517120b2a995b792a7549792a696b597a574a592a571a59175b794a19471949574a95470a25471a051ba60b0a995b7549797a574a571a521a5a975b4759175b065b794a19471949574a95454715041ba60b0a995b7549774a571a590a540a5a975b4759175a1b4b794a19471949574a9545471405195b7b497549774a5b4759175b79471949574547195b7549774a571a5b475b1759175b794a1947194547195b7549774a571a5b4759175b794a19471945471549774a571a5b4759175a194719454717120)) = box30498_10_gram42_run32 := by decide +kernel

private def box30498_10_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram42_run32.bind (run row30498Orientation.signs 32 0xa69797a696b576b5b795a9759574a95497839672b7629842547142517120b2a995b754b792a7b49792a696b597a584a574a542a571a5b795a975a1949574a95470a2b76254714251a0517120b2a995b792a7549792a696b597a574a592a571a59175b794a19471949574a95470a25471a051ba60b0a995b7549797a574a571a521a5a975b4759175b065b794a19471949574a95454715041ba60b0a995b7549774a571a590a540a5a975b4759175a1b4b794a19471949574a9545471405195b7b497549774a5b4759175b7947194))).map Grid.toRows)
private def box30498_10_gram42_run64 : Option (Grid 12) := box30498_10_gram42_run64Rows.map Grid.ofRows
private theorem box30498_10_gram42_run64_eq : (box30498_10_gram42_run32.bind (run row30498Orientation.signs 32 0xa69797a696b576b5b795a9759574a95497839672b7629842547142517120b2a995b754b792a7b49792a696b597a584a574a542a571a5b795a975a1949574a95470a2b76254714251a0517120b2a995b792a7549792a696b597a574a592a571a59175b794a19471949574a95470a25471a051ba60b0a995b7549797a574a571a521a5a975b4759175b065b794a19471949574a95454715041ba60b0a995b7549774a571a590a540a5a975b4759175a1b4b794a19471949574a9545471405195b7b497549774a5b4759175b7947194)) = box30498_10_gram42_run64 := by decide +kernel

private def box30498_10_gram42_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram42_run64.bind (run row30498Orientation.signs 32 0xa69797a696b576b5b795a9759574a95497839672b7629842547142517120b2a995b754b792a7b49792a696b597a584a574a542a571a5b795a975a1949574a95470a2b76254714251a0517120b2a995b792a7549792a696b597a574a592a571a59175b794a19471949574a95470a25471a051ba60b0a995b7549797a574a571a521a5a975b4759175b065b794a194))).map Grid.toRows)
private def box30498_10_gram42_run96 : Option (Grid 12) := box30498_10_gram42_run96Rows.map Grid.ofRows
private theorem box30498_10_gram42_run96_eq : (box30498_10_gram42_run64.bind (run row30498Orientation.signs 32 0xa69797a696b576b5b795a9759574a95497839672b7629842547142517120b2a995b754b792a7b49792a696b597a584a574a542a571a5b795a975a1949574a95470a2b76254714251a0517120b2a995b792a7549792a696b597a574a592a571a59175b794a19471949574a95470a25471a051ba60b0a995b7549797a574a571a521a5a975b4759175b065b794a194)) = box30498_10_gram42_run96 := by decide +kernel

private def box30498_10_gram42_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram42_run96.bind (run row30498Orientation.signs 32 0xa69797a696b576b5b795a9759574a95497839672b7629842547142517120b2a995b754b792a7b49792a696b597a584a574a542a571a5b795a975a1949574a95470a2b76254714251a0517120b2a9))).map Grid.toRows)
private def box30498_10_gram42_run128 : Option (Grid 12) := box30498_10_gram42_run128Rows.map Grid.ofRows
private theorem box30498_10_gram42_run128_eq : (box30498_10_gram42_run96.bind (run row30498Orientation.signs 32 0xa69797a696b576b5b795a9759574a95497839672b7629842547142517120b2a995b754b792a7b49792a696b597a584a574a542a571a5b795a975a1949574a95470a2b76254714251a0517120b2a9)) = box30498_10_gram42_run128 := by decide +kernel

private def box30498_10_gram42_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram42_run128.bind (run row30498Orientation.signs 7 0xa69797a696b576b5b795a9759574))).map Grid.toRows)
private def box30498_10_gram42_run160 : Option (Grid 12) := box30498_10_gram42_run160Rows.map Grid.ofRows
private theorem box30498_10_gram42_run160_eq : (box30498_10_gram42_run128.bind (run row30498Orientation.signs 7 0xa69797a696b576b5b795a9759574)) = box30498_10_gram42_run160 := by decide +kernel

private theorem box30498_10_gram42_run : box30498_10_gram40_right.bind (run row30498Orientation.signs 167 0xa69797a696b576b5b795a9759574a95497839672b7629842547142517120b2a995b754b792a7b49792a696b597a584a574a542a571a5b795a975a1949574a95470a2b76254714251a0517120b2a995b792a7549792a696b597a574a592a571a59175b794a19471949574a95470a25471a051ba60b0a995b7549797a574a571a521a5a975b4759175b065b794a19471949574a95454715041ba60b0a995b7549774a571a590a540a5a975b4759175a1b4b794a19471949574a9545471405195b7b497549774a5b4759175b79471949574547195b7549774a571a5b475b1759175b794a1947194547195b7549774a571a5b4759175b794a19471945471549774a571a5b4759175a194719454717120549774a521a5a975a1759175a15454712150712095b7549787a574a570a250a2a082ba62b7627562b0525471215095b7b7a574a5b2a582a5b765b26565a250a2) = box30498_10_gram42_run160 :=
  run_from_eq row30498Orientation.signs 32 135 0xa69797a696b576b5b795a9759574a95497839672b7629842547142517120b2a995b754b792a7b49792a696b597a584a574a542a571a5b795a975a1949574a95470a2b76254714251a0517120b2a995b792a7549792a696b597a574a592a571a59175b794a19471949574a95470a25471a051ba60b0a995b7549797a574a571a521a5a975b4759175b065b794a19471949574a95454715041ba60b0a995b7549774a571a590a540a5a975b4759175a1b4b794a19471949574a9545471405195b7b497549774a5b4759175b79471949574547195b7549774a571a5b475b1759175b794a1947194547195b7549774a571a5b4759175b794a19471945471549774a571a5b4759175a194719454717120549774a521a5a975a1759175a15454712150712095b7549787a574a570a250a2a082ba62b7627562b0525471215095b7b7a574a5b2a582a5b765b26565a250a2 box30498_10_gram42_run0_eq (run_from_eq row30498Orientation.signs 32 103 0xa69797a696b576b5b795a9759574a95497839672b7629842547142517120b2a995b754b792a7b49792a696b597a584a574a542a571a5b795a975a1949574a95470a2b76254714251a0517120b2a995b792a7549792a696b597a574a592a571a59175b794a19471949574a95470a25471a051ba60b0a995b7549797a574a571a521a5a975b4759175b065b794a19471949574a95454715041ba60b0a995b7549774a571a590a540a5a975b4759175a1b4b794a19471949574a9545471405195b7b497549774a5b4759175b79471949574547195b7549774a571a5b475b1759175b794a1947194547195b7549774a571a5b4759175b794a19471945471549774a571a5b4759175a194719454717120 box30498_10_gram42_run32_eq (run_from_eq row30498Orientation.signs 32 71 0xa69797a696b576b5b795a9759574a95497839672b7629842547142517120b2a995b754b792a7b49792a696b597a584a574a542a571a5b795a975a1949574a95470a2b76254714251a0517120b2a995b792a7549792a696b597a574a592a571a59175b794a19471949574a95470a25471a051ba60b0a995b7549797a574a571a521a5a975b4759175b065b794a19471949574a95454715041ba60b0a995b7549774a571a590a540a5a975b4759175a1b4b794a19471949574a9545471405195b7b497549774a5b4759175b7947194 box30498_10_gram42_run64_eq (run_from_eq row30498Orientation.signs 32 39 0xa69797a696b576b5b795a9759574a95497839672b7629842547142517120b2a995b754b792a7b49792a696b597a584a574a542a571a5b795a975a1949574a95470a2b76254714251a0517120b2a995b792a7549792a696b597a574a592a571a59175b794a19471949574a95470a25471a051ba60b0a995b7549797a574a571a521a5a975b4759175b065b794a194 box30498_10_gram42_run96_eq (run_from_eq row30498Orientation.signs 32 7 0xa69797a696b576b5b795a9759574a95497839672b7629842547142517120b2a995b754b792a7b49792a696b597a584a574a542a571a5b795a975a1949574a95470a2b76254714251a0517120b2a9 box30498_10_gram42_run128_eq (box30498_10_gram42_run160_eq)))))

def box30498_10_gram42 : Tree 12 := .close 167 0xa69797a696b576b5b795a9759574a95497839672b7629842547142517120b2a995b754b792a7b49792a696b597a584a574a542a571a5b795a975a1949574a95470a2b76254714251a0517120b2a995b792a7549792a696b597a574a592a571a59175b794a19471949574a95470a25471a051ba60b0a995b7549797a574a571a521a5a975b4759175b065b794a19471949574a95454715041ba60b0a995b7549774a571a590a540a5a975b4759175a1b4b794a19471949574a9545471405195b7b497549774a5b4759175b79471949574547195b7549774a571a5b475b1759175b794a1947194547195b7549774a571a5b4759175b794a19471945471549774a571a5b4759175a194719454717120549774a521a5a975a1759175a15454712150712095b7549787a574a570a250a2a082ba62b7627562b0525471215095b7b7a574a5b2a582a5b765b26565a250a2
private theorem box30498_10_gram42_checked : box30498_10_gram42.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram42_run (by decide +kernel)

def box30498_10_gram40 : Tree 12 := .split 14 0x54717120215070a250a2a0826072b7627562b2a582a576a265a2a072 5 10 (70799353198144) box30498_10_gram41 box30498_10_gram42
private theorem box30498_10_gram40_checked : box30498_10_gram40.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram40_run box30498_10_gram40_left_eq box30498_10_gram40_right_eq box30498_10_gram41_checked box30498_10_gram42_checked

private def box30498_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram39_right.bind (run row30498Orientation.signs 7 0xb7622150b26576a265a250a2a072))).map Grid.toRows)
private def box30498_10_gram43_run0 : Option (Grid 12) := box30498_10_gram43_run0Rows.map Grid.ofRows
private theorem box30498_10_gram43_run0_eq : (box30498_10_gram39_right.bind (run row30498Orientation.signs 7 0xb7622150b26576a265a250a2a072)) = box30498_10_gram43_run0 := by decide +kernel

private theorem box30498_10_gram43_run : box30498_10_gram39_right.bind (run row30498Orientation.signs 7 0xb7622150b26576a265a250a2a072) = box30498_10_gram43_run0 :=
  box30498_10_gram43_run0_eq

private def box30498_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram43_run0 0 0 5 10 (70799353198144) false).map Grid.toRows)
private def box30498_10_gram43_left : Option (Grid 12) := box30498_10_gram43_leftRows.map Grid.ofRows
private theorem box30498_10_gram43_left_eq : splitChild? row30498Orientation.signs box30498_10_gram43_run0 0 0 5 10 (70799353198144) false = box30498_10_gram43_left := by decide +kernel

private def box30498_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram43_run0 0 0 5 10 (70799353198144) true).map Grid.toRows)
private def box30498_10_gram43_right : Option (Grid 12) := box30498_10_gram43_rightRows.map Grid.ofRows
private theorem box30498_10_gram43_right_eq : splitChild? row30498Orientation.signs box30498_10_gram43_run0 0 0 5 10 (70799353198144) true = box30498_10_gram43_right := by decide +kernel

private def box30498_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram43_left.bind (run row30498Orientation.signs 32 0xa975b475b7947194547195b7549774a5b4759175b794547195b7549774a571a5b475b794a154547195b7549774a571a5b475b794a154547195b7549774a571a5b475547174a5a1545471b761712095b7b76570a2a0827562615282a521a565a2a152))).map Grid.toRows)
private def box30498_10_gram44_run0 : Option (Grid 12) := box30498_10_gram44_run0Rows.map Grid.ofRows
private theorem box30498_10_gram44_run0_eq : (box30498_10_gram43_left.bind (run row30498Orientation.signs 32 0xa975b475b7947194547195b7549774a5b4759175b794547195b7549774a571a5b475b794a154547195b7549774a571a5b475b794a154547195b7549774a571a5b475547174a5a1545471b761712095b7b76570a2a0827562615282a521a565a2a152)) = box30498_10_gram44_run0 := by decide +kernel

private def box30498_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram44_run0.bind (run row30498Orientation.signs 17 0xa975b475b7947194547195b7549774a5b4759175b794547195b7549774a571a5b475))).map Grid.toRows)
private def box30498_10_gram44_run32 : Option (Grid 12) := box30498_10_gram44_run32Rows.map Grid.ofRows
private theorem box30498_10_gram44_run32_eq : (box30498_10_gram44_run0.bind (run row30498Orientation.signs 17 0xa975b475b7947194547195b7549774a5b4759175b794547195b7549774a571a5b475)) = box30498_10_gram44_run32 := by decide +kernel

private theorem box30498_10_gram44_run : box30498_10_gram43_left.bind (run row30498Orientation.signs 49 0xa975b475b7947194547195b7549774a5b4759175b794547195b7549774a571a5b475b794a154547195b7549774a571a5b475b794a154547195b7549774a571a5b475547174a5a1545471b761712095b7b76570a2a0827562615282a521a565a2a152) = box30498_10_gram44_run32 :=
  run_from_eq row30498Orientation.signs 32 17 0xa975b475b7947194547195b7549774a5b4759175b794547195b7549774a571a5b475b794a154547195b7549774a571a5b475b794a154547195b7549774a571a5b475547174a5a1545471b761712095b7b76570a2a0827562615282a521a565a2a152 box30498_10_gram44_run0_eq (box30498_10_gram44_run32_eq)

private def box30498_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram44_run32 0 0 2 10 (-75345417407993) false).map Grid.toRows)
private def box30498_10_gram44_left : Option (Grid 12) := box30498_10_gram44_leftRows.map Grid.ofRows
private theorem box30498_10_gram44_left_eq : splitChild? row30498Orientation.signs box30498_10_gram44_run32 0 0 2 10 (-75345417407993) false = box30498_10_gram44_left := by decide +kernel

private def box30498_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram44_run32 0 0 2 10 (-75345417407993) true).map Grid.toRows)
private def box30498_10_gram44_right : Option (Grid 12) := box30498_10_gram44_rightRows.map Grid.ofRows
private theorem box30498_10_gram44_right_eq : splitChild? row30498Orientation.signs box30498_10_gram44_run32 0 0 2 10 (-75345417407993) true = box30498_10_gram44_right := by decide +kernel

private def box30498_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram44_left.bind (run row30498Orientation.signs 13 0x754171b954b7b49774a5b175b76591a4b79476a275a265a2a152))).map Grid.toRows)
private def box30498_10_gram45_run0 : Option (Grid 12) := box30498_10_gram45_run0Rows.map Grid.ofRows
private theorem box30498_10_gram45_run0_eq : (box30498_10_gram44_left.bind (run row30498Orientation.signs 13 0x754171b954b7b49774a5b175b76591a4b79476a275a265a2a152)) = box30498_10_gram45_run0 := by decide +kernel

private theorem box30498_10_gram45_run : box30498_10_gram44_left.bind (run row30498Orientation.signs 13 0x754171b954b7b49774a5b175b76591a4b79476a275a265a2a152) = box30498_10_gram45_run0 :=
  box30498_10_gram45_run0_eq

def box30498_10_gram45 : Tree 12 := .close 13 0x754171b954b7b49774a5b175b76591a4b79476a275a265a2a152
private theorem box30498_10_gram45_checked : box30498_10_gram45.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram45_run (by decide +kernel)

private def box30498_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram44_right.bind (run row30498Orientation.signs 13 0x754171b954b7b49774a5b175b76591a4b79475a265a2a1525471))).map Grid.toRows)
private def box30498_10_gram46_run0 : Option (Grid 12) := box30498_10_gram46_run0Rows.map Grid.ofRows
private theorem box30498_10_gram46_run0_eq : (box30498_10_gram44_right.bind (run row30498Orientation.signs 13 0x754171b954b7b49774a5b175b76591a4b79475a265a2a1525471)) = box30498_10_gram46_run0 := by decide +kernel

private theorem box30498_10_gram46_run : box30498_10_gram44_right.bind (run row30498Orientation.signs 13 0x754171b954b7b49774a5b175b76591a4b79475a265a2a1525471) = box30498_10_gram46_run0 :=
  box30498_10_gram46_run0_eq

def box30498_10_gram46 : Tree 12 := .close 13 0x754171b954b7b49774a5b175b76591a4b79475a265a2a1525471
private theorem box30498_10_gram46_checked : box30498_10_gram46.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram46_run (by decide +kernel)

def box30498_10_gram44 : Tree 12 := .split 49 0xa975b475b7947194547195b7549774a5b4759175b794547195b7549774a571a5b475b794a154547195b7549774a571a5b475b794a154547195b7549774a571a5b475547174a5a1545471b761712095b7b76570a2a0827562615282a521a565a2a152 2 10 (-75345417407993) box30498_10_gram45 box30498_10_gram46
private theorem box30498_10_gram44_checked : box30498_10_gram44.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram44_run box30498_10_gram44_left_eq box30498_10_gram44_right_eq box30498_10_gram45_checked box30498_10_gram46_checked

private def box30498_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram43_right.bind (run row30498Orientation.signs 14 0x5471712074a521a5a1545471712070a2a082756282a521a565a2a152))).map Grid.toRows)
private def box30498_10_gram47_run0 : Option (Grid 12) := box30498_10_gram47_run0Rows.map Grid.ofRows
private theorem box30498_10_gram47_run0_eq : (box30498_10_gram43_right.bind (run row30498Orientation.signs 14 0x5471712074a521a5a1545471712070a2a082756282a521a565a2a152)) = box30498_10_gram47_run0 := by decide +kernel

private theorem box30498_10_gram47_run : box30498_10_gram43_right.bind (run row30498Orientation.signs 14 0x5471712074a521a5a1545471712070a2a082756282a521a565a2a152) = box30498_10_gram47_run0 :=
  box30498_10_gram47_run0_eq

private def box30498_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram47_run0 0 0 2 10 (-75345417407993) false).map Grid.toRows)
private def box30498_10_gram47_left : Option (Grid 12) := box30498_10_gram47_leftRows.map Grid.ofRows
private theorem box30498_10_gram47_left_eq : splitChild? row30498Orientation.signs box30498_10_gram47_run0 0 0 2 10 (-75345417407993) false = box30498_10_gram47_left := by decide +kernel

private def box30498_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram47_run0 0 0 2 10 (-75345417407993) true).map Grid.toRows)
private def box30498_10_gram47_right : Option (Grid 12) := box30498_10_gram47_rightRows.map Grid.ofRows
private theorem box30498_10_gram47_right_eq : splitChild? row30498Orientation.signs box30498_10_gram47_run0 0 0 2 10 (-75345417407993) true = box30498_10_gram47_right := by decide +kernel

private def box30498_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram47_left.bind (run row30498Orientation.signs 32 0x319797a671963186a9b597b596b591a581a571a5a975967595a491a4a194a95461525471ba41712095b763a7b497549797a574a571a521a5a975b1759175a1b471b4a954a15470a2a382a082ba62b76275625471712095b754b732a7b497a38787a574a582a5a975b475b175b765b26586a276a275a265a270a2a082a152))).map Grid.toRows)
private def box30498_10_gram48_run0 : Option (Grid 12) := box30498_10_gram48_run0Rows.map Grid.ofRows
private theorem box30498_10_gram48_run0_eq : (box30498_10_gram47_left.bind (run row30498Orientation.signs 32 0x319797a671963186a9b597b596b591a581a571a5a975967595a491a4a194a95461525471ba41712095b763a7b497549797a574a571a521a5a975b1759175a1b471b4a954a15470a2a382a082ba62b76275625471712095b754b732a7b497a38787a574a582a5a975b475b175b765b26586a276a275a265a270a2a082a152)) = box30498_10_gram48_run0 := by decide +kernel

private def box30498_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram48_run0.bind (run row30498Orientation.signs 31 0x319797a671963186a9b597b596b591a581a571a5a975967595a491a4a194a95461525471ba41712095b763a7b497549797a574a571a521a5a975b1759175))).map Grid.toRows)
private def box30498_10_gram48_run32 : Option (Grid 12) := box30498_10_gram48_run32Rows.map Grid.ofRows
private theorem box30498_10_gram48_run32_eq : (box30498_10_gram48_run0.bind (run row30498Orientation.signs 31 0x319797a671963186a9b597b596b591a581a571a5a975967595a491a4a194a95461525471ba41712095b763a7b497549797a574a571a521a5a975b1759175)) = box30498_10_gram48_run32 := by decide +kernel

private theorem box30498_10_gram48_run : box30498_10_gram47_left.bind (run row30498Orientation.signs 63 0x319797a671963186a9b597b596b591a581a571a5a975967595a491a4a194a95461525471ba41712095b763a7b497549797a574a571a521a5a975b1759175a1b471b4a954a15470a2a382a082ba62b76275625471712095b754b732a7b497a38787a574a582a5a975b475b175b765b26586a276a275a265a270a2a082a152) = box30498_10_gram48_run32 :=
  run_from_eq row30498Orientation.signs 32 31 0x319797a671963186a9b597b596b591a581a571a5a975967595a491a4a194a95461525471ba41712095b763a7b497549797a574a571a521a5a975b1759175a1b471b4a954a15470a2a382a082ba62b76275625471712095b754b732a7b497a38787a574a582a5a975b475b175b765b26586a276a275a265a270a2a082a152 box30498_10_gram48_run0_eq (box30498_10_gram48_run32_eq)

def box30498_10_gram48 : Tree 12 := .close 63 0x319797a671963186a9b597b596b591a581a571a5a975967595a491a4a194a95461525471ba41712095b763a7b497549797a574a571a521a5a975b1759175a1b471b4a954a15470a2a382a082ba62b76275625471712095b754b732a7b497a38787a574a582a5a975b475b175b765b26586a276a275a265a270a2a082a152
private theorem box30498_10_gram48_checked : box30498_10_gram48.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram48_run (by decide +kernel)

private def box30498_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram47_right.bind (run row30498Orientation.signs 32 0x71a5a1957195917595a491a4a1947154547195b7549797a574a5a97571b4a954b76275625471712095b754b791b7b49774a521a5a975b475b175b765b26576a275a265a270a2a152))).map Grid.toRows)
private def box30498_10_gram49_run0 : Option (Grid 12) := box30498_10_gram49_run0Rows.map Grid.ofRows
private theorem box30498_10_gram49_run0_eq : (box30498_10_gram47_right.bind (run row30498Orientation.signs 32 0x71a5a1957195917595a491a4a1947154547195b7549797a574a5a97571b4a954b76275625471712095b754b791b7b49774a521a5a975b475b175b765b26576a275a265a270a2a152)) = box30498_10_gram49_run0 := by decide +kernel

private def box30498_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram49_run0.bind (run row30498Orientation.signs 4 0x71a5a19571959175))).map Grid.toRows)
private def box30498_10_gram49_run32 : Option (Grid 12) := box30498_10_gram49_run32Rows.map Grid.ofRows
private theorem box30498_10_gram49_run32_eq : (box30498_10_gram49_run0.bind (run row30498Orientation.signs 4 0x71a5a19571959175)) = box30498_10_gram49_run32 := by decide +kernel

private theorem box30498_10_gram49_run : box30498_10_gram47_right.bind (run row30498Orientation.signs 36 0x71a5a1957195917595a491a4a1947154547195b7549797a574a5a97571b4a954b76275625471712095b754b791b7b49774a521a5a975b475b175b765b26576a275a265a270a2a152) = box30498_10_gram49_run32 :=
  run_from_eq row30498Orientation.signs 32 4 0x71a5a1957195917595a491a4a1947154547195b7549797a574a5a97571b4a954b76275625471712095b754b791b7b49774a521a5a975b475b175b765b26576a275a265a270a2a152 box30498_10_gram49_run0_eq (box30498_10_gram49_run32_eq)

def box30498_10_gram49 : Tree 12 := .close 36 0x71a5a1957195917595a491a4a1947154547195b7549797a574a5a97571b4a954b76275625471712095b754b791b7b49774a521a5a975b475b175b765b26576a275a265a270a2a152
private theorem box30498_10_gram49_checked : box30498_10_gram49.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram49_run (by decide +kernel)

def box30498_10_gram47 : Tree 12 := .split 14 0x5471712074a521a5a1545471712070a2a082756282a521a565a2a152 2 10 (-75345417407993) box30498_10_gram48 box30498_10_gram49
private theorem box30498_10_gram47_checked : box30498_10_gram47.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram43_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram47_run box30498_10_gram47_left_eq box30498_10_gram47_right_eq box30498_10_gram48_checked box30498_10_gram49_checked

def box30498_10_gram43 : Tree 12 := .split 7 0xb7622150b26576a265a250a2a072 5 10 (70799353198144) box30498_10_gram44 box30498_10_gram47
private theorem box30498_10_gram43_checked : box30498_10_gram43.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram39_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram43_run box30498_10_gram43_left_eq box30498_10_gram43_right_eq box30498_10_gram44_checked box30498_10_gram47_checked

def box30498_10_gram39 : Tree 12 := .split 3 0x876265a775a2 2 10 (-81005383912853) box30498_10_gram40 box30498_10_gram43
theorem box30498_10_gram39_checked : box30498_10_gram39.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram39_run box30498_10_gram39_left_eq box30498_10_gram39_right_eq box30498_10_gram40_checked box30498_10_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
