module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box08.Bounds

/-! # Gram checks for row 30498 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram22_right.bind (run row30498Orientation.signs 4 0x876270a676a2a072))).map Grid.toRows)
private def box30498_8_gram32_run0 : Option (Grid 12) := box30498_8_gram32_run0Rows.map Grid.ofRows
private theorem box30498_8_gram32_run0_eq : (box30498_8_gram22_right.bind (run row30498Orientation.signs 4 0x876270a676a2a072)) = box30498_8_gram32_run0 := by decide +kernel

private theorem box30498_8_gram32_run : box30498_8_gram22_right.bind (run row30498Orientation.signs 4 0x876270a676a2a072) = box30498_8_gram32_run0 :=
  box30498_8_gram32_run0_eq

private def box30498_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram32_run0 0 0 5 10 (80215738635087) false).map Grid.toRows)
private def box30498_8_gram32_left : Option (Grid 12) := box30498_8_gram32_leftRows.map Grid.ofRows
private theorem box30498_8_gram32_left_eq : splitChild? row30498Orientation.signs box30498_8_gram32_run0 0 0 5 10 (80215738635087) false = box30498_8_gram32_left := by decide +kernel

private def box30498_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram32_run0 0 0 5 10 (80215738635087) true).map Grid.toRows)
private def box30498_8_gram32_right : Option (Grid 12) := box30498_8_gram32_rightRows.map Grid.ofRows
private theorem box30498_8_gram32_right_eq : splitChild? row30498Orientation.signs box30498_8_gram32_run0 0 0 5 10 (80215738635087) true = box30498_8_gram32_right := by decide +kernel

private def box30498_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram32_left.bind (run row30498Orientation.signs 3 0x65a7b7a575a2))).map Grid.toRows)
private def box30498_8_gram33_run0 : Option (Grid 12) := box30498_8_gram33_run0Rows.map Grid.ofRows
private theorem box30498_8_gram33_run0_eq : (box30498_8_gram32_left.bind (run row30498Orientation.signs 3 0x65a7b7a575a2)) = box30498_8_gram33_run0 := by decide +kernel

private theorem box30498_8_gram33_run : box30498_8_gram32_left.bind (run row30498Orientation.signs 3 0x65a7b7a575a2) = box30498_8_gram33_run0 :=
  box30498_8_gram33_run0_eq

private def box30498_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram33_run0 0 0 2 10 (-80006588117722) false).map Grid.toRows)
private def box30498_8_gram33_left : Option (Grid 12) := box30498_8_gram33_leftRows.map Grid.ofRows
private theorem box30498_8_gram33_left_eq : splitChild? row30498Orientation.signs box30498_8_gram33_run0 0 0 2 10 (-80006588117722) false = box30498_8_gram33_left := by decide +kernel

private def box30498_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram33_run0 0 0 2 10 (-80006588117722) true).map Grid.toRows)
private def box30498_8_gram33_right : Option (Grid 12) := box30498_8_gram33_rightRows.map Grid.ofRows
private theorem box30498_8_gram33_right_eq : splitChild? row30498Orientation.signs box30498_8_gram33_run0 0 0 2 10 (-80006588117722) true = box30498_8_gram33_right := by decide +kernel

private def box30498_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram33_left.bind (run row30498Orientation.signs 30 0x549774a55471549774a55471549774a554717120549774a554712150712095b7b76570a250a2a082b7627562215082a5b26576a265a250a2a082a072))).map Grid.toRows)
private def box30498_8_gram34_run0 : Option (Grid 12) := box30498_8_gram34_run0Rows.map Grid.ofRows
private theorem box30498_8_gram34_run0_eq : (box30498_8_gram33_left.bind (run row30498Orientation.signs 30 0x549774a55471549774a55471549774a554717120549774a554712150712095b7b76570a250a2a082b7627562215082a5b26576a265a250a2a082a072)) = box30498_8_gram34_run0 := by decide +kernel

private theorem box30498_8_gram34_run : box30498_8_gram33_left.bind (run row30498Orientation.signs 30 0x549774a55471549774a55471549774a554717120549774a554712150712095b7b76570a250a2a082b7627562215082a5b26576a265a250a2a082a072) = box30498_8_gram34_run0 :=
  box30498_8_gram34_run0_eq

private def box30498_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram34_run0 0 0 5 10 (70551621262254) false).map Grid.toRows)
private def box30498_8_gram34_left : Option (Grid 12) := box30498_8_gram34_leftRows.map Grid.ofRows
private theorem box30498_8_gram34_left_eq : splitChild? row30498Orientation.signs box30498_8_gram34_run0 0 0 5 10 (70551621262254) false = box30498_8_gram34_left := by decide +kernel

private def box30498_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram34_run0 0 0 5 10 (70551621262254) true).map Grid.toRows)
private def box30498_8_gram34_right : Option (Grid 12) := box30498_8_gram34_rightRows.map Grid.ofRows
private theorem box30498_8_gram34_right_eq : splitChild? row30498Orientation.signs box30498_8_gram34_run0 0 0 5 10 (70551621262254) true = box30498_8_gram34_right := by decide +kernel

private def box30498_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram34_left.bind (run row30498Orientation.signs 32 0xb175b794b19471949174b754915454717451712095b7b497549797a574a5b4759175b76571b4b7949574a95470a2a08275625471215095b754b7b497b7a574a582a571a5a975b475a175b765a15465a250a25471))).map Grid.toRows)
private def box30498_8_gram35_run0 : Option (Grid 12) := box30498_8_gram35_run0Rows.map Grid.ofRows
private theorem box30498_8_gram35_run0_eq : (box30498_8_gram34_left.bind (run row30498Orientation.signs 32 0xb175b794b19471949174b754915454717451712095b7b497549797a574a5b4759175b76571b4b7949574a95470a2a08275625471215095b754b7b497b7a574a582a571a5a975b475a175b765a15465a250a25471)) = box30498_8_gram35_run0 := by decide +kernel

private def box30498_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram35_run0.bind (run row30498Orientation.signs 10 0xb175b794b19471949174b7549154547174517120))).map Grid.toRows)
private def box30498_8_gram35_run32 : Option (Grid 12) := box30498_8_gram35_run32Rows.map Grid.ofRows
private theorem box30498_8_gram35_run32_eq : (box30498_8_gram35_run0.bind (run row30498Orientation.signs 10 0xb175b794b19471949174b7549154547174517120)) = box30498_8_gram35_run32 := by decide +kernel

private theorem box30498_8_gram35_run : box30498_8_gram34_left.bind (run row30498Orientation.signs 42 0xb175b794b19471949174b754915454717451712095b7b497549797a574a5b4759175b76571b4b7949574a95470a2a08275625471215095b754b7b497b7a574a582a571a5a975b475a175b765a15465a250a25471) = box30498_8_gram35_run32 :=
  run_from_eq row30498Orientation.signs 32 10 0xb175b794b19471949174b754915454717451712095b7b497549797a574a5b4759175b76571b4b7949574a95470a2a08275625471215095b754b7b497b7a574a582a571a5a975b475a175b765a15465a250a25471 box30498_8_gram35_run0_eq (box30498_8_gram35_run32_eq)

def box30498_8_gram35 : Tree 12 := .close 42 0xb175b794b19471949174b754915454717451712095b7b497549797a574a5b4759175b76571b4b7949574a95470a2a08275625471215095b754b7b497b7a574a582a571a5a975b475a175b765a15465a250a25471
private theorem box30498_8_gram35_checked : box30498_8_gram35.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram35_run (by decide +kernel)

private def box30498_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram34_right.bind (run row30498Orientation.signs 32 0x957696b576b5b79595a4a95454717120549774a571a521a5a975a1545471712095b7549774a571a5a154b76275625471215095b754b7b497b7a574a5b2a5a175b765b265a15465a250a2))).map Grid.toRows)
private def box30498_8_gram36_run0 : Option (Grid 12) := box30498_8_gram36_run0Rows.map Grid.ofRows
private theorem box30498_8_gram36_run0_eq : (box30498_8_gram34_right.bind (run row30498Orientation.signs 32 0x957696b576b5b79595a4a95454717120549774a571a521a5a975a1545471712095b7549774a571a5a154b76275625471215095b754b7b497b7a574a5b2a5a175b765b265a15465a250a2)) = box30498_8_gram36_run0 := by decide +kernel

private def box30498_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram36_run0.bind (run row30498Orientation.signs 5 0x957696b576b5b79595a4))).map Grid.toRows)
private def box30498_8_gram36_run32 : Option (Grid 12) := box30498_8_gram36_run32Rows.map Grid.ofRows
private theorem box30498_8_gram36_run32_eq : (box30498_8_gram36_run0.bind (run row30498Orientation.signs 5 0x957696b576b5b79595a4)) = box30498_8_gram36_run32 := by decide +kernel

private theorem box30498_8_gram36_run : box30498_8_gram34_right.bind (run row30498Orientation.signs 37 0x957696b576b5b79595a4a95454717120549774a571a521a5a975a1545471712095b7549774a571a5a154b76275625471215095b754b7b497b7a574a5b2a5a175b765b265a15465a250a2) = box30498_8_gram36_run32 :=
  run_from_eq row30498Orientation.signs 32 5 0x957696b576b5b79595a4a95454717120549774a571a521a5a975a1545471712095b7549774a571a5a154b76275625471215095b754b7b497b7a574a5b2a5a175b765b265a15465a250a2 box30498_8_gram36_run0_eq (box30498_8_gram36_run32_eq)

def box30498_8_gram36 : Tree 12 := .close 37 0x957696b576b5b79595a4a95454717120549774a571a521a5a975a1545471712095b7549774a571a5a154b76275625471215095b754b7b497b7a574a5b2a5a175b765b265a15465a250a2
private theorem box30498_8_gram36_checked : box30498_8_gram36.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram36_run (by decide +kernel)

def box30498_8_gram34 : Tree 12 := .split 30 0x549774a55471549774a55471549774a554717120549774a554712150712095b7b76570a250a2a082b7627562215082a5b26576a265a250a2a082a072 5 10 (70551621262254) box30498_8_gram35 box30498_8_gram36
private theorem box30498_8_gram34_checked : box30498_8_gram34.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram34_run box30498_8_gram34_left_eq box30498_8_gram34_right_eq box30498_8_gram35_checked box30498_8_gram36_checked

private def box30498_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram33_right.bind (run row30498Orientation.signs 14 0xa1545471712070a2a082b7627562215082a5b26576a265a250a2a072))).map Grid.toRows)
private def box30498_8_gram37_run0 : Option (Grid 12) := box30498_8_gram37_run0Rows.map Grid.ofRows
private theorem box30498_8_gram37_run0_eq : (box30498_8_gram33_right.bind (run row30498Orientation.signs 14 0xa1545471712070a2a082b7627562215082a5b26576a265a250a2a072)) = box30498_8_gram37_run0 := by decide +kernel

private theorem box30498_8_gram37_run : box30498_8_gram33_right.bind (run row30498Orientation.signs 14 0xa1545471712070a2a082b7627562215082a5b26576a265a250a2a072) = box30498_8_gram37_run0 :=
  box30498_8_gram37_run0_eq

private def box30498_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram37_run0 0 0 5 10 (70551621262254) false).map Grid.toRows)
private def box30498_8_gram37_left : Option (Grid 12) := box30498_8_gram37_leftRows.map Grid.ofRows
private theorem box30498_8_gram37_left_eq : splitChild? row30498Orientation.signs box30498_8_gram37_run0 0 0 5 10 (70551621262254) false = box30498_8_gram37_left := by decide +kernel

private def box30498_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram37_run0 0 0 5 10 (70551621262254) true).map Grid.toRows)
private def box30498_8_gram37_right : Option (Grid 12) := box30498_8_gram37_rightRows.map Grid.ofRows
private theorem box30498_8_gram37_right_eq : splitChild? row30498Orientation.signs box30498_8_gram37_run0 0 0 5 10 (70551621262254) true = box30498_8_gram37_right := by decide +kernel

private def box30498_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram37_left.bind (run row30498Orientation.signs 29 0xb754b791547171b9b49774a5b17571b491a4b794a1947194b497549774a5a975b475b1759175b76575625471712095b774a521a5b76565a2a152))).map Grid.toRows)
private def box30498_8_gram38_run0 : Option (Grid 12) := box30498_8_gram38_run0Rows.map Grid.ofRows
private theorem box30498_8_gram38_run0_eq : (box30498_8_gram37_left.bind (run row30498Orientation.signs 29 0xb754b791547171b9b49774a5b17571b491a4b794a1947194b497549774a5a975b475b1759175b76575625471712095b774a521a5b76565a2a152)) = box30498_8_gram38_run0 := by decide +kernel

private theorem box30498_8_gram38_run : box30498_8_gram37_left.bind (run row30498Orientation.signs 29 0xb754b791547171b9b49774a5b17571b491a4b794a1947194b497549774a5a975b475b1759175b76575625471712095b774a521a5b76565a2a152) = box30498_8_gram38_run0 :=
  box30498_8_gram38_run0_eq

def box30498_8_gram38 : Tree 12 := .close 29 0xb754b791547171b9b49774a5b17571b491a4b794a1947194b497549774a5a975b475b1759175b76575625471712095b774a521a5b76565a2a152
private theorem box30498_8_gram38_checked : box30498_8_gram38.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram38_run (by decide +kernel)

private def box30498_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram37_right.bind (run row30498Orientation.signs 32 0xa69797a696b5a975967595749783a94298425471425195b7549792a696b597a584a574a542a571a5b795a975967595749274a954a1545471425195b792a7549774a592a571a521a5b7959574a954a154547195b7549774a571a5b795b794a1949574547195b7549774a571a59175b794a19471945471549774a571a5a975b4759175a19471945471712095b7549787a574a521a5a9759175b765a15470a2a082b76275625471712095b774a582a521a5b765b26565a2a152))).map Grid.toRows)
private def box30498_8_gram39_run0 : Option (Grid 12) := box30498_8_gram39_run0Rows.map Grid.ofRows
private theorem box30498_8_gram39_run0_eq : (box30498_8_gram37_right.bind (run row30498Orientation.signs 32 0xa69797a696b5a975967595749783a94298425471425195b7549792a696b597a584a574a542a571a5b795a975967595749274a954a1545471425195b792a7549774a592a571a521a5b7959574a954a154547195b7549774a571a5b795b794a1949574547195b7549774a571a59175b794a19471945471549774a571a5a975b4759175a19471945471712095b7549787a574a521a5a9759175b765a15470a2a082b76275625471712095b774a582a521a5b765b26565a2a152)) = box30498_8_gram39_run0 := by decide +kernel

private def box30498_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram39_run0.bind (run row30498Orientation.signs 32 0xa69797a696b5a975967595749783a94298425471425195b7549792a696b597a584a574a542a571a5b795a975967595749274a954a1545471425195b792a7549774a592a571a521a5b7959574a954a154547195b7549774a571a5b795b794a1949574547195b7549774a571a59175b794a194719454715497))).map Grid.toRows)
private def box30498_8_gram39_run32 : Option (Grid 12) := box30498_8_gram39_run32Rows.map Grid.ofRows
private theorem box30498_8_gram39_run32_eq : (box30498_8_gram39_run0.bind (run row30498Orientation.signs 32 0xa69797a696b5a975967595749783a94298425471425195b7549792a696b597a584a574a542a571a5b795a975967595749274a954a1545471425195b792a7549774a592a571a521a5b7959574a954a154547195b7549774a571a5b795b794a1949574547195b7549774a571a59175b794a194719454715497)) = box30498_8_gram39_run32 := by decide +kernel

private def box30498_8_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram39_run32.bind (run row30498Orientation.signs 28 0xa69797a696b5a975967595749783a94298425471425195b7549792a696b597a584a574a542a571a5b795a975967595749274a954a1545471))).map Grid.toRows)
private def box30498_8_gram39_run64 : Option (Grid 12) := box30498_8_gram39_run64Rows.map Grid.ofRows
private theorem box30498_8_gram39_run64_eq : (box30498_8_gram39_run32.bind (run row30498Orientation.signs 28 0xa69797a696b5a975967595749783a94298425471425195b7549792a696b597a584a574a542a571a5b795a975967595749274a954a1545471)) = box30498_8_gram39_run64 := by decide +kernel

private theorem box30498_8_gram39_run : box30498_8_gram37_right.bind (run row30498Orientation.signs 92 0xa69797a696b5a975967595749783a94298425471425195b7549792a696b597a584a574a542a571a5b795a975967595749274a954a1545471425195b792a7549774a592a571a521a5b7959574a954a154547195b7549774a571a5b795b794a1949574547195b7549774a571a59175b794a19471945471549774a571a5a975b4759175a19471945471712095b7549787a574a521a5a9759175b765a15470a2a082b76275625471712095b774a582a521a5b765b26565a2a152) = box30498_8_gram39_run64 :=
  run_from_eq row30498Orientation.signs 32 60 0xa69797a696b5a975967595749783a94298425471425195b7549792a696b597a584a574a542a571a5b795a975967595749274a954a1545471425195b792a7549774a592a571a521a5b7959574a954a154547195b7549774a571a5b795b794a1949574547195b7549774a571a59175b794a19471945471549774a571a5a975b4759175a19471945471712095b7549787a574a521a5a9759175b765a15470a2a082b76275625471712095b774a582a521a5b765b26565a2a152 box30498_8_gram39_run0_eq (run_from_eq row30498Orientation.signs 32 28 0xa69797a696b5a975967595749783a94298425471425195b7549792a696b597a584a574a542a571a5b795a975967595749274a954a1545471425195b792a7549774a592a571a521a5b7959574a954a154547195b7549774a571a5b795b794a1949574547195b7549774a571a59175b794a194719454715497 box30498_8_gram39_run32_eq (box30498_8_gram39_run64_eq))

def box30498_8_gram39 : Tree 12 := .close 92 0xa69797a696b5a975967595749783a94298425471425195b7549792a696b597a584a574a542a571a5b795a975967595749274a954a1545471425195b792a7549774a592a571a521a5b7959574a954a154547195b7549774a571a5b795b794a1949574547195b7549774a571a59175b794a19471945471549774a571a5a975b4759175a19471945471712095b7549787a574a521a5a9759175b765a15470a2a082b76275625471712095b774a582a521a5b765b26565a2a152
private theorem box30498_8_gram39_checked : box30498_8_gram39.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram39_run (by decide +kernel)

def box30498_8_gram37 : Tree 12 := .split 14 0xa1545471712070a2a082b7627562215082a5b26576a265a250a2a072 5 10 (70551621262254) box30498_8_gram38 box30498_8_gram39
private theorem box30498_8_gram37_checked : box30498_8_gram37.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram37_run box30498_8_gram37_left_eq box30498_8_gram37_right_eq box30498_8_gram38_checked box30498_8_gram39_checked

def box30498_8_gram33 : Tree 12 := .split 3 0x65a7b7a575a2 2 10 (-80006588117722) box30498_8_gram34 box30498_8_gram37
private theorem box30498_8_gram33_checked : box30498_8_gram33.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram33_run box30498_8_gram33_left_eq box30498_8_gram33_right_eq box30498_8_gram34_checked box30498_8_gram37_checked

private theorem box30498_8_gram40_run : box30498_8_gram32_right.bind (run row30498Orientation.signs 0 0x0) = box30498_8_gram32_right :=
  run_from_zero row30498Orientation.signs 0 box30498_8_gram32_right

private def box30498_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram32_right 0 0 2 10 (-80006588117722) false).map Grid.toRows)
private def box30498_8_gram40_left : Option (Grid 12) := box30498_8_gram40_leftRows.map Grid.ofRows
private theorem box30498_8_gram40_left_eq : splitChild? row30498Orientation.signs box30498_8_gram32_right 0 0 2 10 (-80006588117722) false = box30498_8_gram40_left := by decide +kernel

private def box30498_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram32_right 0 0 2 10 (-80006588117722) true).map Grid.toRows)
private def box30498_8_gram40_right : Option (Grid 12) := box30498_8_gram40_rightRows.map Grid.ofRows
private theorem box30498_8_gram40_right_eq : splitChild? row30498Orientation.signs box30498_8_gram32_right 0 0 2 10 (-80006588117722) true = box30498_8_gram40_right := by decide +kernel

private def box30498_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram40_left.bind (run row30498Orientation.signs 4 0x65a776a275a2a072))).map Grid.toRows)
private def box30498_8_gram41_run0 : Option (Grid 12) := box30498_8_gram41_run0Rows.map Grid.ofRows
private theorem box30498_8_gram41_run0_eq : (box30498_8_gram40_left.bind (run row30498Orientation.signs 4 0x65a776a275a2a072)) = box30498_8_gram41_run0 := by decide +kernel

private theorem box30498_8_gram41_run : box30498_8_gram40_left.bind (run row30498Orientation.signs 4 0x65a776a275a2a072) = box30498_8_gram41_run0 :=
  box30498_8_gram41_run0_eq

private def box30498_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram41_run0 0 0 5 10 (89879856007919) false).map Grid.toRows)
private def box30498_8_gram41_left : Option (Grid 12) := box30498_8_gram41_leftRows.map Grid.ofRows
private theorem box30498_8_gram41_left_eq : splitChild? row30498Orientation.signs box30498_8_gram41_run0 0 0 5 10 (89879856007919) false = box30498_8_gram41_left := by decide +kernel

private def box30498_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram41_run0 0 0 5 10 (89879856007919) true).map Grid.toRows)
private def box30498_8_gram41_right : Option (Grid 12) := box30498_8_gram41_rightRows.map Grid.ofRows
private theorem box30498_8_gram41_right_eq : splitChild? row30498Orientation.signs box30498_8_gram41_run0 0 0 5 10 (89879856007919) true = box30498_8_gram41_right := by decide +kernel

private def box30498_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram41_left.bind (run row30498Orientation.signs 10 0x7120b052215070a250a2a082b762b7a5b2a582a5))).map Grid.toRows)
private def box30498_8_gram42_run0 : Option (Grid 12) := box30498_8_gram42_run0Rows.map Grid.ofRows
private theorem box30498_8_gram42_run0_eq : (box30498_8_gram41_left.bind (run row30498Orientation.signs 10 0x7120b052215070a250a2a082b762b7a5b2a582a5)) = box30498_8_gram42_run0 := by decide +kernel

private theorem box30498_8_gram42_run : box30498_8_gram41_left.bind (run row30498Orientation.signs 10 0x7120b052215070a250a2a082b762b7a5b2a582a5) = box30498_8_gram42_run0 :=
  box30498_8_gram42_run0_eq

private def box30498_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram42_run0 0 0 2 10 (-85784143489685) false).map Grid.toRows)
private def box30498_8_gram42_left : Option (Grid 12) := box30498_8_gram42_leftRows.map Grid.ofRows
private theorem box30498_8_gram42_left_eq : splitChild? row30498Orientation.signs box30498_8_gram42_run0 0 0 2 10 (-85784143489685) false = box30498_8_gram42_left := by decide +kernel

private def box30498_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram42_run0 0 0 2 10 (-85784143489685) true).map Grid.toRows)
private def box30498_8_gram42_right : Option (Grid 12) := box30498_8_gram42_rightRows.map Grid.ofRows
private theorem box30498_8_gram42_right_eq : splitChild? row30498Orientation.signs box30498_8_gram42_run0 0 0 2 10 (-85784143489685) true = box30498_8_gram42_right := by decide +kernel

private def box30498_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram42_left.bind (run row30498Orientation.signs 19 0xb0a4b052b4714051712040ba54b7b497ba75b175b765b26576a275a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_8_gram43_run0 : Option (Grid 12) := box30498_8_gram43_run0Rows.map Grid.ofRows
private theorem box30498_8_gram43_run0_eq : (box30498_8_gram42_left.bind (run row30498Orientation.signs 19 0xb0a4b052b4714051712040ba54b7b497ba75b175b765b26576a275a265a270a250a2a082a072)) = box30498_8_gram43_run0 := by decide +kernel

private theorem box30498_8_gram43_run : box30498_8_gram42_left.bind (run row30498Orientation.signs 19 0xb0a4b052b4714051712040ba54b7b497ba75b175b765b26576a275a265a270a250a2a082a072) = box30498_8_gram43_run0 :=
  box30498_8_gram43_run0_eq

def box30498_8_gram43 : Tree 12 := .close 19 0xb0a4b052b4714051712040ba54b7b497ba75b175b765b26576a275a265a270a250a2a082a072
private theorem box30498_8_gram43_checked : box30498_8_gram43.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram43_run (by decide +kernel)

private def box30498_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram42_right.bind (run row30498Orientation.signs 32 0xa042405142a0428042ba40bab497549784a574a5b475a0b4807387a2b0a2b4715471405171205410421040ba95b754b7b49782a5b0a5ba75b175b765b265b06576a275a265a270a250a2a072))).map Grid.toRows)
private def box30498_8_gram44_run0 : Option (Grid 12) := box30498_8_gram44_run0Rows.map Grid.ofRows
private theorem box30498_8_gram44_run0_eq : (box30498_8_gram42_right.bind (run row30498Orientation.signs 32 0xa042405142a0428042ba40bab497549784a574a5b475a0b4807387a2b0a2b4715471405171205410421040ba95b754b7b49782a5b0a5ba75b175b765b265b06576a275a265a270a250a2a072)) = box30498_8_gram44_run0 := by decide +kernel

private def box30498_8_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram44_run0.bind (run row30498Orientation.signs 6 0xa042405142a0428042ba40ba))).map Grid.toRows)
private def box30498_8_gram44_run32 : Option (Grid 12) := box30498_8_gram44_run32Rows.map Grid.ofRows
private theorem box30498_8_gram44_run32_eq : (box30498_8_gram44_run0.bind (run row30498Orientation.signs 6 0xa042405142a0428042ba40ba)) = box30498_8_gram44_run32 := by decide +kernel

private theorem box30498_8_gram44_run : box30498_8_gram42_right.bind (run row30498Orientation.signs 38 0xa042405142a0428042ba40bab497549784a574a5b475a0b4807387a2b0a2b4715471405171205410421040ba95b754b7b49782a5b0a5ba75b175b765b265b06576a275a265a270a250a2a072) = box30498_8_gram44_run32 :=
  run_from_eq row30498Orientation.signs 32 6 0xa042405142a0428042ba40bab497549784a574a5b475a0b4807387a2b0a2b4715471405171205410421040ba95b754b7b49782a5b0a5ba75b175b765b265b06576a275a265a270a250a2a072 box30498_8_gram44_run0_eq (box30498_8_gram44_run32_eq)

def box30498_8_gram44 : Tree 12 := .close 38 0xa042405142a0428042ba40bab497549784a574a5b475a0b4807387a2b0a2b4715471405171205410421040ba95b754b7b49782a5b0a5ba75b175b765b265b06576a275a265a270a250a2a072
private theorem box30498_8_gram44_checked : box30498_8_gram44.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram44_run (by decide +kernel)

def box30498_8_gram42 : Tree 12 := .split 10 0x7120b052215070a250a2a082b762b7a5b2a582a5 2 10 (-85784143489685) box30498_8_gram43 box30498_8_gram44
private theorem box30498_8_gram42_checked : box30498_8_gram42.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram42_run box30498_8_gram42_left_eq box30498_8_gram42_right_eq box30498_8_gram43_checked box30498_8_gram44_checked

private def box30498_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram41_right.bind (run row30498Orientation.signs 9 0x4051549795b7b762b052b7a5b2a575a250a2))).map Grid.toRows)
private def box30498_8_gram45_run0 : Option (Grid 12) := box30498_8_gram45_run0Rows.map Grid.ofRows
private theorem box30498_8_gram45_run0_eq : (box30498_8_gram41_right.bind (run row30498Orientation.signs 9 0x4051549795b7b762b052b7a5b2a575a250a2)) = box30498_8_gram45_run0 := by decide +kernel

private theorem box30498_8_gram45_run : box30498_8_gram41_right.bind (run row30498Orientation.signs 9 0x4051549795b7b762b052b7a5b2a575a250a2) = box30498_8_gram45_run0 :=
  box30498_8_gram45_run0_eq

private def box30498_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram45_run0 0 0 2 10 (-85784143489685) false).map Grid.toRows)
private def box30498_8_gram45_left : Option (Grid 12) := box30498_8_gram45_leftRows.map Grid.ofRows
private theorem box30498_8_gram45_left_eq : splitChild? row30498Orientation.signs box30498_8_gram45_run0 0 0 2 10 (-85784143489685) false = box30498_8_gram45_left := by decide +kernel

private def box30498_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram45_run0 0 0 2 10 (-85784143489685) true).map Grid.toRows)
private def box30498_8_gram45_right : Option (Grid 12) := box30498_8_gram45_rightRows.map Grid.ofRows
private theorem box30498_8_gram45_right_eq : splitChild? row30498Orientation.signs box30498_8_gram45_run0 0 0 2 10 (-85784143489685) true = box30498_8_gram45_right := by decide +kernel

private def box30498_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram45_left.bind (run row30498Orientation.signs 30 0x50a44051504154a05410549740a66475a0826082607240515041541040ba95b754b7b49782a5b0a5ba75b76576a275a265a2b0a250a2a082a072ba62))).map Grid.toRows)
private def box30498_8_gram46_run0 : Option (Grid 12) := box30498_8_gram46_run0Rows.map Grid.ofRows
private theorem box30498_8_gram46_run0_eq : (box30498_8_gram45_left.bind (run row30498Orientation.signs 30 0x50a44051504154a05410549740a66475a0826082607240515041541040ba95b754b7b49782a5b0a5ba75b76576a275a265a2b0a250a2a082a072ba62)) = box30498_8_gram46_run0 := by decide +kernel

private theorem box30498_8_gram46_run : box30498_8_gram45_left.bind (run row30498Orientation.signs 30 0x50a44051504154a05410549740a66475a0826082607240515041541040ba95b754b7b49782a5b0a5ba75b76576a275a265a2b0a250a2a082a072ba62) = box30498_8_gram46_run0 :=
  box30498_8_gram46_run0_eq

def box30498_8_gram46 : Tree 12 := .close 30 0x50a44051504154a05410549740a66475a0826082607240515041541040ba95b754b7b49782a5b0a5ba75b76576a275a265a2b0a250a2a082a072ba62
private theorem box30498_8_gram46_checked : box30498_8_gram46.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram46_run (by decide +kernel)

private def box30498_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram45_right.bind (run row30498Orientation.signs 30 0x541050b640a660b56475b0a4a054b05240515041541040bab4975497b0a250a2a0826072ba62b762405195b754b7b497b765b26576a275a265a2a072))).map Grid.toRows)
private def box30498_8_gram47_run0 : Option (Grid 12) := box30498_8_gram47_run0Rows.map Grid.ofRows
private theorem box30498_8_gram47_run0_eq : (box30498_8_gram45_right.bind (run row30498Orientation.signs 30 0x541050b640a660b56475b0a4a054b05240515041541040bab4975497b0a250a2a0826072ba62b762405195b754b7b497b765b26576a275a265a2a072)) = box30498_8_gram47_run0 := by decide +kernel

private theorem box30498_8_gram47_run : box30498_8_gram45_right.bind (run row30498Orientation.signs 30 0x541050b640a660b56475b0a4a054b05240515041541040bab4975497b0a250a2a0826072ba62b762405195b754b7b497b765b26576a275a265a2a072) = box30498_8_gram47_run0 :=
  box30498_8_gram47_run0_eq

def box30498_8_gram47 : Tree 12 := .close 30 0x541050b640a660b56475b0a4a054b05240515041541040bab4975497b0a250a2a0826072ba62b762405195b754b7b497b765b26576a275a265a2a072
private theorem box30498_8_gram47_checked : box30498_8_gram47.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram47_run (by decide +kernel)

def box30498_8_gram45 : Tree 12 := .split 9 0x4051549795b7b762b052b7a5b2a575a250a2 2 10 (-85784143489685) box30498_8_gram46 box30498_8_gram47
private theorem box30498_8_gram45_checked : box30498_8_gram45.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram45_run box30498_8_gram45_left_eq box30498_8_gram45_right_eq box30498_8_gram46_checked box30498_8_gram47_checked

def box30498_8_gram41 : Tree 12 := .split 4 0x65a776a275a2a072 5 10 (89879856007919) box30498_8_gram42 box30498_8_gram45
private theorem box30498_8_gram41_checked : box30498_8_gram41.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram41_run box30498_8_gram41_left_eq box30498_8_gram41_right_eq box30498_8_gram42_checked box30498_8_gram45_checked

private def box30498_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram40_right.bind (run row30498Orientation.signs 3 0x65a742a775a2))).map Grid.toRows)
private def box30498_8_gram48_run0 : Option (Grid 12) := box30498_8_gram48_run0Rows.map Grid.ofRows
private theorem box30498_8_gram48_run0_eq : (box30498_8_gram40_right.bind (run row30498Orientation.signs 3 0x65a742a775a2)) = box30498_8_gram48_run0 := by decide +kernel

private theorem box30498_8_gram48_run : box30498_8_gram40_right.bind (run row30498Orientation.signs 3 0x65a742a775a2) = box30498_8_gram48_run0 :=
  box30498_8_gram48_run0_eq

private def box30498_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram48_run0 0 0 5 10 (89879856007919) false).map Grid.toRows)
private def box30498_8_gram48_left : Option (Grid 12) := box30498_8_gram48_leftRows.map Grid.ofRows
private theorem box30498_8_gram48_left_eq : splitChild? row30498Orientation.signs box30498_8_gram48_run0 0 0 5 10 (89879856007919) false = box30498_8_gram48_left := by decide +kernel

private def box30498_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram48_run0 0 0 5 10 (89879856007919) true).map Grid.toRows)
private def box30498_8_gram48_right : Option (Grid 12) := box30498_8_gram48_rightRows.map Grid.ofRows
private theorem box30498_8_gram48_right_eq : splitChild? row30498Orientation.signs box30498_8_gram48_run0 0 0 5 10 (89879856007919) true = box30498_8_gram48_right := by decide +kernel

private def box30498_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram48_left.bind (run row30498Orientation.signs 6 0x215050a2a082b76282a5b265))).map Grid.toRows)
private def box30498_8_gram49_run0 : Option (Grid 12) := box30498_8_gram49_run0Rows.map Grid.ofRows
private theorem box30498_8_gram49_run0_eq : (box30498_8_gram48_left.bind (run row30498Orientation.signs 6 0x215050a2a082b76282a5b265)) = box30498_8_gram49_run0 := by decide +kernel

private theorem box30498_8_gram49_run : box30498_8_gram48_left.bind (run row30498Orientation.signs 6 0x215050a2a082b76282a5b265) = box30498_8_gram49_run0 :=
  box30498_8_gram49_run0_eq

private def box30498_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram49_run0 0 0 2 10 (-74229032745759) false).map Grid.toRows)
private def box30498_8_gram49_left : Option (Grid 12) := box30498_8_gram49_leftRows.map Grid.ofRows
private theorem box30498_8_gram49_left_eq : splitChild? row30498Orientation.signs box30498_8_gram49_run0 0 0 2 10 (-74229032745759) false = box30498_8_gram49_left := by decide +kernel

private def box30498_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram49_run0 0 0 2 10 (-74229032745759) true).map Grid.toRows)
private def box30498_8_gram49_right : Option (Grid 12) := box30498_8_gram49_rightRows.map Grid.ofRows
private theorem box30498_8_gram49_right_eq : splitChild? row30498Orientation.signs box30498_8_gram49_run0 0 0 2 10 (-74229032745759) true = box30498_8_gram49_right := by decide +kernel

private def box30498_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram49_left.bind (run row30498Orientation.signs 25 0xa0545471405150417120549774a540a570a250a2a08254714051712095b754b7b49782a5b765807387a276a275a265a270a2))).map Grid.toRows)
private def box30498_8_gram50_run0 : Option (Grid 12) := box30498_8_gram50_run0Rows.map Grid.ofRows
private theorem box30498_8_gram50_run0_eq : (box30498_8_gram49_left.bind (run row30498Orientation.signs 25 0xa0545471405150417120549774a540a570a250a2a08254714051712095b754b7b49782a5b765807387a276a275a265a270a2)) = box30498_8_gram50_run0 := by decide +kernel

private theorem box30498_8_gram50_run : box30498_8_gram49_left.bind (run row30498Orientation.signs 25 0xa0545471405150417120549774a540a570a250a2a08254714051712095b754b7b49782a5b765807387a276a275a265a270a2) = box30498_8_gram50_run0 :=
  box30498_8_gram50_run0_eq

def box30498_8_gram50 : Tree 12 := .close 25 0xa0545471405150417120549774a540a570a250a2a08254714051712095b754b7b49782a5b765807387a276a275a265a270a2
private theorem box30498_8_gram50_checked : box30498_8_gram50.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram50_run (by decide +kernel)

private def box30498_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram49_right.bind (run row30498Orientation.signs 30 0xa05440a2a04254714251405150417120549774a542a540a550a2a082756254712150712095b754b7b49782a5b765807387a276a275a265a270a250a2))).map Grid.toRows)
private def box30498_8_gram51_run0 : Option (Grid 12) := box30498_8_gram51_run0Rows.map Grid.ofRows
private theorem box30498_8_gram51_run0_eq : (box30498_8_gram49_right.bind (run row30498Orientation.signs 30 0xa05440a2a04254714251405150417120549774a542a540a550a2a082756254712150712095b754b7b49782a5b765807387a276a275a265a270a250a2)) = box30498_8_gram51_run0 := by decide +kernel

private theorem box30498_8_gram51_run : box30498_8_gram49_right.bind (run row30498Orientation.signs 30 0xa05440a2a04254714251405150417120549774a542a540a550a2a082756254712150712095b754b7b49782a5b765807387a276a275a265a270a250a2) = box30498_8_gram51_run0 :=
  box30498_8_gram51_run0_eq

def box30498_8_gram51 : Tree 12 := .close 30 0xa05440a2a04254714251405150417120549774a542a540a550a2a082756254712150712095b754b7b49782a5b765807387a276a275a265a270a250a2
private theorem box30498_8_gram51_checked : box30498_8_gram51.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram51_run (by decide +kernel)

def box30498_8_gram49 : Tree 12 := .split 6 0x215050a2a082b76282a5b265 2 10 (-74229032745759) box30498_8_gram50 box30498_8_gram51
private theorem box30498_8_gram49_checked : box30498_8_gram49.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram49_run box30498_8_gram49_left_eq box30498_8_gram49_right_eq box30498_8_gram50_checked box30498_8_gram51_checked

private def box30498_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram48_right.bind (run row30498Orientation.signs 3 0xb76282a5b265))).map Grid.toRows)
private def box30498_8_gram52_run0 : Option (Grid 12) := box30498_8_gram52_run0Rows.map Grid.ofRows
private theorem box30498_8_gram52_run0_eq : (box30498_8_gram48_right.bind (run row30498Orientation.signs 3 0xb76282a5b265)) = box30498_8_gram52_run0 := by decide +kernel

private theorem box30498_8_gram52_run : box30498_8_gram48_right.bind (run row30498Orientation.signs 3 0xb76282a5b265) = box30498_8_gram52_run0 :=
  box30498_8_gram52_run0_eq

private def box30498_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram52_run0 0 0 2 10 (-74229032745759) false).map Grid.toRows)
private def box30498_8_gram52_left : Option (Grid 12) := box30498_8_gram52_leftRows.map Grid.ofRows
private theorem box30498_8_gram52_left_eq : splitChild? row30498Orientation.signs box30498_8_gram52_run0 0 0 2 10 (-74229032745759) false = box30498_8_gram52_left := by decide +kernel

private def box30498_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram52_run0 0 0 2 10 (-74229032745759) true).map Grid.toRows)
private def box30498_8_gram52_right : Option (Grid 12) := box30498_8_gram52_rightRows.map Grid.ofRows
private theorem box30498_8_gram52_right_eq : splitChild? row30498Orientation.signs box30498_8_gram52_run0 0 0 2 10 (-74229032745759) true = box30498_8_gram52_right := by decide +kernel

private def box30498_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram52_left.bind (run row30498Orientation.signs 32 0x32a832a7a39797a696b5a395a97596759574a954978354a2984284a092a042a0428098a584a574a592a542a540a5a9759075a954a054a082547140515041712040ba53a895b7b4975497807387a2b0a270a250a2a082ba62b762b052215095b7a38792b682a5a9759675b765b265807387a276a275a265a250a2a082a072))).map Grid.toRows)
private def box30498_8_gram53_run0 : Option (Grid 12) := box30498_8_gram53_run0Rows.map Grid.ofRows
private theorem box30498_8_gram53_run0_eq : (box30498_8_gram52_left.bind (run row30498Orientation.signs 32 0x32a832a7a39797a696b5a395a97596759574a954978354a2984284a092a042a0428098a584a574a592a542a540a5a9759075a954a054a082547140515041712040ba53a895b7b4975497807387a2b0a270a250a2a082ba62b762b052215095b7a38792b682a5a9759675b765b265807387a276a275a265a250a2a082a072)) = box30498_8_gram53_run0 := by decide +kernel

private def box30498_8_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram53_run0.bind (run row30498Orientation.signs 31 0x32a832a7a39797a696b5a395a97596759574a954978354a2984284a092a042a0428098a584a574a592a542a540a5a9759075a954a054a082547140515041))).map Grid.toRows)
private def box30498_8_gram53_run32 : Option (Grid 12) := box30498_8_gram53_run32Rows.map Grid.ofRows
private theorem box30498_8_gram53_run32_eq : (box30498_8_gram53_run0.bind (run row30498Orientation.signs 31 0x32a832a7a39797a696b5a395a97596759574a954978354a2984284a092a042a0428098a584a574a592a542a540a5a9759075a954a054a082547140515041)) = box30498_8_gram53_run32 := by decide +kernel

private theorem box30498_8_gram53_run : box30498_8_gram52_left.bind (run row30498Orientation.signs 63 0x32a832a7a39797a696b5a395a97596759574a954978354a2984284a092a042a0428098a584a574a592a542a540a5a9759075a954a054a082547140515041712040ba53a895b7b4975497807387a2b0a270a250a2a082ba62b762b052215095b7a38792b682a5a9759675b765b265807387a276a275a265a250a2a082a072) = box30498_8_gram53_run32 :=
  run_from_eq row30498Orientation.signs 32 31 0x32a832a7a39797a696b5a395a97596759574a954978354a2984284a092a042a0428098a584a574a592a542a540a5a9759075a954a054a082547140515041712040ba53a895b7b4975497807387a2b0a270a250a2a082ba62b762b052215095b7a38792b682a5a9759675b765b265807387a276a275a265a250a2a082a072 box30498_8_gram53_run0_eq (box30498_8_gram53_run32_eq)

def box30498_8_gram53 : Tree 12 := .close 63 0x32a832a7a39797a696b5a395a97596759574a954978354a2984284a092a042a0428098a584a574a592a542a540a5a9759075a954a054a082547140515041712040ba53a895b7b4975497807387a2b0a270a250a2a082ba62b762b052215095b7a38792b682a5a9759675b765b265807387a276a275a265a250a2a082a072
private theorem box30498_8_gram53_checked : box30498_8_gram53.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram53_run (by decide +kernel)

private def box30498_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram52_right.bind (run row30498Orientation.signs 32 0x80548093908384a254a290a280a250a240a2a9429842a042405184a092a042a042808420549784a574a592a542a590a540a5a97550a4a954a054a082547140515041712040ba95b7b4975497807387a2b0a270a250a2a082b762b052215095b792b682a5ba75a9759675b765b265807387a276a275a265a250a2a082a072))).map Grid.toRows)
private def box30498_8_gram54_run0 : Option (Grid 12) := box30498_8_gram54_run0Rows.map Grid.ofRows
private theorem box30498_8_gram54_run0_eq : (box30498_8_gram52_right.bind (run row30498Orientation.signs 32 0x80548093908384a254a290a280a250a240a2a9429842a042405184a092a042a042808420549784a574a592a542a590a540a5a97550a4a954a054a082547140515041712040ba95b7b4975497807387a2b0a270a250a2a082b762b052215095b792b682a5ba75a9759675b765b265807387a276a275a265a250a2a082a072)) = box30498_8_gram54_run0 := by decide +kernel

private def box30498_8_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram54_run0.bind (run row30498Orientation.signs 31 0x80548093908384a254a290a280a250a240a2a9429842a042405184a092a042a042808420549784a574a592a542a590a540a5a97550a4a954a054a0825471))).map Grid.toRows)
private def box30498_8_gram54_run32 : Option (Grid 12) := box30498_8_gram54_run32Rows.map Grid.ofRows
private theorem box30498_8_gram54_run32_eq : (box30498_8_gram54_run0.bind (run row30498Orientation.signs 31 0x80548093908384a254a290a280a250a240a2a9429842a042405184a092a042a042808420549784a574a592a542a590a540a5a97550a4a954a054a0825471)) = box30498_8_gram54_run32 := by decide +kernel

private theorem box30498_8_gram54_run : box30498_8_gram52_right.bind (run row30498Orientation.signs 63 0x80548093908384a254a290a280a250a240a2a9429842a042405184a092a042a042808420549784a574a592a542a590a540a5a97550a4a954a054a082547140515041712040ba95b7b4975497807387a2b0a270a250a2a082b762b052215095b792b682a5ba75a9759675b765b265807387a276a275a265a250a2a082a072) = box30498_8_gram54_run32 :=
  run_from_eq row30498Orientation.signs 32 31 0x80548093908384a254a290a280a250a240a2a9429842a042405184a092a042a042808420549784a574a592a542a590a540a5a97550a4a954a054a082547140515041712040ba95b7b4975497807387a2b0a270a250a2a082b762b052215095b792b682a5ba75a9759675b765b265807387a276a275a265a250a2a082a072 box30498_8_gram54_run0_eq (box30498_8_gram54_run32_eq)

def box30498_8_gram54 : Tree 12 := .close 63 0x80548093908384a254a290a280a250a240a2a9429842a042405184a092a042a042808420549784a574a592a542a590a540a5a97550a4a954a054a082547140515041712040ba95b7b4975497807387a2b0a270a250a2a082b762b052215095b792b682a5ba75a9759675b765b265807387a276a275a265a250a2a082a072
private theorem box30498_8_gram54_checked : box30498_8_gram54.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram54_run (by decide +kernel)

def box30498_8_gram52 : Tree 12 := .split 3 0xb76282a5b265 2 10 (-74229032745759) box30498_8_gram53 box30498_8_gram54
private theorem box30498_8_gram52_checked : box30498_8_gram52.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram48_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram52_run box30498_8_gram52_left_eq box30498_8_gram52_right_eq box30498_8_gram53_checked box30498_8_gram54_checked

def box30498_8_gram48 : Tree 12 := .split 3 0x65a742a775a2 5 10 (89879856007919) box30498_8_gram49 box30498_8_gram52
private theorem box30498_8_gram48_checked : box30498_8_gram48.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram40_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram48_run box30498_8_gram48_left_eq box30498_8_gram48_right_eq box30498_8_gram49_checked box30498_8_gram52_checked

def box30498_8_gram40 : Tree 12 := .split 0 0x0 2 10 (-80006588117722) box30498_8_gram41 box30498_8_gram48
private theorem box30498_8_gram40_checked : box30498_8_gram40.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram40_run box30498_8_gram40_left_eq box30498_8_gram40_right_eq box30498_8_gram41_checked box30498_8_gram48_checked

def box30498_8_gram32 : Tree 12 := .split 4 0x876270a676a2a072 5 10 (80215738635087) box30498_8_gram33 box30498_8_gram40
theorem box30498_8_gram32_checked : box30498_8_gram32.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram32_run box30498_8_gram32_left_eq box30498_8_gram32_right_eq box30498_8_gram33_checked box30498_8_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
