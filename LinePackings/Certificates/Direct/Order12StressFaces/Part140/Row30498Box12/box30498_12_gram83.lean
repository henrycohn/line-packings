module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

/-! # Gram checks for row 30498 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30498_12_gram83_run : box30498_12_gram82_left.bind (run row30498Orientation.signs 0 0x0) = box30498_12_gram82_left :=
  run_from_zero row30498Orientation.signs 0 box30498_12_gram82_left

private def box30498_12_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram82_left 0 0 2 10 (-76395330172831) false).map Grid.toRows)
private def box30498_12_gram83_left : Option (Grid 12) := box30498_12_gram83_leftRows.map Grid.ofRows
private theorem box30498_12_gram83_left_eq : splitChild? row30498Orientation.signs box30498_12_gram82_left 0 0 2 10 (-76395330172831) false = box30498_12_gram83_left := by decide +kernel

private def box30498_12_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram82_left 0 0 2 10 (-76395330172831) true).map Grid.toRows)
private def box30498_12_gram83_right : Option (Grid 12) := box30498_12_gram83_rightRows.map Grid.ofRows
private theorem box30498_12_gram83_right_eq : splitChild? row30498Orientation.signs box30498_12_gram82_left 0 0 2 10 (-76395330172831) true = box30498_12_gram83_right := by decide +kernel

private def box30498_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram83_left.bind (run row30498Orientation.signs 31 0x549774a5917554717120549774a521a5a1945471549774a5a975a17591755471712095b7807387a270a2a082b762215082a5b26576a275a265a250a2a082))).map Grid.toRows)
private def box30498_12_gram84_run0 : Option (Grid 12) := box30498_12_gram84_run0Rows.map Grid.ofRows
private theorem box30498_12_gram84_run0_eq : (box30498_12_gram83_left.bind (run row30498Orientation.signs 31 0x549774a5917554717120549774a521a5a1945471549774a5a975a17591755471712095b7807387a270a2a082b762215082a5b26576a275a265a250a2a082)) = box30498_12_gram84_run0 := by decide +kernel

private theorem box30498_12_gram84_run : box30498_12_gram83_left.bind (run row30498Orientation.signs 31 0x549774a5917554717120549774a521a5a1945471549774a5a975a17591755471712095b7807387a270a2a082b762215082a5b26576a275a265a250a2a082) = box30498_12_gram84_run0 :=
  box30498_12_gram84_run0_eq

private def box30498_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram84_run0 0 0 5 10 (84286638039996) false).map Grid.toRows)
private def box30498_12_gram84_left : Option (Grid 12) := box30498_12_gram84_leftRows.map Grid.ofRows
private theorem box30498_12_gram84_left_eq : splitChild? row30498Orientation.signs box30498_12_gram84_run0 0 0 5 10 (84286638039996) false = box30498_12_gram84_left := by decide +kernel

private def box30498_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram84_run0 0 0 5 10 (84286638039996) true).map Grid.toRows)
private def box30498_12_gram84_right : Option (Grid 12) := box30498_12_gram84_rightRows.map Grid.ofRows
private theorem box30498_12_gram84_right_eq : splitChild? row30498Orientation.signs box30498_12_gram84_run0 0 0 5 10 (84286638039996) true = box30498_12_gram84_right := by decide +kernel

private def box30498_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram84_left.bind (run row30498Orientation.signs 32 0x50a454a140515041549797a574a540a5a185a1b4a95450a2a082547150418120712095b7b497549774a581a571a521a540a5b475b175a1b4a1949574807370a250a2a082ba62b76254714051712095b754b7b49787a574a582a521a5a975b475b175b765b265a19475a265a25471))).map Grid.toRows)
private def box30498_12_gram85_run0 : Option (Grid 12) := box30498_12_gram85_run0Rows.map Grid.ofRows
private theorem box30498_12_gram85_run0_eq : (box30498_12_gram84_left.bind (run row30498Orientation.signs 32 0x50a454a140515041549797a574a540a5a185a1b4a95450a2a082547150418120712095b7b497549774a581a571a521a540a5b475b175a1b4a1949574807370a250a2a082ba62b76254714051712095b754b7b49787a574a582a521a5a975b475b175b765b265a19475a265a25471)) = box30498_12_gram85_run0 := by decide +kernel

private def box30498_12_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram85_run0.bind (run row30498Orientation.signs 23 0x50a454a140515041549797a574a540a5a185a1b4a95450a2a082547150418120712095b7b497549774a581a571a5))).map Grid.toRows)
private def box30498_12_gram85_run32 : Option (Grid 12) := box30498_12_gram85_run32Rows.map Grid.ofRows
private theorem box30498_12_gram85_run32_eq : (box30498_12_gram85_run0.bind (run row30498Orientation.signs 23 0x50a454a140515041549797a574a540a5a185a1b4a95450a2a082547150418120712095b7b497549774a581a571a5)) = box30498_12_gram85_run32 := by decide +kernel

private theorem box30498_12_gram85_run : box30498_12_gram84_left.bind (run row30498Orientation.signs 55 0x50a454a140515041549797a574a540a5a185a1b4a95450a2a082547150418120712095b7b497549774a581a571a521a540a5b475b175a1b4a1949574807370a250a2a082ba62b76254714051712095b754b7b49787a574a582a521a5a975b475b175b765b265a19475a265a25471) = box30498_12_gram85_run32 :=
  run_from_eq row30498Orientation.signs 32 23 0x50a454a140515041549797a574a540a5a185a1b4a95450a2a082547150418120712095b7b497549774a581a571a521a540a5b475b175a1b4a1949574807370a250a2a082ba62b76254714051712095b754b7b49787a574a582a521a5a975b475b175b765b265a19475a265a25471 box30498_12_gram85_run0_eq (box30498_12_gram85_run32_eq)

def box30498_12_gram85 : Tree 12 := .close 55 0x50a454a140515041549797a574a540a5a185a1b4a95450a2a082547150418120712095b7b497549774a581a571a521a540a5b475b175a1b4a1949574807370a250a2a082ba62b76254714051712095b754b7b49787a574a582a521a5a975b475b175b765b265a19475a265a25471
private theorem box30498_12_gram85_checked : box30498_12_gram85.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram84_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram85_run (by decide +kernel)

private def box30498_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram84_right.bind (run row30498Orientation.signs 32 0x504150a854b7b49774a540a5b7959574978398425471a04150414280712092a7549784a574a592a542a571a521a540a5a185b475a194a9545471405150414280812092a7549774a571a521a540a5a9759175a194719450a2a0825471405195b7549774a5a97591758073b762547195b7549787a574a582a581a571a5b765b265a19475a265a2))).map Grid.toRows)
private def box30498_12_gram86_run0 : Option (Grid 12) := box30498_12_gram86_run0Rows.map Grid.ofRows
private theorem box30498_12_gram86_run0_eq : (box30498_12_gram84_right.bind (run row30498Orientation.signs 32 0x504150a854b7b49774a540a5b7959574978398425471a04150414280712092a7549784a574a592a542a571a521a540a5a185b475a194a9545471405150414280812092a7549774a571a521a540a5a9759175a194719450a2a0825471405195b7549774a5a97591758073b762547195b7549787a574a582a581a571a5b765b265a19475a265a2)) = box30498_12_gram86_run0 := by decide +kernel

private def box30498_12_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram86_run0.bind (run row30498Orientation.signs 32 0x504150a854b7b49774a540a5b7959574978398425471a04150414280712092a7549784a574a592a542a571a521a540a5a185b475a194a9545471405150414280812092a75497))).map Grid.toRows)
private def box30498_12_gram86_run32 : Option (Grid 12) := box30498_12_gram86_run32Rows.map Grid.ofRows
private theorem box30498_12_gram86_run32_eq : (box30498_12_gram86_run0.bind (run row30498Orientation.signs 32 0x504150a854b7b49774a540a5b7959574978398425471a04150414280712092a7549784a574a592a542a571a521a540a5a185b475a194a9545471405150414280812092a75497)) = box30498_12_gram86_run32 := by decide +kernel

private def box30498_12_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram86_run32.bind (run row30498Orientation.signs 3 0x504150a854b7))).map Grid.toRows)
private def box30498_12_gram86_run64 : Option (Grid 12) := box30498_12_gram86_run64Rows.map Grid.ofRows
private theorem box30498_12_gram86_run64_eq : (box30498_12_gram86_run32.bind (run row30498Orientation.signs 3 0x504150a854b7)) = box30498_12_gram86_run64 := by decide +kernel

private theorem box30498_12_gram86_run : box30498_12_gram84_right.bind (run row30498Orientation.signs 67 0x504150a854b7b49774a540a5b7959574978398425471a04150414280712092a7549784a574a592a542a571a521a540a5a185b475a194a9545471405150414280812092a7549774a571a521a540a5a9759175a194719450a2a0825471405195b7549774a5a97591758073b762547195b7549787a574a582a581a571a5b765b265a19475a265a2) = box30498_12_gram86_run64 :=
  run_from_eq row30498Orientation.signs 32 35 0x504150a854b7b49774a540a5b7959574978398425471a04150414280712092a7549784a574a592a542a571a521a540a5a185b475a194a9545471405150414280812092a7549774a571a521a540a5a9759175a194719450a2a0825471405195b7549774a5a97591758073b762547195b7549787a574a582a581a571a5b765b265a19475a265a2 box30498_12_gram86_run0_eq (run_from_eq row30498Orientation.signs 32 3 0x504150a854b7b49774a540a5b7959574978398425471a04150414280712092a7549784a574a592a542a571a521a540a5a185b475a194a9545471405150414280812092a75497 box30498_12_gram86_run32_eq (box30498_12_gram86_run64_eq))

def box30498_12_gram86 : Tree 12 := .close 67 0x504150a854b7b49774a540a5b7959574978398425471a04150414280712092a7549784a574a592a542a571a521a540a5a185b475a194a9545471405150414280812092a7549774a571a521a540a5a9759175a194719450a2a0825471405195b7549774a5a97591758073b762547195b7549787a574a582a581a571a5b765b265a19475a265a2
private theorem box30498_12_gram86_checked : box30498_12_gram86.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram84_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram86_run (by decide +kernel)

def box30498_12_gram84 : Tree 12 := .split 31 0x549774a5917554717120549774a521a5a1945471549774a5a975a17591755471712095b7807387a270a2a082b762215082a5b26576a275a265a250a2a082 5 10 (84286638039996) box30498_12_gram85 box30498_12_gram86
private theorem box30498_12_gram84_checked : box30498_12_gram84.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram83_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram84_run box30498_12_gram84_left_eq box30498_12_gram84_right_eq box30498_12_gram85_checked box30498_12_gram86_checked

private def box30498_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram83_right.bind (run row30498Orientation.signs 32 0x549774a521a59175a1945471712074a521a59175a19454717120549721a59175a975712095b7807387a270a2a082b76275625062a152215082a5b26576a265a250a2))).map Grid.toRows)
private def box30498_12_gram87_run0 : Option (Grid 12) := box30498_12_gram87_run0Rows.map Grid.ofRows
private theorem box30498_12_gram87_run0_eq : (box30498_12_gram83_right.bind (run row30498Orientation.signs 32 0x549774a521a59175a1945471712074a521a59175a19454717120549721a59175a975712095b7807387a270a2a082b76275625062a152215082a5b26576a265a250a2)) = box30498_12_gram87_run0 := by decide +kernel

private def box30498_12_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram87_run0.bind (run row30498Orientation.signs 1 0x5497))).map Grid.toRows)
private def box30498_12_gram87_run32 : Option (Grid 12) := box30498_12_gram87_run32Rows.map Grid.ofRows
private theorem box30498_12_gram87_run32_eq : (box30498_12_gram87_run0.bind (run row30498Orientation.signs 1 0x5497)) = box30498_12_gram87_run32 := by decide +kernel

private theorem box30498_12_gram87_run : box30498_12_gram83_right.bind (run row30498Orientation.signs 33 0x549774a521a59175a1945471712074a521a59175a19454717120549721a59175a975712095b7807387a270a2a082b76275625062a152215082a5b26576a265a250a2) = box30498_12_gram87_run32 :=
  run_from_eq row30498Orientation.signs 32 1 0x549774a521a59175a1945471712074a521a59175a19454717120549721a59175a975712095b7807387a270a2a082b76275625062a152215082a5b26576a265a250a2 box30498_12_gram87_run0_eq (box30498_12_gram87_run32_eq)

private def box30498_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram87_run32 0 0 5 10 (84286638039996) false).map Grid.toRows)
private def box30498_12_gram87_left : Option (Grid 12) := box30498_12_gram87_leftRows.map Grid.ofRows
private theorem box30498_12_gram87_left_eq : splitChild? row30498Orientation.signs box30498_12_gram87_run32 0 0 5 10 (84286638039996) false = box30498_12_gram87_left := by decide +kernel

private def box30498_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram87_run32 0 0 5 10 (84286638039996) true).map Grid.toRows)
private def box30498_12_gram87_right : Option (Grid 12) := box30498_12_gram87_rightRows.map Grid.ofRows
private theorem box30498_12_gram87_right_eq : splitChild? row30498Orientation.signs box30498_12_gram87_run32 0 0 5 10 (84286638039996) true = box30498_12_gram87_right := by decide +kernel

private def box30498_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram87_left.bind (run row30498Orientation.signs 32 0x821081a521a580a5a08550a4a194a0545471405150418120549797a574a571a521a540a5a9759175a1b4a95450a2a082547140515041712095b7b497549774a571a540a5b175a194807370a250a2a082ba62b76254714051712095b754b7b49787a574a582a521a5a975b4759175b765b265a19475a265a254717120))).map Grid.toRows)
private def box30498_12_gram88_run0 : Option (Grid 12) := box30498_12_gram88_run0Rows.map Grid.ofRows
private theorem box30498_12_gram88_run0_eq : (box30498_12_gram87_left.bind (run row30498Orientation.signs 32 0x821081a521a580a5a08550a4a194a0545471405150418120549797a574a571a521a540a5a9759175a1b4a95450a2a082547140515041712095b7b497549774a571a540a5b175a194807370a250a2a082ba62b76254714051712095b754b7b49787a574a582a521a5a975b4759175b765b265a19475a265a254717120)) = box30498_12_gram88_run0 := by decide +kernel

private def box30498_12_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram88_run0.bind (run row30498Orientation.signs 30 0x821081a521a580a5a08550a4a194a0545471405150418120549797a574a571a521a540a5a9759175a1b4a95450a2a082547140515041712095b7b497))).map Grid.toRows)
private def box30498_12_gram88_run32 : Option (Grid 12) := box30498_12_gram88_run32Rows.map Grid.ofRows
private theorem box30498_12_gram88_run32_eq : (box30498_12_gram88_run0.bind (run row30498Orientation.signs 30 0x821081a521a580a5a08550a4a194a0545471405150418120549797a574a571a521a540a5a9759175a1b4a95450a2a082547140515041712095b7b497)) = box30498_12_gram88_run32 := by decide +kernel

private theorem box30498_12_gram88_run : box30498_12_gram87_left.bind (run row30498Orientation.signs 62 0x821081a521a580a5a08550a4a194a0545471405150418120549797a574a571a521a540a5a9759175a1b4a95450a2a082547140515041712095b7b497549774a571a540a5b175a194807370a250a2a082ba62b76254714051712095b754b7b49787a574a582a521a5a975b4759175b765b265a19475a265a254717120) = box30498_12_gram88_run32 :=
  run_from_eq row30498Orientation.signs 32 30 0x821081a521a580a5a08550a4a194a0545471405150418120549797a574a571a521a540a5a9759175a1b4a95450a2a082547140515041712095b7b497549774a571a540a5b175a194807370a250a2a082ba62b76254714051712095b754b7b49787a574a582a521a5a975b4759175b765b265a19475a265a254717120 box30498_12_gram88_run0_eq (box30498_12_gram88_run32_eq)

def box30498_12_gram88 : Tree 12 := .close 62 0x821081a521a580a5a08550a4a194a0545471405150418120549797a574a571a521a540a5a9759175a1b4a95450a2a082547140515041712095b7b497549774a571a540a5b175a194807370a250a2a082ba62b76254714051712095b754b7b49787a574a582a521a5a975b4759175b765b265a19475a265a254717120
private theorem box30498_12_gram88_checked : box30498_12_gram88.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram87_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram88_run (by decide +kernel)

private def box30498_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram87_right.bind (run row30498Orientation.signs 32 0x504150a854b7b49774a540a59783984254a1a041504192a042a04280549784a574a592a542a540a5a185b475a194a954a05454714051504192a042808120549774a581a571a521a590a540a5a9759175a194719450a2a08254714051712095b7549774a5a9759175807370a2a082b762547195b7549787a574a582a571a5b765b265a19475a265a2))).map Grid.toRows)
private def box30498_12_gram89_run0 : Option (Grid 12) := box30498_12_gram89_run0Rows.map Grid.ofRows
private theorem box30498_12_gram89_run0_eq : (box30498_12_gram87_right.bind (run row30498Orientation.signs 32 0x504150a854b7b49774a540a59783984254a1a041504192a042a04280549784a574a592a542a540a5a185b475a194a954a05454714051504192a042808120549774a581a571a521a590a540a5a9759175a194719450a2a08254714051712095b7549774a5a9759175807370a2a082b762547195b7549787a574a582a571a5b765b265a19475a265a2)) = box30498_12_gram89_run0 := by decide +kernel

private def box30498_12_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram89_run0.bind (run row30498Orientation.signs 32 0x504150a854b7b49774a540a59783984254a1a041504192a042a04280549784a574a592a542a540a5a185b475a194a954a05454714051504192a042808120549774a581a571a521a5))).map Grid.toRows)
private def box30498_12_gram89_run32 : Option (Grid 12) := box30498_12_gram89_run32Rows.map Grid.ofRows
private theorem box30498_12_gram89_run32_eq : (box30498_12_gram89_run0.bind (run row30498Orientation.signs 32 0x504150a854b7b49774a540a59783984254a1a041504192a042a04280549784a574a592a542a540a5a185b475a194a954a05454714051504192a042808120549774a581a571a521a5)) = box30498_12_gram89_run32 := by decide +kernel

private def box30498_12_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram89_run32.bind (run row30498Orientation.signs 4 0x504150a854b7b497))).map Grid.toRows)
private def box30498_12_gram89_run64 : Option (Grid 12) := box30498_12_gram89_run64Rows.map Grid.ofRows
private theorem box30498_12_gram89_run64_eq : (box30498_12_gram89_run32.bind (run row30498Orientation.signs 4 0x504150a854b7b497)) = box30498_12_gram89_run64 := by decide +kernel

private theorem box30498_12_gram89_run : box30498_12_gram87_right.bind (run row30498Orientation.signs 68 0x504150a854b7b49774a540a59783984254a1a041504192a042a04280549784a574a592a542a540a5a185b475a194a954a05454714051504192a042808120549774a581a571a521a590a540a5a9759175a194719450a2a08254714051712095b7549774a5a9759175807370a2a082b762547195b7549787a574a582a571a5b765b265a19475a265a2) = box30498_12_gram89_run64 :=
  run_from_eq row30498Orientation.signs 32 36 0x504150a854b7b49774a540a59783984254a1a041504192a042a04280549784a574a592a542a540a5a185b475a194a954a05454714051504192a042808120549774a581a571a521a590a540a5a9759175a194719450a2a08254714051712095b7549774a5a9759175807370a2a082b762547195b7549787a574a582a571a5b765b265a19475a265a2 box30498_12_gram89_run0_eq (run_from_eq row30498Orientation.signs 32 4 0x504150a854b7b49774a540a59783984254a1a041504192a042a04280549784a574a592a542a540a5a185b475a194a954a05454714051504192a042808120549774a581a571a521a5 box30498_12_gram89_run32_eq (box30498_12_gram89_run64_eq))

def box30498_12_gram89 : Tree 12 := .close 68 0x504150a854b7b49774a540a59783984254a1a041504192a042a04280549784a574a592a542a540a5a185b475a194a954a05454714051504192a042808120549774a581a571a521a590a540a5a9759175a194719450a2a08254714051712095b7549774a5a9759175807370a2a082b762547195b7549787a574a582a571a5b765b265a19475a265a2
private theorem box30498_12_gram89_checked : box30498_12_gram89.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram87_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram89_run (by decide +kernel)

def box30498_12_gram87 : Tree 12 := .split 33 0x549774a521a59175a1945471712074a521a59175a19454717120549721a59175a975712095b7807387a270a2a082b76275625062a152215082a5b26576a265a250a2 5 10 (84286638039996) box30498_12_gram88 box30498_12_gram89
private theorem box30498_12_gram87_checked : box30498_12_gram87.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram83_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram87_run box30498_12_gram87_left_eq box30498_12_gram87_right_eq box30498_12_gram88_checked box30498_12_gram89_checked

def box30498_12_gram83 : Tree 12 := .split 0 0x0 2 10 (-76395330172831) box30498_12_gram84 box30498_12_gram87
theorem box30498_12_gram83_checked : box30498_12_gram83.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram82_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram83_run box30498_12_gram83_left_eq box30498_12_gram83_right_eq box30498_12_gram84_checked box30498_12_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
