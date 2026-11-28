module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.Bounds

/-! # Gram checks for row 30498 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30498_14_gram83_run : box30498_14_gram75_right.bind (run row30498Orientation.signs 0 0x0) = box30498_14_gram75_right :=
  run_from_zero row30498Orientation.signs 0 box30498_14_gram75_right

private def box30498_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram75_right 0 0 2 10 (-77435648440010) false).map Grid.toRows)
private def box30498_14_gram83_left : Option (Grid 12) := box30498_14_gram83_leftRows.map Grid.ofRows
private theorem box30498_14_gram83_left_eq : splitChild? row30498Orientation.signs box30498_14_gram75_right 0 0 2 10 (-77435648440010) false = box30498_14_gram83_left := by decide +kernel

private def box30498_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram75_right 0 0 2 10 (-77435648440010) true).map Grid.toRows)
private def box30498_14_gram83_right : Option (Grid 12) := box30498_14_gram83_rightRows.map Grid.ofRows
private theorem box30498_14_gram83_right_eq : splitChild? row30498Orientation.signs box30498_14_gram75_right 0 0 2 10 (-77435648440010) true = box30498_14_gram83_right := by decide +kernel

private def box30498_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram83_left.bind (run row30498Orientation.signs 2 0x76a2a072))).map Grid.toRows)
private def box30498_14_gram84_run0 : Option (Grid 12) := box30498_14_gram84_run0Rows.map Grid.ofRows
private theorem box30498_14_gram84_run0_eq : (box30498_14_gram83_left.bind (run row30498Orientation.signs 2 0x76a2a072)) = box30498_14_gram84_run0 := by decide +kernel

private theorem box30498_14_gram84_run : box30498_14_gram83_left.bind (run row30498Orientation.signs 2 0x76a2a072) = box30498_14_gram84_run0 :=
  box30498_14_gram84_run0_eq

private def box30498_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram84_run0 0 0 5 10 (75293651056205) false).map Grid.toRows)
private def box30498_14_gram84_left : Option (Grid 12) := box30498_14_gram84_leftRows.map Grid.ofRows
private theorem box30498_14_gram84_left_eq : splitChild? row30498Orientation.signs box30498_14_gram84_run0 0 0 5 10 (75293651056205) false = box30498_14_gram84_left := by decide +kernel

private def box30498_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram84_run0 0 0 5 10 (75293651056205) true).map Grid.toRows)
private def box30498_14_gram84_right : Option (Grid 12) := box30498_14_gram84_rightRows.map Grid.ofRows
private theorem box30498_14_gram84_right_eq : splitChild? row30498Orientation.signs box30498_14_gram84_run0 0 0 5 10 (75293651056205) true = box30498_14_gram84_right := by decide +kernel

private def box30498_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram84_left.bind (run row30498Orientation.signs 32 0x549797a574a571a5a194a954547195b7549797a574a571a5a9759175a194a954547195b7549797a574a571a5a9759175a1949574a954547195b7549797a574a571a5a9759175a1949574a954547195b7549797a574a59175a9545471549774a571a5a19495745471549774a591755471549774a571a5a1945471549774a5a97591755471712095b7807370a2a082b762215087a582a5b26575a265a250a2))).map Grid.toRows)
private def box30498_14_gram85_run0 : Option (Grid 12) := box30498_14_gram85_run0Rows.map Grid.ofRows
private theorem box30498_14_gram85_run0_eq : (box30498_14_gram84_left.bind (run row30498Orientation.signs 32 0x549797a574a571a5a194a954547195b7549797a574a571a5a9759175a194a954547195b7549797a574a571a5a9759175a1949574a954547195b7549797a574a571a5a9759175a1949574a954547195b7549797a574a59175a9545471549774a571a5a19495745471549774a591755471549774a571a5a1945471549774a5a97591755471712095b7807370a2a082b762215087a582a5b26575a265a250a2)) = box30498_14_gram85_run0 := by decide +kernel

private def box30498_14_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram85_run0.bind (run row30498Orientation.signs 32 0x549797a574a571a5a194a954547195b7549797a574a571a5a9759175a194a954547195b7549797a574a571a5a9759175a1949574a954547195b7549797a574a571a5a9759175a1949574a954547195b7549797a574a59175a95454715497))).map Grid.toRows)
private def box30498_14_gram85_run32 : Option (Grid 12) := box30498_14_gram85_run32Rows.map Grid.ofRows
private theorem box30498_14_gram85_run32_eq : (box30498_14_gram85_run0.bind (run row30498Orientation.signs 32 0x549797a574a571a5a194a954547195b7549797a574a571a5a9759175a194a954547195b7549797a574a571a5a9759175a1949574a954547195b7549797a574a571a5a9759175a1949574a954547195b7549797a574a59175a95454715497)) = box30498_14_gram85_run32 := by decide +kernel

private def box30498_14_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram85_run32.bind (run row30498Orientation.signs 15 0x549797a574a571a5a194a954547195b7549797a574a571a5a9759175a194))).map Grid.toRows)
private def box30498_14_gram85_run64 : Option (Grid 12) := box30498_14_gram85_run64Rows.map Grid.ofRows
private theorem box30498_14_gram85_run64_eq : (box30498_14_gram85_run32.bind (run row30498Orientation.signs 15 0x549797a574a571a5a194a954547195b7549797a574a571a5a9759175a194)) = box30498_14_gram85_run64 := by decide +kernel

private theorem box30498_14_gram85_run : box30498_14_gram84_left.bind (run row30498Orientation.signs 79 0x549797a574a571a5a194a954547195b7549797a574a571a5a9759175a194a954547195b7549797a574a571a5a9759175a1949574a954547195b7549797a574a571a5a9759175a1949574a954547195b7549797a574a59175a9545471549774a571a5a19495745471549774a591755471549774a571a5a1945471549774a5a97591755471712095b7807370a2a082b762215087a582a5b26575a265a250a2) = box30498_14_gram85_run64 :=
  run_from_eq row30498Orientation.signs 32 47 0x549797a574a571a5a194a954547195b7549797a574a571a5a9759175a194a954547195b7549797a574a571a5a9759175a1949574a954547195b7549797a574a571a5a9759175a1949574a954547195b7549797a574a59175a9545471549774a571a5a19495745471549774a591755471549774a571a5a1945471549774a5a97591755471712095b7807370a2a082b762215087a582a5b26575a265a250a2 box30498_14_gram85_run0_eq (run_from_eq row30498Orientation.signs 32 15 0x549797a574a571a5a194a954547195b7549797a574a571a5a9759175a194a954547195b7549797a574a571a5a9759175a1949574a954547195b7549797a574a571a5a9759175a1949574a954547195b7549797a574a59175a95454715497 box30498_14_gram85_run32_eq (box30498_14_gram85_run64_eq))

private def box30498_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram85_run64 0 0 2 10 (-80138831005638) false).map Grid.toRows)
private def box30498_14_gram85_left : Option (Grid 12) := box30498_14_gram85_leftRows.map Grid.ofRows
private theorem box30498_14_gram85_left_eq : splitChild? row30498Orientation.signs box30498_14_gram85_run64 0 0 2 10 (-80138831005638) false = box30498_14_gram85_left := by decide +kernel

private def box30498_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram85_run64 0 0 2 10 (-80138831005638) true).map Grid.toRows)
private def box30498_14_gram85_right : Option (Grid 12) := box30498_14_gram85_rightRows.map Grid.ofRows
private theorem box30498_14_gram85_right_eq : splitChild? row30498Orientation.signs box30498_14_gram85_run64 0 0 2 10 (-80138831005638) true = box30498_14_gram85_right := by decide +kernel

private def box30498_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram85_left.bind (run row30498Orientation.signs 21 0xa054a082547140515041712054b7b49774a582a540a5b475b76576a275a265a270a250a2a082a0724051))).map Grid.toRows)
private def box30498_14_gram86_run0 : Option (Grid 12) := box30498_14_gram86_run0Rows.map Grid.ofRows
private theorem box30498_14_gram86_run0_eq : (box30498_14_gram85_left.bind (run row30498Orientation.signs 21 0xa054a082547140515041712054b7b49774a582a540a5b475b76576a275a265a270a250a2a082a0724051)) = box30498_14_gram86_run0 := by decide +kernel

private theorem box30498_14_gram86_run : box30498_14_gram85_left.bind (run row30498Orientation.signs 21 0xa054a082547140515041712054b7b49774a582a540a5b475b76576a275a265a270a250a2a082a0724051) = box30498_14_gram86_run0 :=
  box30498_14_gram86_run0_eq

def box30498_14_gram86 : Tree 12 := .close 21 0xa054a082547140515041712054b7b49774a582a540a5b475b76576a275a265a270a250a2a082a0724051
private theorem box30498_14_gram86_checked : box30498_14_gram86.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram85_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram86_run (by decide +kernel)

private def box30498_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram85_right.bind (run row30498Orientation.signs 32 0x521050b660b521a5a1b4b0a450a4b0a2a082ba62547140515041712054b7b49774a582a540a5b475b175b765b265807387a276a275a265a270a250a2a08254714051))).map Grid.toRows)
private def box30498_14_gram87_run0 : Option (Grid 12) := box30498_14_gram87_run0Rows.map Grid.ofRows
private theorem box30498_14_gram87_run0_eq : (box30498_14_gram85_right.bind (run row30498Orientation.signs 32 0x521050b660b521a5a1b4b0a450a4b0a2a082ba62547140515041712054b7b49774a582a540a5b475b175b765b265807387a276a275a265a270a250a2a08254714051)) = box30498_14_gram87_run0 := by decide +kernel

private def box30498_14_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram87_run0.bind (run row30498Orientation.signs 1 0x5210))).map Grid.toRows)
private def box30498_14_gram87_run32 : Option (Grid 12) := box30498_14_gram87_run32Rows.map Grid.ofRows
private theorem box30498_14_gram87_run32_eq : (box30498_14_gram87_run0.bind (run row30498Orientation.signs 1 0x5210)) = box30498_14_gram87_run32 := by decide +kernel

private theorem box30498_14_gram87_run : box30498_14_gram85_right.bind (run row30498Orientation.signs 33 0x521050b660b521a5a1b4b0a450a4b0a2a082ba62547140515041712054b7b49774a582a540a5b475b175b765b265807387a276a275a265a270a250a2a08254714051) = box30498_14_gram87_run32 :=
  run_from_eq row30498Orientation.signs 32 1 0x521050b660b521a5a1b4b0a450a4b0a2a082ba62547140515041712054b7b49774a582a540a5b475b175b765b265807387a276a275a265a270a250a2a08254714051 box30498_14_gram87_run0_eq (box30498_14_gram87_run32_eq)

def box30498_14_gram87 : Tree 12 := .close 33 0x521050b660b521a5a1b4b0a450a4b0a2a082ba62547140515041712054b7b49774a582a540a5b475b175b765b265807387a276a275a265a270a250a2a08254714051
private theorem box30498_14_gram87_checked : box30498_14_gram87.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram85_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram87_run (by decide +kernel)

def box30498_14_gram85 : Tree 12 := .split 79 0x549797a574a571a5a194a954547195b7549797a574a571a5a9759175a194a954547195b7549797a574a571a5a9759175a1949574a954547195b7549797a574a571a5a9759175a1949574a954547195b7549797a574a59175a9545471549774a571a5a19495745471549774a591755471549774a571a5a1945471549774a5a97591755471712095b7807370a2a082b762215087a582a5b26575a265a250a2 2 10 (-80138831005638) box30498_14_gram86 box30498_14_gram87
private theorem box30498_14_gram85_checked : box30498_14_gram85.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram84_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram85_run box30498_14_gram85_left_eq box30498_14_gram85_right_eq box30498_14_gram86_checked box30498_14_gram87_checked

private def box30498_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram84_right.bind (run row30498Orientation.signs 28 0x549774a5549774a55471549774a571a55471a194549774a5a97591755471712095b7807370a2a082b762215087a582a5b26575a265a250a2))).map Grid.toRows)
private def box30498_14_gram88_run0 : Option (Grid 12) := box30498_14_gram88_run0Rows.map Grid.ofRows
private theorem box30498_14_gram88_run0_eq : (box30498_14_gram84_right.bind (run row30498Orientation.signs 28 0x549774a5549774a55471549774a571a55471a194549774a5a97591755471712095b7807370a2a082b762215087a582a5b26575a265a250a2)) = box30498_14_gram88_run0 := by decide +kernel

private theorem box30498_14_gram88_run : box30498_14_gram84_right.bind (run row30498Orientation.signs 28 0x549774a5549774a55471549774a571a55471a194549774a5a97591755471712095b7807370a2a082b762215087a582a5b26575a265a250a2) = box30498_14_gram88_run0 :=
  box30498_14_gram88_run0_eq

private def box30498_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram88_run0 0 0 2 10 (-80138831005638) false).map Grid.toRows)
private def box30498_14_gram88_left : Option (Grid 12) := box30498_14_gram88_leftRows.map Grid.ofRows
private theorem box30498_14_gram88_left_eq : splitChild? row30498Orientation.signs box30498_14_gram88_run0 0 0 2 10 (-80138831005638) false = box30498_14_gram88_left := by decide +kernel

private def box30498_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram88_run0 0 0 2 10 (-80138831005638) true).map Grid.toRows)
private def box30498_14_gram88_right : Option (Grid 12) := box30498_14_gram88_rightRows.map Grid.ofRows
private theorem box30498_14_gram88_right_eq : splitChild? row30498Orientation.signs box30498_14_gram88_run0 0 0 2 10 (-80138831005638) true = box30498_14_gram88_right := by decide +kernel

private def box30498_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram88_left.bind (run row30498Orientation.signs 16 0x821081a521a5a175a1b4ba62b49774a582a5b475b175b765b26576a275a265a2))).map Grid.toRows)
private def box30498_14_gram89_run0 : Option (Grid 12) := box30498_14_gram89_run0Rows.map Grid.ofRows
private theorem box30498_14_gram89_run0_eq : (box30498_14_gram88_left.bind (run row30498Orientation.signs 16 0x821081a521a5a175a1b4ba62b49774a582a5b475b175b765b26576a275a265a2)) = box30498_14_gram89_run0 := by decide +kernel

private theorem box30498_14_gram89_run : box30498_14_gram88_left.bind (run row30498Orientation.signs 16 0x821081a521a5a175a1b4ba62b49774a582a5b475b175b765b26576a275a265a2) = box30498_14_gram89_run0 :=
  box30498_14_gram89_run0_eq

def box30498_14_gram89 : Tree 12 := .close 16 0x821081a521a5a175a1b4ba62b49774a582a5b475b175b765b26576a275a265a2
private theorem box30498_14_gram89_checked : box30498_14_gram89.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram88_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram89_run (by decide +kernel)

private def box30498_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram88_right.bind (run row30498Orientation.signs 32 0xa05454a24051504142a0421054b7b49774a540a5a05450a2a082b762547140515041712054b7b49774a582a540a5b475b765b265807387a276a275a265a270a250a2a08254714051))).map Grid.toRows)
private def box30498_14_gram90_run0 : Option (Grid 12) := box30498_14_gram90_run0Rows.map Grid.ofRows
private theorem box30498_14_gram90_run0_eq : (box30498_14_gram88_right.bind (run row30498Orientation.signs 32 0xa05454a24051504142a0421054b7b49774a540a5a05450a2a082b762547140515041712054b7b49774a582a540a5b475b765b265807387a276a275a265a270a250a2a08254714051)) = box30498_14_gram90_run0 := by decide +kernel

private def box30498_14_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram90_run0.bind (run row30498Orientation.signs 4 0xa05454a240515041))).map Grid.toRows)
private def box30498_14_gram90_run32 : Option (Grid 12) := box30498_14_gram90_run32Rows.map Grid.ofRows
private theorem box30498_14_gram90_run32_eq : (box30498_14_gram90_run0.bind (run row30498Orientation.signs 4 0xa05454a240515041)) = box30498_14_gram90_run32 := by decide +kernel

private theorem box30498_14_gram90_run : box30498_14_gram88_right.bind (run row30498Orientation.signs 36 0xa05454a24051504142a0421054b7b49774a540a5a05450a2a082b762547140515041712054b7b49774a582a540a5b475b765b265807387a276a275a265a270a250a2a08254714051) = box30498_14_gram90_run32 :=
  run_from_eq row30498Orientation.signs 32 4 0xa05454a24051504142a0421054b7b49774a540a5a05450a2a082b762547140515041712054b7b49774a582a540a5b475b765b265807387a276a275a265a270a250a2a08254714051 box30498_14_gram90_run0_eq (box30498_14_gram90_run32_eq)

def box30498_14_gram90 : Tree 12 := .close 36 0xa05454a24051504142a0421054b7b49774a540a5a05450a2a082b762547140515041712054b7b49774a582a540a5b475b765b265807387a276a275a265a270a250a2a08254714051
private theorem box30498_14_gram90_checked : box30498_14_gram90.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram88_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram90_run (by decide +kernel)

def box30498_14_gram88 : Tree 12 := .split 28 0x549774a5549774a55471549774a571a55471a194549774a5a97591755471712095b7807370a2a082b762215087a582a5b26575a265a250a2 2 10 (-80138831005638) box30498_14_gram89 box30498_14_gram90
private theorem box30498_14_gram88_checked : box30498_14_gram88.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram84_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram88_run box30498_14_gram88_left_eq box30498_14_gram88_right_eq box30498_14_gram89_checked box30498_14_gram90_checked

def box30498_14_gram84 : Tree 12 := .split 2 0x76a2a072 5 10 (75293651056205) box30498_14_gram85 box30498_14_gram88
private theorem box30498_14_gram84_checked : box30498_14_gram84.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram83_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram84_run box30498_14_gram84_left_eq box30498_14_gram84_right_eq box30498_14_gram85_checked box30498_14_gram88_checked

private def box30498_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram83_right.bind (run row30498Orientation.signs 10 0x215070a250a2a082b762b265807387a276a265a2))).map Grid.toRows)
private def box30498_14_gram91_run0 : Option (Grid 12) := box30498_14_gram91_run0Rows.map Grid.ofRows
private theorem box30498_14_gram91_run0_eq : (box30498_14_gram83_right.bind (run row30498Orientation.signs 10 0x215070a250a2a082b762b265807387a276a265a2)) = box30498_14_gram91_run0 := by decide +kernel

private theorem box30498_14_gram91_run : box30498_14_gram83_right.bind (run row30498Orientation.signs 10 0x215070a250a2a082b762b265807387a276a265a2) = box30498_14_gram91_run0 :=
  box30498_14_gram91_run0_eq

private def box30498_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram91_run0 0 0 5 10 (75293651056205) false).map Grid.toRows)
private def box30498_14_gram91_left : Option (Grid 12) := box30498_14_gram91_leftRows.map Grid.ofRows
private theorem box30498_14_gram91_left_eq : splitChild? row30498Orientation.signs box30498_14_gram91_run0 0 0 5 10 (75293651056205) false = box30498_14_gram91_left := by decide +kernel

private def box30498_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram91_run0 0 0 5 10 (75293651056205) true).map Grid.toRows)
private def box30498_14_gram91_right : Option (Grid 12) := box30498_14_gram91_rightRows.map Grid.ofRows
private theorem box30498_14_gram91_right_eq : splitChild? row30498Orientation.signs box30498_14_gram91_run0 0 0 5 10 (75293651056205) true = box30498_14_gram91_right := by decide +kernel

private def box30498_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram91_left.bind (run row30498Orientation.signs 32 0x95b7549797a574a571a5a9759175a194a95470a295715471a051712095b7549797a574a571a5a975917591a4a194a95470a295715471a051712095b7549797a574a571a5a9759175a194a95470a295715471a05195b7549797a574a571a5a9759175a194a954547195b7549797a574a571a5a9759175a194a9549571547195b7549797a574a571a59175a194a95495715471549774a571a59175a1945471549774a571a59175a1945471549774a571a5917591a4a19450a2a08271a5a9759175a19480735471712095b7549787a574a5a975917570a2a082b76275625471712095b782a5b765b26575a265a2a152))).map Grid.toRows)
private def box30498_14_gram92_run0 : Option (Grid 12) := box30498_14_gram92_run0Rows.map Grid.ofRows
private theorem box30498_14_gram92_run0_eq : (box30498_14_gram91_left.bind (run row30498Orientation.signs 32 0x95b7549797a574a571a5a9759175a194a95470a295715471a051712095b7549797a574a571a5a975917591a4a194a95470a295715471a051712095b7549797a574a571a5a9759175a194a95470a295715471a05195b7549797a574a571a5a9759175a194a954547195b7549797a574a571a5a9759175a194a9549571547195b7549797a574a571a59175a194a95495715471549774a571a59175a1945471549774a571a59175a1945471549774a571a5917591a4a19450a2a08271a5a9759175a19480735471712095b7549787a574a5a975917570a2a082b76275625471712095b782a5b765b26575a265a2a152)) = box30498_14_gram92_run0 := by decide +kernel

private def box30498_14_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram92_run0.bind (run row30498Orientation.signs 32 0x95b7549797a574a571a5a9759175a194a95470a295715471a051712095b7549797a574a571a5a975917591a4a194a95470a295715471a051712095b7549797a574a571a5a9759175a194a95470a295715471a05195b7549797a574a571a5a9759175a194a954547195b7549797a574a571a5a9759175a194a9549571547195b7549797a574a571a59175a194a95495715471549774a571a59175a1945471549774a571a59175a1945471549774a5))).map Grid.toRows)
private def box30498_14_gram92_run32 : Option (Grid 12) := box30498_14_gram92_run32Rows.map Grid.ofRows
private theorem box30498_14_gram92_run32_eq : (box30498_14_gram92_run0.bind (run row30498Orientation.signs 32 0x95b7549797a574a571a5a9759175a194a95470a295715471a051712095b7549797a574a571a5a975917591a4a194a95470a295715471a051712095b7549797a574a571a5a9759175a194a95470a295715471a05195b7549797a574a571a5a9759175a194a954547195b7549797a574a571a5a9759175a194a9549571547195b7549797a574a571a59175a194a95495715471549774a571a59175a1945471549774a571a59175a1945471549774a5)) = box30498_14_gram92_run32 := by decide +kernel

private def box30498_14_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram92_run32.bind (run row30498Orientation.signs 32 0x95b7549797a574a571a5a9759175a194a95470a295715471a051712095b7549797a574a571a5a975917591a4a194a95470a295715471a051712095b7549797a574a571a5a9759175a194a95470a295715471a05195b7549797a574a571a5a9759175a194a954547195b7549797a5))).map Grid.toRows)
private def box30498_14_gram92_run64 : Option (Grid 12) := box30498_14_gram92_run64Rows.map Grid.ofRows
private theorem box30498_14_gram92_run64_eq : (box30498_14_gram92_run32.bind (run row30498Orientation.signs 32 0x95b7549797a574a571a5a9759175a194a95470a295715471a051712095b7549797a574a571a5a975917591a4a194a95470a295715471a051712095b7549797a574a571a5a9759175a194a95470a295715471a05195b7549797a574a571a5a9759175a194a954547195b7549797a5)) = box30498_14_gram92_run64 := by decide +kernel

private def box30498_14_gram92_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram92_run64.bind (run row30498Orientation.signs 23 0x95b7549797a574a571a5a9759175a194a95470a295715471a051712095b7549797a574a571a5a975917591a4a194))).map Grid.toRows)
private def box30498_14_gram92_run96 : Option (Grid 12) := box30498_14_gram92_run96Rows.map Grid.ofRows
private theorem box30498_14_gram92_run96_eq : (box30498_14_gram92_run64.bind (run row30498Orientation.signs 23 0x95b7549797a574a571a5a9759175a194a95470a295715471a051712095b7549797a574a571a5a975917591a4a194)) = box30498_14_gram92_run96 := by decide +kernel

private theorem box30498_14_gram92_run : box30498_14_gram91_left.bind (run row30498Orientation.signs 119 0x95b7549797a574a571a5a9759175a194a95470a295715471a051712095b7549797a574a571a5a975917591a4a194a95470a295715471a051712095b7549797a574a571a5a9759175a194a95470a295715471a05195b7549797a574a571a5a9759175a194a954547195b7549797a574a571a5a9759175a194a9549571547195b7549797a574a571a59175a194a95495715471549774a571a59175a1945471549774a571a59175a1945471549774a571a5917591a4a19450a2a08271a5a9759175a19480735471712095b7549787a574a5a975917570a2a082b76275625471712095b782a5b765b26575a265a2a152) = box30498_14_gram92_run96 :=
  run_from_eq row30498Orientation.signs 32 87 0x95b7549797a574a571a5a9759175a194a95470a295715471a051712095b7549797a574a571a5a975917591a4a194a95470a295715471a051712095b7549797a574a571a5a9759175a194a95470a295715471a05195b7549797a574a571a5a9759175a194a954547195b7549797a574a571a5a9759175a194a9549571547195b7549797a574a571a59175a194a95495715471549774a571a59175a1945471549774a571a59175a1945471549774a571a5917591a4a19450a2a08271a5a9759175a19480735471712095b7549787a574a5a975917570a2a082b76275625471712095b782a5b765b26575a265a2a152 box30498_14_gram92_run0_eq (run_from_eq row30498Orientation.signs 32 55 0x95b7549797a574a571a5a9759175a194a95470a295715471a051712095b7549797a574a571a5a975917591a4a194a95470a295715471a051712095b7549797a574a571a5a9759175a194a95470a295715471a05195b7549797a574a571a5a9759175a194a954547195b7549797a574a571a5a9759175a194a9549571547195b7549797a574a571a59175a194a95495715471549774a571a59175a1945471549774a571a59175a1945471549774a5 box30498_14_gram92_run32_eq (run_from_eq row30498Orientation.signs 32 23 0x95b7549797a574a571a5a9759175a194a95470a295715471a051712095b7549797a574a571a5a975917591a4a194a95470a295715471a051712095b7549797a574a571a5a9759175a194a95470a295715471a05195b7549797a574a571a5a9759175a194a954547195b7549797a5 box30498_14_gram92_run64_eq (box30498_14_gram92_run96_eq)))

private def box30498_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram92_run96 0 0 2 10 (-74732465874382) false).map Grid.toRows)
private def box30498_14_gram92_left : Option (Grid 12) := box30498_14_gram92_leftRows.map Grid.ofRows
private theorem box30498_14_gram92_left_eq : splitChild? row30498Orientation.signs box30498_14_gram92_run96 0 0 2 10 (-74732465874382) false = box30498_14_gram92_left := by decide +kernel

private def box30498_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram92_run96 0 0 2 10 (-74732465874382) true).map Grid.toRows)
private def box30498_14_gram92_right : Option (Grid 12) := box30498_14_gram92_rightRows.map Grid.ofRows
private theorem box30498_14_gram92_right_eq : splitChild? row30498Orientation.signs box30498_14_gram92_run96 0 0 2 10 (-74732465874382) true = box30498_14_gram92_right := by decide +kernel

private def box30498_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram92_left.bind (run row30498Orientation.signs 13 0x821081a521a5a1b4ba62b49774a5b475b175b765b26575a265a2))).map Grid.toRows)
private def box30498_14_gram93_run0 : Option (Grid 12) := box30498_14_gram93_run0Rows.map Grid.ofRows
private theorem box30498_14_gram93_run0_eq : (box30498_14_gram92_left.bind (run row30498Orientation.signs 13 0x821081a521a5a1b4ba62b49774a5b475b175b765b26575a265a2)) = box30498_14_gram93_run0 := by decide +kernel

private theorem box30498_14_gram93_run : box30498_14_gram92_left.bind (run row30498Orientation.signs 13 0x821081a521a5a1b4ba62b49774a5b475b175b765b26575a265a2) = box30498_14_gram93_run0 :=
  box30498_14_gram93_run0_eq

def box30498_14_gram93 : Tree 12 := .close 13 0x821081a521a5a1b4ba62b49774a5b475b175b765b26575a265a2
private theorem box30498_14_gram93_checked : box30498_14_gram93.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram92_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram93_run (by decide +kernel)

private def box30498_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram92_right.bind (run row30498Orientation.signs 32 0x10b9b0a991a590a5a975b175a1b4b1a491a490a4a954a054b0a2a082ba6295715471a0514051ba41504171b995b754b7b49797a574a582a571a540a5ba75a975b475b1759175b765b26591a4a194a954807387a276a275a265a270a250a2a082a1525471a05140517120))).map Grid.toRows)
private def box30498_14_gram94_run0 : Option (Grid 12) := box30498_14_gram94_run0Rows.map Grid.ofRows
private theorem box30498_14_gram94_run0_eq : (box30498_14_gram92_right.bind (run row30498Orientation.signs 32 0x10b9b0a991a590a5a975b175a1b4b1a491a490a4a954a054b0a2a082ba6295715471a0514051ba41504171b995b754b7b49797a574a582a571a540a5ba75a975b475b1759175b765b26591a4a194a954807387a276a275a265a270a250a2a082a1525471a05140517120)) = box30498_14_gram94_run0 := by decide +kernel

private def box30498_14_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram94_run0.bind (run row30498Orientation.signs 21 0x10b9b0a991a590a5a975b175a1b4b1a491a490a4a954a054b0a2a082ba6295715471a0514051ba415041))).map Grid.toRows)
private def box30498_14_gram94_run32 : Option (Grid 12) := box30498_14_gram94_run32Rows.map Grid.ofRows
private theorem box30498_14_gram94_run32_eq : (box30498_14_gram94_run0.bind (run row30498Orientation.signs 21 0x10b9b0a991a590a5a975b175a1b4b1a491a490a4a954a054b0a2a082ba6295715471a0514051ba415041)) = box30498_14_gram94_run32 := by decide +kernel

private theorem box30498_14_gram94_run : box30498_14_gram92_right.bind (run row30498Orientation.signs 53 0x10b9b0a991a590a5a975b175a1b4b1a491a490a4a954a054b0a2a082ba6295715471a0514051ba41504171b995b754b7b49797a574a582a571a540a5ba75a975b475b1759175b765b26591a4a194a954807387a276a275a265a270a250a2a082a1525471a05140517120) = box30498_14_gram94_run32 :=
  run_from_eq row30498Orientation.signs 32 21 0x10b9b0a991a590a5a975b175a1b4b1a491a490a4a954a054b0a2a082ba6295715471a0514051ba41504171b995b754b7b49797a574a582a571a540a5ba75a975b475b1759175b765b26591a4a194a954807387a276a275a265a270a250a2a082a1525471a05140517120 box30498_14_gram94_run0_eq (box30498_14_gram94_run32_eq)

def box30498_14_gram94 : Tree 12 := .close 53 0x10b9b0a991a590a5a975b175a1b4b1a491a490a4a954a054b0a2a082ba6295715471a0514051ba41504171b995b754b7b49797a574a582a571a540a5ba75a975b475b1759175b765b26591a4a194a954807387a276a275a265a270a250a2a082a1525471a05140517120
private theorem box30498_14_gram94_checked : box30498_14_gram94.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram92_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram94_run (by decide +kernel)

def box30498_14_gram92 : Tree 12 := .split 119 0x95b7549797a574a571a5a9759175a194a95470a295715471a051712095b7549797a574a571a5a975917591a4a194a95470a295715471a051712095b7549797a574a571a5a9759175a194a95470a295715471a05195b7549797a574a571a5a9759175a194a954547195b7549797a574a571a5a9759175a194a9549571547195b7549797a574a571a59175a194a95495715471549774a571a59175a1945471549774a571a59175a1945471549774a571a5917591a4a19450a2a08271a5a9759175a19480735471712095b7549787a574a5a975917570a2a082b76275625471712095b782a5b765b26575a265a2a152 2 10 (-74732465874382) box30498_14_gram93 box30498_14_gram94
private theorem box30498_14_gram92_checked : box30498_14_gram92.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram91_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram92_run box30498_14_gram92_left_eq box30498_14_gram92_right_eq box30498_14_gram93_checked box30498_14_gram94_checked

private def box30498_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram91_right.bind (run row30498Orientation.signs 18 0x9175549774a55471549774a5a97580735471712095b7b762756287a582a5b26575a265a2))).map Grid.toRows)
private def box30498_14_gram95_run0 : Option (Grid 12) := box30498_14_gram95_run0Rows.map Grid.ofRows
private theorem box30498_14_gram95_run0_eq : (box30498_14_gram91_right.bind (run row30498Orientation.signs 18 0x9175549774a55471549774a5a97580735471712095b7b762756287a582a5b26575a265a2)) = box30498_14_gram95_run0 := by decide +kernel

private theorem box30498_14_gram95_run : box30498_14_gram91_right.bind (run row30498Orientation.signs 18 0x9175549774a55471549774a5a97580735471712095b7b762756287a582a5b26575a265a2) = box30498_14_gram95_run0 :=
  box30498_14_gram95_run0_eq

private def box30498_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram95_run0 0 0 2 10 (-74732465874382) false).map Grid.toRows)
private def box30498_14_gram95_left : Option (Grid 12) := box30498_14_gram95_leftRows.map Grid.ofRows
private theorem box30498_14_gram95_left_eq : splitChild? row30498Orientation.signs box30498_14_gram95_run0 0 0 2 10 (-74732465874382) false = box30498_14_gram95_left := by decide +kernel

private def box30498_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram95_run0 0 0 2 10 (-74732465874382) true).map Grid.toRows)
private def box30498_14_gram95_right : Option (Grid 12) := box30498_14_gram95_rightRows.map Grid.ofRows
private theorem box30498_14_gram95_right_eq : splitChild? row30498Orientation.signs box30498_14_gram95_run0 0 0 2 10 (-74732465874382) true = box30498_14_gram95_right := by decide +kernel

private def box30498_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram95_left.bind (run row30498Orientation.signs 32 0x50a4a08254714051504154b7b49774a540a5b475807387a270a250a2a082b76254714051712054b7b49774a582a571a5b475b765b265a194807387a276a275a265a270a250a2a0825471))).map Grid.toRows)
private def box30498_14_gram96_run0 : Option (Grid 12) := box30498_14_gram96_run0Rows.map Grid.ofRows
private theorem box30498_14_gram96_run0_eq : (box30498_14_gram95_left.bind (run row30498Orientation.signs 32 0x50a4a08254714051504154b7b49774a540a5b475807387a270a250a2a082b76254714051712054b7b49774a582a571a5b475b765b265a194807387a276a275a265a270a250a2a0825471)) = box30498_14_gram96_run0 := by decide +kernel

private def box30498_14_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram96_run0.bind (run row30498Orientation.signs 5 0x50a4a082547140515041))).map Grid.toRows)
private def box30498_14_gram96_run32 : Option (Grid 12) := box30498_14_gram96_run32Rows.map Grid.ofRows
private theorem box30498_14_gram96_run32_eq : (box30498_14_gram96_run0.bind (run row30498Orientation.signs 5 0x50a4a082547140515041)) = box30498_14_gram96_run32 := by decide +kernel

private theorem box30498_14_gram96_run : box30498_14_gram95_left.bind (run row30498Orientation.signs 37 0x50a4a08254714051504154b7b49774a540a5b475807387a270a250a2a082b76254714051712054b7b49774a582a571a5b475b765b265a194807387a276a275a265a270a250a2a0825471) = box30498_14_gram96_run32 :=
  run_from_eq row30498Orientation.signs 32 5 0x50a4a08254714051504154b7b49774a540a5b475807387a270a250a2a082b76254714051712054b7b49774a582a571a5b475b765b265a194807387a276a275a265a270a250a2a0825471 box30498_14_gram96_run0_eq (box30498_14_gram96_run32_eq)

def box30498_14_gram96 : Tree 12 := .close 37 0x50a4a08254714051504154b7b49774a540a5b475807387a270a250a2a082b76254714051712054b7b49774a582a571a5b475b765b265a194807387a276a275a265a270a250a2a0825471
private theorem box30498_14_gram96_checked : box30498_14_gram96.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram95_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram96_run (by decide +kernel)

private def box30498_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram95_right.bind (run row30498Orientation.signs 32 0xa054a082547140515041712054b7b49774a540a5b475807370a250a2a082b762756254714051712054b7b49774a582a571a5b765b265a194807387a276a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_14_gram97_run0 : Option (Grid 12) := box30498_14_gram97_run0Rows.map Grid.ofRows
private theorem box30498_14_gram97_run0_eq : (box30498_14_gram95_right.bind (run row30498Orientation.signs 32 0xa054a082547140515041712054b7b49774a540a5b475807370a250a2a082b762756254714051712054b7b49774a582a571a5b765b265a194807387a276a275a265a270a250a2a082)) = box30498_14_gram97_run0 := by decide +kernel

private def box30498_14_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram97_run0.bind (run row30498Orientation.signs 4 0xa054a08254714051))).map Grid.toRows)
private def box30498_14_gram97_run32 : Option (Grid 12) := box30498_14_gram97_run32Rows.map Grid.ofRows
private theorem box30498_14_gram97_run32_eq : (box30498_14_gram97_run0.bind (run row30498Orientation.signs 4 0xa054a08254714051)) = box30498_14_gram97_run32 := by decide +kernel

private theorem box30498_14_gram97_run : box30498_14_gram95_right.bind (run row30498Orientation.signs 36 0xa054a082547140515041712054b7b49774a540a5b475807370a250a2a082b762756254714051712054b7b49774a582a571a5b765b265a194807387a276a275a265a270a250a2a082) = box30498_14_gram97_run32 :=
  run_from_eq row30498Orientation.signs 32 4 0xa054a082547140515041712054b7b49774a540a5b475807370a250a2a082b762756254714051712054b7b49774a582a571a5b765b265a194807387a276a275a265a270a250a2a082 box30498_14_gram97_run0_eq (box30498_14_gram97_run32_eq)

def box30498_14_gram97 : Tree 12 := .close 36 0xa054a082547140515041712054b7b49774a540a5b475807370a250a2a082b762756254714051712054b7b49774a582a571a5b765b265a194807387a276a275a265a270a250a2a082
private theorem box30498_14_gram97_checked : box30498_14_gram97.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram97_run (by decide +kernel)

def box30498_14_gram95 : Tree 12 := .split 18 0x9175549774a55471549774a5a97580735471712095b7b762756287a582a5b26575a265a2 2 10 (-74732465874382) box30498_14_gram96 box30498_14_gram97
private theorem box30498_14_gram95_checked : box30498_14_gram95.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram91_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram95_run box30498_14_gram95_left_eq box30498_14_gram95_right_eq box30498_14_gram96_checked box30498_14_gram97_checked

def box30498_14_gram91 : Tree 12 := .split 10 0x215070a250a2a082b762b265807387a276a265a2 5 10 (75293651056205) box30498_14_gram92 box30498_14_gram95
private theorem box30498_14_gram91_checked : box30498_14_gram91.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram83_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram91_run box30498_14_gram91_left_eq box30498_14_gram91_right_eq box30498_14_gram92_checked box30498_14_gram95_checked

def box30498_14_gram83 : Tree 12 := .split 0 0x0 2 10 (-77435648440010) box30498_14_gram84 box30498_14_gram91
theorem box30498_14_gram83_checked : box30498_14_gram83.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram75_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram83_run box30498_14_gram83_left_eq box30498_14_gram83_right_eq box30498_14_gram84_checked box30498_14_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
