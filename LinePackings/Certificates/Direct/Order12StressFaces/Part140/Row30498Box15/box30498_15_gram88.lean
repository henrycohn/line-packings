module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.Bounds

/-! # Gram checks for row 30498 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram87_left.bind (run row30498Orientation.signs 2 0x215050a2))).map Grid.toRows)
private def box30498_15_gram88_run0 : Option (Grid 12) := box30498_15_gram88_run0Rows.map Grid.ofRows
private theorem box30498_15_gram88_run0_eq : (box30498_15_gram87_left.bind (run row30498Orientation.signs 2 0x215050a2)) = box30498_15_gram88_run0 := by decide +kernel

private theorem box30498_15_gram88_run : box30498_15_gram87_left.bind (run row30498Orientation.signs 2 0x215050a2) = box30498_15_gram88_run0 :=
  box30498_15_gram88_run0_eq

private def box30498_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram88_run0 0 0 2 10 (-77951992372148) false).map Grid.toRows)
private def box30498_15_gram88_left : Option (Grid 12) := box30498_15_gram88_leftRows.map Grid.ofRows
private theorem box30498_15_gram88_left_eq : splitChild? row30498Orientation.signs box30498_15_gram88_run0 0 0 2 10 (-77951992372148) false = box30498_15_gram88_left := by decide +kernel

private def box30498_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram88_run0 0 0 2 10 (-77951992372148) true).map Grid.toRows)
private def box30498_15_gram88_right : Option (Grid 12) := box30498_15_gram88_rightRows.map Grid.ofRows
private theorem box30498_15_gram88_right_eq : splitChild? row30498Orientation.signs box30498_15_gram88_run0 0 0 2 10 (-77951992372148) true = box30498_15_gram88_right := by decide +kernel

private def box30498_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram88_left.bind (run row30498Orientation.signs 1 0x76a2))).map Grid.toRows)
private def box30498_15_gram89_run0 : Option (Grid 12) := box30498_15_gram89_run0Rows.map Grid.ofRows
private theorem box30498_15_gram89_run0_eq : (box30498_15_gram88_left.bind (run row30498Orientation.signs 1 0x76a2)) = box30498_15_gram89_run0 := by decide +kernel

private theorem box30498_15_gram89_run : box30498_15_gram88_left.bind (run row30498Orientation.signs 1 0x76a2) = box30498_15_gram89_run0 :=
  box30498_15_gram89_run0_eq

private def box30498_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram89_run0 0 0 5 10 (66960527069695) false).map Grid.toRows)
private def box30498_15_gram89_left : Option (Grid 12) := box30498_15_gram89_leftRows.map Grid.ofRows
private theorem box30498_15_gram89_left_eq : splitChild? row30498Orientation.signs box30498_15_gram89_run0 0 0 5 10 (66960527069695) false = box30498_15_gram89_left := by decide +kernel

private def box30498_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram89_run0 0 0 5 10 (66960527069695) true).map Grid.toRows)
private def box30498_15_gram89_right : Option (Grid 12) := box30498_15_gram89_rightRows.map Grid.ofRows
private theorem box30498_15_gram89_right_eq : splitChild? row30498Orientation.signs box30498_15_gram89_run0 0 0 5 10 (66960527069695) true = box30498_15_gram89_right := by decide +kernel

private def box30498_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram89_left.bind (run row30498Orientation.signs 21 0x549774a571a5a194549774a55471549774a5a97591755471712095b770a2a082b76282a5b26575a265a2))).map Grid.toRows)
private def box30498_15_gram90_run0 : Option (Grid 12) := box30498_15_gram90_run0Rows.map Grid.ofRows
private theorem box30498_15_gram90_run0_eq : (box30498_15_gram89_left.bind (run row30498Orientation.signs 21 0x549774a571a5a194549774a55471549774a5a97591755471712095b770a2a082b76282a5b26575a265a2)) = box30498_15_gram90_run0 := by decide +kernel

private theorem box30498_15_gram90_run : box30498_15_gram89_left.bind (run row30498Orientation.signs 21 0x549774a571a5a194549774a55471549774a5a97591755471712095b770a2a082b76282a5b26575a265a2) = box30498_15_gram90_run0 :=
  box30498_15_gram90_run0_eq

private def box30498_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram90_run0 0 0 2 10 (-80622860173179) false).map Grid.toRows)
private def box30498_15_gram90_left : Option (Grid 12) := box30498_15_gram90_leftRows.map Grid.ofRows
private theorem box30498_15_gram90_left_eq : splitChild? row30498Orientation.signs box30498_15_gram90_run0 0 0 2 10 (-80622860173179) false = box30498_15_gram90_left := by decide +kernel

private def box30498_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram90_run0 0 0 2 10 (-80622860173179) true).map Grid.toRows)
private def box30498_15_gram90_right : Option (Grid 12) := box30498_15_gram90_rightRows.map Grid.ofRows
private theorem box30498_15_gram90_right_eq : splitChild? row30498Orientation.signs box30498_15_gram90_run0 0 0 2 10 (-80622860173179) true = box30498_15_gram90_right := by decide +kernel

private def box30498_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram90_left.bind (run row30498Orientation.signs 20 0x754171b954b7b49774a5b17591a4712054b7b49774a5a975b475b76576a275a265a270a2a082a152))).map Grid.toRows)
private def box30498_15_gram91_run0 : Option (Grid 12) := box30498_15_gram91_run0Rows.map Grid.ofRows
private theorem box30498_15_gram91_run0_eq : (box30498_15_gram90_left.bind (run row30498Orientation.signs 20 0x754171b954b7b49774a5b17591a4712054b7b49774a5a975b475b76576a275a265a270a2a082a152)) = box30498_15_gram91_run0 := by decide +kernel

private theorem box30498_15_gram91_run : box30498_15_gram90_left.bind (run row30498Orientation.signs 20 0x754171b954b7b49774a5b17591a4712054b7b49774a5a975b475b76576a275a265a270a2a082a152) = box30498_15_gram91_run0 :=
  box30498_15_gram91_run0_eq

def box30498_15_gram91 : Tree 12 := .close 20 0x754171b954b7b49774a5b17591a4712054b7b49774a5a975b475b76576a275a265a270a2a082a152
private theorem box30498_15_gram91_checked : box30498_15_gram91.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram90_left = true :=
  Tree.checkToFrom_close_eq box30498_15_gram91_run (by decide +kernel)

private def box30498_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram90_right.bind (run row30498Orientation.signs 32 0x94b1b471b761b74171b9b49774a591a571a5a975b175a1b4b1a491a49574a954ba62b76261525471712095b754b7b49774a5a975b475b175b765b26576a275a265a270a2a1525471))).map Grid.toRows)
private def box30498_15_gram92_run0 : Option (Grid 12) := box30498_15_gram92_run0Rows.map Grid.ofRows
private theorem box30498_15_gram92_run0_eq : (box30498_15_gram90_right.bind (run row30498Orientation.signs 32 0x94b1b471b761b74171b9b49774a591a571a5a975b175a1b4b1a491a49574a954ba62b76261525471712095b754b7b49774a5a975b475b175b765b26576a275a265a270a2a1525471)) = box30498_15_gram92_run0 := by decide +kernel

private def box30498_15_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram92_run0.bind (run row30498Orientation.signs 4 0x94b1b471b761b741))).map Grid.toRows)
private def box30498_15_gram92_run32 : Option (Grid 12) := box30498_15_gram92_run32Rows.map Grid.ofRows
private theorem box30498_15_gram92_run32_eq : (box30498_15_gram92_run0.bind (run row30498Orientation.signs 4 0x94b1b471b761b741)) = box30498_15_gram92_run32 := by decide +kernel

private theorem box30498_15_gram92_run : box30498_15_gram90_right.bind (run row30498Orientation.signs 36 0x94b1b471b761b74171b9b49774a591a571a5a975b175a1b4b1a491a49574a954ba62b76261525471712095b754b7b49774a5a975b475b175b765b26576a275a265a270a2a1525471) = box30498_15_gram92_run32 :=
  run_from_eq row30498Orientation.signs 32 4 0x94b1b471b761b74171b9b49774a591a571a5a975b175a1b4b1a491a49574a954ba62b76261525471712095b754b7b49774a5a975b475b175b765b26576a275a265a270a2a1525471 box30498_15_gram92_run0_eq (box30498_15_gram92_run32_eq)

def box30498_15_gram92 : Tree 12 := .close 36 0x94b1b471b761b74171b9b49774a591a571a5a975b175a1b4b1a491a49574a954ba62b76261525471712095b754b7b49774a5a975b475b175b765b26576a275a265a270a2a1525471
private theorem box30498_15_gram92_checked : box30498_15_gram92.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram90_right = true :=
  Tree.checkToFrom_close_eq box30498_15_gram92_run (by decide +kernel)

def box30498_15_gram90 : Tree 12 := .split 21 0x549774a571a5a194549774a55471549774a5a97591755471712095b770a2a082b76282a5b26575a265a2 2 10 (-80622860173179) box30498_15_gram91 box30498_15_gram92
private theorem box30498_15_gram90_checked : box30498_15_gram90.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram89_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram90_run box30498_15_gram90_left_eq box30498_15_gram90_right_eq box30498_15_gram91_checked box30498_15_gram92_checked

private def box30498_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram89_right.bind (run row30498Orientation.signs 24 0x549774a571a5a1945471549774a59175549774a55471549774a5a9755471712095b770a2a082b76282a5b26575a265a2))).map Grid.toRows)
private def box30498_15_gram93_run0 : Option (Grid 12) := box30498_15_gram93_run0Rows.map Grid.ofRows
private theorem box30498_15_gram93_run0_eq : (box30498_15_gram89_right.bind (run row30498Orientation.signs 24 0x549774a571a5a1945471549774a59175549774a55471549774a5a9755471712095b770a2a082b76282a5b26575a265a2)) = box30498_15_gram93_run0 := by decide +kernel

private theorem box30498_15_gram93_run : box30498_15_gram89_right.bind (run row30498Orientation.signs 24 0x549774a571a5a1945471549774a59175549774a55471549774a5a9755471712095b770a2a082b76282a5b26575a265a2) = box30498_15_gram93_run0 :=
  box30498_15_gram93_run0_eq

private def box30498_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram93_run0 0 0 2 10 (-80622860173179) false).map Grid.toRows)
private def box30498_15_gram93_left : Option (Grid 12) := box30498_15_gram93_leftRows.map Grid.ofRows
private theorem box30498_15_gram93_left_eq : splitChild? row30498Orientation.signs box30498_15_gram93_run0 0 0 2 10 (-80622860173179) false = box30498_15_gram93_left := by decide +kernel

private def box30498_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram93_run0 0 0 2 10 (-80622860173179) true).map Grid.toRows)
private def box30498_15_gram93_right : Option (Grid 12) := box30498_15_gram93_rightRows.map Grid.ofRows
private theorem box30498_15_gram93_right_eq : splitChild? row30498Orientation.signs box30498_15_gram93_run0 0 0 2 10 (-80622860173179) true = box30498_15_gram93_right := by decide +kernel

private def box30498_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram93_left.bind (run row30498Orientation.signs 32 0x50a454714051504154b7b49774a571a540a5b475a1b450a2a082ba62b76254714051712054b7b49774a582a521a5b475b175b765b26576a275a265a270a250a2a082a0725471))).map Grid.toRows)
private def box30498_15_gram94_run0 : Option (Grid 12) := box30498_15_gram94_run0Rows.map Grid.ofRows
private theorem box30498_15_gram94_run0_eq : (box30498_15_gram93_left.bind (run row30498Orientation.signs 32 0x50a454714051504154b7b49774a571a540a5b475a1b450a2a082ba62b76254714051712054b7b49774a582a521a5b475b175b765b26576a275a265a270a250a2a082a0725471)) = box30498_15_gram94_run0 := by decide +kernel

private def box30498_15_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram94_run0.bind (run row30498Orientation.signs 3 0x50a454714051))).map Grid.toRows)
private def box30498_15_gram94_run32 : Option (Grid 12) := box30498_15_gram94_run32Rows.map Grid.ofRows
private theorem box30498_15_gram94_run32_eq : (box30498_15_gram94_run0.bind (run row30498Orientation.signs 3 0x50a454714051)) = box30498_15_gram94_run32 := by decide +kernel

private theorem box30498_15_gram94_run : box30498_15_gram93_left.bind (run row30498Orientation.signs 35 0x50a454714051504154b7b49774a571a540a5b475a1b450a2a082ba62b76254714051712054b7b49774a582a521a5b475b175b765b26576a275a265a270a250a2a082a0725471) = box30498_15_gram94_run32 :=
  run_from_eq row30498Orientation.signs 32 3 0x50a454714051504154b7b49774a571a540a5b475a1b450a2a082ba62b76254714051712054b7b49774a582a521a5b475b175b765b26576a275a265a270a250a2a082a0725471 box30498_15_gram94_run0_eq (box30498_15_gram94_run32_eq)

def box30498_15_gram94 : Tree 12 := .close 35 0x50a454714051504154b7b49774a571a540a5b475a1b450a2a082ba62b76254714051712054b7b49774a582a521a5b475b175b765b26576a275a265a270a250a2a082a0725471
private theorem box30498_15_gram94_checked : box30498_15_gram94.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram93_left = true :=
  Tree.checkToFrom_close_eq box30498_15_gram94_run (by decide +kernel)

private def box30498_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram93_right.bind (run row30498Orientation.signs 32 0x94b1b471b74171b9b49774a591a571a5a975a1b4b1a491a49574a954547195b754b7b49774a571a5a975b475b175a1b4ba62b7625471712095b754b7b49774a5b475b175b765b26576a275a265a270a2a152))).map Grid.toRows)
private def box30498_15_gram95_run0 : Option (Grid 12) := box30498_15_gram95_run0Rows.map Grid.ofRows
private theorem box30498_15_gram95_run0_eq : (box30498_15_gram93_right.bind (run row30498Orientation.signs 32 0x94b1b471b74171b9b49774a591a571a5a975a1b4b1a491a49574a954547195b754b7b49774a571a5a975b475b175a1b4ba62b7625471712095b754b7b49774a5b475b175b765b26576a275a265a270a2a152)) = box30498_15_gram95_run0 := by decide +kernel

private def box30498_15_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram95_run0.bind (run row30498Orientation.signs 9 0x94b1b471b74171b9b49774a591a571a5a975))).map Grid.toRows)
private def box30498_15_gram95_run32 : Option (Grid 12) := box30498_15_gram95_run32Rows.map Grid.ofRows
private theorem box30498_15_gram95_run32_eq : (box30498_15_gram95_run0.bind (run row30498Orientation.signs 9 0x94b1b471b74171b9b49774a591a571a5a975)) = box30498_15_gram95_run32 := by decide +kernel

private theorem box30498_15_gram95_run : box30498_15_gram93_right.bind (run row30498Orientation.signs 41 0x94b1b471b74171b9b49774a591a571a5a975a1b4b1a491a49574a954547195b754b7b49774a571a5a975b475b175a1b4ba62b7625471712095b754b7b49774a5b475b175b765b26576a275a265a270a2a152) = box30498_15_gram95_run32 :=
  run_from_eq row30498Orientation.signs 32 9 0x94b1b471b74171b9b49774a591a571a5a975a1b4b1a491a49574a954547195b754b7b49774a571a5a975b475b175a1b4ba62b7625471712095b754b7b49774a5b475b175b765b26576a275a265a270a2a152 box30498_15_gram95_run0_eq (box30498_15_gram95_run32_eq)

def box30498_15_gram95 : Tree 12 := .close 41 0x94b1b471b74171b9b49774a591a571a5a975a1b4b1a491a49574a954547195b754b7b49774a571a5a975b475b175a1b4ba62b7625471712095b754b7b49774a5b475b175b765b26576a275a265a270a2a152
private theorem box30498_15_gram95_checked : box30498_15_gram95.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram93_right = true :=
  Tree.checkToFrom_close_eq box30498_15_gram95_run (by decide +kernel)

def box30498_15_gram93 : Tree 12 := .split 24 0x549774a571a5a1945471549774a59175549774a55471549774a5a9755471712095b770a2a082b76282a5b26575a265a2 2 10 (-80622860173179) box30498_15_gram94 box30498_15_gram95
private theorem box30498_15_gram93_checked : box30498_15_gram93.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram89_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram93_run box30498_15_gram93_left_eq box30498_15_gram93_right_eq box30498_15_gram94_checked box30498_15_gram95_checked

def box30498_15_gram89 : Tree 12 := .split 1 0x76a2 5 10 (66960527069695) box30498_15_gram90 box30498_15_gram93
private theorem box30498_15_gram89_checked : box30498_15_gram89.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram88_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram89_run box30498_15_gram89_left_eq box30498_15_gram89_right_eq box30498_15_gram90_checked box30498_15_gram93_checked

private def box30498_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram88_right.bind (run row30498Orientation.signs 18 0x615221a5a18581733160712063a787a270a2a382a082b7627562615282a5b26576a265a2))).map Grid.toRows)
private def box30498_15_gram96_run0 : Option (Grid 12) := box30498_15_gram96_run0Rows.map Grid.ofRows
private theorem box30498_15_gram96_run0_eq : (box30498_15_gram88_right.bind (run row30498Orientation.signs 18 0x615221a5a18581733160712063a787a270a2a382a082b7627562615282a5b26576a265a2)) = box30498_15_gram96_run0 := by decide +kernel

private theorem box30498_15_gram96_run : box30498_15_gram88_right.bind (run row30498Orientation.signs 18 0x615221a5a18581733160712063a787a270a2a382a082b7627562615282a5b26576a265a2) = box30498_15_gram96_run0 :=
  box30498_15_gram96_run0_eq

private def box30498_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram96_run0 0 0 5 10 (66960527069695) false).map Grid.toRows)
private def box30498_15_gram96_left : Option (Grid 12) := box30498_15_gram96_leftRows.map Grid.ofRows
private theorem box30498_15_gram96_left_eq : splitChild? row30498Orientation.signs box30498_15_gram96_run0 0 0 5 10 (66960527069695) false = box30498_15_gram96_left := by decide +kernel

private def box30498_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram96_run0 0 0 5 10 (66960527069695) true).map Grid.toRows)
private def box30498_15_gram96_right : Option (Grid 12) := box30498_15_gram96_rightRows.map Grid.ofRows
private theorem box30498_15_gram96_right_eq : splitChild? row30498Orientation.signs box30498_15_gram96_run0 0 0 5 10 (66960527069695) true = box30498_15_gram96_right := by decide +kernel

private def box30498_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram96_left.bind (run row30498Orientation.signs 32 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1b391b361316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761b36195b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a19571b761316095b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a1b76195b754b7b49797a574a571a521a5a975b4759175a194a95454a1b76195b754b7b49774a571a5a975b4759175a1945471b76195b754b7b49774a571a5b4759175a1945471b761549774a571a59175a19461525471549774a571a5a975b1759175a1945471712095b754b763a7b497a387b8a587a574a571a5a185a975b47591758173807370a2a0826082ba62b7627562b85254713160712095b763a7a38787a582a521a5a185b765b26565a2a152))).map Grid.toRows)
private def box30498_15_gram97_run0 : Option (Grid 12) := box30498_15_gram97_run0Rows.map Grid.ofRows
private theorem box30498_15_gram97_run0_eq : (box30498_15_gram96_left.bind (run row30498Orientation.signs 32 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1b391b361316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761b36195b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a19571b761316095b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a1b76195b754b7b49797a574a571a521a5a975b4759175a194a95454a1b76195b754b7b49774a571a5a975b4759175a1945471b76195b754b7b49774a571a5b4759175a1945471b761549774a571a59175a19461525471549774a571a5a975b1759175a1945471712095b754b763a7b497a387b8a587a574a571a5a185a975b47591758173807370a2a0826082ba62b7627562b85254713160712095b763a7a38787a582a521a5a185b765b26565a2a152)) = box30498_15_gram97_run0 := by decide +kernel

private def box30498_15_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram97_run0.bind (run row30498Orientation.signs 32 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1b391b361316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761b36195b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a19571b761316095b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a1b76195b754b7b49797a574a571a521a5a975b4759175a194a95454a1b76195b754b7b49774a571a5a975b4759175a1945471b76195b754b7b49774a571a5b4759175a1945471b761549774a571a59175a19461525471549774a571a5a975b1759175a1945471712095b754b763a7b497))).map Grid.toRows)
private def box30498_15_gram97_run32 : Option (Grid 12) := box30498_15_gram97_run32Rows.map Grid.ofRows
private theorem box30498_15_gram97_run32_eq : (box30498_15_gram97_run0.bind (run row30498Orientation.signs 32 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1b391b361316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761b36195b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a19571b761316095b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a1b76195b754b7b49797a574a571a521a5a975b4759175a194a95454a1b76195b754b7b49774a571a5a975b4759175a1945471b76195b754b7b49774a571a5b4759175a1945471b761549774a571a59175a19461525471549774a571a5a975b1759175a1945471712095b754b763a7b497)) = box30498_15_gram97_run32 := by decide +kernel

private def box30498_15_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram97_run32.bind (run row30498Orientation.signs 32 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1b391b361316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761b36195b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a19571b761316095b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a1b76195b754b7b49797a574a571a521a5a975b4759175a194a95454a1b76195b754b7b49774a571a5a975b4759175a194))).map Grid.toRows)
private def box30498_15_gram97_run64 : Option (Grid 12) := box30498_15_gram97_run64Rows.map Grid.ofRows
private theorem box30498_15_gram97_run64_eq : (box30498_15_gram97_run32.bind (run row30498Orientation.signs 32 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1b391b361316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761b36195b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a19571b761316095b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a1b76195b754b7b49797a574a571a521a5a975b4759175a194a95454a1b76195b754b7b49774a571a5a975b4759175a194)) = box30498_15_gram97_run64 := by decide +kernel

private def box30498_15_gram97_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram97_run64.bind (run row30498Orientation.signs 32 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1b391b361316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761b36195b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a19571b761316095b754b7b49797a574a571a521a5))).map Grid.toRows)
private def box30498_15_gram97_run96 : Option (Grid 12) := box30498_15_gram97_run96Rows.map Grid.ofRows
private theorem box30498_15_gram97_run96_eq : (box30498_15_gram97_run64.bind (run row30498Orientation.signs 32 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1b391b361316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761b36195b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a19571b761316095b754b7b49797a574a571a521a5)) = box30498_15_gram97_run96 := by decide +kernel

private def box30498_15_gram97_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram97_run96.bind (run row30498Orientation.signs 32 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1b391b361316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761316095b7549797a574a571a521a5a975917591a4a194a954))).map Grid.toRows)
private def box30498_15_gram97_run128 : Option (Grid 12) := box30498_15_gram97_run128Rows.map Grid.ofRows
private theorem box30498_15_gram97_run128_eq : (box30498_15_gram97_run96.bind (run row30498Orientation.signs 32 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1b391b361316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761316095b7549797a574a571a521a5a975917591a4a194a954)) = box30498_15_gram97_run128 := by decide +kernel

private def box30498_15_gram97_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram97_run128.bind (run row30498Orientation.signs 16 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1))).map Grid.toRows)
private def box30498_15_gram97_run160 : Option (Grid 12) := box30498_15_gram97_run160Rows.map Grid.ofRows
private theorem box30498_15_gram97_run160_eq : (box30498_15_gram97_run128.bind (run row30498Orientation.signs 16 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1)) = box30498_15_gram97_run160 := by decide +kernel

private theorem box30498_15_gram97_run : box30498_15_gram96_left.bind (run row30498Orientation.signs 176 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1b391b361316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761b36195b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a19571b761316095b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a1b76195b754b7b49797a574a571a521a5a975b4759175a194a95454a1b76195b754b7b49774a571a5a975b4759175a1945471b76195b754b7b49774a571a5b4759175a1945471b761549774a571a59175a19461525471549774a571a5a975b1759175a1945471712095b754b763a7b497a387b8a587a574a571a5a185a975b47591758173807370a2a0826082ba62b7627562b85254713160712095b763a7a38787a582a521a5a185b765b26565a2a152) = box30498_15_gram97_run160 :=
  run_from_eq row30498Orientation.signs 32 144 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1b391b361316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761b36195b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a19571b761316095b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a1b76195b754b7b49797a574a571a521a5a975b4759175a194a95454a1b76195b754b7b49774a571a5a975b4759175a1945471b76195b754b7b49774a571a5b4759175a1945471b761549774a571a59175a19461525471549774a571a5a975b1759175a1945471712095b754b763a7b497a387b8a587a574a571a5a185a975b47591758173807370a2a0826082ba62b7627562b85254713160712095b763a7a38787a582a521a5a185b765b26565a2a152 box30498_15_gram97_run0_eq (run_from_eq row30498Orientation.signs 32 112 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1b391b361316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761b36195b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a19571b761316095b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a1b76195b754b7b49797a574a571a521a5a975b4759175a194a95454a1b76195b754b7b49774a571a5a975b4759175a1945471b76195b754b7b49774a571a5b4759175a1945471b761549774a571a59175a19461525471549774a571a5a975b1759175a1945471712095b754b763a7b497 box30498_15_gram97_run32_eq (run_from_eq row30498Orientation.signs 32 80 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1b391b361316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761b36195b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a19571b761316095b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a1b76195b754b7b49797a574a571a521a5a975b4759175a194a95454a1b76195b754b7b49774a571a5a975b4759175a194 box30498_15_gram97_run64_eq (run_from_eq row30498Orientation.signs 32 48 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1b391b361316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761b36195b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a19571b761316095b754b7b49797a574a571a521a5 box30498_15_gram97_run96_eq (run_from_eq row30498Orientation.signs 32 16 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1b391b361316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761316095b7549797a574a571a521a5a975917591a4a194a954 box30498_15_gram97_run128_eq (box30498_15_gram97_run160_eq)))))

private def box30498_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram97_run160 0 0 2 10 (-75281124571118) false).map Grid.toRows)
private def box30498_15_gram97_left : Option (Grid 12) := box30498_15_gram97_leftRows.map Grid.ofRows
private theorem box30498_15_gram97_left_eq : splitChild? row30498Orientation.signs box30498_15_gram97_run160 0 0 2 10 (-75281124571118) false = box30498_15_gram97_left := by decide +kernel

private def box30498_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram97_run160 0 0 2 10 (-75281124571118) true).map Grid.toRows)
private def box30498_15_gram97_right : Option (Grid 12) := box30498_15_gram97_rightRows.map Grid.ofRows
private theorem box30498_15_gram97_right_eq : splitChild? row30498Orientation.signs box30498_15_gram97_run160 0 0 2 10 (-75281124571118) true = box30498_15_gram97_right := by decide +kernel

private def box30498_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram97_left.bind (run row30498Orientation.signs 32 0x31b931a8b3a7a397a38797a696b581b5b8a587a5ba95b795a9759675b175a1b4b1a491a49574a954ba62b762756295715471ba4171b995b754b7b49774a581a571a5a975b475b175b765b26591a4a19476a275a265a2a152))).map Grid.toRows)
private def box30498_15_gram98_run0 : Option (Grid 12) := box30498_15_gram98_run0Rows.map Grid.ofRows
private theorem box30498_15_gram98_run0_eq : (box30498_15_gram97_left.bind (run row30498Orientation.signs 32 0x31b931a8b3a7a397a38797a696b581b5b8a587a5ba95b795a9759675b175a1b4b1a491a49574a954ba62b762756295715471ba4171b995b754b7b49774a581a571a5a975b475b175b765b26591a4a19476a275a265a2a152)) = box30498_15_gram98_run0 := by decide +kernel

private def box30498_15_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram98_run0.bind (run row30498Orientation.signs 12 0x31b931a8b3a7a397a38797a696b581b5b8a587a5ba95b795))).map Grid.toRows)
private def box30498_15_gram98_run32 : Option (Grid 12) := box30498_15_gram98_run32Rows.map Grid.ofRows
private theorem box30498_15_gram98_run32_eq : (box30498_15_gram98_run0.bind (run row30498Orientation.signs 12 0x31b931a8b3a7a397a38797a696b581b5b8a587a5ba95b795)) = box30498_15_gram98_run32 := by decide +kernel

private theorem box30498_15_gram98_run : box30498_15_gram97_left.bind (run row30498Orientation.signs 44 0x31b931a8b3a7a397a38797a696b581b5b8a587a5ba95b795a9759675b175a1b4b1a491a49574a954ba62b762756295715471ba4171b995b754b7b49774a581a571a5a975b475b175b765b26591a4a19476a275a265a2a152) = box30498_15_gram98_run32 :=
  run_from_eq row30498Orientation.signs 32 12 0x31b931a8b3a7a397a38797a696b581b5b8a587a5ba95b795a9759675b175a1b4b1a491a49574a954ba62b762756295715471ba4171b995b754b7b49774a581a571a5a975b475b175b765b26591a4a19476a275a265a2a152 box30498_15_gram98_run0_eq (box30498_15_gram98_run32_eq)

def box30498_15_gram98 : Tree 12 := .close 44 0x31b931a8b3a7a397a38797a696b581b5b8a587a5ba95b795a9759675b175a1b4b1a491a49574a954ba62b762756295715471ba4171b995b754b7b49774a581a571a5a975b475b175b765b26591a4a19476a275a265a2a152
private theorem box30498_15_gram98_checked : box30498_15_gram98.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram97_left = true :=
  Tree.checkToFrom_close_eq box30498_15_gram98_run (by decide +kernel)

private def box30498_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram97_right.bind (run row30498Orientation.signs 32 0xb173b743714343b1b391b471b3714371b7617451b741316071b954b7b49774a571a5b475b1759175b765b1a491a4a19476a275a265a260a2a082ba62a152615263b154a1b39195713160))).map Grid.toRows)
private def box30498_15_gram99_run0 : Option (Grid 12) := box30498_15_gram99_run0Rows.map Grid.ofRows
private theorem box30498_15_gram99_run0_eq : (box30498_15_gram97_right.bind (run row30498Orientation.signs 32 0xb173b743714343b1b391b471b3714371b7617451b741316071b954b7b49774a571a5b475b1759175b765b1a491a4a19476a275a265a260a2a082ba62a152615263b154a1b39195713160)) = box30498_15_gram99_run0 := by decide +kernel

private def box30498_15_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram99_run0.bind (run row30498Orientation.signs 5 0xb173b743714343b1b391))).map Grid.toRows)
private def box30498_15_gram99_run32 : Option (Grid 12) := box30498_15_gram99_run32Rows.map Grid.ofRows
private theorem box30498_15_gram99_run32_eq : (box30498_15_gram99_run0.bind (run row30498Orientation.signs 5 0xb173b743714343b1b391)) = box30498_15_gram99_run32 := by decide +kernel

private theorem box30498_15_gram99_run : box30498_15_gram97_right.bind (run row30498Orientation.signs 37 0xb173b743714343b1b391b471b3714371b7617451b741316071b954b7b49774a571a5b475b1759175b765b1a491a4a19476a275a265a260a2a082ba62a152615263b154a1b39195713160) = box30498_15_gram99_run32 :=
  run_from_eq row30498Orientation.signs 32 5 0xb173b743714343b1b391b471b3714371b7617451b741316071b954b7b49774a571a5b475b1759175b765b1a491a4a19476a275a265a260a2a082ba62a152615263b154a1b39195713160 box30498_15_gram99_run0_eq (box30498_15_gram99_run32_eq)

def box30498_15_gram99 : Tree 12 := .close 37 0xb173b743714343b1b391b471b3714371b7617451b741316071b954b7b49774a571a5b475b1759175b765b1a491a4a19476a275a265a260a2a082ba62a152615263b154a1b39195713160
private theorem box30498_15_gram99_checked : box30498_15_gram99.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram97_right = true :=
  Tree.checkToFrom_close_eq box30498_15_gram99_run (by decide +kernel)

def box30498_15_gram97 : Tree 12 := .split 176 0x95b7b497549797a574a571a521a5a975917591a4a194a954b783615263b154a1b391b361316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761316095b7549797a574a571a521a5a975917591a4a194a954615263b154a1b3919571b761b36195b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a19571b761316095b754b7b49797a574a571a521a5a975b475917591a4a194a954615254a1b76195b754b7b49797a574a571a521a5a975b4759175a194a95454a1b76195b754b7b49774a571a5a975b4759175a1945471b76195b754b7b49774a571a5b4759175a1945471b761549774a571a59175a19461525471549774a571a5a975b1759175a1945471712095b754b763a7b497a387b8a587a574a571a5a185a975b47591758173807370a2a0826082ba62b7627562b85254713160712095b763a7a38787a582a521a5a185b765b26565a2a152 2 10 (-75281124571118) box30498_15_gram98 box30498_15_gram99
private theorem box30498_15_gram97_checked : box30498_15_gram97.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram96_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram97_run box30498_15_gram97_left_eq box30498_15_gram97_right_eq box30498_15_gram98_checked box30498_15_gram99_checked

private def box30498_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram96_right.bind (run row30498Orientation.signs 27 0x549774a55471549774a571a5a1945471549774a5a97591755471712095b754b7b49774a570a2a082b7627562547182a521a5b26565a2))).map Grid.toRows)
private def box30498_15_gram100_run0 : Option (Grid 12) := box30498_15_gram100_run0Rows.map Grid.ofRows
private theorem box30498_15_gram100_run0_eq : (box30498_15_gram96_right.bind (run row30498Orientation.signs 27 0x549774a55471549774a571a5a1945471549774a5a97591755471712095b754b7b49774a570a2a082b7627562547182a521a5b26565a2)) = box30498_15_gram100_run0 := by decide +kernel

private theorem box30498_15_gram100_run : box30498_15_gram96_right.bind (run row30498Orientation.signs 27 0x549774a55471549774a571a5a1945471549774a5a97591755471712095b754b7b49774a570a2a082b7627562547182a521a5b26565a2) = box30498_15_gram100_run0 :=
  box30498_15_gram100_run0_eq

private def box30498_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram100_run0 0 0 2 10 (-75281124571118) false).map Grid.toRows)
private def box30498_15_gram100_left : Option (Grid 12) := box30498_15_gram100_leftRows.map Grid.ofRows
private theorem box30498_15_gram100_left_eq : splitChild? row30498Orientation.signs box30498_15_gram100_run0 0 0 2 10 (-75281124571118) false = box30498_15_gram100_left := by decide +kernel

private def box30498_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_15_gram100_run0 0 0 2 10 (-75281124571118) true).map Grid.toRows)
private def box30498_15_gram100_right : Option (Grid 12) := box30498_15_gram100_rightRows.map Grid.ofRows
private theorem box30498_15_gram100_right_eq : splitChild? row30498Orientation.signs box30498_15_gram100_run0 0 0 2 10 (-75281124571118) true = box30498_15_gram100_right := by decide +kernel

private def box30498_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram100_left.bind (run row30498Orientation.signs 32 0x94b1b4717451b74171b954b7b49774a571a59175a1b4b1a491a495b754b7b49797a574a571a5a975b175a1b4a954ba62b762712095b754b7b49774a5b475b175b765b26576a275a265a270a2a152))).map Grid.toRows)
private def box30498_15_gram101_run0 : Option (Grid 12) := box30498_15_gram101_run0Rows.map Grid.ofRows
private theorem box30498_15_gram101_run0_eq : (box30498_15_gram100_left.bind (run row30498Orientation.signs 32 0x94b1b4717451b74171b954b7b49774a571a59175a1b4b1a491a495b754b7b49797a574a571a5a975b175a1b4a954ba62b762712095b754b7b49774a5b475b175b765b26576a275a265a270a2a152)) = box30498_15_gram101_run0 := by decide +kernel

private def box30498_15_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram101_run0.bind (run row30498Orientation.signs 7 0x94b1b4717451b74171b954b7b497))).map Grid.toRows)
private def box30498_15_gram101_run32 : Option (Grid 12) := box30498_15_gram101_run32Rows.map Grid.ofRows
private theorem box30498_15_gram101_run32_eq : (box30498_15_gram101_run0.bind (run row30498Orientation.signs 7 0x94b1b4717451b74171b954b7b497)) = box30498_15_gram101_run32 := by decide +kernel

private theorem box30498_15_gram101_run : box30498_15_gram100_left.bind (run row30498Orientation.signs 39 0x94b1b4717451b74171b954b7b49774a571a59175a1b4b1a491a495b754b7b49797a574a571a5a975b175a1b4a954ba62b762712095b754b7b49774a5b475b175b765b26576a275a265a270a2a152) = box30498_15_gram101_run32 :=
  run_from_eq row30498Orientation.signs 32 7 0x94b1b4717451b74171b954b7b49774a571a59175a1b4b1a491a495b754b7b49797a574a571a5a975b175a1b4a954ba62b762712095b754b7b49774a5b475b175b765b26576a275a265a270a2a152 box30498_15_gram101_run0_eq (box30498_15_gram101_run32_eq)

def box30498_15_gram101 : Tree 12 := .close 39 0x94b1b4717451b74171b954b7b49774a571a59175a1b4b1a491a495b754b7b49797a574a571a5a975b175a1b4a954ba62b762712095b754b7b49774a5b475b175b765b26576a275a265a270a2a152
private theorem box30498_15_gram101_checked : box30498_15_gram101.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram100_left = true :=
  Tree.checkToFrom_close_eq box30498_15_gram101_run (by decide +kernel)

private def box30498_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram100_right.bind (run row30498Orientation.signs 32 0x71a571959175a1b491a495749754715475a27562a15254a171b995b754b7b497a27697a574a5a975b475b175b765a1b491a4a95476a265a2ba627562a1525471712095b754b7b497a27674a5a975b475b175b765b26576a275a265a270a25471))).map Grid.toRows)
private def box30498_15_gram102_run0 : Option (Grid 12) := box30498_15_gram102_run0Rows.map Grid.ofRows
private theorem box30498_15_gram102_run0_eq : (box30498_15_gram100_right.bind (run row30498Orientation.signs 32 0x71a571959175a1b491a495749754715475a27562a15254a171b995b754b7b497a27697a574a5a975b475b175b765a1b491a4a95476a265a2ba627562a1525471712095b754b7b497a27674a5a975b475b175b765b26576a275a265a270a25471)) = box30498_15_gram102_run0 := by decide +kernel

private def box30498_15_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram102_run0.bind (run row30498Orientation.signs 16 0x71a571959175a1b491a495749754715475a27562a15254a171b995b754b7b497))).map Grid.toRows)
private def box30498_15_gram102_run32 : Option (Grid 12) := box30498_15_gram102_run32Rows.map Grid.ofRows
private theorem box30498_15_gram102_run32_eq : (box30498_15_gram102_run0.bind (run row30498Orientation.signs 16 0x71a571959175a1b491a495749754715475a27562a15254a171b995b754b7b497)) = box30498_15_gram102_run32 := by decide +kernel

private theorem box30498_15_gram102_run : box30498_15_gram100_right.bind (run row30498Orientation.signs 48 0x71a571959175a1b491a495749754715475a27562a15254a171b995b754b7b497a27697a574a5a975b475b175b765a1b491a4a95476a265a2ba627562a1525471712095b754b7b497a27674a5a975b475b175b765b26576a275a265a270a25471) = box30498_15_gram102_run32 :=
  run_from_eq row30498Orientation.signs 32 16 0x71a571959175a1b491a495749754715475a27562a15254a171b995b754b7b497a27697a574a5a975b475b175b765a1b491a4a95476a265a2ba627562a1525471712095b754b7b497a27674a5a975b475b175b765b26576a275a265a270a25471 box30498_15_gram102_run0_eq (box30498_15_gram102_run32_eq)

def box30498_15_gram102 : Tree 12 := .close 48 0x71a571959175a1b491a495749754715475a27562a15254a171b995b754b7b497a27697a574a5a975b475b175b765a1b491a4a95476a265a2ba627562a1525471712095b754b7b497a27674a5a975b475b175b765b26576a275a265a270a25471
private theorem box30498_15_gram102_checked : box30498_15_gram102.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram100_right = true :=
  Tree.checkToFrom_close_eq box30498_15_gram102_run (by decide +kernel)

def box30498_15_gram100 : Tree 12 := .split 27 0x549774a55471549774a571a5a1945471549774a5a97591755471712095b754b7b49774a570a2a082b7627562547182a521a5b26565a2 2 10 (-75281124571118) box30498_15_gram101 box30498_15_gram102
private theorem box30498_15_gram100_checked : box30498_15_gram100.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram96_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram100_run box30498_15_gram100_left_eq box30498_15_gram100_right_eq box30498_15_gram101_checked box30498_15_gram102_checked

def box30498_15_gram96 : Tree 12 := .split 18 0x615221a5a18581733160712063a787a270a2a382a082b7627562615282a5b26576a265a2 5 10 (66960527069695) box30498_15_gram97 box30498_15_gram100
private theorem box30498_15_gram96_checked : box30498_15_gram96.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram88_right = true :=
  Tree.checkToFrom_split_eq box30498_15_gram96_run box30498_15_gram96_left_eq box30498_15_gram96_right_eq box30498_15_gram97_checked box30498_15_gram100_checked

def box30498_15_gram88 : Tree 12 := .split 2 0x215050a2 2 10 (-77951992372148) box30498_15_gram89 box30498_15_gram96
theorem box30498_15_gram88_checked : box30498_15_gram88.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box30498_15_gram88_run box30498_15_gram88_left_eq box30498_15_gram88_right_eq box30498_15_gram89_checked box30498_15_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
