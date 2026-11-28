module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_5_gram203_run : box36647_5_gram93_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram93_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram93_right

private def box36647_5_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram93_right 0 0 5 6 (145725307807677) false).map Grid.toRows)
private def box36647_5_gram203_left : Option (Grid 11) := box36647_5_gram203_leftRows.map Grid.ofRows
private theorem box36647_5_gram203_left_eq : splitChild? row36647Orientation.signs box36647_5_gram93_right 0 0 5 6 (145725307807677) false = box36647_5_gram203_left := by decide +kernel

private def box36647_5_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram93_right 0 0 5 6 (145725307807677) true).map Grid.toRows)
private def box36647_5_gram203_right : Option (Grid 11) := box36647_5_gram203_rightRows.map Grid.ofRows
private theorem box36647_5_gram203_right_eq : splitChild? row36647Orientation.signs box36647_5_gram93_right 0 0 5 6 (145725307807677) true = box36647_5_gram203_right := by decide +kernel

private def box36647_5_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram203_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265))).map Grid.toRows)
private def box36647_5_gram204_run0 : Option (Grid 11) := box36647_5_gram204_run0Rows.map Grid.ofRows
private theorem box36647_5_gram204_run0_eq : (box36647_5_gram203_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265)) = box36647_5_gram204_run0 := by decide +kernel

private theorem box36647_5_gram204_run : box36647_5_gram203_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265) = box36647_5_gram204_run0 :=
  box36647_5_gram204_run0_eq

private def box36647_5_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram204_run0 0 0 4 5 (18046266511059) false).map Grid.toRows)
private def box36647_5_gram204_left : Option (Grid 11) := box36647_5_gram204_leftRows.map Grid.ofRows
private theorem box36647_5_gram204_left_eq : splitChild? row36647Orientation.signs box36647_5_gram204_run0 0 0 4 5 (18046266511059) false = box36647_5_gram204_left := by decide +kernel

private def box36647_5_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram204_run0 0 0 4 5 (18046266511059) true).map Grid.toRows)
private def box36647_5_gram204_right : Option (Grid 11) := box36647_5_gram204_rightRows.map Grid.ofRows
private theorem box36647_5_gram204_right_eq : splitChild? row36647Orientation.signs box36647_5_gram204_run0 0 0 4 5 (18046266511059) true = box36647_5_gram204_right := by decide +kernel

private def box36647_5_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram204_left.bind (run row36647Orientation.signs 6 0x21a6615221a661949154a451))).map Grid.toRows)
private def box36647_5_gram205_run0 : Option (Grid 11) := box36647_5_gram205_run0Rows.map Grid.ofRows
private theorem box36647_5_gram205_run0_eq : (box36647_5_gram204_left.bind (run row36647Orientation.signs 6 0x21a6615221a661949154a451)) = box36647_5_gram205_run0 := by decide +kernel

private theorem box36647_5_gram205_run : box36647_5_gram204_left.bind (run row36647Orientation.signs 6 0x21a6615221a661949154a451) = box36647_5_gram205_run0 :=
  box36647_5_gram205_run0_eq

private def box36647_5_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram205_run0 0 0 4 6 (-120189499548354) false).map Grid.toRows)
private def box36647_5_gram205_left : Option (Grid 11) := box36647_5_gram205_leftRows.map Grid.ofRows
private theorem box36647_5_gram205_left_eq : splitChild? row36647Orientation.signs box36647_5_gram205_run0 0 0 4 6 (-120189499548354) false = box36647_5_gram205_left := by decide +kernel

private def box36647_5_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram205_run0 0 0 4 6 (-120189499548354) true).map Grid.toRows)
private def box36647_5_gram205_right : Option (Grid 11) := box36647_5_gram205_rightRows.map Grid.ofRows
private theorem box36647_5_gram205_right_eq : splitChild? row36647Orientation.signs box36647_5_gram205_run0 0 0 4 6 (-120189499548354) true = box36647_5_gram205_right := by decide +kernel

private def box36647_5_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram205_left.bind (run row36647Orientation.signs 8 0x638486a18164615243a8a46521658194619498649164))).map Grid.toRows)
private def box36647_5_gram206_run0 : Option (Grid 11) := box36647_5_gram206_run0Rows.map Grid.ofRows
private theorem box36647_5_gram206_run0_eq : (box36647_5_gram205_left.bind (run row36647Orientation.signs 8 0x638486a18164615243a8a46521658194619498649164)) = box36647_5_gram206_run0 := by decide +kernel

private def box36647_5_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram206_run0.bind (run row36647Orientation.signs 3 0x638486a18164))).map Grid.toRows)
private def box36647_5_gram206_run8 : Option (Grid 11) := box36647_5_gram206_run8Rows.map Grid.ofRows
private theorem box36647_5_gram206_run8_eq : (box36647_5_gram206_run0.bind (run row36647Orientation.signs 3 0x638486a18164)) = box36647_5_gram206_run8 := by decide +kernel

private theorem box36647_5_gram206_run : box36647_5_gram205_left.bind (run row36647Orientation.signs 11 0x638486a18164615243a8a46521658194619498649164) = box36647_5_gram206_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x638486a18164615243a8a46521658194619498649164 box36647_5_gram206_run0_eq (box36647_5_gram206_run8_eq)

private def box36647_5_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram206_run8 0 0 5 6 (120189499548353) false).map Grid.toRows)
private def box36647_5_gram206_left : Option (Grid 11) := box36647_5_gram206_leftRows.map Grid.ofRows
private theorem box36647_5_gram206_left_eq : splitChild? row36647Orientation.signs box36647_5_gram206_run8 0 0 5 6 (120189499548353) false = box36647_5_gram206_left := by decide +kernel

private def box36647_5_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram206_run8 0 0 5 6 (120189499548353) true).map Grid.toRows)
private def box36647_5_gram206_right : Option (Grid 11) := box36647_5_gram206_rightRows.map Grid.ofRows
private theorem box36647_5_gram206_right_eq : splitChild? row36647Orientation.signs box36647_5_gram206_run8 0 0 5 6 (120189499548353) true = box36647_5_gram206_right := by decide +kernel

private def box36647_5_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram206_left.bind (run row36647Orientation.signs 8 0xa073a792703232a1a381a96092608160316090a8a09880969086a0626052638150619041604131203210a9649864816486a1405150213120a465a265a1652165916481646152))).map Grid.toRows)
private def box36647_5_gram207_run0 : Option (Grid 11) := box36647_5_gram207_run0Rows.map Grid.ofRows
private theorem box36647_5_gram207_run0_eq : (box36647_5_gram206_left.bind (run row36647Orientation.signs 8 0xa073a792703232a1a381a96092608160316090a8a09880969086a0626052638150619041604131203210a9649864816486a1405150213120a465a265a1652165916481646152)) = box36647_5_gram207_run0 := by decide +kernel

private def box36647_5_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram207_run0.bind (run row36647Orientation.signs 8 0xa073a792703232a1a381a96092608160316090a8a09880969086a0626052638150619041604131203210a9649864816486a140515021))).map Grid.toRows)
private def box36647_5_gram207_run8 : Option (Grid 11) := box36647_5_gram207_run8Rows.map Grid.ofRows
private theorem box36647_5_gram207_run8_eq : (box36647_5_gram207_run0.bind (run row36647Orientation.signs 8 0xa073a792703232a1a381a96092608160316090a8a09880969086a0626052638150619041604131203210a9649864816486a140515021)) = box36647_5_gram207_run8 := by decide +kernel

private def box36647_5_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram207_run8.bind (run row36647Orientation.signs 8 0xa073a792703232a1a381a96092608160316090a8a09880969086a06260526381506190416041))).map Grid.toRows)
private def box36647_5_gram207_run16 : Option (Grid 11) := box36647_5_gram207_run16Rows.map Grid.ofRows
private theorem box36647_5_gram207_run16_eq : (box36647_5_gram207_run8.bind (run row36647Orientation.signs 8 0xa073a792703232a1a381a96092608160316090a8a09880969086a06260526381506190416041)) = box36647_5_gram207_run16 := by decide +kernel

private def box36647_5_gram207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram207_run16.bind (run row36647Orientation.signs 8 0xa073a792703232a1a381a96092608160316090a8a098))).map Grid.toRows)
private def box36647_5_gram207_run24 : Option (Grid 11) := box36647_5_gram207_run24Rows.map Grid.ofRows
private theorem box36647_5_gram207_run24_eq : (box36647_5_gram207_run16.bind (run row36647Orientation.signs 8 0xa073a792703232a1a381a96092608160316090a8a098)) = box36647_5_gram207_run24 := by decide +kernel

private def box36647_5_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram207_run24.bind (run row36647Orientation.signs 3 0xa073a7927032))).map Grid.toRows)
private def box36647_5_gram207_run32 : Option (Grid 11) := box36647_5_gram207_run32Rows.map Grid.ofRows
private theorem box36647_5_gram207_run32_eq : (box36647_5_gram207_run24.bind (run row36647Orientation.signs 3 0xa073a7927032)) = box36647_5_gram207_run32 := by decide +kernel

private theorem box36647_5_gram207_run : box36647_5_gram206_left.bind (run row36647Orientation.signs 35 0xa073a792703232a1a381a96092608160316090a8a09880969086a0626052638150619041604131203210a9649864816486a1405150213120a465a265a1652165916481646152) = box36647_5_gram207_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0xa073a792703232a1a381a96092608160316090a8a09880969086a0626052638150619041604131203210a9649864816486a1405150213120a465a265a1652165916481646152 box36647_5_gram207_run0_eq (run_from_eq row36647Orientation.signs 8 19 0xa073a792703232a1a381a96092608160316090a8a09880969086a0626052638150619041604131203210a9649864816486a140515021 box36647_5_gram207_run8_eq (run_from_eq row36647Orientation.signs 8 11 0xa073a792703232a1a381a96092608160316090a8a09880969086a06260526381506190416041 box36647_5_gram207_run16_eq (run_from_eq row36647Orientation.signs 8 3 0xa073a792703232a1a381a96092608160316090a8a098 box36647_5_gram207_run24_eq (box36647_5_gram207_run32_eq))))

def box36647_5_gram207 : Tree 11 := .close 35 0xa073a792703232a1a381a96092608160316090a8a09880969086a0626052638150619041604131203210a9649864816486a1405150213120a465a265a1652165916481646152
private theorem box36647_5_gram207_checked : box36647_5_gram207.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram206_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram207_run (by decide +kernel)

private def box36647_5_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram206_right.bind (run row36647Orientation.signs 8 0x21a0a2502150a0989086a065a96498645062605286a190a1a0618061506190416041a265a165406591648164a0625062615260525061))).map Grid.toRows)
private def box36647_5_gram208_run0 : Option (Grid 11) := box36647_5_gram208_run0Rows.map Grid.ofRows
private theorem box36647_5_gram208_run0_eq : (box36647_5_gram206_right.bind (run row36647Orientation.signs 8 0x21a0a2502150a0989086a065a96498645062605286a190a1a0618061506190416041a265a165406591648164a0625062615260525061)) = box36647_5_gram208_run0 := by decide +kernel

private def box36647_5_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram208_run0.bind (run row36647Orientation.signs 8 0x21a0a2502150a0989086a065a96498645062605286a190a1a0618061506190416041a265a165))).map Grid.toRows)
private def box36647_5_gram208_run8 : Option (Grid 11) := box36647_5_gram208_run8Rows.map Grid.ofRows
private theorem box36647_5_gram208_run8_eq : (box36647_5_gram208_run0.bind (run row36647Orientation.signs 8 0x21a0a2502150a0989086a065a96498645062605286a190a1a0618061506190416041a265a165)) = box36647_5_gram208_run8 := by decide +kernel

private def box36647_5_gram208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram208_run8.bind (run row36647Orientation.signs 8 0x21a0a2502150a0989086a065a96498645062605286a1))).map Grid.toRows)
private def box36647_5_gram208_run16 : Option (Grid 11) := box36647_5_gram208_run16Rows.map Grid.ofRows
private theorem box36647_5_gram208_run16_eq : (box36647_5_gram208_run8.bind (run row36647Orientation.signs 8 0x21a0a2502150a0989086a065a96498645062605286a1)) = box36647_5_gram208_run16 := by decide +kernel

private def box36647_5_gram208_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram208_run16.bind (run row36647Orientation.signs 3 0x21a0a2502150))).map Grid.toRows)
private def box36647_5_gram208_run24 : Option (Grid 11) := box36647_5_gram208_run24Rows.map Grid.ofRows
private theorem box36647_5_gram208_run24_eq : (box36647_5_gram208_run16.bind (run row36647Orientation.signs 3 0x21a0a2502150)) = box36647_5_gram208_run24 := by decide +kernel

private theorem box36647_5_gram208_run : box36647_5_gram206_right.bind (run row36647Orientation.signs 27 0x21a0a2502150a0989086a065a96498645062605286a190a1a0618061506190416041a265a165406591648164a0625062615260525061) = box36647_5_gram208_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x21a0a2502150a0989086a065a96498645062605286a190a1a0618061506190416041a265a165406591648164a0625062615260525061 box36647_5_gram208_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x21a0a2502150a0989086a065a96498645062605286a190a1a0618061506190416041a265a165 box36647_5_gram208_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x21a0a2502150a0989086a065a96498645062605286a1 box36647_5_gram208_run16_eq (box36647_5_gram208_run24_eq)))

def box36647_5_gram208 : Tree 11 := .close 27 0x21a0a2502150a0989086a065a96498645062605286a190a1a0618061506190416041a265a165406591648164a0625062615260525061
private theorem box36647_5_gram208_checked : box36647_5_gram208.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram206_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram208_run (by decide +kernel)

def box36647_5_gram206 : Tree 11 := .split 11 0x638486a18164615243a8a46521658194619498649164 5 6 (120189499548353) box36647_5_gram207 box36647_5_gram208
private theorem box36647_5_gram206_checked : box36647_5_gram206.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram205_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram206_run box36647_5_gram206_left_eq box36647_5_gram206_right_eq box36647_5_gram207_checked box36647_5_gram208_checked

private def box36647_5_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram205_right.bind (run row36647Orientation.signs 8 0x64524210406550626052506160416152405150214265216561949164))).map Grid.toRows)
private def box36647_5_gram209_run0 : Option (Grid 11) := box36647_5_gram209_run0Rows.map Grid.ofRows
private theorem box36647_5_gram209_run0_eq : (box36647_5_gram205_right.bind (run row36647Orientation.signs 8 0x64524210406550626052506160416152405150214265216561949164)) = box36647_5_gram209_run0 := by decide +kernel

private def box36647_5_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram209_run0.bind (run row36647Orientation.signs 6 0x645242104065506260525061))).map Grid.toRows)
private def box36647_5_gram209_run8 : Option (Grid 11) := box36647_5_gram209_run8Rows.map Grid.ofRows
private theorem box36647_5_gram209_run8_eq : (box36647_5_gram209_run0.bind (run row36647Orientation.signs 6 0x645242104065506260525061)) = box36647_5_gram209_run8 := by decide +kernel

private theorem box36647_5_gram209_run : box36647_5_gram205_right.bind (run row36647Orientation.signs 14 0x64524210406550626052506160416152405150214265216561949164) = box36647_5_gram209_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x64524210406550626052506160416152405150214265216561949164 box36647_5_gram209_run0_eq (box36647_5_gram209_run8_eq)

def box36647_5_gram209 : Tree 11 := .close 14 0x64524210406550626052506160416152405150214265216561949164
private theorem box36647_5_gram209_checked : box36647_5_gram209.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram205_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram209_run (by decide +kernel)

def box36647_5_gram205 : Tree 11 := .split 6 0x21a6615221a661949154a451 4 6 (-120189499548354) box36647_5_gram206 box36647_5_gram209
private theorem box36647_5_gram205_checked : box36647_5_gram205.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram204_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram205_run box36647_5_gram205_left_eq box36647_5_gram205_right_eq box36647_5_gram206_checked box36647_5_gram209_checked

private def box36647_5_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram204_right.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154))).map Grid.toRows)
private def box36647_5_gram210_run0 : Option (Grid 11) := box36647_5_gram210_run0Rows.map Grid.ofRows
private theorem box36647_5_gram210_run0_eq : (box36647_5_gram204_right.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154)) = box36647_5_gram210_run0 := by decide +kernel

private theorem box36647_5_gram210_run : box36647_5_gram204_right.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154) = box36647_5_gram210_run0 :=
  box36647_5_gram210_run0_eq

def box36647_5_gram210 : Tree 11 := .close 6 0x6542425121a6426561949154
private theorem box36647_5_gram210_checked : box36647_5_gram210.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram204_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram210_run (by decide +kernel)

def box36647_5_gram204 : Tree 11 := .split 4 0x615242a621a5a265 4 5 (18046266511059) box36647_5_gram205 box36647_5_gram210
private theorem box36647_5_gram204_checked : box36647_5_gram204.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram203_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram204_run box36647_5_gram204_left_eq box36647_5_gram204_right_eq box36647_5_gram205_checked box36647_5_gram210_checked

private def box36647_5_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram203_right.bind (run row36647Orientation.signs 8 0x615221505062605250626052a2655062))).map Grid.toRows)
private def box36647_5_gram211_run0 : Option (Grid 11) := box36647_5_gram211_run0Rows.map Grid.ofRows
private theorem box36647_5_gram211_run0_eq : (box36647_5_gram203_right.bind (run row36647Orientation.signs 8 0x615221505062605250626052a2655062)) = box36647_5_gram211_run0 := by decide +kernel

private theorem box36647_5_gram211_run : box36647_5_gram203_right.bind (run row36647Orientation.signs 8 0x615221505062605250626052a2655062) = box36647_5_gram211_run0 :=
  box36647_5_gram211_run0_eq

private def box36647_5_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram211_run0 0 0 4 5 (18046266511059) false).map Grid.toRows)
private def box36647_5_gram211_left : Option (Grid 11) := box36647_5_gram211_leftRows.map Grid.ofRows
private theorem box36647_5_gram211_left_eq : splitChild? row36647Orientation.signs box36647_5_gram211_run0 0 0 4 5 (18046266511059) false = box36647_5_gram211_left := by decide +kernel

private def box36647_5_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram211_run0 0 0 4 5 (18046266511059) true).map Grid.toRows)
private def box36647_5_gram211_right : Option (Grid 11) := box36647_5_gram211_rightRows.map Grid.ofRows
private theorem box36647_5_gram211_right_eq : splitChild? row36647Orientation.signs box36647_5_gram211_run0 0 0 4 5 (18046266511059) true = box36647_5_gram211_right := by decide +kernel

private def box36647_5_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram211_left.bind (run row36647Orientation.signs 2 0xa4514251))).map Grid.toRows)
private def box36647_5_gram212_run0 : Option (Grid 11) := box36647_5_gram212_run0Rows.map Grid.ofRows
private theorem box36647_5_gram212_run0_eq : (box36647_5_gram211_left.bind (run row36647Orientation.signs 2 0xa4514251)) = box36647_5_gram212_run0 := by decide +kernel

private theorem box36647_5_gram212_run : box36647_5_gram211_left.bind (run row36647Orientation.signs 2 0xa4514251) = box36647_5_gram212_run0 :=
  box36647_5_gram212_run0_eq

private def box36647_5_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram212_run0 0 0 4 6 (-120189499548354) false).map Grid.toRows)
private def box36647_5_gram212_left : Option (Grid 11) := box36647_5_gram212_leftRows.map Grid.ofRows
private theorem box36647_5_gram212_left_eq : splitChild? row36647Orientation.signs box36647_5_gram212_run0 0 0 4 6 (-120189499548354) false = box36647_5_gram212_left := by decide +kernel

private def box36647_5_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram212_run0 0 0 4 6 (-120189499548354) true).map Grid.toRows)
private def box36647_5_gram212_right : Option (Grid 11) := box36647_5_gram212_rightRows.map Grid.ofRows
private theorem box36647_5_gram212_right_eq : splitChild? row36647Orientation.signs box36647_5_gram212_run0 0 0 4 6 (-120189499548354) true = box36647_5_gram212_right := by decide +kernel

private def box36647_5_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram212_left.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_5_gram213_run0 : Option (Grid 11) := box36647_5_gram213_run0Rows.map Grid.ofRows
private theorem box36647_5_gram213_run0_eq : (box36647_5_gram212_left.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_5_gram213_run0 := by decide +kernel

private theorem box36647_5_gram213_run : box36647_5_gram212_left.bind (run row36647Orientation.signs 1 0x42a6) = box36647_5_gram213_run0 :=
  box36647_5_gram213_run0_eq

private def box36647_5_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram213_run0 0 0 5 6 (171261116067000) false).map Grid.toRows)
private def box36647_5_gram213_left : Option (Grid 11) := box36647_5_gram213_leftRows.map Grid.ofRows
private theorem box36647_5_gram213_left_eq : splitChild? row36647Orientation.signs box36647_5_gram213_run0 0 0 5 6 (171261116067000) false = box36647_5_gram213_left := by decide +kernel

private def box36647_5_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram213_run0 0 0 5 6 (171261116067000) true).map Grid.toRows)
private def box36647_5_gram213_right : Option (Grid 11) := box36647_5_gram213_rightRows.map Grid.ofRows
private theorem box36647_5_gram213_right_eq : splitChild? row36647Orientation.signs box36647_5_gram213_run0 0 0 5 6 (171261116067000) true = box36647_5_gram213_right := by decide +kernel

private def box36647_5_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram213_left.bind (run row36647Orientation.signs 8 0x904140519864615286a4619491542154a4654265))).map Grid.toRows)
private def box36647_5_gram214_run0 : Option (Grid 11) := box36647_5_gram214_run0Rows.map Grid.ofRows
private theorem box36647_5_gram214_run0_eq : (box36647_5_gram213_left.bind (run row36647Orientation.signs 8 0x904140519864615286a4619491542154a4654265)) = box36647_5_gram214_run0 := by decide +kernel

private def box36647_5_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram214_run0.bind (run row36647Orientation.signs 2 0x90414051))).map Grid.toRows)
private def box36647_5_gram214_run8 : Option (Grid 11) := box36647_5_gram214_run8Rows.map Grid.ofRows
private theorem box36647_5_gram214_run8_eq : (box36647_5_gram214_run0.bind (run row36647Orientation.signs 2 0x90414051)) = box36647_5_gram214_run8 := by decide +kernel

private theorem box36647_5_gram214_run : box36647_5_gram213_left.bind (run row36647Orientation.signs 10 0x904140519864615286a4619491542154a4654265) = box36647_5_gram214_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x904140519864615286a4619491542154a4654265 box36647_5_gram214_run0_eq (box36647_5_gram214_run8_eq)

private def box36647_5_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram214_run8 0 0 4 5 (5278362381397) false).map Grid.toRows)
private def box36647_5_gram214_left : Option (Grid 11) := box36647_5_gram214_leftRows.map Grid.ofRows
private theorem box36647_5_gram214_left_eq : splitChild? row36647Orientation.signs box36647_5_gram214_run8 0 0 4 5 (5278362381397) false = box36647_5_gram214_left := by decide +kernel

private def box36647_5_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram214_run8 0 0 4 5 (5278362381397) true).map Grid.toRows)
private def box36647_5_gram214_right : Option (Grid 11) := box36647_5_gram214_rightRows.map Grid.ofRows
private theorem box36647_5_gram214_right_eq : splitChild? row36647Orientation.signs box36647_5_gram214_run8 0 0 4 5 (5278362381397) true = box36647_5_gram214_right := by decide +kernel

private def box36647_5_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram214_left.bind (run row36647Orientation.signs 8 0x90a88096a06586a4a084a964986490546054645260525042406142108096a465426595649054a0526052405242515041))).map Grid.toRows)
private def box36647_5_gram215_run0 : Option (Grid 11) := box36647_5_gram215_run0Rows.map Grid.ofRows
private theorem box36647_5_gram215_run0_eq : (box36647_5_gram214_left.bind (run row36647Orientation.signs 8 0x90a88096a06586a4a084a964986490546054645260525042406142108096a465426595649054a0526052405242515041)) = box36647_5_gram215_run0 := by decide +kernel

private def box36647_5_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram215_run0.bind (run row36647Orientation.signs 8 0x90a88096a06586a4a084a964986490546054645260525042406142108096a465))).map Grid.toRows)
private def box36647_5_gram215_run8 : Option (Grid 11) := box36647_5_gram215_run8Rows.map Grid.ofRows
private theorem box36647_5_gram215_run8_eq : (box36647_5_gram215_run0.bind (run row36647Orientation.signs 8 0x90a88096a06586a4a084a964986490546054645260525042406142108096a465)) = box36647_5_gram215_run8 := by decide +kernel

private def box36647_5_gram215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram215_run8.bind (run row36647Orientation.signs 8 0x90a88096a06586a4a084a96498649054))).map Grid.toRows)
private def box36647_5_gram215_run16 : Option (Grid 11) := box36647_5_gram215_run16Rows.map Grid.ofRows
private theorem box36647_5_gram215_run16_eq : (box36647_5_gram215_run8.bind (run row36647Orientation.signs 8 0x90a88096a06586a4a084a96498649054)) = box36647_5_gram215_run16 := by decide +kernel

private theorem box36647_5_gram215_run : box36647_5_gram214_left.bind (run row36647Orientation.signs 24 0x90a88096a06586a4a084a964986490546054645260525042406142108096a465426595649054a0526052405242515041) = box36647_5_gram215_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x90a88096a06586a4a084a964986490546054645260525042406142108096a465426595649054a0526052405242515041 box36647_5_gram215_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x90a88096a06586a4a084a964986490546054645260525042406142108096a465 box36647_5_gram215_run8_eq (box36647_5_gram215_run16_eq))

def box36647_5_gram215 : Tree 11 := .close 24 0x90a88096a06586a4a084a964986490546054645260525042406142108096a465426595649054a0526052405242515041
private theorem box36647_5_gram215_checked : box36647_5_gram215.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram214_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram215_run (by decide +kernel)

private def box36647_5_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram214_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_5_gram216_run0 : Option (Grid 11) := box36647_5_gram216_run0Rows.map Grid.ofRows
private theorem box36647_5_gram216_run0_eq : (box36647_5_gram214_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_5_gram216_run0 := by decide +kernel

private theorem box36647_5_gram216_run : box36647_5_gram214_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_5_gram216_run0 :=
  box36647_5_gram216_run0_eq

def box36647_5_gram216 : Tree 11 := .close 2 0x65424251
private theorem box36647_5_gram216_checked : box36647_5_gram216.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram214_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram216_run (by decide +kernel)

def box36647_5_gram214 : Tree 11 := .split 10 0x904140519864615286a4619491542154a4654265 4 5 (5278362381397) box36647_5_gram215 box36647_5_gram216
private theorem box36647_5_gram214_checked : box36647_5_gram214.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram213_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram214_run box36647_5_gram214_left_eq box36647_5_gram214_right_eq box36647_5_gram215_checked box36647_5_gram216_checked

private theorem box36647_5_gram217_run : box36647_5_gram213_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram213_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram213_right

private def box36647_5_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram213_right 0 0 5 6 (184029020196662) false).map Grid.toRows)
private def box36647_5_gram217_left : Option (Grid 11) := box36647_5_gram217_leftRows.map Grid.ofRows
private theorem box36647_5_gram217_left_eq : splitChild? row36647Orientation.signs box36647_5_gram213_right 0 0 5 6 (184029020196662) false = box36647_5_gram217_left := by decide +kernel

private def box36647_5_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram213_right 0 0 5 6 (184029020196662) true).map Grid.toRows)
private def box36647_5_gram217_right : Option (Grid 11) := box36647_5_gram217_rightRows.map Grid.ofRows
private theorem box36647_5_gram217_right_eq : splitChild? row36647Orientation.signs box36647_5_gram213_right 0 0 5 6 (184029020196662) true = box36647_5_gram217_right := by decide +kernel

private def box36647_5_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram217_left.bind (run row36647Orientation.signs 8 0x5264546264524210402121505042421040512150504240514265))).map Grid.toRows)
private def box36647_5_gram218_run0 : Option (Grid 11) := box36647_5_gram218_run0Rows.map Grid.ofRows
private theorem box36647_5_gram218_run0_eq : (box36647_5_gram217_left.bind (run row36647Orientation.signs 8 0x5264546264524210402121505042421040512150504240514265)) = box36647_5_gram218_run0 := by decide +kernel

private def box36647_5_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram218_run0.bind (run row36647Orientation.signs 5 0x52645462645242104021))).map Grid.toRows)
private def box36647_5_gram218_run8 : Option (Grid 11) := box36647_5_gram218_run8Rows.map Grid.ofRows
private theorem box36647_5_gram218_run8_eq : (box36647_5_gram218_run0.bind (run row36647Orientation.signs 5 0x52645462645242104021)) = box36647_5_gram218_run8 := by decide +kernel

private theorem box36647_5_gram218_run : box36647_5_gram217_left.bind (run row36647Orientation.signs 13 0x5264546264524210402121505042421040512150504240514265) = box36647_5_gram218_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x5264546264524210402121505042421040512150504240514265 box36647_5_gram218_run0_eq (box36647_5_gram218_run8_eq)

def box36647_5_gram218 : Tree 11 := .close 13 0x5264546264524210402121505042421040512150504240514265
private theorem box36647_5_gram218_checked : box36647_5_gram218.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram217_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram218_run (by decide +kernel)

private def box36647_5_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram217_right.bind (run row36647Orientation.signs 8 0x98645062605221a586a49254a465a26542659564))).map Grid.toRows)
private def box36647_5_gram219_run0 : Option (Grid 11) := box36647_5_gram219_run0Rows.map Grid.ofRows
private theorem box36647_5_gram219_run0_eq : (box36647_5_gram217_right.bind (run row36647Orientation.signs 8 0x98645062605221a586a49254a465a26542659564)) = box36647_5_gram219_run0 := by decide +kernel

private def box36647_5_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram219_run0.bind (run row36647Orientation.signs 2 0x98645062))).map Grid.toRows)
private def box36647_5_gram219_run8 : Option (Grid 11) := box36647_5_gram219_run8Rows.map Grid.ofRows
private theorem box36647_5_gram219_run8_eq : (box36647_5_gram219_run0.bind (run row36647Orientation.signs 2 0x98645062)) = box36647_5_gram219_run8 := by decide +kernel

private theorem box36647_5_gram219_run : box36647_5_gram217_right.bind (run row36647Orientation.signs 10 0x98645062605221a586a49254a465a26542659564) = box36647_5_gram219_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x98645062605221a586a49254a465a26542659564 box36647_5_gram219_run0_eq (box36647_5_gram219_run8_eq)

private def box36647_5_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram219_run8 0 0 4 5 (5278362381397) false).map Grid.toRows)
private def box36647_5_gram219_left : Option (Grid 11) := box36647_5_gram219_leftRows.map Grid.ofRows
private theorem box36647_5_gram219_left_eq : splitChild? row36647Orientation.signs box36647_5_gram219_run8 0 0 4 5 (5278362381397) false = box36647_5_gram219_left := by decide +kernel

private def box36647_5_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram219_run8 0 0 4 5 (5278362381397) true).map Grid.toRows)
private def box36647_5_gram219_right : Option (Grid 11) := box36647_5_gram219_rightRows.map Grid.ofRows
private theorem box36647_5_gram219_right_eq : splitChild? row36647Orientation.signs box36647_5_gram219_run8 0 0 4 5 (5278362381397) true = box36647_5_gram219_right := by decide +kernel

private def box36647_5_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram219_left.bind (run row36647Orientation.signs 8 0x50a660a5a0844052504242108096a465426590549062a052605240525042425140515041))).map Grid.toRows)
private def box36647_5_gram220_run0 : Option (Grid 11) := box36647_5_gram220_run0Rows.map Grid.ofRows
private theorem box36647_5_gram220_run0_eq : (box36647_5_gram219_left.bind (run row36647Orientation.signs 8 0x50a660a5a0844052504242108096a465426590549062a052605240525042425140515041)) = box36647_5_gram220_run0 := by decide +kernel

private def box36647_5_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram220_run0.bind (run row36647Orientation.signs 8 0x50a660a5a0844052504242108096a46542659054))).map Grid.toRows)
private def box36647_5_gram220_run8 : Option (Grid 11) := box36647_5_gram220_run8Rows.map Grid.ofRows
private theorem box36647_5_gram220_run8_eq : (box36647_5_gram220_run0.bind (run row36647Orientation.signs 8 0x50a660a5a0844052504242108096a46542659054)) = box36647_5_gram220_run8 := by decide +kernel

private def box36647_5_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram220_run8.bind (run row36647Orientation.signs 2 0x50a660a5))).map Grid.toRows)
private def box36647_5_gram220_run16 : Option (Grid 11) := box36647_5_gram220_run16Rows.map Grid.ofRows
private theorem box36647_5_gram220_run16_eq : (box36647_5_gram220_run8.bind (run row36647Orientation.signs 2 0x50a660a5)) = box36647_5_gram220_run16 := by decide +kernel

private theorem box36647_5_gram220_run : box36647_5_gram219_left.bind (run row36647Orientation.signs 18 0x50a660a5a0844052504242108096a465426590549062a052605240525042425140515041) = box36647_5_gram220_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x50a660a5a0844052504242108096a465426590549062a052605240525042425140515041 box36647_5_gram220_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x50a660a5a0844052504242108096a46542659054 box36647_5_gram220_run8_eq (box36647_5_gram220_run16_eq))

def box36647_5_gram220 : Tree 11 := .close 18 0x50a660a5a0844052504242108096a465426590549062a052605240525042425140515041
private theorem box36647_5_gram220_checked : box36647_5_gram220.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram219_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram220_run (by decide +kernel)

private def box36647_5_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram219_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_5_gram221_run0 : Option (Grid 11) := box36647_5_gram221_run0Rows.map Grid.ofRows
private theorem box36647_5_gram221_run0_eq : (box36647_5_gram219_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_5_gram221_run0 := by decide +kernel

private theorem box36647_5_gram221_run : box36647_5_gram219_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_5_gram221_run0 :=
  box36647_5_gram221_run0_eq

def box36647_5_gram221 : Tree 11 := .close 2 0x65424251
private theorem box36647_5_gram221_checked : box36647_5_gram221.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram219_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram221_run (by decide +kernel)

def box36647_5_gram219 : Tree 11 := .split 10 0x98645062605221a586a49254a465a26542659564 4 5 (5278362381397) box36647_5_gram220 box36647_5_gram221
private theorem box36647_5_gram219_checked : box36647_5_gram219.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram217_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram219_run box36647_5_gram219_left_eq box36647_5_gram219_right_eq box36647_5_gram220_checked box36647_5_gram221_checked

def box36647_5_gram217 : Tree 11 := .split 0 0x0 5 6 (184029020196662) box36647_5_gram218 box36647_5_gram219
private theorem box36647_5_gram217_checked : box36647_5_gram217.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram213_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram217_run box36647_5_gram217_left_eq box36647_5_gram217_right_eq box36647_5_gram218_checked box36647_5_gram219_checked

def box36647_5_gram213 : Tree 11 := .split 1 0x42a6 5 6 (171261116067000) box36647_5_gram214 box36647_5_gram217
private theorem box36647_5_gram213_checked : box36647_5_gram213.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram212_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram213_run box36647_5_gram213_left_eq box36647_5_gram213_right_eq box36647_5_gram214_checked box36647_5_gram217_checked

private def box36647_5_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram212_right.bind (run row36647Orientation.signs 2 0x426542a6))).map Grid.toRows)
private def box36647_5_gram222_run0 : Option (Grid 11) := box36647_5_gram222_run0Rows.map Grid.ofRows
private theorem box36647_5_gram222_run0_eq : (box36647_5_gram212_right.bind (run row36647Orientation.signs 2 0x426542a6)) = box36647_5_gram222_run0 := by decide +kernel

private theorem box36647_5_gram222_run : box36647_5_gram212_right.bind (run row36647Orientation.signs 2 0x426542a6) = box36647_5_gram222_run0 :=
  box36647_5_gram222_run0_eq

private def box36647_5_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram222_run0 0 0 5 6 (171261116067000) false).map Grid.toRows)
private def box36647_5_gram222_left : Option (Grid 11) := box36647_5_gram222_leftRows.map Grid.ofRows
private theorem box36647_5_gram222_left_eq : splitChild? row36647Orientation.signs box36647_5_gram222_run0 0 0 5 6 (171261116067000) false = box36647_5_gram222_left := by decide +kernel

private def box36647_5_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram222_run0 0 0 5 6 (171261116067000) true).map Grid.toRows)
private def box36647_5_gram222_right : Option (Grid 11) := box36647_5_gram222_rightRows.map Grid.ofRows
private theorem box36647_5_gram222_right_eq : splitChild? row36647Orientation.signs box36647_5_gram222_run0 0 0 5 6 (171261116067000) true = box36647_5_gram222_right := by decide +kernel

private def box36647_5_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram222_left.bind (run row36647Orientation.signs 3 0x654242515462))).map Grid.toRows)
private def box36647_5_gram223_run0 : Option (Grid 11) := box36647_5_gram223_run0Rows.map Grid.ofRows
private theorem box36647_5_gram223_run0_eq : (box36647_5_gram222_left.bind (run row36647Orientation.signs 3 0x654242515462)) = box36647_5_gram223_run0 := by decide +kernel

private theorem box36647_5_gram223_run : box36647_5_gram222_left.bind (run row36647Orientation.signs 3 0x654242515462) = box36647_5_gram223_run0 :=
  box36647_5_gram223_run0_eq

def box36647_5_gram223 : Tree 11 := .close 3 0x654242515462
private theorem box36647_5_gram223_checked : box36647_5_gram223.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram222_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram223_run (by decide +kernel)

private def box36647_5_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram222_right.bind (run row36647Orientation.signs 5 0x42514265215454624265))).map Grid.toRows)
private def box36647_5_gram224_run0 : Option (Grid 11) := box36647_5_gram224_run0Rows.map Grid.ofRows
private theorem box36647_5_gram224_run0_eq : (box36647_5_gram222_right.bind (run row36647Orientation.signs 5 0x42514265215454624265)) = box36647_5_gram224_run0 := by decide +kernel

private theorem box36647_5_gram224_run : box36647_5_gram222_right.bind (run row36647Orientation.signs 5 0x42514265215454624265) = box36647_5_gram224_run0 :=
  box36647_5_gram224_run0_eq

def box36647_5_gram224 : Tree 11 := .close 5 0x42514265215454624265
private theorem box36647_5_gram224_checked : box36647_5_gram224.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram222_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram224_run (by decide +kernel)

def box36647_5_gram222 : Tree 11 := .split 2 0x426542a6 5 6 (171261116067000) box36647_5_gram223 box36647_5_gram224
private theorem box36647_5_gram222_checked : box36647_5_gram222.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram212_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram222_run box36647_5_gram222_left_eq box36647_5_gram222_right_eq box36647_5_gram223_checked box36647_5_gram224_checked

def box36647_5_gram212 : Tree 11 := .split 2 0xa4514251 4 6 (-120189499548354) box36647_5_gram213 box36647_5_gram222
private theorem box36647_5_gram212_checked : box36647_5_gram212.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram211_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram212_run box36647_5_gram212_left_eq box36647_5_gram212_right_eq box36647_5_gram213_checked box36647_5_gram222_checked

private def box36647_5_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram211_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_5_gram225_run0 : Option (Grid 11) := box36647_5_gram225_run0Rows.map Grid.ofRows
private theorem box36647_5_gram225_run0_eq : (box36647_5_gram211_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_5_gram225_run0 := by decide +kernel

private theorem box36647_5_gram225_run : box36647_5_gram211_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_5_gram225_run0 :=
  box36647_5_gram225_run0_eq

private def box36647_5_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram225_run0 0 0 4 6 (-120189499548354) false).map Grid.toRows)
private def box36647_5_gram225_left : Option (Grid 11) := box36647_5_gram225_leftRows.map Grid.ofRows
private theorem box36647_5_gram225_left_eq : splitChild? row36647Orientation.signs box36647_5_gram225_run0 0 0 4 6 (-120189499548354) false = box36647_5_gram225_left := by decide +kernel

private def box36647_5_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram225_run0 0 0 4 6 (-120189499548354) true).map Grid.toRows)
private def box36647_5_gram225_right : Option (Grid 11) := box36647_5_gram225_rightRows.map Grid.ofRows
private theorem box36647_5_gram225_right_eq : splitChild? row36647Orientation.signs box36647_5_gram225_run0 0 0 4 6 (-120189499548354) true = box36647_5_gram225_right := by decide +kernel

private theorem box36647_5_gram226_run : box36647_5_gram225_left.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram225_left :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram225_left

private def box36647_5_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram225_left 0 0 5 6 (171261116067000) false).map Grid.toRows)
private def box36647_5_gram226_left : Option (Grid 11) := box36647_5_gram226_leftRows.map Grid.ofRows
private theorem box36647_5_gram226_left_eq : splitChild? row36647Orientation.signs box36647_5_gram225_left 0 0 5 6 (171261116067000) false = box36647_5_gram226_left := by decide +kernel

private def box36647_5_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram225_left 0 0 5 6 (171261116067000) true).map Grid.toRows)
private def box36647_5_gram226_right : Option (Grid 11) := box36647_5_gram226_rightRows.map Grid.ofRows
private theorem box36647_5_gram226_right_eq : splitChild? row36647Orientation.signs box36647_5_gram225_left 0 0 5 6 (171261116067000) true = box36647_5_gram226_right := by decide +kernel

private def box36647_5_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram226_left.bind (run row36647Orientation.signs 6 0x6542425142a621a5a465a265))).map Grid.toRows)
private def box36647_5_gram227_run0 : Option (Grid 11) := box36647_5_gram227_run0Rows.map Grid.ofRows
private theorem box36647_5_gram227_run0_eq : (box36647_5_gram226_left.bind (run row36647Orientation.signs 6 0x6542425142a621a5a465a265)) = box36647_5_gram227_run0 := by decide +kernel

private theorem box36647_5_gram227_run : box36647_5_gram226_left.bind (run row36647Orientation.signs 6 0x6542425142a621a5a465a265) = box36647_5_gram227_run0 :=
  box36647_5_gram227_run0_eq

def box36647_5_gram227 : Tree 11 := .close 6 0x6542425142a621a5a465a265
private theorem box36647_5_gram227_checked : box36647_5_gram227.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram226_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram227_run (by decide +kernel)

private def box36647_5_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram226_right.bind (run row36647Orientation.signs 8 0x5264645265424251427621767694619491547462615242514296927621a57495a26595647652))).map Grid.toRows)
private def box36647_5_gram228_run0 : Option (Grid 11) := box36647_5_gram228_run0Rows.map Grid.ofRows
private theorem box36647_5_gram228_run0_eq : (box36647_5_gram226_right.bind (run row36647Orientation.signs 8 0x5264645265424251427621767694619491547462615242514296927621a57495a26595647652)) = box36647_5_gram228_run0 := by decide +kernel

private def box36647_5_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram228_run0.bind (run row36647Orientation.signs 8 0x52646452654242514276217676946194915474626152))).map Grid.toRows)
private def box36647_5_gram228_run8 : Option (Grid 11) := box36647_5_gram228_run8Rows.map Grid.ofRows
private theorem box36647_5_gram228_run8_eq : (box36647_5_gram228_run0.bind (run row36647Orientation.signs 8 0x52646452654242514276217676946194915474626152)) = box36647_5_gram228_run8 := by decide +kernel

private def box36647_5_gram228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram228_run8.bind (run row36647Orientation.signs 3 0x526464526542))).map Grid.toRows)
private def box36647_5_gram228_run16 : Option (Grid 11) := box36647_5_gram228_run16Rows.map Grid.ofRows
private theorem box36647_5_gram228_run16_eq : (box36647_5_gram228_run8.bind (run row36647Orientation.signs 3 0x526464526542)) = box36647_5_gram228_run16 := by decide +kernel

private theorem box36647_5_gram228_run : box36647_5_gram226_right.bind (run row36647Orientation.signs 19 0x5264645265424251427621767694619491547462615242514296927621a57495a26595647652) = box36647_5_gram228_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x5264645265424251427621767694619491547462615242514296927621a57495a26595647652 box36647_5_gram228_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x52646452654242514276217676946194915474626152 box36647_5_gram228_run8_eq (box36647_5_gram228_run16_eq))

def box36647_5_gram228 : Tree 11 := .close 19 0x5264645265424251427621767694619491547462615242514296927621a57495a26595647652
private theorem box36647_5_gram228_checked : box36647_5_gram228.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram226_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram228_run (by decide +kernel)

def box36647_5_gram226 : Tree 11 := .split 0 0x0 5 6 (171261116067000) box36647_5_gram227 box36647_5_gram228
private theorem box36647_5_gram226_checked : box36647_5_gram226.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram225_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram226_run box36647_5_gram226_left_eq box36647_5_gram226_right_eq box36647_5_gram227_checked box36647_5_gram228_checked

private def box36647_5_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram225_right.bind (run row36647Orientation.signs 8 0x4251217621a5a265426576946194915474627652654242a67495a4659564))).map Grid.toRows)
private def box36647_5_gram229_run0 : Option (Grid 11) := box36647_5_gram229_run0Rows.map Grid.ofRows
private theorem box36647_5_gram229_run0_eq : (box36647_5_gram225_right.bind (run row36647Orientation.signs 8 0x4251217621a5a265426576946194915474627652654242a67495a4659564)) = box36647_5_gram229_run0 := by decide +kernel

private def box36647_5_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram229_run0.bind (run row36647Orientation.signs 7 0x4251217621a5a265426576946194))).map Grid.toRows)
private def box36647_5_gram229_run8 : Option (Grid 11) := box36647_5_gram229_run8Rows.map Grid.ofRows
private theorem box36647_5_gram229_run8_eq : (box36647_5_gram229_run0.bind (run row36647Orientation.signs 7 0x4251217621a5a265426576946194)) = box36647_5_gram229_run8 := by decide +kernel

private theorem box36647_5_gram229_run : box36647_5_gram225_right.bind (run row36647Orientation.signs 15 0x4251217621a5a265426576946194915474627652654242a67495a4659564) = box36647_5_gram229_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x4251217621a5a265426576946194915474627652654242a67495a4659564 box36647_5_gram229_run0_eq (box36647_5_gram229_run8_eq)

def box36647_5_gram229 : Tree 11 := .close 15 0x4251217621a5a265426576946194915474627652654242a67495a4659564
private theorem box36647_5_gram229_checked : box36647_5_gram229.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram225_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram229_run (by decide +kernel)

def box36647_5_gram225 : Tree 11 := .split 1 0x4251 4 6 (-120189499548354) box36647_5_gram226 box36647_5_gram229
private theorem box36647_5_gram225_checked : box36647_5_gram225.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram211_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram225_run box36647_5_gram225_left_eq box36647_5_gram225_right_eq box36647_5_gram226_checked box36647_5_gram229_checked

def box36647_5_gram211 : Tree 11 := .split 8 0x615221505062605250626052a2655062 4 5 (18046266511059) box36647_5_gram212 box36647_5_gram225
private theorem box36647_5_gram211_checked : box36647_5_gram211.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram203_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram211_run box36647_5_gram211_left_eq box36647_5_gram211_right_eq box36647_5_gram212_checked box36647_5_gram225_checked

def box36647_5_gram203 : Tree 11 := .split 0 0x0 5 6 (145725307807677) box36647_5_gram204 box36647_5_gram211
theorem box36647_5_gram203_checked : box36647_5_gram203.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram93_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram203_run box36647_5_gram203_left_eq box36647_5_gram203_right_eq box36647_5_gram204_checked box36647_5_gram211_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
