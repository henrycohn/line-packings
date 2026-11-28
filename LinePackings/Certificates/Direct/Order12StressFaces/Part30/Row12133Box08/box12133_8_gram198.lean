module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds

/-! # Gram checks for row 12133 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_8_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram160_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_8_gram198_run0 : Option (Grid 12) := box12133_8_gram198_run0Rows.map Grid.ofRows
private theorem box12133_8_gram198_run0_eq : (box12133_8_gram160_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_8_gram198_run0 := by decide +kernel

private theorem box12133_8_gram198_run : box12133_8_gram160_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_8_gram198_run0 :=
  box12133_8_gram198_run0_eq

private def box12133_8_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram198_run0 0 0 4 8 (64613075098703) false).map Grid.toRows)
private def box12133_8_gram198_left : Option (Grid 12) := box12133_8_gram198_leftRows.map Grid.ofRows
private theorem box12133_8_gram198_left_eq : splitChild? row12133Orientation.signs box12133_8_gram198_run0 0 0 4 8 (64613075098703) false = box12133_8_gram198_left := by decide +kernel

private def box12133_8_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram198_run0 0 0 4 8 (64613075098703) true).map Grid.toRows)
private def box12133_8_gram198_right : Option (Grid 12) := box12133_8_gram198_rightRows.map Grid.ofRows
private theorem box12133_8_gram198_right_eq : splitChild? row12133Orientation.signs box12133_8_gram198_run0 0 0 4 8 (64613075098703) true = box12133_8_gram198_right := by decide +kernel

private def box12133_8_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram198_left.bind (run row12133Orientation.signs 20 0x51a454b8b5805183b0315398b384938143818031b1988143438181434381b184b498918481434381))).map Grid.toRows)
private def box12133_8_gram199_run0 : Option (Grid 12) := box12133_8_gram199_run0Rows.map Grid.ofRows
private theorem box12133_8_gram199_run0_eq : (box12133_8_gram198_left.bind (run row12133Orientation.signs 20 0x51a454b8b5805183b0315398b384938143818031b1988143438181434381b184b498918481434381)) = box12133_8_gram199_run0 := by decide +kernel

private theorem box12133_8_gram199_run : box12133_8_gram198_left.bind (run row12133Orientation.signs 20 0x51a454b8b5805183b0315398b384938143818031b1988143438181434381b184b498918481434381) = box12133_8_gram199_run0 :=
  box12133_8_gram199_run0_eq

private def box12133_8_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram199_run0 0 0 1 10 (91561698861648) false).map Grid.toRows)
private def box12133_8_gram199_left : Option (Grid 12) := box12133_8_gram199_leftRows.map Grid.ofRows
private theorem box12133_8_gram199_left_eq : splitChild? row12133Orientation.signs box12133_8_gram199_run0 0 0 1 10 (91561698861648) false = box12133_8_gram199_left := by decide +kernel

private def box12133_8_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram199_run0 0 0 1 10 (91561698861648) true).map Grid.toRows)
private def box12133_8_gram199_right : Option (Grid 12) := box12133_8_gram199_rightRows.map Grid.ofRows
private theorem box12133_8_gram199_right_eq : splitChild? row12133Orientation.signs box12133_8_gram199_run0 0 0 1 10 (91561698861648) true = box12133_8_gram199_right := by decide +kernel

private theorem box12133_8_gram200_run : box12133_8_gram199_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram199_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram199_left

private def box12133_8_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram199_left 0 0 4 8 (47348500392591) false).map Grid.toRows)
private def box12133_8_gram200_left : Option (Grid 12) := box12133_8_gram200_leftRows.map Grid.ofRows
private theorem box12133_8_gram200_left_eq : splitChild? row12133Orientation.signs box12133_8_gram199_left 0 0 4 8 (47348500392591) false = box12133_8_gram200_left := by decide +kernel

private def box12133_8_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram199_left 0 0 4 8 (47348500392591) true).map Grid.toRows)
private def box12133_8_gram200_right : Option (Grid 12) := box12133_8_gram200_rightRows.map Grid.ofRows
private theorem box12133_8_gram200_right_eq : splitChild? row12133Orientation.signs box12133_8_gram199_left 0 0 4 8 (47348500392591) true = box12133_8_gram200_right := by decide +kernel

private def box12133_8_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram200_left.bind (run row12133Orientation.signs 4 0x805151a9a9419184))).map Grid.toRows)
private def box12133_8_gram201_run0 : Option (Grid 12) := box12133_8_gram201_run0Rows.map Grid.ofRows
private theorem box12133_8_gram201_run0_eq : (box12133_8_gram200_left.bind (run row12133Orientation.signs 4 0x805151a9a9419184)) = box12133_8_gram201_run0 := by decide +kernel

private theorem box12133_8_gram201_run : box12133_8_gram200_left.bind (run row12133Orientation.signs 4 0x805151a9a9419184) = box12133_8_gram201_run0 :=
  box12133_8_gram201_run0_eq

def box12133_8_gram201 : Tree 12 := .close 4 0x805151a9a9419184
private theorem box12133_8_gram201_checked : box12133_8_gram201.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram200_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram201_run (by decide +kernel)

private def box12133_8_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram200_right.bind (run row12133Orientation.signs 19 0x51945184915454a151a954b851a45183b5a1ba41a94154b8b4985398ba859384ba814381a841))).map Grid.toRows)
private def box12133_8_gram202_run0 : Option (Grid 12) := box12133_8_gram202_run0Rows.map Grid.ofRows
private theorem box12133_8_gram202_run0_eq : (box12133_8_gram200_right.bind (run row12133Orientation.signs 19 0x51945184915454a151a954b851a45183b5a1ba41a94154b8b4985398ba859384ba814381a841)) = box12133_8_gram202_run0 := by decide +kernel

private theorem box12133_8_gram202_run : box12133_8_gram200_right.bind (run row12133Orientation.signs 19 0x51945184915454a151a954b851a45183b5a1ba41a94154b8b4985398ba859384ba814381a841) = box12133_8_gram202_run0 :=
  box12133_8_gram202_run0_eq

def box12133_8_gram202 : Tree 12 := .close 19 0x51945184915454a151a954b851a45183b5a1ba41a94154b8b4985398ba859384ba814381a841
private theorem box12133_8_gram202_checked : box12133_8_gram202.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram200_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram202_run (by decide +kernel)

def box12133_8_gram200 : Tree 12 := .split 0 0x0 4 8 (47348500392591) box12133_8_gram201 box12133_8_gram202
private theorem box12133_8_gram200_checked : box12133_8_gram200.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram199_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram200_run box12133_8_gram200_left_eq box12133_8_gram200_right_eq box12133_8_gram201_checked box12133_8_gram202_checked

private def box12133_8_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram199_right.bind (run row12133Orientation.signs 10 0x108551a454b8b5a1b581ba4151a4ba94ba71a941))).map Grid.toRows)
private def box12133_8_gram203_run0 : Option (Grid 12) := box12133_8_gram203_run0Rows.map Grid.ofRows
private theorem box12133_8_gram203_run0_eq : (box12133_8_gram199_right.bind (run row12133Orientation.signs 10 0x108551a454b8b5a1b581ba4151a4ba94ba71a941)) = box12133_8_gram203_run0 := by decide +kernel

private theorem box12133_8_gram203_run : box12133_8_gram199_right.bind (run row12133Orientation.signs 10 0x108551a454b8b5a1b581ba4151a4ba94ba71a941) = box12133_8_gram203_run0 :=
  box12133_8_gram203_run0_eq

def box12133_8_gram203 : Tree 12 := .close 10 0x108551a454b8b5a1b581ba4151a4ba94ba71a941
private theorem box12133_8_gram203_checked : box12133_8_gram203.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram199_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram203_run (by decide +kernel)

def box12133_8_gram199 : Tree 12 := .split 20 0x51a454b8b5805183b0315398b384938143818031b1988143438181434381b184b498918481434381 1 10 (91561698861648) box12133_8_gram200 box12133_8_gram203
private theorem box12133_8_gram199_checked : box12133_8_gram199.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram198_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram199_run box12133_8_gram199_left_eq box12133_8_gram199_right_eq box12133_8_gram200_checked box12133_8_gram203_checked

private def box12133_8_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram198_right.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_8_gram204_run0 : Option (Grid 12) := box12133_8_gram204_run0Rows.map Grid.ofRows
private theorem box12133_8_gram204_run0_eq : (box12133_8_gram198_right.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_8_gram204_run0 := by decide +kernel

private theorem box12133_8_gram204_run : box12133_8_gram198_right.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_8_gram204_run0 :=
  box12133_8_gram204_run0_eq

private def box12133_8_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram204_run0 0 0 1 10 (91561698861648) false).map Grid.toRows)
private def box12133_8_gram204_left : Option (Grid 12) := box12133_8_gram204_leftRows.map Grid.ofRows
private theorem box12133_8_gram204_left_eq : splitChild? row12133Orientation.signs box12133_8_gram204_run0 0 0 1 10 (91561698861648) false = box12133_8_gram204_left := by decide +kernel

private def box12133_8_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram204_run0 0 0 1 10 (91561698861648) true).map Grid.toRows)
private def box12133_8_gram204_right : Option (Grid 12) := box12133_8_gram204_rightRows.map Grid.ofRows
private theorem box12133_8_gram204_right_eq : splitChild? row12133Orientation.signs box12133_8_gram204_run0 0 0 1 10 (91561698861648) true = box12133_8_gram204_right := by decide +kernel

private theorem box12133_8_gram205_run : box12133_8_gram204_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram204_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram204_left

private def box12133_8_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram204_left 0 0 1 8 (184542985463034) false).map Grid.toRows)
private def box12133_8_gram205_left : Option (Grid 12) := box12133_8_gram205_leftRows.map Grid.ofRows
private theorem box12133_8_gram205_left_eq : splitChild? row12133Orientation.signs box12133_8_gram204_left 0 0 1 8 (184542985463034) false = box12133_8_gram205_left := by decide +kernel

private def box12133_8_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram204_left 0 0 1 8 (184542985463034) true).map Grid.toRows)
private def box12133_8_gram205_right : Option (Grid 12) := box12133_8_gram205_rightRows.map Grid.ofRows
private theorem box12133_8_gram205_right_eq : splitChild? row12133Orientation.signs box12133_8_gram204_left 0 0 1 8 (184542985463034) true = box12133_8_gram205_right := by decide +kernel

private def box12133_8_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram205_left.bind (run row12133Orientation.signs 6 0xb580b084ba844081a8418031))).map Grid.toRows)
private def box12133_8_gram206_run0 : Option (Grid 12) := box12133_8_gram206_run0Rows.map Grid.ofRows
private theorem box12133_8_gram206_run0_eq : (box12133_8_gram205_left.bind (run row12133Orientation.signs 6 0xb580b084ba844081a8418031)) = box12133_8_gram206_run0 := by decide +kernel

private theorem box12133_8_gram206_run : box12133_8_gram205_left.bind (run row12133Orientation.signs 6 0xb580b084ba844081a8418031) = box12133_8_gram206_run0 :=
  box12133_8_gram206_run0_eq

private def box12133_8_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram206_run0 0 0 4 8 (81877649804815) false).map Grid.toRows)
private def box12133_8_gram206_left : Option (Grid 12) := box12133_8_gram206_leftRows.map Grid.ofRows
private theorem box12133_8_gram206_left_eq : splitChild? row12133Orientation.signs box12133_8_gram206_run0 0 0 4 8 (81877649804815) false = box12133_8_gram206_left := by decide +kernel

private def box12133_8_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram206_run0 0 0 4 8 (81877649804815) true).map Grid.toRows)
private def box12133_8_gram206_right : Option (Grid 12) := box12133_8_gram206_rightRows.map Grid.ofRows
private theorem box12133_8_gram206_right_eq : splitChild? row12133Orientation.signs box12133_8_gram206_run0 0 0 4 8 (81877649804815) true = box12133_8_gram206_right := by decide +kernel

private def box12133_8_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram206_left.bind (run row12133Orientation.signs 19 0xb1a5b1a451a45183ba4154b85398ba85b5a4b1a4938443b1ba4154b8b498b198ba85b184a841))).map Grid.toRows)
private def box12133_8_gram207_run0 : Option (Grid 12) := box12133_8_gram207_run0Rows.map Grid.ofRows
private theorem box12133_8_gram207_run0_eq : (box12133_8_gram206_left.bind (run row12133Orientation.signs 19 0xb1a5b1a451a45183ba4154b85398ba85b5a4b1a4938443b1ba4154b8b498b198ba85b184a841)) = box12133_8_gram207_run0 := by decide +kernel

private theorem box12133_8_gram207_run : box12133_8_gram206_left.bind (run row12133Orientation.signs 19 0xb1a5b1a451a45183ba4154b85398ba85b5a4b1a4938443b1ba4154b8b498b198ba85b184a841) = box12133_8_gram207_run0 :=
  box12133_8_gram207_run0_eq

def box12133_8_gram207 : Tree 12 := .close 19 0xb1a5b1a451a45183ba4154b85398ba85b5a4b1a4938443b1ba4154b8b498b198ba85b184a841
private theorem box12133_8_gram207_checked : box12133_8_gram207.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram206_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram207_run (by decide +kernel)

private def box12133_8_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram206_right.bind (run row12133Orientation.signs 17 0xba85a8b4b5a1ba41ba85a8b4b1a45183ba41b4985398b198ba85938491844381a841))).map Grid.toRows)
private def box12133_8_gram208_run0 : Option (Grid 12) := box12133_8_gram208_run0Rows.map Grid.ofRows
private theorem box12133_8_gram208_run0_eq : (box12133_8_gram206_right.bind (run row12133Orientation.signs 17 0xba85a8b4b5a1ba41ba85a8b4b1a45183ba41b4985398b198ba85938491844381a841)) = box12133_8_gram208_run0 := by decide +kernel

private theorem box12133_8_gram208_run : box12133_8_gram206_right.bind (run row12133Orientation.signs 17 0xba85a8b4b5a1ba41ba85a8b4b1a45183ba41b4985398b198ba85938491844381a841) = box12133_8_gram208_run0 :=
  box12133_8_gram208_run0_eq

def box12133_8_gram208 : Tree 12 := .close 17 0xba85a8b4b5a1ba41ba85a8b4b1a45183ba41b4985398b198ba85938491844381a841
private theorem box12133_8_gram208_checked : box12133_8_gram208.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram206_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram208_run (by decide +kernel)

def box12133_8_gram206 : Tree 12 := .split 6 0xb580b084ba844081a8418031 4 8 (81877649804815) box12133_8_gram207 box12133_8_gram208
private theorem box12133_8_gram206_checked : box12133_8_gram206.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram205_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram206_run box12133_8_gram206_left_eq box12133_8_gram206_right_eq box12133_8_gram207_checked box12133_8_gram208_checked

private def box12133_8_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram205_right.bind (run row12133Orientation.signs 32 0xb052b5a1b2a15081ba51a251ba41b541b198918551a454b85098b5a154a1ba8551a4b58054b8b043ba414031b580ba949084b04343b1a94190414031b1985198b384918440834381a8418031))).map Grid.toRows)
private def box12133_8_gram209_run0 : Option (Grid 12) := box12133_8_gram209_run0Rows.map Grid.ofRows
private theorem box12133_8_gram209_run0_eq : (box12133_8_gram205_right.bind (run row12133Orientation.signs 32 0xb052b5a1b2a15081ba51a251ba41b541b198918551a454b85098b5a154a1ba8551a4b58054b8b043ba414031b580ba949084b04343b1a94190414031b1985198b384918440834381a8418031)) = box12133_8_gram209_run0 := by decide +kernel

private def box12133_8_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram209_run0.bind (run row12133Orientation.signs 6 0xb052b5a1b2a15081ba51a251))).map Grid.toRows)
private def box12133_8_gram209_run32 : Option (Grid 12) := box12133_8_gram209_run32Rows.map Grid.ofRows
private theorem box12133_8_gram209_run32_eq : (box12133_8_gram209_run0.bind (run row12133Orientation.signs 6 0xb052b5a1b2a15081ba51a251)) = box12133_8_gram209_run32 := by decide +kernel

private theorem box12133_8_gram209_run : box12133_8_gram205_right.bind (run row12133Orientation.signs 38 0xb052b5a1b2a15081ba51a251ba41b541b198918551a454b85098b5a154a1ba8551a4b58054b8b043ba414031b580ba949084b04343b1a94190414031b1985198b384918440834381a8418031) = box12133_8_gram209_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0xb052b5a1b2a15081ba51a251ba41b541b198918551a454b85098b5a154a1ba8551a4b58054b8b043ba414031b580ba949084b04343b1a94190414031b1985198b384918440834381a8418031 box12133_8_gram209_run0_eq (box12133_8_gram209_run32_eq)

def box12133_8_gram209 : Tree 12 := .close 38 0xb052b5a1b2a15081ba51a251ba41b541b198918551a454b85098b5a154a1ba8551a4b58054b8b043ba414031b580ba949084b04343b1a94190414031b1985198b384918440834381a8418031
private theorem box12133_8_gram209_checked : box12133_8_gram209.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram205_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram209_run (by decide +kernel)

def box12133_8_gram205 : Tree 12 := .split 0 0x0 1 8 (184542985463034) box12133_8_gram206 box12133_8_gram209
private theorem box12133_8_gram205_checked : box12133_8_gram205.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram204_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram205_run box12133_8_gram205_left_eq box12133_8_gram205_right_eq box12133_8_gram206_checked box12133_8_gram209_checked

private def box12133_8_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram204_right.bind (run row12133Orientation.signs 3 0x51a4ba94a941))).map Grid.toRows)
private def box12133_8_gram210_run0 : Option (Grid 12) := box12133_8_gram210_run0Rows.map Grid.ofRows
private theorem box12133_8_gram210_run0_eq : (box12133_8_gram204_right.bind (run row12133Orientation.signs 3 0x51a4ba94a941)) = box12133_8_gram210_run0 := by decide +kernel

private theorem box12133_8_gram210_run : box12133_8_gram204_right.bind (run row12133Orientation.signs 3 0x51a4ba94a941) = box12133_8_gram210_run0 :=
  box12133_8_gram210_run0_eq

private def box12133_8_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram210_run0 0 0 1 8 (184542985463034) false).map Grid.toRows)
private def box12133_8_gram210_left : Option (Grid 12) := box12133_8_gram210_leftRows.map Grid.ofRows
private theorem box12133_8_gram210_left_eq : splitChild? row12133Orientation.signs box12133_8_gram210_run0 0 0 1 8 (184542985463034) false = box12133_8_gram210_left := by decide +kernel

private def box12133_8_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram210_run0 0 0 1 8 (184542985463034) true).map Grid.toRows)
private def box12133_8_gram210_right : Option (Grid 12) := box12133_8_gram210_rightRows.map Grid.ofRows
private theorem box12133_8_gram210_right_eq : splitChild? row12133Orientation.signs box12133_8_gram210_run0 0 0 1 8 (184542985463034) true = box12133_8_gram210_right := by decide +kernel

private def box12133_8_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram210_left.bind (run row12133Orientation.signs 32 0x51b8b1a551a4b5a1ba4154b8b1a451a4b5a154b8ba85ba41b580b1a4b031ba85b1a4b580ba85b08451834031b5805398b198b3849384b08443814081a8418031))).map Grid.toRows)
private def box12133_8_gram211_run0 : Option (Grid 12) := box12133_8_gram211_run0Rows.map Grid.ofRows
private theorem box12133_8_gram211_run0_eq : (box12133_8_gram210_left.bind (run row12133Orientation.signs 32 0x51b8b1a551a4b5a1ba4154b8b1a451a4b5a154b8ba85ba41b580b1a4b031ba85b1a4b580ba85b08451834031b5805398b198b3849384b08443814081a8418031)) = box12133_8_gram211_run0 := by decide +kernel

private theorem box12133_8_gram211_run : box12133_8_gram210_left.bind (run row12133Orientation.signs 32 0x51b8b1a551a4b5a1ba4154b8b1a451a4b5a154b8ba85ba41b580b1a4b031ba85b1a4b580ba85b08451834031b5805398b198b3849384b08443814081a8418031) = box12133_8_gram211_run0 :=
  box12133_8_gram211_run0_eq

def box12133_8_gram211 : Tree 12 := .close 32 0x51b8b1a551a4b5a1ba4154b8b1a451a4b5a154b8ba85ba41b580b1a4b031ba85b1a4b580ba85b08451834031b5805398b198b3849384b08443814081a8418031
private theorem box12133_8_gram211_checked : box12133_8_gram211.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram210_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram211_run (by decide +kernel)

private def box12133_8_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram210_right.bind (run row12133Orientation.signs 23 0x918591a451a4519454a1a95154b851a4b58054b8b0434031b580b384b04343b14031b1985198b384918443818031))).map Grid.toRows)
private def box12133_8_gram212_run0 : Option (Grid 12) := box12133_8_gram212_run0Rows.map Grid.ofRows
private theorem box12133_8_gram212_run0_eq : (box12133_8_gram210_right.bind (run row12133Orientation.signs 23 0x918591a451a4519454a1a95154b851a4b58054b8b0434031b580b384b04343b14031b1985198b384918443818031)) = box12133_8_gram212_run0 := by decide +kernel

private theorem box12133_8_gram212_run : box12133_8_gram210_right.bind (run row12133Orientation.signs 23 0x918591a451a4519454a1a95154b851a4b58054b8b0434031b580b384b04343b14031b1985198b384918443818031) = box12133_8_gram212_run0 :=
  box12133_8_gram212_run0_eq

def box12133_8_gram212 : Tree 12 := .close 23 0x918591a451a4519454a1a95154b851a4b58054b8b0434031b580b384b04343b14031b1985198b384918443818031
private theorem box12133_8_gram212_checked : box12133_8_gram212.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram210_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram212_run (by decide +kernel)

def box12133_8_gram210 : Tree 12 := .split 3 0x51a4ba94a941 1 8 (184542985463034) box12133_8_gram211 box12133_8_gram212
private theorem box12133_8_gram210_checked : box12133_8_gram210.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram204_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram210_run box12133_8_gram210_left_eq box12133_8_gram210_right_eq box12133_8_gram211_checked box12133_8_gram212_checked

def box12133_8_gram204 : Tree 12 := .split 2 0xb4989184 1 10 (91561698861648) box12133_8_gram205 box12133_8_gram210
private theorem box12133_8_gram204_checked : box12133_8_gram204.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram198_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram204_run box12133_8_gram204_left_eq box12133_8_gram204_right_eq box12133_8_gram205_checked box12133_8_gram210_checked

def box12133_8_gram198 : Tree 12 := .split 1 0x8431 4 8 (64613075098703) box12133_8_gram199 box12133_8_gram204
theorem box12133_8_gram198_checked : box12133_8_gram198.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram160_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram198_run box12133_8_gram198_left_eq box12133_8_gram198_right_eq box12133_8_gram199_checked box12133_8_gram204_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
