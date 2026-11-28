module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

/-! # Gram checks for row 12133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_14_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram157_left.bind (run row12133Orientation.signs 2 0x81434381))).map Grid.toRows)
private def box12133_14_gram158_run0 : Option (Grid 12) := box12133_14_gram158_run0Rows.map Grid.ofRows
private theorem box12133_14_gram158_run0_eq : (box12133_14_gram157_left.bind (run row12133Orientation.signs 2 0x81434381)) = box12133_14_gram158_run0 := by decide +kernel

private theorem box12133_14_gram158_run : box12133_14_gram157_left.bind (run row12133Orientation.signs 2 0x81434381) = box12133_14_gram158_run0 :=
  box12133_14_gram158_run0_eq

private def box12133_14_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram158_run0 0 0 1 10 (51347244694184) false).map Grid.toRows)
private def box12133_14_gram158_left : Option (Grid 12) := box12133_14_gram158_leftRows.map Grid.ofRows
private theorem box12133_14_gram158_left_eq : splitChild? row12133Orientation.signs box12133_14_gram158_run0 0 0 1 10 (51347244694184) false = box12133_14_gram158_left := by decide +kernel

private def box12133_14_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram158_run0 0 0 1 10 (51347244694184) true).map Grid.toRows)
private def box12133_14_gram158_right : Option (Grid 12) := box12133_14_gram158_rightRows.map Grid.ofRows
private theorem box12133_14_gram158_right_eq : splitChild? row12133Orientation.signs box12133_14_gram158_run0 0 0 1 10 (51347244694184) true = box12133_14_gram158_right := by decide +kernel

private def box12133_14_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram158_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_14_gram159_run0 : Option (Grid 12) := box12133_14_gram159_run0Rows.map Grid.ofRows
private theorem box12133_14_gram159_run0_eq : (box12133_14_gram158_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_14_gram159_run0 := by decide +kernel

private theorem box12133_14_gram159_run : box12133_14_gram158_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_14_gram159_run0 :=
  box12133_14_gram159_run0_eq

private def box12133_14_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram159_run0 0 0 4 8 (52345657356925) false).map Grid.toRows)
private def box12133_14_gram159_left : Option (Grid 12) := box12133_14_gram159_leftRows.map Grid.ofRows
private theorem box12133_14_gram159_left_eq : splitChild? row12133Orientation.signs box12133_14_gram159_run0 0 0 4 8 (52345657356925) false = box12133_14_gram159_left := by decide +kernel

private def box12133_14_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram159_run0 0 0 4 8 (52345657356925) true).map Grid.toRows)
private def box12133_14_gram159_right : Option (Grid 12) := box12133_14_gram159_rightRows.map Grid.ofRows
private theorem box12133_14_gram159_right_eq : splitChild? row12133Orientation.signs box12133_14_gram159_run0 0 0 4 8 (52345657356925) true = box12133_14_gram159_right := by decide +kernel

private def box12133_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram159_left.bind (run row12133Orientation.signs 32 0xb062603232b1b231b0312130321021b33240421042b343b142a1b2314031324021304210b398938443b1403132404210b49343b19381408180314031b398b1989384b493814393814381918481434381))).map Grid.toRows)
private def box12133_14_gram160_run0 : Option (Grid 12) := box12133_14_gram160_run0Rows.map Grid.ofRows
private theorem box12133_14_gram160_run0_eq : (box12133_14_gram159_left.bind (run row12133Orientation.signs 32 0xb062603232b1b231b0312130321021b33240421042b343b142a1b2314031324021304210b398938443b1403132404210b49343b19381408180314031b398b1989384b493814393814381918481434381)) = box12133_14_gram160_run0 := by decide +kernel

private def box12133_14_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram160_run0.bind (run row12133Orientation.signs 8 0xb062603232b1b231b0312130321021b3))).map Grid.toRows)
private def box12133_14_gram160_run32 : Option (Grid 12) := box12133_14_gram160_run32Rows.map Grid.ofRows
private theorem box12133_14_gram160_run32_eq : (box12133_14_gram160_run0.bind (run row12133Orientation.signs 8 0xb062603232b1b231b0312130321021b3)) = box12133_14_gram160_run32 := by decide +kernel

private theorem box12133_14_gram160_run : box12133_14_gram159_left.bind (run row12133Orientation.signs 40 0xb062603232b1b231b0312130321021b33240421042b343b142a1b2314031324021304210b398938443b1403132404210b49343b19381408180314031b398b1989384b493814393814381918481434381) = box12133_14_gram160_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0xb062603232b1b231b0312130321021b33240421042b343b142a1b2314031324021304210b398938443b1403132404210b49343b19381408180314031b398b1989384b493814393814381918481434381 box12133_14_gram160_run0_eq (box12133_14_gram160_run32_eq)

def box12133_14_gram160 : Tree 12 := .close 40 0xb062603232b1b231b0312130321021b33240421042b343b142a1b2314031324021304210b398938443b1403132404210b49343b19381408180314031b398b1989384b493814393814381918481434381
private theorem box12133_14_gram160_checked : box12133_14_gram160.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram159_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram160_run (by decide +kernel)

private def box12133_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram159_right.bind (run row12133Orientation.signs 9 0x4031814343b1b384b498b198918481434381))).map Grid.toRows)
private def box12133_14_gram161_run0 : Option (Grid 12) := box12133_14_gram161_run0Rows.map Grid.ofRows
private theorem box12133_14_gram161_run0_eq : (box12133_14_gram159_right.bind (run row12133Orientation.signs 9 0x4031814343b1b384b498b198918481434381)) = box12133_14_gram161_run0 := by decide +kernel

private theorem box12133_14_gram161_run : box12133_14_gram159_right.bind (run row12133Orientation.signs 9 0x4031814343b1b384b498b198918481434381) = box12133_14_gram161_run0 :=
  box12133_14_gram161_run0_eq

private def box12133_14_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram161_run0 0 0 1 8 (177254210488896) false).map Grid.toRows)
private def box12133_14_gram161_left : Option (Grid 12) := box12133_14_gram161_leftRows.map Grid.ofRows
private theorem box12133_14_gram161_left_eq : splitChild? row12133Orientation.signs box12133_14_gram161_run0 0 0 1 8 (177254210488896) false = box12133_14_gram161_left := by decide +kernel

private def box12133_14_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram161_run0 0 0 1 8 (177254210488896) true).map Grid.toRows)
private def box12133_14_gram161_right : Option (Grid 12) := box12133_14_gram161_rightRows.map Grid.ofRows
private theorem box12133_14_gram161_right_eq : splitChild? row12133Orientation.signs box12133_14_gram161_run0 0 0 1 8 (177254210488896) true = box12133_14_gram161_right := by decide +kernel

private def box12133_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram161_left.bind (run row12133Orientation.signs 32 0x42a132402130421032402130421042a132402130421032402130421054b842a1b5803240213042104031324021304210b384b084518343b142a153803240213042105398b384938432402130421042a132402130421040313240421043b14031b198b384438140818031))).map Grid.toRows)
private def box12133_14_gram162_run0 : Option (Grid 12) := box12133_14_gram162_run0Rows.map Grid.ofRows
private theorem box12133_14_gram162_run0_eq : (box12133_14_gram161_left.bind (run row12133Orientation.signs 32 0x42a132402130421032402130421042a132402130421032402130421054b842a1b5803240213042104031324021304210b384b084518343b142a153803240213042105398b384938432402130421042a132402130421040313240421043b14031b198b384438140818031)) = box12133_14_gram162_run0 := by decide +kernel

private def box12133_14_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram162_run0.bind (run row12133Orientation.signs 21 0x42a132402130421032402130421042a132402130421032402130421054b842a1b5803240213042104031))).map Grid.toRows)
private def box12133_14_gram162_run32 : Option (Grid 12) := box12133_14_gram162_run32Rows.map Grid.ofRows
private theorem box12133_14_gram162_run32_eq : (box12133_14_gram162_run0.bind (run row12133Orientation.signs 21 0x42a132402130421032402130421042a132402130421032402130421054b842a1b5803240213042104031)) = box12133_14_gram162_run32 := by decide +kernel

private theorem box12133_14_gram162_run : box12133_14_gram161_left.bind (run row12133Orientation.signs 53 0x42a132402130421032402130421042a132402130421032402130421054b842a1b5803240213042104031324021304210b384b084518343b142a153803240213042105398b384938432402130421042a132402130421040313240421043b14031b198b384438140818031) = box12133_14_gram162_run32 :=
  run_from_eq row12133Orientation.signs 32 21 0x42a132402130421032402130421042a132402130421032402130421054b842a1b5803240213042104031324021304210b384b084518343b142a153803240213042105398b384938432402130421042a132402130421040313240421043b14031b198b384438140818031 box12133_14_gram162_run0_eq (box12133_14_gram162_run32_eq)

private def box12133_14_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram162_run32 0 0 1 10 (40062803476447) false).map Grid.toRows)
private def box12133_14_gram162_left : Option (Grid 12) := box12133_14_gram162_leftRows.map Grid.ofRows
private theorem box12133_14_gram162_left_eq : splitChild? row12133Orientation.signs box12133_14_gram162_run32 0 0 1 10 (40062803476447) false = box12133_14_gram162_left := by decide +kernel

private def box12133_14_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram162_run32 0 0 1 10 (40062803476447) true).map Grid.toRows)
private def box12133_14_gram162_right : Option (Grid 12) := box12133_14_gram162_rightRows.map Grid.ofRows
private theorem box12133_14_gram162_right_eq : splitChild? row12133Orientation.signs box12133_14_gram162_run32 0 0 1 10 (40062803476447) true = box12133_14_gram162_right := by decide +kernel

private def box12133_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram162_left.bind (run row12133Orientation.signs 16 0xb0626032b2312130321021b332402130421042b33240213042b3324042b342a1))).map Grid.toRows)
private def box12133_14_gram163_run0 : Option (Grid 12) := box12133_14_gram163_run0Rows.map Grid.ofRows
private theorem box12133_14_gram163_run0_eq : (box12133_14_gram162_left.bind (run row12133Orientation.signs 16 0xb0626032b2312130321021b332402130421042b33240213042b3324042b342a1)) = box12133_14_gram163_run0 := by decide +kernel

private theorem box12133_14_gram163_run : box12133_14_gram162_left.bind (run row12133Orientation.signs 16 0xb0626032b2312130321021b332402130421042b33240213042b3324042b342a1) = box12133_14_gram163_run0 :=
  box12133_14_gram163_run0_eq

def box12133_14_gram163 : Tree 12 := .close 16 0xb0626032b2312130321021b332402130421042b33240213042b3324042b342a1
private theorem box12133_14_gram163_checked : box12133_14_gram163.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram162_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram163_run (by decide +kernel)

private def box12133_14_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram162_right.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b33240213042103240213042b3324042b3b2a142a1a251324021304210ba85b5a142a1a251324021304210ba8551a4ba8442a1a841324021304210))).map Grid.toRows)
private def box12133_14_gram164_run0 : Option (Grid 12) := box12133_14_gram164_run0Rows.map Grid.ofRows
private theorem box12133_14_gram164_run0_eq : (box12133_14_gram162_right.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b33240213042103240213042b3324042b3b2a142a1a251324021304210ba85b5a142a1a251324021304210ba8551a4ba8442a1a841324021304210)) = box12133_14_gram164_run0 := by decide +kernel

private def box12133_14_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram164_run0.bind (run row12133Orientation.signs 3 0xb0626032b231))).map Grid.toRows)
private def box12133_14_gram164_run32 : Option (Grid 12) := box12133_14_gram164_run32Rows.map Grid.ofRows
private theorem box12133_14_gram164_run32_eq : (box12133_14_gram164_run0.bind (run row12133Orientation.signs 3 0xb0626032b231)) = box12133_14_gram164_run32 := by decide +kernel

private theorem box12133_14_gram164_run : box12133_14_gram162_right.bind (run row12133Orientation.signs 35 0xb0626032b2312130321021b33240213042103240213042b3324042b3b2a142a1a251324021304210ba85b5a142a1a251324021304210ba8551a4ba8442a1a841324021304210) = box12133_14_gram164_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xb0626032b2312130321021b33240213042103240213042b3324042b3b2a142a1a251324021304210ba85b5a142a1a251324021304210ba8551a4ba8442a1a841324021304210 box12133_14_gram164_run0_eq (box12133_14_gram164_run32_eq)

def box12133_14_gram164 : Tree 12 := .close 35 0xb0626032b2312130321021b33240213042103240213042b3324042b3b2a142a1a251324021304210ba85b5a142a1a251324021304210ba8551a4ba8442a1a841324021304210
private theorem box12133_14_gram164_checked : box12133_14_gram164.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram162_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram164_run (by decide +kernel)

def box12133_14_gram162 : Tree 12 := .split 53 0x42a132402130421032402130421042a132402130421032402130421054b842a1b5803240213042104031324021304210b384b084518343b142a153803240213042105398b384938432402130421042a132402130421040313240421043b14031b198b384438140818031 1 10 (40062803476447) box12133_14_gram163 box12133_14_gram164
private theorem box12133_14_gram162_checked : box12133_14_gram162.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram161_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram162_run box12133_14_gram162_left_eq box12133_14_gram162_right_eq box12133_14_gram163_checked box12133_14_gram164_checked

private def box12133_14_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram161_right.bind (run row12133Orientation.signs 32 0xb0626032b23121303210b19821b38143b04343b1324021304210b38442b34031324021304210408343b142a180314031324021304210b198b3844083814343b1803140313240b498b198b384918440838143438184318031))).map Grid.toRows)
private def box12133_14_gram165_run0 : Option (Grid 12) := box12133_14_gram165_run0Rows.map Grid.ofRows
private theorem box12133_14_gram165_run0_eq : (box12133_14_gram161_right.bind (run row12133Orientation.signs 32 0xb0626032b23121303210b19821b38143b04343b1324021304210b38442b34031324021304210408343b142a180314031324021304210b198b3844083814343b1803140313240b498b198b384918440838143438184318031)) = box12133_14_gram165_run0 := by decide +kernel

private def box12133_14_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram165_run0.bind (run row12133Orientation.signs 12 0xb0626032b23121303210b19821b38143b04343b132402130))).map Grid.toRows)
private def box12133_14_gram165_run32 : Option (Grid 12) := box12133_14_gram165_run32Rows.map Grid.ofRows
private theorem box12133_14_gram165_run32_eq : (box12133_14_gram165_run0.bind (run row12133Orientation.signs 12 0xb0626032b23121303210b19821b38143b04343b132402130)) = box12133_14_gram165_run32 := by decide +kernel

private theorem box12133_14_gram165_run : box12133_14_gram161_right.bind (run row12133Orientation.signs 44 0xb0626032b23121303210b19821b38143b04343b1324021304210b38442b34031324021304210408343b142a180314031324021304210b198b3844083814343b1803140313240b498b198b384918440838143438184318031) = box12133_14_gram165_run32 :=
  run_from_eq row12133Orientation.signs 32 12 0xb0626032b23121303210b19821b38143b04343b1324021304210b38442b34031324021304210408343b142a180314031324021304210b198b3844083814343b1803140313240b498b198b384918440838143438184318031 box12133_14_gram165_run0_eq (box12133_14_gram165_run32_eq)

def box12133_14_gram165 : Tree 12 := .close 44 0xb0626032b23121303210b19821b38143b04343b1324021304210b38442b34031324021304210408343b142a180314031324021304210b198b3844083814343b1803140313240b498b198b384918440838143438184318031
private theorem box12133_14_gram165_checked : box12133_14_gram165.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram161_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram165_run (by decide +kernel)

def box12133_14_gram161 : Tree 12 := .split 9 0x4031814343b1b384b498b198918481434381 1 8 (177254210488896) box12133_14_gram162 box12133_14_gram165
private theorem box12133_14_gram161_checked : box12133_14_gram161.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram159_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram161_run box12133_14_gram161_left_eq box12133_14_gram161_right_eq box12133_14_gram162_checked box12133_14_gram165_checked

def box12133_14_gram159 : Tree 12 := .split 1 0x42a1 4 8 (52345657356925) box12133_14_gram160 box12133_14_gram161
private theorem box12133_14_gram159_checked : box12133_14_gram159.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram158_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram159_run box12133_14_gram159_left_eq box12133_14_gram159_right_eq box12133_14_gram160_checked box12133_14_gram161_checked

private theorem box12133_14_gram166_run : box12133_14_gram158_right.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram158_right :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram158_right

private def box12133_14_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram158_right 0 0 4 8 (52345657356925) false).map Grid.toRows)
private def box12133_14_gram166_left : Option (Grid 12) := box12133_14_gram166_leftRows.map Grid.ofRows
private theorem box12133_14_gram166_left_eq : splitChild? row12133Orientation.signs box12133_14_gram158_right 0 0 4 8 (52345657356925) false = box12133_14_gram166_left := by decide +kernel

private def box12133_14_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram158_right 0 0 4 8 (52345657356925) true).map Grid.toRows)
private def box12133_14_gram166_right : Option (Grid 12) := box12133_14_gram166_rightRows.map Grid.ofRows
private theorem box12133_14_gram166_right_eq : splitChild? row12133Orientation.signs box12133_14_gram158_right 0 0 4 8 (52345657356925) true = box12133_14_gram166_right := by decide +kernel

private def box12133_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram166_left.bind (run row12133Orientation.signs 32 0xb052b5a1b2a1ba51a251ba41b58051a950a951b8b198b098a09551a4b4935483814343b19381a041903180314031b3985398509893848143ba819381438190814081a94190318031b498b198918481434381a841))).map Grid.toRows)
private def box12133_14_gram167_run0 : Option (Grid 12) := box12133_14_gram167_run0Rows.map Grid.ofRows
private theorem box12133_14_gram167_run0_eq : (box12133_14_gram166_left.bind (run row12133Orientation.signs 32 0xb052b5a1b2a1ba51a251ba41b58051a950a951b8b198b098a09551a4b4935483814343b19381a041903180314031b3985398509893848143ba819381438190814081a94190318031b498b198918481434381a841)) = box12133_14_gram167_run0 := by decide +kernel

private def box12133_14_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram167_run0.bind (run row12133Orientation.signs 10 0xb052b5a1b2a1ba51a251ba41b58051a950a951b8))).map Grid.toRows)
private def box12133_14_gram167_run32 : Option (Grid 12) := box12133_14_gram167_run32Rows.map Grid.ofRows
private theorem box12133_14_gram167_run32_eq : (box12133_14_gram167_run0.bind (run row12133Orientation.signs 10 0xb052b5a1b2a1ba51a251ba41b58051a950a951b8)) = box12133_14_gram167_run32 := by decide +kernel

private theorem box12133_14_gram167_run : box12133_14_gram166_left.bind (run row12133Orientation.signs 42 0xb052b5a1b2a1ba51a251ba41b58051a950a951b8b198b098a09551a4b4935483814343b19381a041903180314031b3985398509893848143ba819381438190814081a94190318031b498b198918481434381a841) = box12133_14_gram167_run32 :=
  run_from_eq row12133Orientation.signs 32 10 0xb052b5a1b2a1ba51a251ba41b58051a950a951b8b198b098a09551a4b4935483814343b19381a041903180314031b3985398509893848143ba819381438190814081a94190318031b498b198918481434381a841 box12133_14_gram167_run0_eq (box12133_14_gram167_run32_eq)

def box12133_14_gram167 : Tree 12 := .close 42 0xb052b5a1b2a1ba51a251ba41b58051a950a951b8b198b098a09551a4b4935483814343b19381a041903180314031b3985398509893848143ba819381438190814081a94190318031b498b198918481434381a841
private theorem box12133_14_gram167_checked : box12133_14_gram167.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram166_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram167_run (by decide +kernel)

private def box12133_14_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram166_right.bind (run row12133Orientation.signs 32 0x10b3b052b2a1b5815081ba51a251b5415031b198918551a4518354b8539854a1b581538151a4b384938454b8b581ba8551a45183814343b154b85398b580b198b04343b1a84180314031b3849384814343b1b198b384b18481434381b4989184))).map Grid.toRows)
private def box12133_14_gram168_run0 : Option (Grid 12) := box12133_14_gram168_run0Rows.map Grid.ofRows
private theorem box12133_14_gram168_run0_eq : (box12133_14_gram166_right.bind (run row12133Orientation.signs 32 0x10b3b052b2a1b5815081ba51a251b5415031b198918551a4518354b8539854a1b581538151a4b384938454b8b581ba8551a45183814343b154b85398b580b198b04343b1a84180314031b3849384814343b1b198b384b18481434381b4989184)) = box12133_14_gram168_run0 := by decide +kernel

private def box12133_14_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram168_run0.bind (run row12133Orientation.signs 16 0x10b3b052b2a1b5815081ba51a251b5415031b198918551a4518354b8539854a1))).map Grid.toRows)
private def box12133_14_gram168_run32 : Option (Grid 12) := box12133_14_gram168_run32Rows.map Grid.ofRows
private theorem box12133_14_gram168_run32_eq : (box12133_14_gram168_run0.bind (run row12133Orientation.signs 16 0x10b3b052b2a1b5815081ba51a251b5415031b198918551a4518354b8539854a1)) = box12133_14_gram168_run32 := by decide +kernel

private theorem box12133_14_gram168_run : box12133_14_gram166_right.bind (run row12133Orientation.signs 48 0x10b3b052b2a1b5815081ba51a251b5415031b198918551a4518354b8539854a1b581538151a4b384938454b8b581ba8551a45183814343b154b85398b580b198b04343b1a84180314031b3849384814343b1b198b384b18481434381b4989184) = box12133_14_gram168_run32 :=
  run_from_eq row12133Orientation.signs 32 16 0x10b3b052b2a1b5815081ba51a251b5415031b198918551a4518354b8539854a1b581538151a4b384938454b8b581ba8551a45183814343b154b85398b580b198b04343b1a84180314031b3849384814343b1b198b384b18481434381b4989184 box12133_14_gram168_run0_eq (box12133_14_gram168_run32_eq)

def box12133_14_gram168 : Tree 12 := .close 48 0x10b3b052b2a1b5815081ba51a251b5415031b198918551a4518354b8539854a1b581538151a4b384938454b8b581ba8551a45183814343b154b85398b580b198b04343b1a84180314031b3849384814343b1b198b384b18481434381b4989184
private theorem box12133_14_gram168_checked : box12133_14_gram168.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram166_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram168_run (by decide +kernel)

def box12133_14_gram166 : Tree 12 := .split 0 0x0 4 8 (52345657356925) box12133_14_gram167 box12133_14_gram168
private theorem box12133_14_gram166_checked : box12133_14_gram166.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram158_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram166_run box12133_14_gram166_left_eq box12133_14_gram166_right_eq box12133_14_gram167_checked box12133_14_gram168_checked

def box12133_14_gram158 : Tree 12 := .split 2 0x81434381 1 10 (51347244694184) box12133_14_gram159 box12133_14_gram166
theorem box12133_14_gram158_checked : box12133_14_gram158.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram157_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram158_run box12133_14_gram158_left_eq box12133_14_gram158_right_eq box12133_14_gram159_checked box12133_14_gram166_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
