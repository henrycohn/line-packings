module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1168_right.bind (run row17503Orientation.signs 8 0x54a1519891a451a495a354a193814381a94191a451a4a371a94153a891a8718387a184a140a1a341a041a031))).map Grid.toRows)
private def box17503_13_gram1206_run0 : Option (Grid 11) := box17503_13_gram1206_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1206_run0_eq : (box17503_13_gram1168_right.bind (run row17503Orientation.signs 8 0x54a1519891a451a495a354a193814381a94191a451a4a371a94153a891a8718387a184a140a1a341a041a031)) = box17503_13_gram1206_run0 := by decide +kernel

private def box17503_13_gram1206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1206_run0.bind (run row17503Orientation.signs 8 0x54a1519891a451a495a354a193814381a94191a451a4a371a94153a8))).map Grid.toRows)
private def box17503_13_gram1206_run8 : Option (Grid 11) := box17503_13_gram1206_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1206_run8_eq : (box17503_13_gram1206_run0.bind (run row17503Orientation.signs 8 0x54a1519891a451a495a354a193814381a94191a451a4a371a94153a8)) = box17503_13_gram1206_run8 := by decide +kernel

private def box17503_13_gram1206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1206_run8.bind (run row17503Orientation.signs 6 0x54a1519891a451a495a354a1))).map Grid.toRows)
private def box17503_13_gram1206_run16 : Option (Grid 11) := box17503_13_gram1206_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1206_run16_eq : (box17503_13_gram1206_run8.bind (run row17503Orientation.signs 6 0x54a1519891a451a495a354a1)) = box17503_13_gram1206_run16 := by decide +kernel

private theorem box17503_13_gram1206_run : box17503_13_gram1168_right.bind (run row17503Orientation.signs 22 0x54a1519891a451a495a354a193814381a94191a451a4a371a94153a891a8718387a184a140a1a341a041a031) = box17503_13_gram1206_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x54a1519891a451a495a354a193814381a94191a451a4a371a94153a891a8718387a184a140a1a341a041a031 box17503_13_gram1206_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x54a1519891a451a495a354a193814381a94191a451a4a371a94153a8 box17503_13_gram1206_run8_eq (box17503_13_gram1206_run16_eq))

private def box17503_13_gram1206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1206_run16 0 0 8 10 (-125969007956764) false).map Grid.toRows)
private def box17503_13_gram1206_left : Option (Grid 11) := box17503_13_gram1206_leftRows.map Grid.ofRows
private theorem box17503_13_gram1206_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1206_run16 0 0 8 10 (-125969007956764) false = box17503_13_gram1206_left := by decide +kernel

private def box17503_13_gram1206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1206_run16 0 0 8 10 (-125969007956764) true).map Grid.toRows)
private def box17503_13_gram1206_right : Option (Grid 11) := box17503_13_gram1206_rightRows.map Grid.ofRows
private theorem box17503_13_gram1206_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1206_run16 0 0 8 10 (-125969007956764) true = box17503_13_gram1206_right := by decide +kernel

private def box17503_13_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1206_left.bind (run row17503Orientation.signs 2 0xa19491a8))).map Grid.toRows)
private def box17503_13_gram1207_run0 : Option (Grid 11) := box17503_13_gram1207_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1207_run0_eq : (box17503_13_gram1206_left.bind (run row17503Orientation.signs 2 0xa19491a8)) = box17503_13_gram1207_run0 := by decide +kernel

private theorem box17503_13_gram1207_run : box17503_13_gram1206_left.bind (run row17503Orientation.signs 2 0xa19491a8) = box17503_13_gram1207_run0 :=
  box17503_13_gram1207_run0_eq

def box17503_13_gram1207 : Tree 11 := .close 2 0xa19491a8
private theorem box17503_13_gram1207_checked : box17503_13_gram1207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1206_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1207_run (by decide +kernel)

private def box17503_13_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1206_right.bind (run row17503Orientation.signs 8 0x91a45043a941903191a454a3a94153a891a886a7))).map Grid.toRows)
private def box17503_13_gram1208_run0 : Option (Grid 11) := box17503_13_gram1208_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1208_run0_eq : (box17503_13_gram1206_right.bind (run row17503Orientation.signs 8 0x91a45043a941903191a454a3a94153a891a886a7)) = box17503_13_gram1208_run0 := by decide +kernel

private def box17503_13_gram1208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1208_run0.bind (run row17503Orientation.signs 2 0x91a45043))).map Grid.toRows)
private def box17503_13_gram1208_run8 : Option (Grid 11) := box17503_13_gram1208_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1208_run8_eq : (box17503_13_gram1208_run0.bind (run row17503Orientation.signs 2 0x91a45043)) = box17503_13_gram1208_run8 := by decide +kernel

private theorem box17503_13_gram1208_run : box17503_13_gram1206_right.bind (run row17503Orientation.signs 10 0x91a45043a941903191a454a3a94153a891a886a7) = box17503_13_gram1208_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x91a45043a941903191a454a3a94153a891a886a7 box17503_13_gram1208_run0_eq (box17503_13_gram1208_run8_eq)

private def box17503_13_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1208_run8 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram1208_left : Option (Grid 11) := box17503_13_gram1208_leftRows.map Grid.ofRows
private theorem box17503_13_gram1208_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1208_run8 0 0 1 8 (128102879811978) false = box17503_13_gram1208_left := by decide +kernel

private def box17503_13_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1208_run8 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram1208_right : Option (Grid 11) := box17503_13_gram1208_rightRows.map Grid.ofRows
private theorem box17503_13_gram1208_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1208_run8 0 0 1 8 (128102879811978) true = box17503_13_gram1208_right := by decide +kernel

private def box17503_13_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1208_left.bind (run row17503Orientation.signs 8 0x42966480867142515198619492716480612095a354a36052978143814081849050a8718384a19381a08190818031))).map Grid.toRows)
private def box17503_13_gram1209_run0 : Option (Grid 11) := box17503_13_gram1209_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1209_run0_eq : (box17503_13_gram1208_left.bind (run row17503Orientation.signs 8 0x42966480867142515198619492716480612095a354a36052978143814081849050a8718384a19381a08190818031)) = box17503_13_gram1209_run0 := by decide +kernel

private def box17503_13_gram1209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1209_run0.bind (run row17503Orientation.signs 8 0x42966480867142515198619492716480612095a354a36052978143814081))).map Grid.toRows)
private def box17503_13_gram1209_run8 : Option (Grid 11) := box17503_13_gram1209_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1209_run8_eq : (box17503_13_gram1209_run0.bind (run row17503Orientation.signs 8 0x42966480867142515198619492716480612095a354a36052978143814081)) = box17503_13_gram1209_run8 := by decide +kernel

private def box17503_13_gram1209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1209_run8.bind (run row17503Orientation.signs 7 0x4296648086714251519861949271))).map Grid.toRows)
private def box17503_13_gram1209_run16 : Option (Grid 11) := box17503_13_gram1209_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1209_run16_eq : (box17503_13_gram1209_run8.bind (run row17503Orientation.signs 7 0x4296648086714251519861949271)) = box17503_13_gram1209_run16 := by decide +kernel

private theorem box17503_13_gram1209_run : box17503_13_gram1208_left.bind (run row17503Orientation.signs 23 0x42966480867142515198619492716480612095a354a36052978143814081849050a8718384a19381a08190818031) = box17503_13_gram1209_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x42966480867142515198619492716480612095a354a36052978143814081849050a8718384a19381a08190818031 box17503_13_gram1209_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x42966480867142515198619492716480612095a354a36052978143814081 box17503_13_gram1209_run8_eq (box17503_13_gram1209_run16_eq))

private def box17503_13_gram1209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1209_run16 0 0 1 10 (187858038704699) false).map Grid.toRows)
private def box17503_13_gram1209_left : Option (Grid 11) := box17503_13_gram1209_leftRows.map Grid.ofRows
private theorem box17503_13_gram1209_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1209_run16 0 0 1 10 (187858038704699) false = box17503_13_gram1209_left := by decide +kernel

private def box17503_13_gram1209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1209_run16 0 0 1 10 (187858038704699) true).map Grid.toRows)
private def box17503_13_gram1209_right : Option (Grid 11) := box17503_13_gram1209_rightRows.map Grid.ofRows
private theorem box17503_13_gram1209_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1209_run16 0 0 1 10 (187858038704699) true = box17503_13_gram1209_right := by decide +kernel

private def box17503_13_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1209_left.bind (run row17503Orientation.signs 8 0xa241213032a94296a28592a382a3a2539381a9416480324053a891a484a140a1a371a941a031))).map Grid.toRows)
private def box17503_13_gram1210_run0 : Option (Grid 11) := box17503_13_gram1210_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1210_run0_eq : (box17503_13_gram1209_left.bind (run row17503Orientation.signs 8 0xa241213032a94296a28592a382a3a2539381a9416480324053a891a484a140a1a371a941a031)) = box17503_13_gram1210_run0 := by decide +kernel

private def box17503_13_gram1210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1210_run0.bind (run row17503Orientation.signs 8 0xa241213032a94296a28592a382a3a2539381a9416480))).map Grid.toRows)
private def box17503_13_gram1210_run8 : Option (Grid 11) := box17503_13_gram1210_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1210_run8_eq : (box17503_13_gram1210_run0.bind (run row17503Orientation.signs 8 0xa241213032a94296a28592a382a3a2539381a9416480)) = box17503_13_gram1210_run8 := by decide +kernel

private def box17503_13_gram1210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1210_run8.bind (run row17503Orientation.signs 3 0xa241213032a9))).map Grid.toRows)
private def box17503_13_gram1210_run16 : Option (Grid 11) := box17503_13_gram1210_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1210_run16_eq : (box17503_13_gram1210_run8.bind (run row17503Orientation.signs 3 0xa241213032a9)) = box17503_13_gram1210_run16 := by decide +kernel

private theorem box17503_13_gram1210_run : box17503_13_gram1209_left.bind (run row17503Orientation.signs 19 0xa241213032a94296a28592a382a3a2539381a9416480324053a891a484a140a1a371a941a031) = box17503_13_gram1210_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa241213032a94296a28592a382a3a2539381a9416480324053a891a484a140a1a371a941a031 box17503_13_gram1210_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa241213032a94296a28592a382a3a2539381a9416480 box17503_13_gram1210_run8_eq (box17503_13_gram1210_run16_eq))

def box17503_13_gram1210 : Tree 11 := .close 19 0xa241213032a94296a28592a382a3a2539381a9416480324053a891a484a140a1a371a941a031
private theorem box17503_13_gram1210_checked : box17503_13_gram1210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1209_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1210_run (by decide +kernel)

private def box17503_13_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1209_right.bind (run row17503Orientation.signs 8 0x6052608165a850a886a7a687618787a1a681a081a031))).map Grid.toRows)
private def box17503_13_gram1211_run0 : Option (Grid 11) := box17503_13_gram1211_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1211_run0_eq : (box17503_13_gram1209_right.bind (run row17503Orientation.signs 8 0x6052608165a850a886a7a687618787a1a681a081a031)) = box17503_13_gram1211_run0 := by decide +kernel

private def box17503_13_gram1211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1211_run0.bind (run row17503Orientation.signs 3 0x6052608165a8))).map Grid.toRows)
private def box17503_13_gram1211_run8 : Option (Grid 11) := box17503_13_gram1211_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1211_run8_eq : (box17503_13_gram1211_run0.bind (run row17503Orientation.signs 3 0x6052608165a8)) = box17503_13_gram1211_run8 := by decide +kernel

private theorem box17503_13_gram1211_run : box17503_13_gram1209_right.bind (run row17503Orientation.signs 11 0x6052608165a850a886a7a687618787a1a681a081a031) = box17503_13_gram1211_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x6052608165a850a886a7a687618787a1a681a081a031 box17503_13_gram1211_run0_eq (box17503_13_gram1211_run8_eq)

def box17503_13_gram1211 : Tree 11 := .close 11 0x6052608165a850a886a7a687618787a1a681a081a031
private theorem box17503_13_gram1211_checked : box17503_13_gram1211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1209_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1211_run (by decide +kernel)

def box17503_13_gram1209 : Tree 11 := .split 23 0x42966480867142515198619492716480612095a354a36052978143814081849050a8718384a19381a08190818031 1 10 (187858038704699) box17503_13_gram1210 box17503_13_gram1211
private theorem box17503_13_gram1209_checked : box17503_13_gram1209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1208_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1209_run box17503_13_gram1209_left_eq box17503_13_gram1209_right_eq box17503_13_gram1210_checked box17503_13_gram1211_checked

private def box17503_13_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1208_right.bind (run row17503Orientation.signs 8 0x931091a4906260529381608192719761a9419031215091a850a86198519886a7618791a451a487a1a9819781a0818031))).map Grid.toRows)
private def box17503_13_gram1212_run0 : Option (Grid 11) := box17503_13_gram1212_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1212_run0_eq : (box17503_13_gram1208_right.bind (run row17503Orientation.signs 8 0x931091a4906260529381608192719761a9419031215091a850a86198519886a7618791a451a487a1a9819781a0818031)) = box17503_13_gram1212_run0 := by decide +kernel

private def box17503_13_gram1212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1212_run0.bind (run row17503Orientation.signs 8 0x931091a4906260529381608192719761a9419031215091a850a86198519886a7))).map Grid.toRows)
private def box17503_13_gram1212_run8 : Option (Grid 11) := box17503_13_gram1212_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1212_run8_eq : (box17503_13_gram1212_run0.bind (run row17503Orientation.signs 8 0x931091a4906260529381608192719761a9419031215091a850a86198519886a7)) = box17503_13_gram1212_run8 := by decide +kernel

private def box17503_13_gram1212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1212_run8.bind (run row17503Orientation.signs 8 0x931091a4906260529381608192719761))).map Grid.toRows)
private def box17503_13_gram1212_run16 : Option (Grid 11) := box17503_13_gram1212_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1212_run16_eq : (box17503_13_gram1212_run8.bind (run row17503Orientation.signs 8 0x931091a4906260529381608192719761)) = box17503_13_gram1212_run16 := by decide +kernel

private theorem box17503_13_gram1212_run : box17503_13_gram1208_right.bind (run row17503Orientation.signs 24 0x931091a4906260529381608192719761a9419031215091a850a86198519886a7618791a451a487a1a9819781a0818031) = box17503_13_gram1212_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x931091a4906260529381608192719761a9419031215091a850a86198519886a7618791a451a487a1a9819781a0818031 box17503_13_gram1212_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x931091a4906260529381608192719761a9419031215091a850a86198519886a7 box17503_13_gram1212_run8_eq (box17503_13_gram1212_run16_eq))

def box17503_13_gram1212 : Tree 11 := .close 24 0x931091a4906260529381608192719761a9419031215091a850a86198519886a7618791a451a487a1a9819781a0818031
private theorem box17503_13_gram1212_checked : box17503_13_gram1212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1208_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1212_run (by decide +kernel)

def box17503_13_gram1208 : Tree 11 := .split 10 0x91a45043a941903191a454a3a94153a891a886a7 1 8 (128102879811978) box17503_13_gram1209 box17503_13_gram1212
private theorem box17503_13_gram1208_checked : box17503_13_gram1208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1206_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1208_run box17503_13_gram1208_left_eq box17503_13_gram1208_right_eq box17503_13_gram1209_checked box17503_13_gram1212_checked

def box17503_13_gram1206 : Tree 11 := .split 22 0x54a1519891a451a495a354a193814381a94191a451a4a371a94153a891a8718387a184a140a1a341a041a031 8 10 (-125969007956764) box17503_13_gram1207 box17503_13_gram1208
theorem box17503_13_gram1206_checked : box17503_13_gram1206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1168_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1206_run box17503_13_gram1206_left_eq box17503_13_gram1206_right_eq box17503_13_gram1207_checked box17503_13_gram1208_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
