module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram1182_run : box17503_8_gram1181_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1181_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1181_left

private def box17503_8_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1181_left 0 0 8 10 (-21366643384857) false).map Grid.toRows)
private def box17503_8_gram1182_left : Option (Grid 11) := box17503_8_gram1182_leftRows.map Grid.ofRows
private theorem box17503_8_gram1182_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1181_left 0 0 8 10 (-21366643384857) false = box17503_8_gram1182_left := by decide +kernel

private def box17503_8_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1181_left 0 0 8 10 (-21366643384857) true).map Grid.toRows)
private def box17503_8_gram1182_right : Option (Grid 11) := box17503_8_gram1182_rightRows.map Grid.ofRows
private theorem box17503_8_gram1182_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1181_left 0 0 8 10 (-21366643384857) true = box17503_8_gram1182_right := by decide +kernel

private theorem box17503_8_gram1183_run : box17503_8_gram1182_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1182_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1182_left

private def box17503_8_gram1183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1182_left 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram1183_left : Option (Grid 11) := box17503_8_gram1183_leftRows.map Grid.ofRows
private theorem box17503_8_gram1183_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1182_left 0 0 1 8 (173611780115567) false = box17503_8_gram1183_left := by decide +kernel

private def box17503_8_gram1183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1182_left 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram1183_right : Option (Grid 11) := box17503_8_gram1183_rightRows.map Grid.ofRows
private theorem box17503_8_gram1183_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1182_left 0 0 1 8 (173611780115567) true = box17503_8_gram1183_right := by decide +kernel

private def box17503_8_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1183_left.bind (run row17503Orientation.signs 8 0x903193819183a0819184a08384a1a3818031))).map Grid.toRows)
private def box17503_8_gram1184_run0 : Option (Grid 11) := box17503_8_gram1184_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1184_run0_eq : (box17503_8_gram1183_left.bind (run row17503Orientation.signs 8 0x903193819183a0819184a08384a1a3818031)) = box17503_8_gram1184_run0 := by decide +kernel

private def box17503_8_gram1184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1184_run0.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_8_gram1184_run8 : Option (Grid 11) := box17503_8_gram1184_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1184_run8_eq : (box17503_8_gram1184_run0.bind (run row17503Orientation.signs 1 0x9031)) = box17503_8_gram1184_run8 := by decide +kernel

private theorem box17503_8_gram1184_run : box17503_8_gram1183_left.bind (run row17503Orientation.signs 9 0x903193819183a0819184a08384a1a3818031) = box17503_8_gram1184_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x903193819183a0819184a08384a1a3818031 box17503_8_gram1184_run0_eq (box17503_8_gram1184_run8_eq)

private def box17503_8_gram1184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1184_run8 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram1184_left : Option (Grid 11) := box17503_8_gram1184_leftRows.map Grid.ofRows
private theorem box17503_8_gram1184_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1184_run8 0 0 1 10 (109726581454583) false = box17503_8_gram1184_left := by decide +kernel

private def box17503_8_gram1184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1184_run8 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram1184_right : Option (Grid 11) := box17503_8_gram1184_rightRows.map Grid.ofRows
private theorem box17503_8_gram1184_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1184_run8 0 0 1 10 (109726581454583) true = box17503_8_gram1184_right := by decide +kernel

private def box17503_8_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1184_left.bind (run row17503Orientation.signs 8 0x421021a940989276a28572858094905275a192a1a25184a082a042a021a0958050a8518792769084a97475a174a140a197817481a251725175a871a851a8a08791835183708387a1938153a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_8_gram1185_run0 : Option (Grid 11) := box17503_8_gram1185_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1185_run0_eq : (box17503_8_gram1184_left.bind (run row17503Orientation.signs 8 0x421021a940989276a28572858094905275a192a1a25184a082a042a021a0958050a8518792769084a97475a174a140a197817481a251725175a871a851a8a08791835183708387a1938153a8918487a384a1a381a081)) = box17503_8_gram1185_run0 := by decide +kernel

private def box17503_8_gram1185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1185_run0.bind (run row17503Orientation.signs 8 0x421021a940989276a28572858094905275a192a1a25184a082a042a021a0958050a8518792769084a97475a174a140a197817481a251725175a871a851a8a087918351837083))).map Grid.toRows)
private def box17503_8_gram1185_run8 : Option (Grid 11) := box17503_8_gram1185_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1185_run8_eq : (box17503_8_gram1185_run0.bind (run row17503Orientation.signs 8 0x421021a940989276a28572858094905275a192a1a25184a082a042a021a0958050a8518792769084a97475a174a140a197817481a251725175a871a851a8a087918351837083)) = box17503_8_gram1185_run8 := by decide +kernel

private def box17503_8_gram1185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1185_run8.bind (run row17503Orientation.signs 8 0x421021a940989276a28572858094905275a192a1a25184a082a042a021a0958050a8518792769084a97475a174a140a197817481a251))).map Grid.toRows)
private def box17503_8_gram1185_run16 : Option (Grid 11) := box17503_8_gram1185_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1185_run16_eq : (box17503_8_gram1185_run8.bind (run row17503Orientation.signs 8 0x421021a940989276a28572858094905275a192a1a25184a082a042a021a0958050a8518792769084a97475a174a140a197817481a251)) = box17503_8_gram1185_run16 := by decide +kernel

private def box17503_8_gram1185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1185_run16.bind (run row17503Orientation.signs 8 0x421021a940989276a28572858094905275a192a1a25184a082a042a021a0958050a851879276))).map Grid.toRows)
private def box17503_8_gram1185_run24 : Option (Grid 11) := box17503_8_gram1185_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1185_run24_eq : (box17503_8_gram1185_run16.bind (run row17503Orientation.signs 8 0x421021a940989276a28572858094905275a192a1a25184a082a042a021a0958050a851879276)) = box17503_8_gram1185_run24 := by decide +kernel

private def box17503_8_gram1185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1185_run24.bind (run row17503Orientation.signs 8 0x421021a940989276a28572858094905275a192a1a251))).map Grid.toRows)
private def box17503_8_gram1185_run32 : Option (Grid 11) := box17503_8_gram1185_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1185_run32_eq : (box17503_8_gram1185_run24.bind (run row17503Orientation.signs 8 0x421021a940989276a28572858094905275a192a1a251)) = box17503_8_gram1185_run32 := by decide +kernel

private def box17503_8_gram1185_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1185_run32.bind (run row17503Orientation.signs 3 0x421021a94098))).map Grid.toRows)
private def box17503_8_gram1185_run40 : Option (Grid 11) := box17503_8_gram1185_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1185_run40_eq : (box17503_8_gram1185_run32.bind (run row17503Orientation.signs 3 0x421021a94098)) = box17503_8_gram1185_run40 := by decide +kernel

private theorem box17503_8_gram1185_run : box17503_8_gram1184_left.bind (run row17503Orientation.signs 43 0x421021a940989276a28572858094905275a192a1a25184a082a042a021a0958050a8518792769084a97475a174a140a197817481a251725175a871a851a8a08791835183708387a1938153a8918487a384a1a381a081) = box17503_8_gram1185_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x421021a940989276a28572858094905275a192a1a25184a082a042a021a0958050a8518792769084a97475a174a140a197817481a251725175a871a851a8a08791835183708387a1938153a8918487a384a1a381a081 box17503_8_gram1185_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x421021a940989276a28572858094905275a192a1a25184a082a042a021a0958050a8518792769084a97475a174a140a197817481a251725175a871a851a8a087918351837083 box17503_8_gram1185_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x421021a940989276a28572858094905275a192a1a25184a082a042a021a0958050a8518792769084a97475a174a140a197817481a251 box17503_8_gram1185_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x421021a940989276a28572858094905275a192a1a25184a082a042a021a0958050a851879276 box17503_8_gram1185_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x421021a940989276a28572858094905275a192a1a251 box17503_8_gram1185_run32_eq (box17503_8_gram1185_run40_eq)))))

def box17503_8_gram1185 : Tree 11 := .close 43 0x421021a940989276a28572858094905275a192a1a25184a082a042a021a0958050a8518792769084a97475a174a140a197817481a251725175a871a851a8a08791835183708387a1938153a8918487a384a1a381a081
private theorem box17503_8_gram1185_checked : box17503_8_gram1185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1184_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1185_run (by decide +kernel)

private def box17503_8_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1184_right.bind (run row17503Orientation.signs 8 0x7296728597a4976292a1a92182a021a09276a285728582a0a28582a0a28582a0a285a97474a1978182a075a871a8a0879183708387a19381745187a5918375a154a1a25151a851a4918484a1))).map Grid.toRows)
private def box17503_8_gram1186_run0 : Option (Grid 11) := box17503_8_gram1186_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1186_run0_eq : (box17503_8_gram1184_right.bind (run row17503Orientation.signs 8 0x7296728597a4976292a1a92182a021a09276a285728582a0a28582a0a28582a0a285a97474a1978182a075a871a8a0879183708387a19381745187a5918375a154a1a25151a851a4918484a1)) = box17503_8_gram1186_run0 := by decide +kernel

private def box17503_8_gram1186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1186_run0.bind (run row17503Orientation.signs 8 0x7296728597a4976292a1a92182a021a09276a285728582a0a28582a0a28582a0a285a97474a1978182a075a871a8a0879183708387a19381745187a5))).map Grid.toRows)
private def box17503_8_gram1186_run8 : Option (Grid 11) := box17503_8_gram1186_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1186_run8_eq : (box17503_8_gram1186_run0.bind (run row17503Orientation.signs 8 0x7296728597a4976292a1a92182a021a09276a285728582a0a28582a0a28582a0a285a97474a1978182a075a871a8a0879183708387a19381745187a5)) = box17503_8_gram1186_run8 := by decide +kernel

private def box17503_8_gram1186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1186_run8.bind (run row17503Orientation.signs 8 0x7296728597a4976292a1a92182a021a09276a285728582a0a28582a0a28582a0a285a97474a1978182a075a8))).map Grid.toRows)
private def box17503_8_gram1186_run16 : Option (Grid 11) := box17503_8_gram1186_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1186_run16_eq : (box17503_8_gram1186_run8.bind (run row17503Orientation.signs 8 0x7296728597a4976292a1a92182a021a09276a285728582a0a28582a0a28582a0a285a97474a1978182a075a8)) = box17503_8_gram1186_run16 := by decide +kernel

private def box17503_8_gram1186_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1186_run16.bind (run row17503Orientation.signs 8 0x7296728597a4976292a1a92182a021a09276a285728582a0a28582a0))).map Grid.toRows)
private def box17503_8_gram1186_run24 : Option (Grid 11) := box17503_8_gram1186_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1186_run24_eq : (box17503_8_gram1186_run16.bind (run row17503Orientation.signs 8 0x7296728597a4976292a1a92182a021a09276a285728582a0a28582a0)) = box17503_8_gram1186_run24 := by decide +kernel

private def box17503_8_gram1186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1186_run24.bind (run row17503Orientation.signs 6 0x7296728597a4976292a1a921))).map Grid.toRows)
private def box17503_8_gram1186_run32 : Option (Grid 11) := box17503_8_gram1186_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1186_run32_eq : (box17503_8_gram1186_run24.bind (run row17503Orientation.signs 6 0x7296728597a4976292a1a921)) = box17503_8_gram1186_run32 := by decide +kernel

private theorem box17503_8_gram1186_run : box17503_8_gram1184_right.bind (run row17503Orientation.signs 38 0x7296728597a4976292a1a92182a021a09276a285728582a0a28582a0a28582a0a285a97474a1978182a075a871a8a0879183708387a19381745187a5918375a154a1a25151a851a4918484a1) = box17503_8_gram1186_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x7296728597a4976292a1a92182a021a09276a285728582a0a28582a0a28582a0a285a97474a1978182a075a871a8a0879183708387a19381745187a5918375a154a1a25151a851a4918484a1 box17503_8_gram1186_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x7296728597a4976292a1a92182a021a09276a285728582a0a28582a0a28582a0a285a97474a1978182a075a871a8a0879183708387a19381745187a5 box17503_8_gram1186_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x7296728597a4976292a1a92182a021a09276a285728582a0a28582a0a28582a0a285a97474a1978182a075a8 box17503_8_gram1186_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x7296728597a4976292a1a92182a021a09276a285728582a0a28582a0 box17503_8_gram1186_run24_eq (box17503_8_gram1186_run32_eq))))

def box17503_8_gram1186 : Tree 11 := .close 38 0x7296728597a4976292a1a92182a021a09276a285728582a0a28582a0a28582a0a285a97474a1978182a075a871a8a0879183708387a19381745187a5918375a154a1a25151a851a4918484a1
private theorem box17503_8_gram1186_checked : box17503_8_gram1186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1184_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1186_run (by decide +kernel)

def box17503_8_gram1184 : Tree 11 := .split 9 0x903193819183a0819184a08384a1a3818031 1 10 (109726581454583) box17503_8_gram1185 box17503_8_gram1186
private theorem box17503_8_gram1184_checked : box17503_8_gram1184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1183_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1184_run box17503_8_gram1184_left_eq box17503_8_gram1184_right_eq box17503_8_gram1185_checked box17503_8_gram1186_checked

private def box17503_8_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1183_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_8_gram1187_run0 : Option (Grid 11) := box17503_8_gram1187_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1187_run0_eq : (box17503_8_gram1183_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_8_gram1187_run0 := by decide +kernel

private theorem box17503_8_gram1187_run : box17503_8_gram1183_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_8_gram1187_run0 :=
  box17503_8_gram1187_run0_eq

private def box17503_8_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1187_run0 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram1187_left : Option (Grid 11) := box17503_8_gram1187_leftRows.map Grid.ofRows
private theorem box17503_8_gram1187_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1187_run0 0 0 1 10 (109726581454583) false = box17503_8_gram1187_left := by decide +kernel

private def box17503_8_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1187_run0 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram1187_right : Option (Grid 11) := box17503_8_gram1187_rightRows.map Grid.ofRows
private theorem box17503_8_gram1187_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1187_run0 0 0 1 10 (109726581454583) true = box17503_8_gram1187_right := by decide +kernel

private def box17503_8_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1187_left.bind (run row17503Orientation.signs 8 0x9031a0879183708387a1938187a5918375a1938151a89184918384a1))).map Grid.toRows)
private def box17503_8_gram1188_run0 : Option (Grid 11) := box17503_8_gram1188_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1188_run0_eq : (box17503_8_gram1187_left.bind (run row17503Orientation.signs 8 0x9031a0879183708387a1938187a5918375a1938151a89184918384a1)) = box17503_8_gram1188_run0 := by decide +kernel

private def box17503_8_gram1188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1188_run0.bind (run row17503Orientation.signs 6 0x9031a0879183708387a19381))).map Grid.toRows)
private def box17503_8_gram1188_run8 : Option (Grid 11) := box17503_8_gram1188_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1188_run8_eq : (box17503_8_gram1188_run0.bind (run row17503Orientation.signs 6 0x9031a0879183708387a19381)) = box17503_8_gram1188_run8 := by decide +kernel

private theorem box17503_8_gram1188_run : box17503_8_gram1187_left.bind (run row17503Orientation.signs 14 0x9031a0879183708387a1938187a5918375a1938151a89184918384a1) = box17503_8_gram1188_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9031a0879183708387a1938187a5918375a1938151a89184918384a1 box17503_8_gram1188_run0_eq (box17503_8_gram1188_run8_eq)

private def box17503_8_gram1188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1188_run8 0 0 8 10 (-33989491680532) false).map Grid.toRows)
private def box17503_8_gram1188_left : Option (Grid 11) := box17503_8_gram1188_leftRows.map Grid.ofRows
private theorem box17503_8_gram1188_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1188_run8 0 0 8 10 (-33989491680532) false = box17503_8_gram1188_left := by decide +kernel

private def box17503_8_gram1188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1188_run8 0 0 8 10 (-33989491680532) true).map Grid.toRows)
private def box17503_8_gram1188_right : Option (Grid 11) := box17503_8_gram1188_rightRows.map Grid.ofRows
private theorem box17503_8_gram1188_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1188_run8 0 0 8 10 (-33989491680532) true = box17503_8_gram1188_right := by decide +kernel

private def box17503_8_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1188_left.bind (run row17503Orientation.signs 4 0x75a151a891839381))).map Grid.toRows)
private def box17503_8_gram1189_run0 : Option (Grid 11) := box17503_8_gram1189_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1189_run0_eq : (box17503_8_gram1188_left.bind (run row17503Orientation.signs 4 0x75a151a891839381)) = box17503_8_gram1189_run0 := by decide +kernel

private theorem box17503_8_gram1189_run : box17503_8_gram1188_left.bind (run row17503Orientation.signs 4 0x75a151a891839381) = box17503_8_gram1189_run0 :=
  box17503_8_gram1189_run0_eq

private def box17503_8_gram1189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1189_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1189_left : Option (Grid 11) := box17503_8_gram1189_leftRows.map Grid.ofRows
private theorem box17503_8_gram1189_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1189_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1189_left := by decide +kernel

private def box17503_8_gram1189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1189_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1189_right : Option (Grid 11) := box17503_8_gram1189_rightRows.map Grid.ofRows
private theorem box17503_8_gram1189_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1189_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1189_right := by decide +kernel

private def box17503_8_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1189_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031))).map Grid.toRows)
private def box17503_8_gram1190_run0 : Option (Grid 11) := box17503_8_gram1190_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1190_run0_eq : (box17503_8_gram1189_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031)) = box17503_8_gram1190_run0 := by decide +kernel

private def box17503_8_gram1190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1190_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a2517251a941215075a871a851a850a8))).map Grid.toRows)
private def box17503_8_gram1190_run8 : Option (Grid 11) := box17503_8_gram1190_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1190_run8_eq : (box17503_8_gram1190_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a19781a2517251a941215075a871a851a850a8)) = box17503_8_gram1190_run8 := by decide +kernel

private def box17503_8_gram1190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1190_run8.bind (run row17503Orientation.signs 7 0x21a7219772969276976292a19781))).map Grid.toRows)
private def box17503_8_gram1190_run16 : Option (Grid 11) := box17503_8_gram1190_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1190_run16_eq : (box17503_8_gram1190_run8.bind (run row17503Orientation.signs 7 0x21a7219772969276976292a19781)) = box17503_8_gram1190_run16 := by decide +kernel

private theorem box17503_8_gram1190_run : box17503_8_gram1189_left.bind (run row17503Orientation.signs 23 0x21a7219772969276976292a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031) = box17503_8_gram1190_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276976292a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031 box17503_8_gram1190_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276976292a19781a2517251a941215075a871a851a850a8 box17503_8_gram1190_run8_eq (box17503_8_gram1190_run16_eq))

def box17503_8_gram1190 : Tree 11 := .close 23 0x21a7219772969276976292a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031
private theorem box17503_8_gram1190_checked : box17503_8_gram1190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1189_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1190_run (by decide +kernel)

private def box17503_8_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1189_right.bind (run row17503Orientation.signs 8 0x8094905292a140a1a251a94150a8a08792769183954397a154a19781938143817251a941215053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1191_run0 : Option (Grid 11) := box17503_8_gram1191_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1191_run0_eq : (box17503_8_gram1189_right.bind (run row17503Orientation.signs 8 0x8094905292a140a1a251a94150a8a08792769183954397a154a19781938143817251a941215053a851a850a89184918384a1a3819381a0818031)) = box17503_8_gram1191_run0 := by decide +kernel

private def box17503_8_gram1191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1191_run0.bind (run row17503Orientation.signs 8 0x8094905292a140a1a251a94150a8a08792769183954397a154a19781938143817251a941215053a851a8))).map Grid.toRows)
private def box17503_8_gram1191_run8 : Option (Grid 11) := box17503_8_gram1191_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1191_run8_eq : (box17503_8_gram1191_run0.bind (run row17503Orientation.signs 8 0x8094905292a140a1a251a94150a8a08792769183954397a154a19781938143817251a941215053a851a8)) = box17503_8_gram1191_run8 := by decide +kernel

private def box17503_8_gram1191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1191_run8.bind (run row17503Orientation.signs 8 0x8094905292a140a1a251a94150a8a08792769183954397a154a1))).map Grid.toRows)
private def box17503_8_gram1191_run16 : Option (Grid 11) := box17503_8_gram1191_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1191_run16_eq : (box17503_8_gram1191_run8.bind (run row17503Orientation.signs 8 0x8094905292a140a1a251a94150a8a08792769183954397a154a1)) = box17503_8_gram1191_run16 := by decide +kernel

private def box17503_8_gram1191_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1191_run16.bind (run row17503Orientation.signs 5 0x8094905292a140a1a251))).map Grid.toRows)
private def box17503_8_gram1191_run24 : Option (Grid 11) := box17503_8_gram1191_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1191_run24_eq : (box17503_8_gram1191_run16.bind (run row17503Orientation.signs 5 0x8094905292a140a1a251)) = box17503_8_gram1191_run24 := by decide +kernel

private theorem box17503_8_gram1191_run : box17503_8_gram1189_right.bind (run row17503Orientation.signs 29 0x8094905292a140a1a251a94150a8a08792769183954397a154a19781938143817251a941215053a851a850a89184918384a1a3819381a0818031) = box17503_8_gram1191_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8094905292a140a1a251a94150a8a08792769183954397a154a19781938143817251a941215053a851a850a89184918384a1a3819381a0818031 box17503_8_gram1191_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8094905292a140a1a251a94150a8a08792769183954397a154a19781938143817251a941215053a851a8 box17503_8_gram1191_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a140a1a251a94150a8a08792769183954397a154a1 box17503_8_gram1191_run16_eq (box17503_8_gram1191_run24_eq)))

def box17503_8_gram1191 : Tree 11 := .close 29 0x8094905292a140a1a251a94150a8a08792769183954397a154a19781938143817251a941215053a851a850a89184918384a1a3819381a0818031
private theorem box17503_8_gram1191_checked : box17503_8_gram1191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1189_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1191_run (by decide +kernel)

def box17503_8_gram1189 : Tree 11 := .split 4 0x75a151a891839381 1 8 (185849149819938) box17503_8_gram1190 box17503_8_gram1191
private theorem box17503_8_gram1189_checked : box17503_8_gram1189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1188_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1189_run box17503_8_gram1189_left_eq box17503_8_gram1189_right_eq box17503_8_gram1190_checked box17503_8_gram1191_checked

private def box17503_8_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1188_right.bind (run row17503Orientation.signs 8 0x918393817251918375a19381a25171a851a8a0879184708387a184a1))).map Grid.toRows)
private def box17503_8_gram1192_run0 : Option (Grid 11) := box17503_8_gram1192_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1192_run0_eq : (box17503_8_gram1188_right.bind (run row17503Orientation.signs 8 0x918393817251918375a19381a25171a851a8a0879184708387a184a1)) = box17503_8_gram1192_run0 := by decide +kernel

private def box17503_8_gram1192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1192_run0.bind (run row17503Orientation.signs 6 0x918393817251918375a19381))).map Grid.toRows)
private def box17503_8_gram1192_run8 : Option (Grid 11) := box17503_8_gram1192_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1192_run8_eq : (box17503_8_gram1192_run0.bind (run row17503Orientation.signs 6 0x918393817251918375a19381)) = box17503_8_gram1192_run8 := by decide +kernel

private theorem box17503_8_gram1192_run : box17503_8_gram1188_right.bind (run row17503Orientation.signs 14 0x918393817251918375a19381a25171a851a8a0879184708387a184a1) = box17503_8_gram1192_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x918393817251918375a19381a25171a851a8a0879184708387a184a1 box17503_8_gram1192_run0_eq (box17503_8_gram1192_run8_eq)

private def box17503_8_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1192_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1192_left : Option (Grid 11) := box17503_8_gram1192_leftRows.map Grid.ofRows
private theorem box17503_8_gram1192_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1192_run8 0 0 1 8 (185849149819938) false = box17503_8_gram1192_left := by decide +kernel

private def box17503_8_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1192_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1192_right : Option (Grid 11) := box17503_8_gram1192_rightRows.map Grid.ofRows
private theorem box17503_8_gram1192_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1192_run8 0 0 1 8 (185849149819938) true = box17503_8_gram1192_right := by decide +kernel

private def box17503_8_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1192_left.bind (run row17503Orientation.signs 8 0x8094905292a140a1a291a251a94184a09580215050a85187a087927691849084918387a184a140a197819381a0818031))).map Grid.toRows)
private def box17503_8_gram1193_run0 : Option (Grid 11) := box17503_8_gram1193_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1193_run0_eq : (box17503_8_gram1192_left.bind (run row17503Orientation.signs 8 0x8094905292a140a1a291a251a94184a09580215050a85187a087927691849084918387a184a140a197819381a0818031)) = box17503_8_gram1193_run0 := by decide +kernel

private def box17503_8_gram1193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1193_run0.bind (run row17503Orientation.signs 8 0x8094905292a140a1a291a251a94184a09580215050a85187a087927691849084))).map Grid.toRows)
private def box17503_8_gram1193_run8 : Option (Grid 11) := box17503_8_gram1193_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1193_run8_eq : (box17503_8_gram1193_run0.bind (run row17503Orientation.signs 8 0x8094905292a140a1a291a251a94184a09580215050a85187a087927691849084)) = box17503_8_gram1193_run8 := by decide +kernel

private def box17503_8_gram1193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1193_run8.bind (run row17503Orientation.signs 8 0x8094905292a140a1a291a251a94184a0))).map Grid.toRows)
private def box17503_8_gram1193_run16 : Option (Grid 11) := box17503_8_gram1193_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1193_run16_eq : (box17503_8_gram1193_run8.bind (run row17503Orientation.signs 8 0x8094905292a140a1a291a251a94184a0)) = box17503_8_gram1193_run16 := by decide +kernel

private theorem box17503_8_gram1193_run : box17503_8_gram1192_left.bind (run row17503Orientation.signs 24 0x8094905292a140a1a291a251a94184a09580215050a85187a087927691849084918387a184a140a197819381a0818031) = box17503_8_gram1193_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8094905292a140a1a291a251a94184a09580215050a85187a087927691849084918387a184a140a197819381a0818031 box17503_8_gram1193_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905292a140a1a291a251a94184a09580215050a85187a087927691849084 box17503_8_gram1193_run8_eq (box17503_8_gram1193_run16_eq))

def box17503_8_gram1193 : Tree 11 := .close 24 0x8094905292a140a1a291a251a94184a09580215050a85187a087927691849084918387a184a140a197819381a0818031
private theorem box17503_8_gram1193_checked : box17503_8_gram1193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1192_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1193_run (by decide +kernel)

private def box17503_8_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1192_right.bind (run row17503Orientation.signs 8 0x8051502121305120321021a9a298927692a19781a2517251a94182a0215071a851a850a89184918384a19381a0818031))).map Grid.toRows)
private def box17503_8_gram1194_run0 : Option (Grid 11) := box17503_8_gram1194_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1194_run0_eq : (box17503_8_gram1192_right.bind (run row17503Orientation.signs 8 0x8051502121305120321021a9a298927692a19781a2517251a94182a0215071a851a850a89184918384a19381a0818031)) = box17503_8_gram1194_run0 := by decide +kernel

private def box17503_8_gram1194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1194_run0.bind (run row17503Orientation.signs 8 0x8051502121305120321021a9a298927692a19781a2517251a94182a0215071a8))).map Grid.toRows)
private def box17503_8_gram1194_run8 : Option (Grid 11) := box17503_8_gram1194_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1194_run8_eq : (box17503_8_gram1194_run0.bind (run row17503Orientation.signs 8 0x8051502121305120321021a9a298927692a19781a2517251a94182a0215071a8)) = box17503_8_gram1194_run8 := by decide +kernel

private def box17503_8_gram1194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1194_run8.bind (run row17503Orientation.signs 8 0x8051502121305120321021a9a2989276))).map Grid.toRows)
private def box17503_8_gram1194_run16 : Option (Grid 11) := box17503_8_gram1194_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1194_run16_eq : (box17503_8_gram1194_run8.bind (run row17503Orientation.signs 8 0x8051502121305120321021a9a2989276)) = box17503_8_gram1194_run16 := by decide +kernel

private theorem box17503_8_gram1194_run : box17503_8_gram1192_right.bind (run row17503Orientation.signs 24 0x8051502121305120321021a9a298927692a19781a2517251a94182a0215071a851a850a89184918384a19381a0818031) = box17503_8_gram1194_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8051502121305120321021a9a298927692a19781a2517251a94182a0215071a851a850a89184918384a19381a0818031 box17503_8_gram1194_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8051502121305120321021a9a298927692a19781a2517251a94182a0215071a8 box17503_8_gram1194_run8_eq (box17503_8_gram1194_run16_eq))

def box17503_8_gram1194 : Tree 11 := .close 24 0x8051502121305120321021a9a298927692a19781a2517251a94182a0215071a851a850a89184918384a19381a0818031
private theorem box17503_8_gram1194_checked : box17503_8_gram1194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1192_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1194_run (by decide +kernel)

def box17503_8_gram1192 : Tree 11 := .split 14 0x918393817251918375a19381a25171a851a8a0879184708387a184a1 1 8 (185849149819938) box17503_8_gram1193 box17503_8_gram1194
private theorem box17503_8_gram1192_checked : box17503_8_gram1192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1188_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1192_run box17503_8_gram1192_left_eq box17503_8_gram1192_right_eq box17503_8_gram1193_checked box17503_8_gram1194_checked

def box17503_8_gram1188 : Tree 11 := .split 14 0x9031a0879183708387a1938187a5918375a1938151a89184918384a1 8 10 (-33989491680532) box17503_8_gram1189 box17503_8_gram1192
private theorem box17503_8_gram1188_checked : box17503_8_gram1188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1187_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1188_run box17503_8_gram1188_left_eq box17503_8_gram1188_right_eq box17503_8_gram1189_checked box17503_8_gram1192_checked

private def box17503_8_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1187_right.bind (run row17503Orientation.signs 6 0x918387a575a151a891a451a4))).map Grid.toRows)
private def box17503_8_gram1195_run0 : Option (Grid 11) := box17503_8_gram1195_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1195_run0_eq : (box17503_8_gram1187_right.bind (run row17503Orientation.signs 6 0x918387a575a151a891a451a4)) = box17503_8_gram1195_run0 := by decide +kernel

private theorem box17503_8_gram1195_run : box17503_8_gram1187_right.bind (run row17503Orientation.signs 6 0x918387a575a151a891a451a4) = box17503_8_gram1195_run0 :=
  box17503_8_gram1195_run0_eq

private def box17503_8_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1195_run0 0 0 8 10 (-33989491680532) false).map Grid.toRows)
private def box17503_8_gram1195_left : Option (Grid 11) := box17503_8_gram1195_leftRows.map Grid.ofRows
private theorem box17503_8_gram1195_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1195_run0 0 0 8 10 (-33989491680532) false = box17503_8_gram1195_left := by decide +kernel

private def box17503_8_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1195_run0 0 0 8 10 (-33989491680532) true).map Grid.toRows)
private def box17503_8_gram1195_right : Option (Grid 11) := box17503_8_gram1195_rightRows.map Grid.ofRows
private theorem box17503_8_gram1195_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1195_run0 0 0 8 10 (-33989491680532) true = box17503_8_gram1195_right := by decide +kernel

private def box17503_8_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1195_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_8_gram1196_run0 : Option (Grid 11) := box17503_8_gram1196_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1196_run0_eq : (box17503_8_gram1195_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_8_gram1196_run0 := by decide +kernel

private theorem box17503_8_gram1196_run : box17503_8_gram1195_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_8_gram1196_run0 :=
  box17503_8_gram1196_run0_eq

private def box17503_8_gram1196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1196_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1196_left : Option (Grid 11) := box17503_8_gram1196_leftRows.map Grid.ofRows
private theorem box17503_8_gram1196_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1196_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1196_left := by decide +kernel

private def box17503_8_gram1196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1196_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1196_right : Option (Grid 11) := box17503_8_gram1196_rightRows.map Grid.ofRows
private theorem box17503_8_gram1196_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1196_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1196_right := by decide +kernel

private def box17503_8_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1196_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728595439762725182a021a097a893a872969276a2859285954397a17251a94182a0215050a8a087918375a154a1978193814381a25153a851a891849183708387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1197_run0 : Option (Grid 11) := box17503_8_gram1197_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1197_run0_eq : (box17503_8_gram1196_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728595439762725182a021a097a893a872969276a2859285954397a17251a94182a0215050a8a087918375a154a1978193814381a25153a851a891849183708387a184a1a3819381a0818031)) = box17503_8_gram1197_run0 := by decide +kernel

private def box17503_8_gram1197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1197_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728595439762725182a021a097a893a872969276a2859285954397a17251a94182a0215050a8a087918375a154a1978193814381a25153a851a89184))).map Grid.toRows)
private def box17503_8_gram1197_run8 : Option (Grid 11) := box17503_8_gram1197_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1197_run8_eq : (box17503_8_gram1197_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728595439762725182a021a097a893a872969276a2859285954397a17251a94182a0215050a8a087918375a154a1978193814381a25153a851a89184)) = box17503_8_gram1197_run8 := by decide +kernel

private def box17503_8_gram1197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1197_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728595439762725182a021a097a893a872969276a2859285954397a17251a94182a0215050a8a087918375a1))).map Grid.toRows)
private def box17503_8_gram1197_run16 : Option (Grid 11) := box17503_8_gram1197_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1197_run16_eq : (box17503_8_gram1197_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728595439762725182a021a097a893a872969276a2859285954397a17251a94182a0215050a8a087918375a1)) = box17503_8_gram1197_run16 := by decide +kernel

private def box17503_8_gram1197_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1197_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728595439762725182a021a097a893a872969276a2859285954397a1))).map Grid.toRows)
private def box17503_8_gram1197_run24 : Option (Grid 11) := box17503_8_gram1197_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1197_run24_eq : (box17503_8_gram1197_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728595439762725182a021a097a893a872969276a2859285954397a1)) = box17503_8_gram1197_run24 := by decide +kernel

private def box17503_8_gram1197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1197_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728595439762725182a021a0))).map Grid.toRows)
private def box17503_8_gram1197_run32 : Option (Grid 11) := box17503_8_gram1197_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1197_run32_eq : (box17503_8_gram1197_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728595439762725182a021a0)) = box17503_8_gram1197_run32 := by decide +kernel

private def box17503_8_gram1197_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1197_run32.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_8_gram1197_run40 : Option (Grid 11) := box17503_8_gram1197_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1197_run40_eq : (box17503_8_gram1197_run32.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_8_gram1197_run40 := by decide +kernel

private theorem box17503_8_gram1197_run : box17503_8_gram1196_left.bind (run row17503Orientation.signs 44 0x21a7219772969276a2859285728595439762725182a021a097a893a872969276a2859285954397a17251a94182a0215050a8a087918375a154a1978193814381a25153a851a891849183708387a184a1a3819381a0818031) = box17503_8_gram1197_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x21a7219772969276a2859285728595439762725182a021a097a893a872969276a2859285954397a17251a94182a0215050a8a087918375a154a1978193814381a25153a851a891849183708387a184a1a3819381a0818031 box17503_8_gram1197_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x21a7219772969276a2859285728595439762725182a021a097a893a872969276a2859285954397a17251a94182a0215050a8a087918375a154a1978193814381a25153a851a89184 box17503_8_gram1197_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276a2859285728595439762725182a021a097a893a872969276a2859285954397a17251a94182a0215050a8a087918375a1 box17503_8_gram1197_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276a2859285728595439762725182a021a097a893a872969276a2859285954397a1 box17503_8_gram1197_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276a2859285728595439762725182a021a0 box17503_8_gram1197_run32_eq (box17503_8_gram1197_run40_eq)))))

def box17503_8_gram1197 : Tree 11 := .close 44 0x21a7219772969276a2859285728595439762725182a021a097a893a872969276a2859285954397a17251a94182a0215050a8a087918375a154a1978193814381a25153a851a891849183708387a184a1a3819381a0818031
private theorem box17503_8_gram1197_checked : box17503_8_gram1197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1196_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1197_run (by decide +kernel)

private def box17503_8_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1196_right.bind (run row17503Orientation.signs 8 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a097a893a87296a285928591839543a94182a097a893a8a285918397a1a94182a093a8a2859183a94182a093a8918375a154a193814381a251a941215053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1198_run0 : Option (Grid 11) := box17503_8_gram1198_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1198_run0_eq : (box17503_8_gram1196_right.bind (run row17503Orientation.signs 8 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a097a893a87296a285928591839543a94182a097a893a8a285918397a1a94182a093a8a2859183a94182a093a8918375a154a193814381a251a941215053a851a850a89184918384a1a3819381a0818031)) = box17503_8_gram1198_run0 := by decide +kernel

private def box17503_8_gram1198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1198_run0.bind (run row17503Orientation.signs 8 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a097a893a87296a285928591839543a94182a097a893a8a285918397a1a94182a093a8a2859183a94182a093a8918375a154a193814381a251a941215053a851a8))).map Grid.toRows)
private def box17503_8_gram1198_run8 : Option (Grid 11) := box17503_8_gram1198_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1198_run8_eq : (box17503_8_gram1198_run0.bind (run row17503Orientation.signs 8 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a097a893a87296a285928591839543a94182a097a893a8a285918397a1a94182a093a8a2859183a94182a093a8918375a154a193814381a251a941215053a851a8)) = box17503_8_gram1198_run8 := by decide +kernel

private def box17503_8_gram1198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1198_run8.bind (run row17503Orientation.signs 8 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a097a893a87296a285928591839543a94182a097a893a8a285918397a1a94182a093a8a2859183a94182a093a8918375a1))).map Grid.toRows)
private def box17503_8_gram1198_run16 : Option (Grid 11) := box17503_8_gram1198_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1198_run16_eq : (box17503_8_gram1198_run8.bind (run row17503Orientation.signs 8 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a097a893a87296a285928591839543a94182a097a893a8a285918397a1a94182a093a8a2859183a94182a093a8918375a1)) = box17503_8_gram1198_run16 := by decide +kernel

private def box17503_8_gram1198_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1198_run16.bind (run row17503Orientation.signs 8 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a097a893a87296a285928591839543a94182a097a893a8a285918397a1a94182a0))).map Grid.toRows)
private def box17503_8_gram1198_run24 : Option (Grid 11) := box17503_8_gram1198_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1198_run24_eq : (box17503_8_gram1198_run16.bind (run row17503Orientation.signs 8 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a097a893a87296a285928591839543a94182a097a893a8a285918397a1a94182a0)) = box17503_8_gram1198_run24 := by decide +kernel

private def box17503_8_gram1198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1198_run24.bind (run row17503Orientation.signs 8 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a097a893a87296a285928591839543a941))).map Grid.toRows)
private def box17503_8_gram1198_run32 : Option (Grid 11) := box17503_8_gram1198_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1198_run32_eq : (box17503_8_gram1198_run24.bind (run row17503Orientation.signs 8 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a097a893a87296a285928591839543a941)) = box17503_8_gram1198_run32 := by decide +kernel

private def box17503_8_gram1198_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1198_run32.bind (run row17503Orientation.signs 8 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a0))).map Grid.toRows)
private def box17503_8_gram1198_run40 : Option (Grid 11) := box17503_8_gram1198_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1198_run40_eq : (box17503_8_gram1198_run32.bind (run row17503Orientation.signs 8 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a0)) = box17503_8_gram1198_run40 := by decide +kernel

private def box17503_8_gram1198_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1198_run40.bind (run row17503Orientation.signs 8 0x821082a921a992a8a29882a721a77296927682a5))).map Grid.toRows)
private def box17503_8_gram1198_run48 : Option (Grid 11) := box17503_8_gram1198_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1198_run48_eq : (box17503_8_gram1198_run40.bind (run row17503Orientation.signs 8 0x821082a921a992a8a29882a721a77296927682a5)) = box17503_8_gram1198_run48 := by decide +kernel

private def box17503_8_gram1198_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1198_run48.bind (run row17503Orientation.signs 2 0x821082a9))).map Grid.toRows)
private def box17503_8_gram1198_run56 : Option (Grid 11) := box17503_8_gram1198_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1198_run56_eq : (box17503_8_gram1198_run48.bind (run row17503Orientation.signs 2 0x821082a9)) = box17503_8_gram1198_run56 := by decide +kernel

private theorem box17503_8_gram1198_run : box17503_8_gram1196_right.bind (run row17503Orientation.signs 58 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a097a893a87296a285928591839543a94182a097a893a8a285918397a1a94182a093a8a2859183a94182a093a8918375a154a193814381a251a941215053a851a850a89184918384a1a3819381a0818031) = box17503_8_gram1198_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a097a893a87296a285928591839543a94182a097a893a8a285918397a1a94182a093a8a2859183a94182a093a8918375a154a193814381a251a941215053a851a850a89184918384a1a3819381a0818031 box17503_8_gram1198_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a097a893a87296a285928591839543a94182a097a893a8a285918397a1a94182a093a8a2859183a94182a093a8918375a154a193814381a251a941215053a851a8 box17503_8_gram1198_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a097a893a87296a285928591839543a94182a097a893a8a285918397a1a94182a093a8a2859183a94182a093a8918375a1 box17503_8_gram1198_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a097a893a87296a285928591839543a94182a097a893a8a285918397a1a94182a0 box17503_8_gram1198_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a097a893a87296a285928591839543a941 box17503_8_gram1198_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a0 box17503_8_gram1198_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x821082a921a992a8a29882a721a77296927682a5 box17503_8_gram1198_run48_eq (box17503_8_gram1198_run56_eq)))))))

def box17503_8_gram1198 : Tree 11 := .close 58 0x821082a921a992a8a29882a721a77296927682a5a28592859543a2717251a94182a021a097a893a87296a285928591839543a94182a097a893a8a285918397a1a94182a093a8a2859183a94182a093a8918375a154a193814381a251a941215053a851a850a89184918384a1a3819381a0818031
private theorem box17503_8_gram1198_checked : box17503_8_gram1198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1196_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1198_run (by decide +kernel)

def box17503_8_gram1196 : Tree 11 := .split 1 0x87a1 1 8 (185849149819938) box17503_8_gram1197 box17503_8_gram1198
private theorem box17503_8_gram1196_checked : box17503_8_gram1196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1195_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1196_run box17503_8_gram1196_left_eq box17503_8_gram1196_right_eq box17503_8_gram1197_checked box17503_8_gram1198_checked

private def box17503_8_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1195_right.bind (run row17503Orientation.signs 8 0x918393819183938191839381918393819183938191839381918387a1938187a5918484a1))).map Grid.toRows)
private def box17503_8_gram1199_run0 : Option (Grid 11) := box17503_8_gram1199_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1199_run0_eq : (box17503_8_gram1195_right.bind (run row17503Orientation.signs 8 0x918393819183938191839381918393819183938191839381918387a1938187a5918484a1)) = box17503_8_gram1199_run0 := by decide +kernel

private def box17503_8_gram1199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1199_run0.bind (run row17503Orientation.signs 8 0x9183938191839381918393819183938191839381))).map Grid.toRows)
private def box17503_8_gram1199_run8 : Option (Grid 11) := box17503_8_gram1199_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1199_run8_eq : (box17503_8_gram1199_run0.bind (run row17503Orientation.signs 8 0x9183938191839381918393819183938191839381)) = box17503_8_gram1199_run8 := by decide +kernel

private def box17503_8_gram1199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1199_run8.bind (run row17503Orientation.signs 2 0x91839381))).map Grid.toRows)
private def box17503_8_gram1199_run16 : Option (Grid 11) := box17503_8_gram1199_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1199_run16_eq : (box17503_8_gram1199_run8.bind (run row17503Orientation.signs 2 0x91839381)) = box17503_8_gram1199_run16 := by decide +kernel

private theorem box17503_8_gram1199_run : box17503_8_gram1195_right.bind (run row17503Orientation.signs 18 0x918393819183938191839381918393819183938191839381918387a1938187a5918484a1) = box17503_8_gram1199_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x918393819183938191839381918393819183938191839381918387a1938187a5918484a1 box17503_8_gram1199_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9183938191839381918393819183938191839381 box17503_8_gram1199_run8_eq (box17503_8_gram1199_run16_eq))

private def box17503_8_gram1199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1199_run16 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1199_left : Option (Grid 11) := box17503_8_gram1199_leftRows.map Grid.ofRows
private theorem box17503_8_gram1199_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1199_run16 0 0 1 8 (185849149819938) false = box17503_8_gram1199_left := by decide +kernel

private def box17503_8_gram1199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1199_run16 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1199_right : Option (Grid 11) := box17503_8_gram1199_rightRows.map Grid.ofRows
private theorem box17503_8_gram1199_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1199_run16 0 0 1 8 (185849149819938) true = box17503_8_gram1199_right := by decide +kernel

private def box17503_8_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1199_left.bind (run row17503Orientation.signs 8 0x943242a1a29132914251a94193212130321021a99276918354a19781a2517251a941215075a893a871a851a850a8a0879184918387a184a1a38193814381a081a9418031))).map Grid.toRows)
private def box17503_8_gram1200_run0 : Option (Grid 11) := box17503_8_gram1200_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1200_run0_eq : (box17503_8_gram1199_left.bind (run row17503Orientation.signs 8 0x943242a1a29132914251a94193212130321021a99276918354a19781a2517251a941215075a893a871a851a850a8a0879184918387a184a1a38193814381a081a9418031)) = box17503_8_gram1200_run0 := by decide +kernel

private def box17503_8_gram1200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1200_run0.bind (run row17503Orientation.signs 8 0x943242a1a29132914251a94193212130321021a99276918354a19781a2517251a941215075a893a871a851a850a8a08791849183))).map Grid.toRows)
private def box17503_8_gram1200_run8 : Option (Grid 11) := box17503_8_gram1200_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1200_run8_eq : (box17503_8_gram1200_run0.bind (run row17503Orientation.signs 8 0x943242a1a29132914251a94193212130321021a99276918354a19781a2517251a941215075a893a871a851a850a8a08791849183)) = box17503_8_gram1200_run8 := by decide +kernel

private def box17503_8_gram1200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1200_run8.bind (run row17503Orientation.signs 8 0x943242a1a29132914251a94193212130321021a99276918354a19781a2517251a9412150))).map Grid.toRows)
private def box17503_8_gram1200_run16 : Option (Grid 11) := box17503_8_gram1200_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1200_run16_eq : (box17503_8_gram1200_run8.bind (run row17503Orientation.signs 8 0x943242a1a29132914251a94193212130321021a99276918354a19781a2517251a9412150)) = box17503_8_gram1200_run16 := by decide +kernel

private def box17503_8_gram1200_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1200_run16.bind (run row17503Orientation.signs 8 0x943242a1a29132914251a94193212130321021a9))).map Grid.toRows)
private def box17503_8_gram1200_run24 : Option (Grid 11) := box17503_8_gram1200_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1200_run24_eq : (box17503_8_gram1200_run16.bind (run row17503Orientation.signs 8 0x943242a1a29132914251a94193212130321021a9)) = box17503_8_gram1200_run24 := by decide +kernel

private def box17503_8_gram1200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1200_run24.bind (run row17503Orientation.signs 2 0x943242a1))).map Grid.toRows)
private def box17503_8_gram1200_run32 : Option (Grid 11) := box17503_8_gram1200_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1200_run32_eq : (box17503_8_gram1200_run24.bind (run row17503Orientation.signs 2 0x943242a1)) = box17503_8_gram1200_run32 := by decide +kernel

private theorem box17503_8_gram1200_run : box17503_8_gram1199_left.bind (run row17503Orientation.signs 34 0x943242a1a29132914251a94193212130321021a99276918354a19781a2517251a941215075a893a871a851a850a8a0879184918387a184a1a38193814381a081a9418031) = box17503_8_gram1200_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x943242a1a29132914251a94193212130321021a99276918354a19781a2517251a941215075a893a871a851a850a8a0879184918387a184a1a38193814381a081a9418031 box17503_8_gram1200_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x943242a1a29132914251a94193212130321021a99276918354a19781a2517251a941215075a893a871a851a850a8a08791849183 box17503_8_gram1200_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x943242a1a29132914251a94193212130321021a99276918354a19781a2517251a9412150 box17503_8_gram1200_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x943242a1a29132914251a94193212130321021a9 box17503_8_gram1200_run24_eq (box17503_8_gram1200_run32_eq))))

def box17503_8_gram1200 : Tree 11 := .close 34 0x943242a1a29132914251a94193212130321021a99276918354a19781a2517251a941215075a893a871a851a850a8a0879184918387a184a1a38193814381a081a9418031
private theorem box17503_8_gram1200_checked : box17503_8_gram1200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1199_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1200_run (by decide +kernel)

private def box17503_8_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1199_right.bind (run row17503Orientation.signs 8 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a192a14381a94197a893a891a89276849391834381a941903197a893a891a884939183a94193a891a891837251a94193a8918375a1a251a94193a851a850a89184918384a1a38193814381a081a9418031))).map Grid.toRows)
private def box17503_8_gram1201_run0 : Option (Grid 11) := box17503_8_gram1201_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1201_run0_eq : (box17503_8_gram1199_right.bind (run row17503Orientation.signs 8 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a192a14381a94197a893a891a89276849391834381a941903197a893a891a884939183a94193a891a891837251a94193a8918375a1a251a94193a851a850a89184918384a1a38193814381a081a9418031)) = box17503_8_gram1201_run0 := by decide +kernel

private def box17503_8_gram1201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1201_run0.bind (run row17503Orientation.signs 8 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a192a14381a94197a893a891a89276849391834381a941903197a893a891a884939183a94193a891a891837251a94193a8918375a1a251a94193a851a850a89184))).map Grid.toRows)
private def box17503_8_gram1201_run8 : Option (Grid 11) := box17503_8_gram1201_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1201_run8_eq : (box17503_8_gram1201_run0.bind (run row17503Orientation.signs 8 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a192a14381a94197a893a891a89276849391834381a941903197a893a891a884939183a94193a891a891837251a94193a8918375a1a251a94193a851a850a89184)) = box17503_8_gram1201_run8 := by decide +kernel

private def box17503_8_gram1201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1201_run8.bind (run row17503Orientation.signs 8 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a192a14381a94197a893a891a89276849391834381a941903197a893a891a884939183a94193a891a891837251a94193a8))).map Grid.toRows)
private def box17503_8_gram1201_run16 : Option (Grid 11) := box17503_8_gram1201_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1201_run16_eq : (box17503_8_gram1201_run8.bind (run row17503Orientation.signs 8 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a192a14381a94197a893a891a89276849391834381a941903197a893a891a884939183a94193a891a891837251a94193a8)) = box17503_8_gram1201_run16 := by decide +kernel

private def box17503_8_gram1201_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1201_run16.bind (run row17503Orientation.signs 8 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a192a14381a94197a893a891a89276849391834381a941903197a893a891a88493))).map Grid.toRows)
private def box17503_8_gram1201_run24 : Option (Grid 11) := box17503_8_gram1201_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1201_run24_eq : (box17503_8_gram1201_run16.bind (run row17503Orientation.signs 8 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a192a14381a94197a893a891a89276849391834381a941903197a893a891a88493)) = box17503_8_gram1201_run24 := by decide +kernel

private def box17503_8_gram1201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1201_run24.bind (run row17503Orientation.signs 8 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a192a14381a94197a893a891a892768493))).map Grid.toRows)
private def box17503_8_gram1201_run32 : Option (Grid 11) := box17503_8_gram1201_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1201_run32_eq : (box17503_8_gram1201_run24.bind (run row17503Orientation.signs 8 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a192a14381a94197a893a891a892768493)) = box17503_8_gram1201_run32 := by decide +kernel

private def box17503_8_gram1201_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1201_run32.bind (run row17503Orientation.signs 8 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a1))).map Grid.toRows)
private def box17503_8_gram1201_run40 : Option (Grid 11) := box17503_8_gram1201_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1201_run40_eq : (box17503_8_gram1201_run32.bind (run row17503Orientation.signs 8 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a1)) = box17503_8_gram1201_run40 := by decide +kernel

private def box17503_8_gram1201_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1201_run40.bind (run row17503Orientation.signs 8 0x40988493905295a192a140a14381a251a941a290938091802150))).map Grid.toRows)
private def box17503_8_gram1201_run48 : Option (Grid 11) := box17503_8_gram1201_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1201_run48_eq : (box17503_8_gram1201_run40.bind (run row17503Orientation.signs 8 0x40988493905295a192a140a14381a251a941a290938091802150)) = box17503_8_gram1201_run48 := by decide +kernel

private def box17503_8_gram1201_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1201_run48.bind (run row17503Orientation.signs 5 0x40988493905295a192a1))).map Grid.toRows)
private def box17503_8_gram1201_run56 : Option (Grid 11) := box17503_8_gram1201_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1201_run56_eq : (box17503_8_gram1201_run48.bind (run row17503Orientation.signs 5 0x40988493905295a192a1)) = box17503_8_gram1201_run56 := by decide +kernel

private theorem box17503_8_gram1201_run : box17503_8_gram1199_right.bind (run row17503Orientation.signs 61 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a192a14381a94197a893a891a89276849391834381a941903197a893a891a884939183a94193a891a891837251a94193a8918375a1a251a94193a851a850a89184918384a1a38193814381a081a9418031) = box17503_8_gram1201_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a192a14381a94197a893a891a89276849391834381a941903197a893a891a884939183a94193a891a891837251a94193a8918375a1a251a94193a851a850a89184918384a1a38193814381a081a9418031 box17503_8_gram1201_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a192a14381a94197a893a891a89276849391834381a941903197a893a891a884939183a94193a891a891837251a94193a8918375a1a251a94193a851a850a89184 box17503_8_gram1201_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a192a14381a94197a893a891a89276849391834381a941903197a893a891a884939183a94193a891a891837251a94193a8 box17503_8_gram1201_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a192a14381a94197a893a891a89276849391834381a941903197a893a891a88493 box17503_8_gram1201_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a192a14381a94197a893a891a892768493 box17503_8_gram1201_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a1 box17503_8_gram1201_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x40988493905295a192a140a14381a251a941a290938091802150 box17503_8_gram1201_run48_eq (box17503_8_gram1201_run56_eq)))))))

def box17503_8_gram1201 : Tree 11 := .close 61 0x40988493905295a192a140a14381a251a941a29093809180215091a890a850a8a09892768493905295a192a14381a94197a893a891a89276849391834381a941903197a893a891a884939183a94193a891a891837251a94193a8918375a1a251a94193a851a850a89184918384a1a38193814381a081a9418031
private theorem box17503_8_gram1201_checked : box17503_8_gram1201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1199_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1201_run (by decide +kernel)

def box17503_8_gram1199 : Tree 11 := .split 18 0x918393819183938191839381918393819183938191839381918387a1938187a5918484a1 1 8 (185849149819938) box17503_8_gram1200 box17503_8_gram1201
private theorem box17503_8_gram1199_checked : box17503_8_gram1199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1195_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1199_run box17503_8_gram1199_left_eq box17503_8_gram1199_right_eq box17503_8_gram1200_checked box17503_8_gram1201_checked

def box17503_8_gram1195 : Tree 11 := .split 6 0x918387a575a151a891a451a4 8 10 (-33989491680532) box17503_8_gram1196 box17503_8_gram1199
private theorem box17503_8_gram1195_checked : box17503_8_gram1195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1187_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1195_run box17503_8_gram1195_left_eq box17503_8_gram1195_right_eq box17503_8_gram1196_checked box17503_8_gram1199_checked

def box17503_8_gram1187 : Tree 11 := .split 1 0x8431 1 10 (109726581454583) box17503_8_gram1188 box17503_8_gram1195
private theorem box17503_8_gram1187_checked : box17503_8_gram1187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1183_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1187_run box17503_8_gram1187_left_eq box17503_8_gram1187_right_eq box17503_8_gram1188_checked box17503_8_gram1195_checked

def box17503_8_gram1183 : Tree 11 := .split 0 0x0 1 8 (173611780115567) box17503_8_gram1184 box17503_8_gram1187
private theorem box17503_8_gram1183_checked : box17503_8_gram1183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1182_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1183_run box17503_8_gram1183_left_eq box17503_8_gram1183_right_eq box17503_8_gram1184_checked box17503_8_gram1187_checked

private def box17503_8_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1182_right.bind (run row17503Orientation.signs 4 0x84a554a151a8a083))).map Grid.toRows)
private def box17503_8_gram1202_run0 : Option (Grid 11) := box17503_8_gram1202_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1202_run0_eq : (box17503_8_gram1182_right.bind (run row17503Orientation.signs 4 0x84a554a151a8a083)) = box17503_8_gram1202_run0 := by decide +kernel

private theorem box17503_8_gram1202_run : box17503_8_gram1182_right.bind (run row17503Orientation.signs 4 0x84a554a151a8a083) = box17503_8_gram1202_run0 :=
  box17503_8_gram1202_run0_eq

private def box17503_8_gram1202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1202_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram1202_left : Option (Grid 11) := box17503_8_gram1202_leftRows.map Grid.ofRows
private theorem box17503_8_gram1202_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1202_run0 0 0 1 8 (173611780115567) false = box17503_8_gram1202_left := by decide +kernel

private def box17503_8_gram1202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1202_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram1202_right : Option (Grid 11) := box17503_8_gram1202_rightRows.map Grid.ofRows
private theorem box17503_8_gram1202_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1202_run0 0 0 1 8 (173611780115567) true = box17503_8_gram1202_right := by decide +kernel

private def box17503_8_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1202_left.bind (run row17503Orientation.signs 8 0x9183938140819041918484a140a18031))).map Grid.toRows)
private def box17503_8_gram1203_run0 : Option (Grid 11) := box17503_8_gram1203_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1203_run0_eq : (box17503_8_gram1202_left.bind (run row17503Orientation.signs 8 0x9183938140819041918484a140a18031)) = box17503_8_gram1203_run0 := by decide +kernel

private theorem box17503_8_gram1203_run : box17503_8_gram1202_left.bind (run row17503Orientation.signs 8 0x9183938140819041918484a140a18031) = box17503_8_gram1203_run0 :=
  box17503_8_gram1203_run0_eq

private def box17503_8_gram1203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1203_run0 0 0 8 10 (-8743795089182) false).map Grid.toRows)
private def box17503_8_gram1203_left : Option (Grid 11) := box17503_8_gram1203_leftRows.map Grid.ofRows
private theorem box17503_8_gram1203_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1203_run0 0 0 8 10 (-8743795089182) false = box17503_8_gram1203_left := by decide +kernel

private def box17503_8_gram1203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1203_run0 0 0 8 10 (-8743795089182) true).map Grid.toRows)
private def box17503_8_gram1203_right : Option (Grid 11) := box17503_8_gram1203_rightRows.map Grid.ofRows
private theorem box17503_8_gram1203_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1203_run0 0 0 8 10 (-8743795089182) true = box17503_8_gram1203_right := by decide +kernel

private def box17503_8_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1203_left.bind (run row17503Orientation.signs 2 0x87a3a381))).map Grid.toRows)
private def box17503_8_gram1204_run0 : Option (Grid 11) := box17503_8_gram1204_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1204_run0_eq : (box17503_8_gram1203_left.bind (run row17503Orientation.signs 2 0x87a3a381)) = box17503_8_gram1204_run0 := by decide +kernel

private theorem box17503_8_gram1204_run : box17503_8_gram1203_left.bind (run row17503Orientation.signs 2 0x87a3a381) = box17503_8_gram1204_run0 :=
  box17503_8_gram1204_run0_eq

private def box17503_8_gram1204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1204_run0 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram1204_left : Option (Grid 11) := box17503_8_gram1204_leftRows.map Grid.ofRows
private theorem box17503_8_gram1204_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1204_run0 0 0 1 10 (109726581454583) false = box17503_8_gram1204_left := by decide +kernel

private def box17503_8_gram1204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1204_run0 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram1204_right : Option (Grid 11) := box17503_8_gram1204_rightRows.map Grid.ofRows
private theorem box17503_8_gram1204_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1204_run0 0 0 1 10 (109726581454583) true = box17503_8_gram1204_right := by decide +kernel

private def box17503_8_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1204_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_8_gram1205_run0 : Option (Grid 11) := box17503_8_gram1205_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1205_run0_eq : (box17503_8_gram1204_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_8_gram1205_run0 := by decide +kernel

private theorem box17503_8_gram1205_run : box17503_8_gram1204_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_8_gram1205_run0 :=
  box17503_8_gram1205_run0_eq

def box17503_8_gram1205 : Tree 11 := .close 2 0x817387a1
private theorem box17503_8_gram1205_checked : box17503_8_gram1205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1204_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1205_run (by decide +kernel)

private def box17503_8_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1204_right.bind (run row17503Orientation.signs 8 0x9052957192313240213093a843a751a74296927691849084a97474a140a19781a3717451425184a054a03270723095a875a871a851a850a8a08751a49184708387a184a1))).map Grid.toRows)
private def box17503_8_gram1206_run0 : Option (Grid 11) := box17503_8_gram1206_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1206_run0_eq : (box17503_8_gram1204_right.bind (run row17503Orientation.signs 8 0x9052957192313240213093a843a751a74296927691849084a97474a140a19781a3717451425184a054a03270723095a875a871a851a850a8a08751a49184708387a184a1)) = box17503_8_gram1206_run0 := by decide +kernel

private def box17503_8_gram1206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1206_run0.bind (run row17503Orientation.signs 8 0x9052957192313240213093a843a751a74296927691849084a97474a140a19781a3717451425184a054a03270723095a875a871a8))).map Grid.toRows)
private def box17503_8_gram1206_run8 : Option (Grid 11) := box17503_8_gram1206_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1206_run8_eq : (box17503_8_gram1206_run0.bind (run row17503Orientation.signs 8 0x9052957192313240213093a843a751a74296927691849084a97474a140a19781a3717451425184a054a03270723095a875a871a8)) = box17503_8_gram1206_run8 := by decide +kernel

private def box17503_8_gram1206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1206_run8.bind (run row17503Orientation.signs 8 0x9052957192313240213093a843a751a74296927691849084a97474a140a19781a3717451))).map Grid.toRows)
private def box17503_8_gram1206_run16 : Option (Grid 11) := box17503_8_gram1206_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1206_run16_eq : (box17503_8_gram1206_run8.bind (run row17503Orientation.signs 8 0x9052957192313240213093a843a751a74296927691849084a97474a140a19781a3717451)) = box17503_8_gram1206_run16 := by decide +kernel

private def box17503_8_gram1206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1206_run16.bind (run row17503Orientation.signs 8 0x9052957192313240213093a843a751a742969276))).map Grid.toRows)
private def box17503_8_gram1206_run24 : Option (Grid 11) := box17503_8_gram1206_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1206_run24_eq : (box17503_8_gram1206_run16.bind (run row17503Orientation.signs 8 0x9052957192313240213093a843a751a742969276)) = box17503_8_gram1206_run24 := by decide +kernel

private def box17503_8_gram1206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1206_run24.bind (run row17503Orientation.signs 2 0x90529571))).map Grid.toRows)
private def box17503_8_gram1206_run32 : Option (Grid 11) := box17503_8_gram1206_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1206_run32_eq : (box17503_8_gram1206_run24.bind (run row17503Orientation.signs 2 0x90529571)) = box17503_8_gram1206_run32 := by decide +kernel

private theorem box17503_8_gram1206_run : box17503_8_gram1204_right.bind (run row17503Orientation.signs 34 0x9052957192313240213093a843a751a74296927691849084a97474a140a19781a3717451425184a054a03270723095a875a871a851a850a8a08751a49184708387a184a1) = box17503_8_gram1206_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x9052957192313240213093a843a751a74296927691849084a97474a140a19781a3717451425184a054a03270723095a875a871a851a850a8a08751a49184708387a184a1 box17503_8_gram1206_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x9052957192313240213093a843a751a74296927691849084a97474a140a19781a3717451425184a054a03270723095a875a871a8 box17503_8_gram1206_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x9052957192313240213093a843a751a74296927691849084a97474a140a19781a3717451 box17503_8_gram1206_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9052957192313240213093a843a751a742969276 box17503_8_gram1206_run24_eq (box17503_8_gram1206_run32_eq))))

def box17503_8_gram1206 : Tree 11 := .close 34 0x9052957192313240213093a843a751a74296927691849084a97474a140a19781a3717451425184a054a03270723095a875a871a851a850a8a08751a49184708387a184a1
private theorem box17503_8_gram1206_checked : box17503_8_gram1206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1204_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1206_run (by decide +kernel)

def box17503_8_gram1204 : Tree 11 := .split 2 0x87a3a381 1 10 (109726581454583) box17503_8_gram1205 box17503_8_gram1206
private theorem box17503_8_gram1204_checked : box17503_8_gram1204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1203_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1204_run box17503_8_gram1204_left_eq box17503_8_gram1204_right_eq box17503_8_gram1205_checked box17503_8_gram1206_checked

private def box17503_8_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1203_right.bind (run row17503Orientation.signs 8 0x976297817251923132702170723075a893a871a851a8a387918351837083817387a19381a941873153a871a8918487a384a1a981a381))).map Grid.toRows)
private def box17503_8_gram1207_run0 : Option (Grid 11) := box17503_8_gram1207_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1207_run0_eq : (box17503_8_gram1203_right.bind (run row17503Orientation.signs 8 0x976297817251923132702170723075a893a871a851a8a387918351837083817387a19381a941873153a871a8918487a384a1a981a381)) = box17503_8_gram1207_run0 := by decide +kernel

private def box17503_8_gram1207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1207_run0.bind (run row17503Orientation.signs 8 0x976297817251923132702170723075a893a871a851a8a387918351837083817387a19381a941))).map Grid.toRows)
private def box17503_8_gram1207_run8 : Option (Grid 11) := box17503_8_gram1207_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1207_run8_eq : (box17503_8_gram1207_run0.bind (run row17503Orientation.signs 8 0x976297817251923132702170723075a893a871a851a8a387918351837083817387a19381a941)) = box17503_8_gram1207_run8 := by decide +kernel

private def box17503_8_gram1207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1207_run8.bind (run row17503Orientation.signs 8 0x976297817251923132702170723075a893a871a851a8))).map Grid.toRows)
private def box17503_8_gram1207_run16 : Option (Grid 11) := box17503_8_gram1207_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1207_run16_eq : (box17503_8_gram1207_run8.bind (run row17503Orientation.signs 8 0x976297817251923132702170723075a893a871a851a8)) = box17503_8_gram1207_run16 := by decide +kernel

private def box17503_8_gram1207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1207_run16.bind (run row17503Orientation.signs 3 0x976297817251))).map Grid.toRows)
private def box17503_8_gram1207_run24 : Option (Grid 11) := box17503_8_gram1207_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1207_run24_eq : (box17503_8_gram1207_run16.bind (run row17503Orientation.signs 3 0x976297817251)) = box17503_8_gram1207_run24 := by decide +kernel

private theorem box17503_8_gram1207_run : box17503_8_gram1203_right.bind (run row17503Orientation.signs 27 0x976297817251923132702170723075a893a871a851a8a387918351837083817387a19381a941873153a871a8918487a384a1a981a381) = box17503_8_gram1207_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x976297817251923132702170723075a893a871a851a8a387918351837083817387a19381a941873153a871a8918487a384a1a981a381 box17503_8_gram1207_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x976297817251923132702170723075a893a871a851a8a387918351837083817387a19381a941 box17503_8_gram1207_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x976297817251923132702170723075a893a871a851a8 box17503_8_gram1207_run16_eq (box17503_8_gram1207_run24_eq)))

def box17503_8_gram1207 : Tree 11 := .close 27 0x976297817251923132702170723075a893a871a851a8a387918351837083817387a19381a941873153a871a8918487a384a1a981a381
private theorem box17503_8_gram1207_checked : box17503_8_gram1207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1203_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1207_run (by decide +kernel)

def box17503_8_gram1203 : Tree 11 := .split 8 0x9183938140819041918484a140a18031 8 10 (-8743795089182) box17503_8_gram1204 box17503_8_gram1207
private theorem box17503_8_gram1203_checked : box17503_8_gram1203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1202_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1203_run box17503_8_gram1203_left_eq box17503_8_gram1203_right_eq box17503_8_gram1204_checked box17503_8_gram1207_checked

private def box17503_8_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1202_right.bind (run row17503Orientation.signs 8 0x9031918393819184918384a184318031))).map Grid.toRows)
private def box17503_8_gram1208_run0 : Option (Grid 11) := box17503_8_gram1208_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1208_run0_eq : (box17503_8_gram1202_right.bind (run row17503Orientation.signs 8 0x9031918393819184918384a184318031)) = box17503_8_gram1208_run0 := by decide +kernel

private theorem box17503_8_gram1208_run : box17503_8_gram1202_right.bind (run row17503Orientation.signs 8 0x9031918393819184918384a184318031) = box17503_8_gram1208_run0 :=
  box17503_8_gram1208_run0_eq

private def box17503_8_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1208_run0 0 0 8 10 (-8743795089182) false).map Grid.toRows)
private def box17503_8_gram1208_left : Option (Grid 11) := box17503_8_gram1208_leftRows.map Grid.ofRows
private theorem box17503_8_gram1208_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1208_run0 0 0 8 10 (-8743795089182) false = box17503_8_gram1208_left := by decide +kernel

private def box17503_8_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1208_run0 0 0 8 10 (-8743795089182) true).map Grid.toRows)
private def box17503_8_gram1208_right : Option (Grid 11) := box17503_8_gram1208_rightRows.map Grid.ofRows
private theorem box17503_8_gram1208_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1208_run0 0 0 8 10 (-8743795089182) true = box17503_8_gram1208_right := by decide +kernel

private def box17503_8_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1208_left.bind (run row17503Orientation.signs 2 0x91839381))).map Grid.toRows)
private def box17503_8_gram1209_run0 : Option (Grid 11) := box17503_8_gram1209_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1209_run0_eq : (box17503_8_gram1208_left.bind (run row17503Orientation.signs 2 0x91839381)) = box17503_8_gram1209_run0 := by decide +kernel

private theorem box17503_8_gram1209_run : box17503_8_gram1208_left.bind (run row17503Orientation.signs 2 0x91839381) = box17503_8_gram1209_run0 :=
  box17503_8_gram1209_run0_eq

private def box17503_8_gram1209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1209_run0 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram1209_left : Option (Grid 11) := box17503_8_gram1209_leftRows.map Grid.ofRows
private theorem box17503_8_gram1209_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1209_run0 0 0 1 10 (109726581454583) false = box17503_8_gram1209_left := by decide +kernel

private def box17503_8_gram1209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1209_run0 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram1209_right : Option (Grid 11) := box17503_8_gram1209_rightRows.map Grid.ofRows
private theorem box17503_8_gram1209_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1209_run0 0 0 1 10 (109726581454583) true = box17503_8_gram1209_right := by decide +kernel

private def box17503_8_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1209_left.bind (run row17503Orientation.signs 8 0x9052923195803240213095a891a890a842969276a9413270723097a850a843a7a087a9839783918374a140a1a371a07172514251a941703175a893a871a8a387a0879183708387a154a193817451a94151a8918487a384a154a1a381))).map Grid.toRows)
private def box17503_8_gram1210_run0 : Option (Grid 11) := box17503_8_gram1210_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1210_run0_eq : (box17503_8_gram1209_left.bind (run row17503Orientation.signs 8 0x9052923195803240213095a891a890a842969276a9413270723097a850a843a7a087a9839783918374a140a1a371a07172514251a941703175a893a871a8a387a0879183708387a154a193817451a94151a8918487a384a154a1a381)) = box17503_8_gram1210_run0 := by decide +kernel

private def box17503_8_gram1210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1210_run0.bind (run row17503Orientation.signs 8 0x9052923195803240213095a891a890a842969276a9413270723097a850a843a7a087a9839783918374a140a1a371a07172514251a941703175a893a871a8a387a0879183708387a154a19381))).map Grid.toRows)
private def box17503_8_gram1210_run8 : Option (Grid 11) := box17503_8_gram1210_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1210_run8_eq : (box17503_8_gram1210_run0.bind (run row17503Orientation.signs 8 0x9052923195803240213095a891a890a842969276a9413270723097a850a843a7a087a9839783918374a140a1a371a07172514251a941703175a893a871a8a387a0879183708387a154a19381)) = box17503_8_gram1210_run8 := by decide +kernel

private def box17503_8_gram1210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1210_run8.bind (run row17503Orientation.signs 8 0x9052923195803240213095a891a890a842969276a9413270723097a850a843a7a087a9839783918374a140a1a371a07172514251a941703175a893a8))).map Grid.toRows)
private def box17503_8_gram1210_run16 : Option (Grid 11) := box17503_8_gram1210_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1210_run16_eq : (box17503_8_gram1210_run8.bind (run row17503Orientation.signs 8 0x9052923195803240213095a891a890a842969276a9413270723097a850a843a7a087a9839783918374a140a1a371a07172514251a941703175a893a8)) = box17503_8_gram1210_run16 := by decide +kernel

private def box17503_8_gram1210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1210_run16.bind (run row17503Orientation.signs 8 0x9052923195803240213095a891a890a842969276a9413270723097a850a843a7a087a9839783918374a140a1))).map Grid.toRows)
private def box17503_8_gram1210_run24 : Option (Grid 11) := box17503_8_gram1210_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1210_run24_eq : (box17503_8_gram1210_run16.bind (run row17503Orientation.signs 8 0x9052923195803240213095a891a890a842969276a9413270723097a850a843a7a087a9839783918374a140a1)) = box17503_8_gram1210_run24 := by decide +kernel

private def box17503_8_gram1210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1210_run24.bind (run row17503Orientation.signs 8 0x9052923195803240213095a891a890a842969276a9413270723097a8))).map Grid.toRows)
private def box17503_8_gram1210_run32 : Option (Grid 11) := box17503_8_gram1210_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1210_run32_eq : (box17503_8_gram1210_run24.bind (run row17503Orientation.signs 8 0x9052923195803240213095a891a890a842969276a9413270723097a8)) = box17503_8_gram1210_run32 := by decide +kernel

private def box17503_8_gram1210_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1210_run32.bind (run row17503Orientation.signs 6 0x9052923195803240213095a8))).map Grid.toRows)
private def box17503_8_gram1210_run40 : Option (Grid 11) := box17503_8_gram1210_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1210_run40_eq : (box17503_8_gram1210_run32.bind (run row17503Orientation.signs 6 0x9052923195803240213095a8)) = box17503_8_gram1210_run40 := by decide +kernel

private theorem box17503_8_gram1210_run : box17503_8_gram1209_left.bind (run row17503Orientation.signs 46 0x9052923195803240213095a891a890a842969276a9413270723097a850a843a7a087a9839783918374a140a1a371a07172514251a941703175a893a871a8a387a0879183708387a154a193817451a94151a8918487a384a154a1a381) = box17503_8_gram1210_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x9052923195803240213095a891a890a842969276a9413270723097a850a843a7a087a9839783918374a140a1a371a07172514251a941703175a893a871a8a387a0879183708387a154a193817451a94151a8918487a384a154a1a381 box17503_8_gram1210_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x9052923195803240213095a891a890a842969276a9413270723097a850a843a7a087a9839783918374a140a1a371a07172514251a941703175a893a871a8a387a0879183708387a154a19381 box17503_8_gram1210_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x9052923195803240213095a891a890a842969276a9413270723097a850a843a7a087a9839783918374a140a1a371a07172514251a941703175a893a8 box17503_8_gram1210_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x9052923195803240213095a891a890a842969276a9413270723097a850a843a7a087a9839783918374a140a1 box17503_8_gram1210_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x9052923195803240213095a891a890a842969276a9413270723097a8 box17503_8_gram1210_run32_eq (box17503_8_gram1210_run40_eq)))))

def box17503_8_gram1210 : Tree 11 := .close 46 0x9052923195803240213095a891a890a842969276a9413270723097a850a843a7a087a9839783918374a140a1a371a07172514251a941703175a893a871a8a387a0879183708387a154a193817451a94151a8918487a384a154a1a381
private theorem box17503_8_gram1210_checked : box17503_8_gram1210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1209_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1210_run (by decide +kernel)

private def box17503_8_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1209_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a37193a871a887a1a94187a5918375a1938151a851a4918484a1a381a371))).map Grid.toRows)
private def box17503_8_gram1211_run0 : Option (Grid 11) := box17503_8_gram1211_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1211_run0_eq : (box17503_8_gram1209_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a37193a871a887a1a94187a5918375a1938151a851a4918484a1a381a371)) = box17503_8_gram1211_run0 := by decide +kernel

private def box17503_8_gram1211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1211_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a37193a871a887a1a94187a59183))).map Grid.toRows)
private def box17503_8_gram1211_run8 : Option (Grid 11) := box17503_8_gram1211_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1211_run8_eq : (box17503_8_gram1211_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a37193a871a887a1a94187a59183)) = box17503_8_gram1211_run8 := by decide +kernel

private def box17503_8_gram1211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1211_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_8_gram1211_run16 : Option (Grid 11) := box17503_8_gram1211_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1211_run16_eq : (box17503_8_gram1211_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8)) = box17503_8_gram1211_run16 := by decide +kernel

private def box17503_8_gram1211_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1211_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_8_gram1211_run24 : Option (Grid 11) := box17503_8_gram1211_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1211_run24_eq : (box17503_8_gram1211_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a8)) = box17503_8_gram1211_run24 := by decide +kernel

private def box17503_8_gram1211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1211_run24.bind (run row17503Orientation.signs 5 0x93a891a89183a94193a8))).map Grid.toRows)
private def box17503_8_gram1211_run32 : Option (Grid 11) := box17503_8_gram1211_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1211_run32_eq : (box17503_8_gram1211_run24.bind (run row17503Orientation.signs 5 0x93a891a89183a94193a8)) = box17503_8_gram1211_run32 := by decide +kernel

private theorem box17503_8_gram1211_run : box17503_8_gram1209_right.bind (run row17503Orientation.signs 37 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a37193a871a887a1a94187a5918375a1938151a851a4918484a1a381a371) = box17503_8_gram1211_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a37193a871a887a1a94187a5918375a1938151a851a4918484a1a381a371 box17503_8_gram1211_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a37193a871a887a1a94187a59183 box17503_8_gram1211_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8 box17503_8_gram1211_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x93a891a89183a94193a891a89183a94193a891a89183a94193a8 box17503_8_gram1211_run24_eq (box17503_8_gram1211_run32_eq))))

private def box17503_8_gram1211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1211_run32 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1211_left : Option (Grid 11) := box17503_8_gram1211_leftRows.map Grid.ofRows
private theorem box17503_8_gram1211_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1211_run32 0 0 1 8 (185849149819938) false = box17503_8_gram1211_left := by decide +kernel

private def box17503_8_gram1211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1211_run32 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1211_right : Option (Grid 11) := box17503_8_gram1211_rightRows.map Grid.ofRows
private theorem box17503_8_gram1211_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1211_run32 0 0 1 8 (185849149819938) true = box17503_8_gram1211_right := by decide +kernel

private def box17503_8_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1211_left.bind (run row17503Orientation.signs 8 0x312021a991a8a2877296927692a1a251a941723097a851a870a891a4918387a1a981a081a9418031))).map Grid.toRows)
private def box17503_8_gram1212_run0 : Option (Grid 11) := box17503_8_gram1212_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1212_run0_eq : (box17503_8_gram1211_left.bind (run row17503Orientation.signs 8 0x312021a991a8a2877296927692a1a251a941723097a851a870a891a4918387a1a981a081a9418031)) = box17503_8_gram1212_run0 := by decide +kernel

private def box17503_8_gram1212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1212_run0.bind (run row17503Orientation.signs 8 0x312021a991a8a2877296927692a1a251a941723097a851a8))).map Grid.toRows)
private def box17503_8_gram1212_run8 : Option (Grid 11) := box17503_8_gram1212_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1212_run8_eq : (box17503_8_gram1212_run0.bind (run row17503Orientation.signs 8 0x312021a991a8a2877296927692a1a251a941723097a851a8)) = box17503_8_gram1212_run8 := by decide +kernel

private def box17503_8_gram1212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1212_run8.bind (run row17503Orientation.signs 4 0x312021a991a8a287))).map Grid.toRows)
private def box17503_8_gram1212_run16 : Option (Grid 11) := box17503_8_gram1212_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1212_run16_eq : (box17503_8_gram1212_run8.bind (run row17503Orientation.signs 4 0x312021a991a8a287)) = box17503_8_gram1212_run16 := by decide +kernel

private theorem box17503_8_gram1212_run : box17503_8_gram1211_left.bind (run row17503Orientation.signs 20 0x312021a991a8a2877296927692a1a251a941723097a851a870a891a4918387a1a981a081a9418031) = box17503_8_gram1212_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312021a991a8a2877296927692a1a251a941723097a851a870a891a4918387a1a981a081a9418031 box17503_8_gram1212_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a991a8a2877296927692a1a251a941723097a851a8 box17503_8_gram1212_run8_eq (box17503_8_gram1212_run16_eq))

def box17503_8_gram1212 : Tree 11 := .close 20 0x312021a991a8a2877296927692a1a251a941723097a851a870a891a4918387a1a981a081a9418031
private theorem box17503_8_gram1212_checked : box17503_8_gram1212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1211_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1212_run (by decide +kernel)

private def box17503_8_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1211_right.bind (run row17503Orientation.signs 8 0x409890766073403163a9a6974381a94197a893a891a8a981a94170a84398918384a1a0818031))).map Grid.toRows)
private def box17503_8_gram1213_run0 : Option (Grid 11) := box17503_8_gram1213_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1213_run0_eq : (box17503_8_gram1211_right.bind (run row17503Orientation.signs 8 0x409890766073403163a9a6974381a94197a893a891a8a981a94170a84398918384a1a0818031)) = box17503_8_gram1213_run0 := by decide +kernel

private def box17503_8_gram1213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1213_run0.bind (run row17503Orientation.signs 8 0x409890766073403163a9a6974381a94197a893a891a8))).map Grid.toRows)
private def box17503_8_gram1213_run8 : Option (Grid 11) := box17503_8_gram1213_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1213_run8_eq : (box17503_8_gram1213_run0.bind (run row17503Orientation.signs 8 0x409890766073403163a9a6974381a94197a893a891a8)) = box17503_8_gram1213_run8 := by decide +kernel

private def box17503_8_gram1213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1213_run8.bind (run row17503Orientation.signs 3 0x409890766073))).map Grid.toRows)
private def box17503_8_gram1213_run16 : Option (Grid 11) := box17503_8_gram1213_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1213_run16_eq : (box17503_8_gram1213_run8.bind (run row17503Orientation.signs 3 0x409890766073)) = box17503_8_gram1213_run16 := by decide +kernel

private theorem box17503_8_gram1213_run : box17503_8_gram1211_right.bind (run row17503Orientation.signs 19 0x409890766073403163a9a6974381a94197a893a891a8a981a94170a84398918384a1a0818031) = box17503_8_gram1213_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x409890766073403163a9a6974381a94197a893a891a8a981a94170a84398918384a1a0818031 box17503_8_gram1213_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x409890766073403163a9a6974381a94197a893a891a8 box17503_8_gram1213_run8_eq (box17503_8_gram1213_run16_eq))

def box17503_8_gram1213 : Tree 11 := .close 19 0x409890766073403163a9a6974381a94197a893a891a8a981a94170a84398918384a1a0818031
private theorem box17503_8_gram1213_checked : box17503_8_gram1213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1211_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1213_run (by decide +kernel)

def box17503_8_gram1211 : Tree 11 := .split 37 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a37193a871a887a1a94187a5918375a1938151a851a4918484a1a381a371 1 8 (185849149819938) box17503_8_gram1212 box17503_8_gram1213
private theorem box17503_8_gram1211_checked : box17503_8_gram1211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1209_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1211_run box17503_8_gram1211_left_eq box17503_8_gram1211_right_eq box17503_8_gram1212_checked box17503_8_gram1213_checked

def box17503_8_gram1209 : Tree 11 := .split 2 0x91839381 1 10 (109726581454583) box17503_8_gram1210 box17503_8_gram1211
private theorem box17503_8_gram1209_checked : box17503_8_gram1209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1208_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1209_run box17503_8_gram1209_left_eq box17503_8_gram1209_right_eq box17503_8_gram1210_checked box17503_8_gram1211_checked

private def box17503_8_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1208_right.bind (run row17503Orientation.signs 8 0x93a891a8a94191a8918393a8a94191a89183a941723093a891a8a0879183a941703193a871a8a3879183708387a1a94193a887a5918375a19381a94151a8a3859184918384a1a3819381))).map Grid.toRows)
private def box17503_8_gram1214_run0 : Option (Grid 11) := box17503_8_gram1214_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1214_run0_eq : (box17503_8_gram1208_right.bind (run row17503Orientation.signs 8 0x93a891a8a94191a8918393a8a94191a89183a941723093a891a8a0879183a941703193a871a8a3879183708387a1a94193a887a5918375a19381a94151a8a3859184918384a1a3819381)) = box17503_8_gram1214_run0 := by decide +kernel

private def box17503_8_gram1214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1214_run0.bind (run row17503Orientation.signs 8 0x93a891a8a94191a8918393a8a94191a89183a941723093a891a8a0879183a941703193a871a8a3879183708387a1a94193a887a5918375a19381))).map Grid.toRows)
private def box17503_8_gram1214_run8 : Option (Grid 11) := box17503_8_gram1214_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1214_run8_eq : (box17503_8_gram1214_run0.bind (run row17503Orientation.signs 8 0x93a891a8a94191a8918393a8a94191a89183a941723093a891a8a0879183a941703193a871a8a3879183708387a1a94193a887a5918375a19381)) = box17503_8_gram1214_run8 := by decide +kernel

private def box17503_8_gram1214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1214_run8.bind (run row17503Orientation.signs 8 0x93a891a8a94191a8918393a8a94191a89183a941723093a891a8a0879183a941703193a871a8a3879183))).map Grid.toRows)
private def box17503_8_gram1214_run16 : Option (Grid 11) := box17503_8_gram1214_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1214_run16_eq : (box17503_8_gram1214_run8.bind (run row17503Orientation.signs 8 0x93a891a8a94191a8918393a8a94191a89183a941723093a891a8a0879183a941703193a871a8a3879183)) = box17503_8_gram1214_run16 := by decide +kernel

private def box17503_8_gram1214_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1214_run16.bind (run row17503Orientation.signs 8 0x93a891a8a94191a8918393a8a94191a89183a941723093a891a8))).map Grid.toRows)
private def box17503_8_gram1214_run24 : Option (Grid 11) := box17503_8_gram1214_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1214_run24_eq : (box17503_8_gram1214_run16.bind (run row17503Orientation.signs 8 0x93a891a8a94191a8918393a8a94191a89183a941723093a891a8)) = box17503_8_gram1214_run24 := by decide +kernel

private def box17503_8_gram1214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1214_run24.bind (run row17503Orientation.signs 5 0x93a891a8a94191a89183))).map Grid.toRows)
private def box17503_8_gram1214_run32 : Option (Grid 11) := box17503_8_gram1214_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1214_run32_eq : (box17503_8_gram1214_run24.bind (run row17503Orientation.signs 5 0x93a891a8a94191a89183)) = box17503_8_gram1214_run32 := by decide +kernel

private theorem box17503_8_gram1214_run : box17503_8_gram1208_right.bind (run row17503Orientation.signs 37 0x93a891a8a94191a8918393a8a94191a89183a941723093a891a8a0879183a941703193a871a8a3879183708387a1a94193a887a5918375a19381a94151a8a3859184918384a1a3819381) = box17503_8_gram1214_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x93a891a8a94191a8918393a8a94191a89183a941723093a891a8a0879183a941703193a871a8a3879183708387a1a94193a887a5918375a19381a94151a8a3859184918384a1a3819381 box17503_8_gram1214_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x93a891a8a94191a8918393a8a94191a89183a941723093a891a8a0879183a941703193a871a8a3879183708387a1a94193a887a5918375a19381 box17503_8_gram1214_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x93a891a8a94191a8918393a8a94191a89183a941723093a891a8a0879183a941703193a871a8a3879183 box17503_8_gram1214_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x93a891a8a94191a8918393a8a94191a89183a941723093a891a8 box17503_8_gram1214_run24_eq (box17503_8_gram1214_run32_eq))))

private def box17503_8_gram1214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1214_run32 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram1214_left : Option (Grid 11) := box17503_8_gram1214_leftRows.map Grid.ofRows
private theorem box17503_8_gram1214_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1214_run32 0 0 1 10 (109726581454583) false = box17503_8_gram1214_left := by decide +kernel

private def box17503_8_gram1214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1214_run32 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram1214_right : Option (Grid 11) := box17503_8_gram1214_rightRows.map Grid.ofRows
private theorem box17503_8_gram1214_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1214_run32 0 0 1 10 (109726581454583) true = box17503_8_gram1214_right := by decide +kernel

private def box17503_8_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1214_left.bind (run row17503Orientation.signs 8 0x906292313270723091a890a860a8a697a08792769783708387a1a981))).map Grid.toRows)
private def box17503_8_gram1215_run0 : Option (Grid 11) := box17503_8_gram1215_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1215_run0_eq : (box17503_8_gram1214_left.bind (run row17503Orientation.signs 8 0x906292313270723091a890a860a8a697a08792769783708387a1a981)) = box17503_8_gram1215_run0 := by decide +kernel

private def box17503_8_gram1215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1215_run0.bind (run row17503Orientation.signs 6 0x906292313270723091a890a8))).map Grid.toRows)
private def box17503_8_gram1215_run8 : Option (Grid 11) := box17503_8_gram1215_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1215_run8_eq : (box17503_8_gram1215_run0.bind (run row17503Orientation.signs 6 0x906292313270723091a890a8)) = box17503_8_gram1215_run8 := by decide +kernel

private theorem box17503_8_gram1215_run : box17503_8_gram1214_left.bind (run row17503Orientation.signs 14 0x906292313270723091a890a860a8a697a08792769783708387a1a981) = box17503_8_gram1215_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x906292313270723091a890a860a8a697a08792769783708387a1a981 box17503_8_gram1215_run0_eq (box17503_8_gram1215_run8_eq)

def box17503_8_gram1215 : Tree 11 := .close 14 0x906292313270723091a890a860a8a697a08792769783708387a1a981
private theorem box17503_8_gram1215_checked : box17503_8_gram1215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1214_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1215_run (by decide +kernel)

private def box17503_8_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1214_right.bind (run row17503Orientation.signs 8 0x906292312130321091a890a860a8a697219772969276a983a391a981a941923197a893a891a89183a981a941))).map Grid.toRows)
private def box17503_8_gram1216_run0 : Option (Grid 11) := box17503_8_gram1216_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1216_run0_eq : (box17503_8_gram1214_right.bind (run row17503Orientation.signs 8 0x906292312130321091a890a860a8a697219772969276a983a391a981a941923197a893a891a89183a981a941)) = box17503_8_gram1216_run0 := by decide +kernel

private def box17503_8_gram1216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1216_run0.bind (run row17503Orientation.signs 8 0x906292312130321091a890a860a8a697219772969276a983a391a981))).map Grid.toRows)
private def box17503_8_gram1216_run8 : Option (Grid 11) := box17503_8_gram1216_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1216_run8_eq : (box17503_8_gram1216_run0.bind (run row17503Orientation.signs 8 0x906292312130321091a890a860a8a697219772969276a983a391a981)) = box17503_8_gram1216_run8 := by decide +kernel

private def box17503_8_gram1216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1216_run8.bind (run row17503Orientation.signs 6 0x906292312130321091a890a8))).map Grid.toRows)
private def box17503_8_gram1216_run16 : Option (Grid 11) := box17503_8_gram1216_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1216_run16_eq : (box17503_8_gram1216_run8.bind (run row17503Orientation.signs 6 0x906292312130321091a890a8)) = box17503_8_gram1216_run16 := by decide +kernel

private theorem box17503_8_gram1216_run : box17503_8_gram1214_right.bind (run row17503Orientation.signs 22 0x906292312130321091a890a860a8a697219772969276a983a391a981a941923197a893a891a89183a981a941) = box17503_8_gram1216_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x906292312130321091a890a860a8a697219772969276a983a391a981a941923197a893a891a89183a981a941 box17503_8_gram1216_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x906292312130321091a890a860a8a697219772969276a983a391a981 box17503_8_gram1216_run8_eq (box17503_8_gram1216_run16_eq))

def box17503_8_gram1216 : Tree 11 := .close 22 0x906292312130321091a890a860a8a697219772969276a983a391a981a941923197a893a891a89183a981a941
private theorem box17503_8_gram1216_checked : box17503_8_gram1216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1214_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1216_run (by decide +kernel)

def box17503_8_gram1214 : Tree 11 := .split 37 0x93a891a8a94191a8918393a8a94191a89183a941723093a891a8a0879183a941703193a871a8a3879183708387a1a94193a887a5918375a19381a94151a8a3859184918384a1a3819381 1 10 (109726581454583) box17503_8_gram1215 box17503_8_gram1216
private theorem box17503_8_gram1214_checked : box17503_8_gram1214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1208_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1214_run box17503_8_gram1214_left_eq box17503_8_gram1214_right_eq box17503_8_gram1215_checked box17503_8_gram1216_checked

def box17503_8_gram1208 : Tree 11 := .split 8 0x9031918393819184918384a184318031 8 10 (-8743795089182) box17503_8_gram1209 box17503_8_gram1214
private theorem box17503_8_gram1208_checked : box17503_8_gram1208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1202_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1208_run box17503_8_gram1208_left_eq box17503_8_gram1208_right_eq box17503_8_gram1209_checked box17503_8_gram1214_checked

def box17503_8_gram1202 : Tree 11 := .split 4 0x84a554a151a8a083 1 8 (173611780115567) box17503_8_gram1203 box17503_8_gram1208
private theorem box17503_8_gram1202_checked : box17503_8_gram1202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1182_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1202_run box17503_8_gram1202_left_eq box17503_8_gram1202_right_eq box17503_8_gram1203_checked box17503_8_gram1208_checked

def box17503_8_gram1182 : Tree 11 := .split 0 0x0 8 10 (-21366643384857) box17503_8_gram1183 box17503_8_gram1202
theorem box17503_8_gram1182_checked : box17503_8_gram1182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1181_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1182_run box17503_8_gram1182_left_eq box17503_8_gram1182_right_eq box17503_8_gram1183_checked box17503_8_gram1202_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
