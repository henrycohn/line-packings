module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1307_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_11_gram1308_run0 : Option (Grid 11) := box17503_11_gram1308_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1308_run0_eq : (box17503_11_gram1307_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_11_gram1308_run0 := by decide +kernel

private theorem box17503_11_gram1308_run : box17503_11_gram1307_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_11_gram1308_run0 :=
  box17503_11_gram1308_run0_eq

private def box17503_11_gram1308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1308_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram1308_left : Option (Grid 11) := box17503_11_gram1308_leftRows.map Grid.ofRows
private theorem box17503_11_gram1308_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1308_run0 0 0 1 10 (112041907122222) false = box17503_11_gram1308_left := by decide +kernel

private def box17503_11_gram1308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1308_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram1308_right : Option (Grid 11) := box17503_11_gram1308_rightRows.map Grid.ofRows
private theorem box17503_11_gram1308_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1308_run0 0 0 1 10 (112041907122222) true = box17503_11_gram1308_right := by decide +kernel

private def box17503_11_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1308_left.bind (run row17503Orientation.signs 8 0x87a174a1745187a575a154a151a8a081))).map Grid.toRows)
private def box17503_11_gram1309_run0 : Option (Grid 11) := box17503_11_gram1309_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1309_run0_eq : (box17503_11_gram1308_left.bind (run row17503Orientation.signs 8 0x87a174a1745187a575a154a151a8a081)) = box17503_11_gram1309_run0 := by decide +kernel

private theorem box17503_11_gram1309_run : box17503_11_gram1308_left.bind (run row17503Orientation.signs 8 0x87a174a1745187a575a154a151a8a081) = box17503_11_gram1309_run0 :=
  box17503_11_gram1309_run0_eq

private def box17503_11_gram1309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1309_run0 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1309_left : Option (Grid 11) := box17503_11_gram1309_leftRows.map Grid.ofRows
private theorem box17503_11_gram1309_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1309_run0 0 0 8 10 (-62136645636466) false = box17503_11_gram1309_left := by decide +kernel

private def box17503_11_gram1309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1309_run0 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1309_right : Option (Grid 11) := box17503_11_gram1309_rightRows.map Grid.ofRows
private theorem box17503_11_gram1309_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1309_run0 0 0 8 10 (-62136645636466) true = box17503_11_gram1309_right := by decide +kernel

private def box17503_11_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1309_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a0a285918340a19381425182a0a087a25151a8918484a1))).map Grid.toRows)
private def box17503_11_gram1310_run0 : Option (Grid 11) := box17503_11_gram1310_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1310_run0_eq : (box17503_11_gram1309_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a0a285918340a19381425182a0a087a25151a8918484a1)) = box17503_11_gram1310_run0 := by decide +kernel

private def box17503_11_gram1310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1310_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a0a285918340a1))).map Grid.toRows)
private def box17503_11_gram1310_run8 : Option (Grid 11) := box17503_11_gram1310_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1310_run8_eq : (box17503_11_gram1310_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a0a285918340a1)) = box17503_11_gram1310_run8 := by decide +kernel

private def box17503_11_gram1310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1310_run8.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_11_gram1310_run16 : Option (Grid 11) := box17503_11_gram1310_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1310_run16_eq : (box17503_11_gram1310_run8.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_11_gram1310_run16 := by decide +kernel

private theorem box17503_11_gram1310_run : box17503_11_gram1309_left.bind (run row17503Orientation.signs 18 0xa28582a0a28582a0a285904182a0a285918340a19381425182a0a087a25151a8918484a1) = box17503_11_gram1310_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a285904182a0a285918340a19381425182a0a087a25151a8918484a1 box17503_11_gram1310_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a285904182a0a285918340a1 box17503_11_gram1310_run8_eq (box17503_11_gram1310_run16_eq))

private def box17503_11_gram1310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1310_run16 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1310_left : Option (Grid 11) := box17503_11_gram1310_leftRows.map Grid.ofRows
private theorem box17503_11_gram1310_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1310_run16 0 0 1 8 (163049309957412) false = box17503_11_gram1310_left := by decide +kernel

private def box17503_11_gram1310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1310_run16 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1310_right : Option (Grid 11) := box17503_11_gram1310_rightRows.map Grid.ofRows
private theorem box17503_11_gram1310_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1310_run16 0 0 1 8 (163049309957412) true = box17503_11_gram1310_right := by decide +kernel

private def box17503_11_gram1311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1310_left.bind (run row17503Orientation.signs 8 0x905295a192a1a981a92121a0958050a8a08792769184908487a184a172a19781a0814081803121a0))).map Grid.toRows)
private def box17503_11_gram1311_run0 : Option (Grid 11) := box17503_11_gram1311_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1311_run0_eq : (box17503_11_gram1310_left.bind (run row17503Orientation.signs 8 0x905295a192a1a981a92121a0958050a8a08792769184908487a184a172a19781a0814081803121a0)) = box17503_11_gram1311_run0 := by decide +kernel

private def box17503_11_gram1311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1311_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a981a92121a0958050a8a087927691849084))).map Grid.toRows)
private def box17503_11_gram1311_run8 : Option (Grid 11) := box17503_11_gram1311_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1311_run8_eq : (box17503_11_gram1311_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a981a92121a0958050a8a087927691849084)) = box17503_11_gram1311_run8 := by decide +kernel

private def box17503_11_gram1311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1311_run8.bind (run row17503Orientation.signs 4 0x905295a192a1a981))).map Grid.toRows)
private def box17503_11_gram1311_run16 : Option (Grid 11) := box17503_11_gram1311_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1311_run16_eq : (box17503_11_gram1311_run8.bind (run row17503Orientation.signs 4 0x905295a192a1a981)) = box17503_11_gram1311_run16 := by decide +kernel

private theorem box17503_11_gram1311_run : box17503_11_gram1310_left.bind (run row17503Orientation.signs 20 0x905295a192a1a981a92121a0958050a8a08792769184908487a184a172a19781a0814081803121a0) = box17503_11_gram1311_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x905295a192a1a981a92121a0958050a8a08792769184908487a184a172a19781a0814081803121a0 box17503_11_gram1311_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x905295a192a1a981a92121a0958050a8a087927691849084 box17503_11_gram1311_run8_eq (box17503_11_gram1311_run16_eq))

def box17503_11_gram1311 : Tree 11 := .close 20 0x905295a192a1a981a92121a0958050a8a08792769184908487a184a172a19781a0814081803121a0
private theorem box17503_11_gram1311_checked : box17503_11_gram1311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1310_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1311_run (by decide +kernel)

private def box17503_11_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1310_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954354a142a1978193814381725182a021a053a851a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1312_run0 : Option (Grid 11) := box17503_11_gram1312_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1312_run0_eq : (box17503_11_gram1310_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954354a142a1978193814381725182a021a053a851a89184918384a1a3819381a0818031)) = box17503_11_gram1312_run0 := by decide +kernel

private def box17503_11_gram1312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1312_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954354a142a1978193814381725182a021a053a8))).map Grid.toRows)
private def box17503_11_gram1312_run8 : Option (Grid 11) := box17503_11_gram1312_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1312_run8_eq : (box17503_11_gram1312_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954354a142a1978193814381725182a021a053a8)) = box17503_11_gram1312_run8 := by decide +kernel

private def box17503_11_gram1312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1312_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954354a1))).map Grid.toRows)
private def box17503_11_gram1312_run16 : Option (Grid 11) := box17503_11_gram1312_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1312_run16_eq : (box17503_11_gram1312_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954354a1)) = box17503_11_gram1312_run16 := by decide +kernel

private def box17503_11_gram1312_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1312_run16.bind (run row17503Orientation.signs 1 0x4298))).map Grid.toRows)
private def box17503_11_gram1312_run24 : Option (Grid 11) := box17503_11_gram1312_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1312_run24_eq : (box17503_11_gram1312_run16.bind (run row17503Orientation.signs 1 0x4298)) = box17503_11_gram1312_run24 := by decide +kernel

private theorem box17503_11_gram1312_run : box17503_11_gram1310_right.bind (run row17503Orientation.signs 25 0x429882a742a772969276a2859285954354a142a1978193814381725182a021a053a851a89184918384a1a3819381a0818031) = box17503_11_gram1312_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x429882a742a772969276a2859285954354a142a1978193814381725182a021a053a851a89184918384a1a3819381a0818031 box17503_11_gram1312_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x429882a742a772969276a2859285954354a142a1978193814381725182a021a053a8 box17503_11_gram1312_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x429882a742a772969276a2859285954354a1 box17503_11_gram1312_run16_eq (box17503_11_gram1312_run24_eq)))

def box17503_11_gram1312 : Tree 11 := .close 25 0x429882a742a772969276a2859285954354a142a1978193814381725182a021a053a851a89184918384a1a3819381a0818031
private theorem box17503_11_gram1312_checked : box17503_11_gram1312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1310_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1312_run (by decide +kernel)

def box17503_11_gram1310 : Tree 11 := .split 18 0xa28582a0a28582a0a285904182a0a285918340a19381425182a0a087a25151a8918484a1 1 8 (163049309957412) box17503_11_gram1311 box17503_11_gram1312
private theorem box17503_11_gram1310_checked : box17503_11_gram1310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1309_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1310_run box17503_11_gram1310_left_eq box17503_11_gram1310_right_eq box17503_11_gram1311_checked box17503_11_gram1312_checked

private def box17503_11_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1309_right.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a28572859184a981978184a082a0a285918340a1938182a0a0879184918375a19381a25175a871a851a887a184a1a081))).map Grid.toRows)
private def box17503_11_gram1313_run0 : Option (Grid 11) := box17503_11_gram1313_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1313_run0_eq : (box17503_11_gram1309_right.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a28572859184a981978184a082a0a285918340a1938182a0a0879184918375a19381a25175a871a851a887a184a1a081)) = box17503_11_gram1313_run0 := by decide +kernel

private def box17503_11_gram1313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1313_run0.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a28572859184a981978184a082a0a285918340a1938182a0a0879184918375a1))).map Grid.toRows)
private def box17503_11_gram1313_run8 : Option (Grid 11) := box17503_11_gram1313_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1313_run8_eq : (box17503_11_gram1313_run0.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a28572859184a981978184a082a0a285918340a1938182a0a0879184918375a1)) = box17503_11_gram1313_run8 := by decide +kernel

private def box17503_11_gram1313_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1313_run8.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a28572859184a981978184a082a0a285))).map Grid.toRows)
private def box17503_11_gram1313_run16 : Option (Grid 11) := box17503_11_gram1313_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1313_run16_eq : (box17503_11_gram1313_run8.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276a28572859184a981978184a082a0a285)) = box17503_11_gram1313_run16 := by decide +kernel

private def box17503_11_gram1313_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1313_run16.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276))).map Grid.toRows)
private def box17503_11_gram1313_run24 : Option (Grid 11) := box17503_11_gram1313_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1313_run24_eq : (box17503_11_gram1313_run16.bind (run row17503Orientation.signs 8 0x21977296927697a491a492a1a92121a09276)) = box17503_11_gram1313_run24 := by decide +kernel

private def box17503_11_gram1313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1313_run24.bind (run row17503Orientation.signs 1 0x2197))).map Grid.toRows)
private def box17503_11_gram1313_run32 : Option (Grid 11) := box17503_11_gram1313_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1313_run32_eq : (box17503_11_gram1313_run24.bind (run row17503Orientation.signs 1 0x2197)) = box17503_11_gram1313_run32 := by decide +kernel

private theorem box17503_11_gram1313_run : box17503_11_gram1309_right.bind (run row17503Orientation.signs 33 0x21977296927697a491a492a1a92121a09276a28572859184a981978184a082a0a285918340a1938182a0a0879184918375a19381a25175a871a851a887a184a1a081) = box17503_11_gram1313_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x21977296927697a491a492a1a92121a09276a28572859184a981978184a082a0a285918340a1938182a0a0879184918375a19381a25175a871a851a887a184a1a081 box17503_11_gram1313_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x21977296927697a491a492a1a92121a09276a28572859184a981978184a082a0a285918340a1938182a0a0879184918375a1 box17503_11_gram1313_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x21977296927697a491a492a1a92121a09276a28572859184a981978184a082a0a285 box17503_11_gram1313_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x21977296927697a491a492a1a92121a09276 box17503_11_gram1313_run24_eq (box17503_11_gram1313_run32_eq))))

def box17503_11_gram1313 : Tree 11 := .close 33 0x21977296927697a491a492a1a92121a09276a28572859184a981978184a082a0a285918340a1938182a0a0879184918375a19381a25175a871a851a887a184a1a081
private theorem box17503_11_gram1313_checked : box17503_11_gram1313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1309_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1313_run (by decide +kernel)

def box17503_11_gram1309 : Tree 11 := .split 8 0x87a174a1745187a575a154a151a8a081 8 10 (-62136645636466) box17503_11_gram1310 box17503_11_gram1313
private theorem box17503_11_gram1309_checked : box17503_11_gram1309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1308_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1309_run box17503_11_gram1309_left_eq box17503_11_gram1309_right_eq box17503_11_gram1310_checked box17503_11_gram1313_checked

private def box17503_11_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1308_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_11_gram1314_run0 : Option (Grid 11) := box17503_11_gram1314_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1314_run0_eq : (box17503_11_gram1308_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_11_gram1314_run0 := by decide +kernel

private theorem box17503_11_gram1314_run : box17503_11_gram1308_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_11_gram1314_run0 :=
  box17503_11_gram1314_run0_eq

private def box17503_11_gram1314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1314_run0 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1314_left : Option (Grid 11) := box17503_11_gram1314_leftRows.map Grid.ofRows
private theorem box17503_11_gram1314_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1314_run0 0 0 8 10 (-62136645636466) false = box17503_11_gram1314_left := by decide +kernel

private def box17503_11_gram1314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1314_run0 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1314_right : Option (Grid 11) := box17503_11_gram1314_rightRows.map Grid.ofRows
private theorem box17503_11_gram1314_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1314_run0 0 0 8 10 (-62136645636466) true = box17503_11_gram1314_right := by decide +kernel

private def box17503_11_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1314_left.bind (run row17503Orientation.signs 7 0x87a575a1a25175a851a887a3a381))).map Grid.toRows)
private def box17503_11_gram1315_run0 : Option (Grid 11) := box17503_11_gram1315_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1315_run0_eq : (box17503_11_gram1314_left.bind (run row17503Orientation.signs 7 0x87a575a1a25175a851a887a3a381)) = box17503_11_gram1315_run0 := by decide +kernel

private theorem box17503_11_gram1315_run : box17503_11_gram1314_left.bind (run row17503Orientation.signs 7 0x87a575a1a25175a851a887a3a381) = box17503_11_gram1315_run0 :=
  box17503_11_gram1315_run0_eq

private def box17503_11_gram1315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1315_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1315_left : Option (Grid 11) := box17503_11_gram1315_leftRows.map Grid.ofRows
private theorem box17503_11_gram1315_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1315_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1315_left := by decide +kernel

private def box17503_11_gram1315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1315_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1315_right : Option (Grid 11) := box17503_11_gram1315_rightRows.map Grid.ofRows
private theorem box17503_11_gram1315_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1315_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1315_right := by decide +kernel

private def box17503_11_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1315_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a9429821a772969276a2859285976292a19781725184a082a042a021a07296a28592859183954375a154a1a981978193814381408182a053a851a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1316_run0 : Option (Grid 11) := box17503_11_gram1316_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1316_run0_eq : (box17503_11_gram1315_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a9429821a772969276a2859285976292a19781725184a082a042a021a07296a28592859183954375a154a1a981978193814381408182a053a851a89184918387a184a1a3819381a0818031)) = box17503_11_gram1316_run0 := by decide +kernel

private def box17503_11_gram1316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1316_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a9429821a772969276a2859285976292a19781725184a082a042a021a07296a28592859183954375a154a1a981978193814381408182a053a851a8))).map Grid.toRows)
private def box17503_11_gram1316_run8 : Option (Grid 11) := box17503_11_gram1316_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1316_run8_eq : (box17503_11_gram1316_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a9429821a772969276a2859285976292a19781725184a082a042a021a07296a28592859183954375a154a1a981978193814381408182a053a851a8)) = box17503_11_gram1316_run8 := by decide +kernel

private def box17503_11_gram1316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1316_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a9429821a772969276a2859285976292a19781725184a082a042a021a07296a28592859183954375a154a1))).map Grid.toRows)
private def box17503_11_gram1316_run16 : Option (Grid 11) := box17503_11_gram1316_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1316_run16_eq : (box17503_11_gram1316_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a9429821a772969276a2859285976292a19781725184a082a042a021a07296a28592859183954375a154a1)) = box17503_11_gram1316_run16 := by decide +kernel

private def box17503_11_gram1316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1316_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a9429821a772969276a2859285976292a19781725184a082a042a0))).map Grid.toRows)
private def box17503_11_gram1316_run24 : Option (Grid 11) := box17503_11_gram1316_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1316_run24_eq : (box17503_11_gram1316_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a9429821a772969276a2859285976292a19781725184a082a042a0)) = box17503_11_gram1316_run24 := by decide +kernel

private def box17503_11_gram1316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1316_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a9429821a772969276a285))).map Grid.toRows)
private def box17503_11_gram1316_run32 : Option (Grid 11) := box17503_11_gram1316_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1316_run32_eq : (box17503_11_gram1316_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a9429821a772969276a285)) = box17503_11_gram1316_run32 := by decide +kernel

private def box17503_11_gram1316_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1316_run32.bind (run row17503Orientation.signs 2 0xa94292a1))).map Grid.toRows)
private def box17503_11_gram1316_run40 : Option (Grid 11) := box17503_11_gram1316_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1316_run40_eq : (box17503_11_gram1316_run32.bind (run row17503Orientation.signs 2 0xa94292a1)) = box17503_11_gram1316_run40 := by decide +kernel

private theorem box17503_11_gram1316_run : box17503_11_gram1315_left.bind (run row17503Orientation.signs 42 0xa94292a142a1a92121a9429821a772969276a2859285976292a19781725184a082a042a021a07296a28592859183954375a154a1a981978193814381408182a053a851a89184918387a184a1a3819381a0818031) = box17503_11_gram1316_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa94292a142a1a92121a9429821a772969276a2859285976292a19781725184a082a042a021a07296a28592859183954375a154a1a981978193814381408182a053a851a89184918387a184a1a3819381a0818031 box17503_11_gram1316_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa94292a142a1a92121a9429821a772969276a2859285976292a19781725184a082a042a021a07296a28592859183954375a154a1a981978193814381408182a053a851a8 box17503_11_gram1316_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa94292a142a1a92121a9429821a772969276a2859285976292a19781725184a082a042a021a07296a28592859183954375a154a1 box17503_11_gram1316_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa94292a142a1a92121a9429821a772969276a2859285976292a19781725184a082a042a0 box17503_11_gram1316_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa94292a142a1a92121a9429821a772969276a285 box17503_11_gram1316_run32_eq (box17503_11_gram1316_run40_eq)))))

def box17503_11_gram1316 : Tree 11 := .close 42 0xa94292a142a1a92121a9429821a772969276a2859285976292a19781725184a082a042a021a07296a28592859183954375a154a1a981978193814381408182a053a851a89184918387a184a1a3819381a0818031
private theorem box17503_11_gram1316_checked : box17503_11_gram1316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1315_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1316_run (by decide +kernel)

private def box17503_11_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1315_right.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a285905282a0a28592859543938182a0a2859084918354a1a981938143814081903182a053a891a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1317_run0 : Option (Grid 11) := box17503_11_gram1317_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1317_run0_eq : (box17503_11_gram1315_right.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a285905282a0a28592859543938182a0a2859084918354a1a981938143814081903182a053a891a851a850a8918484a1a3819381a0818031)) = box17503_11_gram1317_run0 := by decide +kernel

private def box17503_11_gram1317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1317_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a285905282a0a28592859543938182a0a2859084918354a1a981938143814081903182a053a891a8))).map Grid.toRows)
private def box17503_11_gram1317_run8 : Option (Grid 11) := box17503_11_gram1317_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1317_run8_eq : (box17503_11_gram1317_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a285905282a0a28592859543938182a0a2859084918354a1a981938143814081903182a053a891a8)) = box17503_11_gram1317_run8 := by decide +kernel

private def box17503_11_gram1317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1317_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a285905282a0a28592859543938182a0a2859084918354a1))).map Grid.toRows)
private def box17503_11_gram1317_run16 : Option (Grid 11) := box17503_11_gram1317_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1317_run16_eq : (box17503_11_gram1317_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a285905282a0a28592859543938182a0a2859084918354a1)) = box17503_11_gram1317_run16 := by decide +kernel

private def box17503_11_gram1317_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1317_run16.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a285905282a0a285))).map Grid.toRows)
private def box17503_11_gram1317_run24 : Option (Grid 11) := box17503_11_gram1317_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1317_run24_eq : (box17503_11_gram1317_run16.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a285905282a0a285)) = box17503_11_gram1317_run24 := by decide +kernel

private def box17503_11_gram1317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1317_run24.bind (run row17503Orientation.signs 3 0x908490a240a1))).map Grid.toRows)
private def box17503_11_gram1317_run32 : Option (Grid 11) := box17503_11_gram1317_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1317_run32_eq : (box17503_11_gram1317_run24.bind (run row17503Orientation.signs 3 0x908490a240a1)) = box17503_11_gram1317_run32 := by decide +kernel

private theorem box17503_11_gram1317_run : box17503_11_gram1315_right.bind (run row17503Orientation.signs 35 0x908490a240a1a0418490a9404098a285905282a0a28592859543938182a0a2859084918354a1a981938143814081903182a053a891a851a850a8918484a1a3819381a0818031) = box17503_11_gram1317_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x908490a240a1a0418490a9404098a285905282a0a28592859543938182a0a2859084918354a1a981938143814081903182a053a891a851a850a8918484a1a3819381a0818031 box17503_11_gram1317_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x908490a240a1a0418490a9404098a285905282a0a28592859543938182a0a2859084918354a1a981938143814081903182a053a891a8 box17503_11_gram1317_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x908490a240a1a0418490a9404098a285905282a0a28592859543938182a0a2859084918354a1 box17503_11_gram1317_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x908490a240a1a0418490a9404098a285905282a0a285 box17503_11_gram1317_run24_eq (box17503_11_gram1317_run32_eq))))

def box17503_11_gram1317 : Tree 11 := .close 35 0x908490a240a1a0418490a9404098a285905282a0a28592859543938182a0a2859084918354a1a981938143814081903182a053a891a851a850a8918484a1a3819381a0818031
private theorem box17503_11_gram1317_checked : box17503_11_gram1317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1315_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1317_run (by decide +kernel)

def box17503_11_gram1315 : Tree 11 := .split 7 0x87a575a1a25175a851a887a3a381 1 8 (163049309957412) box17503_11_gram1316 box17503_11_gram1317
private theorem box17503_11_gram1315_checked : box17503_11_gram1315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1314_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1315_run box17503_11_gram1315_left_eq box17503_11_gram1315_right_eq box17503_11_gram1316_checked box17503_11_gram1317_checked

private def box17503_11_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1314_right.bind (run row17503Orientation.signs 8 0x87a575a1a251904151a8918484a140a1a081))).map Grid.toRows)
private def box17503_11_gram1318_run0 : Option (Grid 11) := box17503_11_gram1318_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1318_run0_eq : (box17503_11_gram1314_right.bind (run row17503Orientation.signs 8 0x87a575a1a251904151a8918484a140a1a081)) = box17503_11_gram1318_run0 := by decide +kernel

private def box17503_11_gram1318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1318_run0.bind (run row17503Orientation.signs 1 0x87a5))).map Grid.toRows)
private def box17503_11_gram1318_run8 : Option (Grid 11) := box17503_11_gram1318_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1318_run8_eq : (box17503_11_gram1318_run0.bind (run row17503Orientation.signs 1 0x87a5)) = box17503_11_gram1318_run8 := by decide +kernel

private theorem box17503_11_gram1318_run : box17503_11_gram1314_right.bind (run row17503Orientation.signs 9 0x87a575a1a251904151a8918484a140a1a081) = box17503_11_gram1318_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x87a575a1a251904151a8918484a140a1a081 box17503_11_gram1318_run0_eq (box17503_11_gram1318_run8_eq)

private def box17503_11_gram1318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1318_run8 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1318_left : Option (Grid 11) := box17503_11_gram1318_leftRows.map Grid.ofRows
private theorem box17503_11_gram1318_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1318_run8 0 0 1 8 (163049309957412) false = box17503_11_gram1318_left := by decide +kernel

private def box17503_11_gram1318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1318_run8 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1318_right : Option (Grid 11) := box17503_11_gram1318_rightRows.map Grid.ofRows
private theorem box17503_11_gram1318_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1318_run8 0 0 1 8 (163049309957412) true = box17503_11_gram1318_right := by decide +kernel

private def box17503_11_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1318_left.bind (run row17503Orientation.signs 8 0x905292312130321021a99276a285728591849084954375a154a1a981978193814381408184a082a075a853a851a850a89184918387a184a1a3819381a08140818031))).map Grid.toRows)
private def box17503_11_gram1319_run0 : Option (Grid 11) := box17503_11_gram1319_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1319_run0_eq : (box17503_11_gram1318_left.bind (run row17503Orientation.signs 8 0x905292312130321021a99276a285728591849084954375a154a1a981978193814381408184a082a075a853a851a850a89184918387a184a1a3819381a08140818031)) = box17503_11_gram1319_run0 := by decide +kernel

private def box17503_11_gram1319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1319_run0.bind (run row17503Orientation.signs 8 0x905292312130321021a99276a285728591849084954375a154a1a981978193814381408184a082a075a853a851a850a89184))).map Grid.toRows)
private def box17503_11_gram1319_run8 : Option (Grid 11) := box17503_11_gram1319_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1319_run8_eq : (box17503_11_gram1319_run0.bind (run row17503Orientation.signs 8 0x905292312130321021a99276a285728591849084954375a154a1a981978193814381408184a082a075a853a851a850a89184)) = box17503_11_gram1319_run8 := by decide +kernel

private def box17503_11_gram1319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1319_run8.bind (run row17503Orientation.signs 8 0x905292312130321021a99276a285728591849084954375a154a1a981978193814381))).map Grid.toRows)
private def box17503_11_gram1319_run16 : Option (Grid 11) := box17503_11_gram1319_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1319_run16_eq : (box17503_11_gram1319_run8.bind (run row17503Orientation.signs 8 0x905292312130321021a99276a285728591849084954375a154a1a981978193814381)) = box17503_11_gram1319_run16 := by decide +kernel

private def box17503_11_gram1319_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1319_run16.bind (run row17503Orientation.signs 8 0x905292312130321021a99276a28572859184))).map Grid.toRows)
private def box17503_11_gram1319_run24 : Option (Grid 11) := box17503_11_gram1319_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1319_run24_eq : (box17503_11_gram1319_run16.bind (run row17503Orientation.signs 8 0x905292312130321021a99276a28572859184)) = box17503_11_gram1319_run24 := by decide +kernel

private def box17503_11_gram1319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1319_run24.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_11_gram1319_run32 : Option (Grid 11) := box17503_11_gram1319_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1319_run32_eq : (box17503_11_gram1319_run24.bind (run row17503Orientation.signs 1 0x9052)) = box17503_11_gram1319_run32 := by decide +kernel

private theorem box17503_11_gram1319_run : box17503_11_gram1318_left.bind (run row17503Orientation.signs 33 0x905292312130321021a99276a285728591849084954375a154a1a981978193814381408184a082a075a853a851a850a89184918387a184a1a3819381a08140818031) = box17503_11_gram1319_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x905292312130321021a99276a285728591849084954375a154a1a981978193814381408184a082a075a853a851a850a89184918387a184a1a3819381a08140818031 box17503_11_gram1319_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x905292312130321021a99276a285728591849084954375a154a1a981978193814381408184a082a075a853a851a850a89184 box17503_11_gram1319_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x905292312130321021a99276a285728591849084954375a154a1a981978193814381 box17503_11_gram1319_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x905292312130321021a99276a28572859184 box17503_11_gram1319_run24_eq (box17503_11_gram1319_run32_eq))))

def box17503_11_gram1319 : Tree 11 := .close 33 0x905292312130321021a99276a285728591849084954375a154a1a981978193814381408184a082a075a853a851a850a89184918387a184a1a3819381a08140818031
private theorem box17503_11_gram1319_checked : box17503_11_gram1319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1318_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1319_run (by decide +kernel)

private def box17503_11_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1318_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a08490a9404098a285905282a0a28592859543938182a0a2859084918354a1a98193814381408182a053a851a850a89184918384a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1320_run0 : Option (Grid 11) := box17503_11_gram1320_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1320_run0_eq : (box17503_11_gram1318_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a08490a9404098a285905282a0a28592859543938182a0a2859084918354a1a98193814381408182a053a851a850a89184918384a1a381a0818031)) = box17503_11_gram1320_run0 := by decide +kernel

private def box17503_11_gram1320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1320_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a08490a9404098a285905282a0a28592859543938182a0a2859084918354a1a98193814381408182a053a8))).map Grid.toRows)
private def box17503_11_gram1320_run8 : Option (Grid 11) := box17503_11_gram1320_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1320_run8_eq : (box17503_11_gram1320_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a08490a9404098a285905282a0a28592859543938182a0a2859084918354a1a98193814381408182a053a8)) = box17503_11_gram1320_run8 := by decide +kernel

private def box17503_11_gram1320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1320_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a08490a9404098a285905282a0a28592859543938182a0a2859084))).map Grid.toRows)
private def box17503_11_gram1320_run16 : Option (Grid 11) := box17503_11_gram1320_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1320_run16_eq : (box17503_11_gram1320_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a08490a9404098a285905282a0a28592859543938182a0a2859084)) = box17503_11_gram1320_run16 := by decide +kernel

private def box17503_11_gram1320_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1320_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a08490a9404098a2859052))).map Grid.toRows)
private def box17503_11_gram1320_run24 : Option (Grid 11) := box17503_11_gram1320_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1320_run24_eq : (box17503_11_gram1320_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a04121a08490a9404098a2859052)) = box17503_11_gram1320_run24 := by decide +kernel

private def box17503_11_gram1320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1320_run24.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_11_gram1320_run32 : Option (Grid 11) := box17503_11_gram1320_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1320_run32_eq : (box17503_11_gram1320_run24.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_11_gram1320_run32 := by decide +kernel

private theorem box17503_11_gram1320_run : box17503_11_gram1318_right.bind (run row17503Orientation.signs 35 0x809490a2905292a1a04121a08490a9404098a285905282a0a28592859543938182a0a2859084918354a1a98193814381408182a053a851a850a89184918384a1a381a0818031) = box17503_11_gram1320_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x809490a2905292a1a04121a08490a9404098a285905282a0a28592859543938182a0a2859084918354a1a98193814381408182a053a851a850a89184918384a1a381a0818031 box17503_11_gram1320_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x809490a2905292a1a04121a08490a9404098a285905282a0a28592859543938182a0a2859084918354a1a98193814381408182a053a8 box17503_11_gram1320_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a1a04121a08490a9404098a285905282a0a28592859543938182a0a2859084 box17503_11_gram1320_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a1a04121a08490a9404098a2859052 box17503_11_gram1320_run24_eq (box17503_11_gram1320_run32_eq))))

def box17503_11_gram1320 : Tree 11 := .close 35 0x809490a2905292a1a04121a08490a9404098a285905282a0a28592859543938182a0a2859084918354a1a98193814381408182a053a851a850a89184918384a1a381a0818031
private theorem box17503_11_gram1320_checked : box17503_11_gram1320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1318_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1320_run (by decide +kernel)

def box17503_11_gram1318 : Tree 11 := .split 9 0x87a575a1a251904151a8918484a140a1a081 1 8 (163049309957412) box17503_11_gram1319 box17503_11_gram1320
private theorem box17503_11_gram1318_checked : box17503_11_gram1318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1314_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1318_run box17503_11_gram1318_left_eq box17503_11_gram1318_right_eq box17503_11_gram1319_checked box17503_11_gram1320_checked

def box17503_11_gram1314 : Tree 11 := .split 1 0x51a4 8 10 (-62136645636466) box17503_11_gram1315 box17503_11_gram1318
private theorem box17503_11_gram1314_checked : box17503_11_gram1314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1308_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1314_run box17503_11_gram1314_left_eq box17503_11_gram1314_right_eq box17503_11_gram1315_checked box17503_11_gram1318_checked

def box17503_11_gram1308 : Tree 11 := .split 3 0xa083a3818031 1 10 (112041907122222) box17503_11_gram1309 box17503_11_gram1314
theorem box17503_11_gram1308_checked : box17503_11_gram1308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1307_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1308_run box17503_11_gram1308_left_eq box17503_11_gram1308_right_eq box17503_11_gram1309_checked box17503_11_gram1314_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
