module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram2176_run : box17503_14_gram2175_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2175_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2175_left

private def box17503_14_gram2176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2175_left 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram2176_left : Option (Grid 11) := box17503_14_gram2176_leftRows.map Grid.ofRows
private theorem box17503_14_gram2176_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2175_left 0 0 1 8 (128795131357800) false = box17503_14_gram2176_left := by decide +kernel

private def box17503_14_gram2176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2175_left 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram2176_right : Option (Grid 11) := box17503_14_gram2176_rightRows.map Grid.ofRows
private theorem box17503_14_gram2176_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2175_left 0 0 1 8 (128795131357800) true = box17503_14_gram2176_right := by decide +kernel

private def box17503_14_gram2177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2176_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_14_gram2177_run0 : Option (Grid 11) := box17503_14_gram2177_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2177_run0_eq : (box17503_14_gram2176_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_14_gram2177_run0 := by decide +kernel

private theorem box17503_14_gram2177_run : box17503_14_gram2176_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_14_gram2177_run0 :=
  box17503_14_gram2177_run0_eq

private def box17503_14_gram2177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2177_run0 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram2177_left : Option (Grid 11) := box17503_14_gram2177_leftRows.map Grid.ofRows
private theorem box17503_14_gram2177_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2177_run0 0 0 1 10 (163680793849423) false = box17503_14_gram2177_left := by decide +kernel

private def box17503_14_gram2177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2177_run0 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram2177_right : Option (Grid 11) := box17503_14_gram2177_rightRows.map Grid.ofRows
private theorem box17503_14_gram2177_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2177_run0 0 0 1 10 (163680793849423) true = box17503_14_gram2177_right := by decide +kernel

private def box17503_14_gram2178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2177_left.bind (run row17503Orientation.signs 4 0x91a451a4a081a031))).map Grid.toRows)
private def box17503_14_gram2178_run0 : Option (Grid 11) := box17503_14_gram2178_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2178_run0_eq : (box17503_14_gram2177_left.bind (run row17503Orientation.signs 4 0x91a451a4a081a031)) = box17503_14_gram2178_run0 := by decide +kernel

private theorem box17503_14_gram2178_run : box17503_14_gram2177_left.bind (run row17503Orientation.signs 4 0x91a451a4a081a031) = box17503_14_gram2178_run0 :=
  box17503_14_gram2178_run0_eq

private def box17503_14_gram2178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2178_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram2178_left : Option (Grid 11) := box17503_14_gram2178_leftRows.map Grid.ofRows
private theorem box17503_14_gram2178_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2178_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram2178_left := by decide +kernel

private def box17503_14_gram2178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2178_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram2178_right : Option (Grid 11) := box17503_14_gram2178_rightRows.map Grid.ofRows
private theorem box17503_14_gram2178_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2178_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram2178_right := by decide +kernel

private def box17503_14_gram2179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2178_left.bind (run row17503Orientation.signs 8 0xa285904182a0a28591a4a98182a0a28582a04081a25191a851a884a1))).map Grid.toRows)
private def box17503_14_gram2179_run0 : Option (Grid 11) := box17503_14_gram2179_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2179_run0_eq : (box17503_14_gram2178_left.bind (run row17503Orientation.signs 8 0xa285904182a0a28591a4a98182a0a28582a04081a25191a851a884a1)) = box17503_14_gram2179_run0 := by decide +kernel

private def box17503_14_gram2179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2179_run0.bind (run row17503Orientation.signs 6 0xa285904182a0a28591a4a981))).map Grid.toRows)
private def box17503_14_gram2179_run8 : Option (Grid 11) := box17503_14_gram2179_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2179_run8_eq : (box17503_14_gram2179_run0.bind (run row17503Orientation.signs 6 0xa285904182a0a28591a4a981)) = box17503_14_gram2179_run8 := by decide +kernel

private theorem box17503_14_gram2179_run : box17503_14_gram2178_left.bind (run row17503Orientation.signs 14 0xa285904182a0a28591a4a98182a0a28582a04081a25191a851a884a1) = box17503_14_gram2179_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa285904182a0a28591a4a98182a0a28582a04081a25191a851a884a1 box17503_14_gram2179_run0_eq (box17503_14_gram2179_run8_eq)

private def box17503_14_gram2179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2179_run8 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram2179_left : Option (Grid 11) := box17503_14_gram2179_leftRows.map Grid.ofRows
private theorem box17503_14_gram2179_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2179_run8 0 0 1 8 (116816701597386) false = box17503_14_gram2179_left := by decide +kernel

private def box17503_14_gram2179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2179_run8 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram2179_right : Option (Grid 11) := box17503_14_gram2179_rightRows.map Grid.ofRows
private theorem box17503_14_gram2179_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2179_run8 0 0 1 8 (116816701597386) true = box17503_14_gram2179_right := by decide +kernel

private def box17503_14_gram2180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2179_left.bind (run row17503Orientation.signs 8 0xa092905292a1908121a09180a940a920a2859184905292a1a9819081408184a082a021a0958050a8918484a1a08190818031))).map Grid.toRows)
private def box17503_14_gram2180_run0 : Option (Grid 11) := box17503_14_gram2180_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2180_run0_eq : (box17503_14_gram2179_left.bind (run row17503Orientation.signs 8 0xa092905292a1908121a09180a940a920a2859184905292a1a9819081408184a082a021a0958050a8918484a1a08190818031)) = box17503_14_gram2180_run0 := by decide +kernel

private def box17503_14_gram2180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2180_run0.bind (run row17503Orientation.signs 8 0xa092905292a1908121a09180a940a920a2859184905292a1a9819081408184a082a0))).map Grid.toRows)
private def box17503_14_gram2180_run8 : Option (Grid 11) := box17503_14_gram2180_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2180_run8_eq : (box17503_14_gram2180_run0.bind (run row17503Orientation.signs 8 0xa092905292a1908121a09180a940a920a2859184905292a1a9819081408184a082a0)) = box17503_14_gram2180_run8 := by decide +kernel

private def box17503_14_gram2180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2180_run8.bind (run row17503Orientation.signs 8 0xa092905292a1908121a09180a940a920a285))).map Grid.toRows)
private def box17503_14_gram2180_run16 : Option (Grid 11) := box17503_14_gram2180_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2180_run16_eq : (box17503_14_gram2180_run8.bind (run row17503Orientation.signs 8 0xa092905292a1908121a09180a940a920a285)) = box17503_14_gram2180_run16 := by decide +kernel

private def box17503_14_gram2180_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2180_run16.bind (run row17503Orientation.signs 1 0xa092))).map Grid.toRows)
private def box17503_14_gram2180_run24 : Option (Grid 11) := box17503_14_gram2180_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2180_run24_eq : (box17503_14_gram2180_run16.bind (run row17503Orientation.signs 1 0xa092)) = box17503_14_gram2180_run24 := by decide +kernel

private theorem box17503_14_gram2180_run : box17503_14_gram2179_left.bind (run row17503Orientation.signs 25 0xa092905292a1908121a09180a940a920a2859184905292a1a9819081408184a082a021a0958050a8918484a1a08190818031) = box17503_14_gram2180_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa092905292a1908121a09180a940a920a2859184905292a1a9819081408184a082a021a0958050a8918484a1a08190818031 box17503_14_gram2180_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa092905292a1908121a09180a940a920a2859184905292a1a9819081408184a082a0 box17503_14_gram2180_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa092905292a1908121a09180a940a920a285 box17503_14_gram2180_run16_eq (box17503_14_gram2180_run24_eq)))

def box17503_14_gram2180 : Tree 11 := .close 25 0xa092905292a1908121a09180a940a920a2859184905292a1a9819081408184a082a021a0958050a8918484a1a08190818031
private theorem box17503_14_gram2180_checked : box17503_14_gram2180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2179_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2180_run (by decide +kernel)

private def box17503_14_gram2181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2179_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28591a4a943954354a19381438182a021a053a891a850a891a4a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_14_gram2181_run0 : Option (Grid 11) := box17503_14_gram2181_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2181_run0_eq : (box17503_14_gram2179_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28591a4a943954354a19381438182a021a053a891a850a891a4a94384a1a38193814381a0818031)) = box17503_14_gram2181_run0 := by decide +kernel

private def box17503_14_gram2181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2181_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28591a4a943954354a19381438182a021a053a891a850a8))).map Grid.toRows)
private def box17503_14_gram2181_run8 : Option (Grid 11) := box17503_14_gram2181_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2181_run8_eq : (box17503_14_gram2181_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28591a4a943954354a19381438182a021a053a891a850a8)) = box17503_14_gram2181_run8 := by decide +kernel

private def box17503_14_gram2181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2181_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28591a4a9439543))).map Grid.toRows)
private def box17503_14_gram2181_run16 : Option (Grid 11) := box17503_14_gram2181_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2181_run16_eq : (box17503_14_gram2181_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a28591a4a9439543)) = box17503_14_gram2181_run16 := by decide +kernel

private theorem box17503_14_gram2181_run : box17503_14_gram2179_right.bind (run row17503Orientation.signs 24 0x809490a2905292a1a28591a4a943954354a19381438182a021a053a891a850a891a4a94384a1a38193814381a0818031) = box17503_14_gram2181_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490a2905292a1a28591a4a943954354a19381438182a021a053a891a850a891a4a94384a1a38193814381a0818031 box17503_14_gram2181_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1a28591a4a943954354a19381438182a021a053a891a850a8 box17503_14_gram2181_run8_eq (box17503_14_gram2181_run16_eq))

def box17503_14_gram2181 : Tree 11 := .close 24 0x809490a2905292a1a28591a4a943954354a19381438182a021a053a891a850a891a4a94384a1a38193814381a0818031
private theorem box17503_14_gram2181_checked : box17503_14_gram2181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2179_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2181_run (by decide +kernel)

def box17503_14_gram2179 : Tree 11 := .split 14 0xa285904182a0a28591a4a98182a0a28582a04081a25191a851a884a1 1 8 (116816701597386) box17503_14_gram2180 box17503_14_gram2181
private theorem box17503_14_gram2179_checked : box17503_14_gram2179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2178_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2179_run box17503_14_gram2179_left_eq box17503_14_gram2179_right_eq box17503_14_gram2180_checked box17503_14_gram2181_checked

private def box17503_14_gram2182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2178_right.bind (run row17503Orientation.signs 8 0x9041408184a0a28582a0a28582a0a28582a04081a25151a8a081))).map Grid.toRows)
private def box17503_14_gram2182_run0 : Option (Grid 11) := box17503_14_gram2182_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2182_run0_eq : (box17503_14_gram2178_right.bind (run row17503Orientation.signs 8 0x9041408184a0a28582a0a28582a0a28582a04081a25151a8a081)) = box17503_14_gram2182_run0 := by decide +kernel

private def box17503_14_gram2182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2182_run0.bind (run row17503Orientation.signs 5 0x9041408184a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2182_run8 : Option (Grid 11) := box17503_14_gram2182_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2182_run8_eq : (box17503_14_gram2182_run0.bind (run row17503Orientation.signs 5 0x9041408184a0a28582a0)) = box17503_14_gram2182_run8 := by decide +kernel

private theorem box17503_14_gram2182_run : box17503_14_gram2178_right.bind (run row17503Orientation.signs 13 0x9041408184a0a28582a0a28582a0a28582a04081a25151a8a081) = box17503_14_gram2182_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9041408184a0a28582a0a28582a0a28582a04081a25151a8a081 box17503_14_gram2182_run0_eq (box17503_14_gram2182_run8_eq)

private def box17503_14_gram2182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2182_run8 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram2182_left : Option (Grid 11) := box17503_14_gram2182_leftRows.map Grid.ofRows
private theorem box17503_14_gram2182_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2182_run8 0 0 1 8 (116816701597386) false = box17503_14_gram2182_left := by decide +kernel

private def box17503_14_gram2182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2182_run8 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram2182_right : Option (Grid 11) := box17503_14_gram2182_rightRows.map Grid.ofRows
private theorem box17503_14_gram2182_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2182_run8 0 0 1 8 (116816701597386) true = box17503_14_gram2182_right := by decide +kernel

private def box17503_14_gram2183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2182_left.bind (run row17503Orientation.signs 8 0x84104098905292a1a98184a021a0958050a89184908484a1a0818031))).map Grid.toRows)
private def box17503_14_gram2183_run0 : Option (Grid 11) := box17503_14_gram2183_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2183_run0_eq : (box17503_14_gram2182_left.bind (run row17503Orientation.signs 8 0x84104098905292a1a98184a021a0958050a89184908484a1a0818031)) = box17503_14_gram2183_run0 := by decide +kernel

private def box17503_14_gram2183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2183_run0.bind (run row17503Orientation.signs 6 0x84104098905292a1a98184a0))).map Grid.toRows)
private def box17503_14_gram2183_run8 : Option (Grid 11) := box17503_14_gram2183_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2183_run8_eq : (box17503_14_gram2183_run0.bind (run row17503Orientation.signs 6 0x84104098905292a1a98184a0)) = box17503_14_gram2183_run8 := by decide +kernel

private theorem box17503_14_gram2183_run : box17503_14_gram2182_left.bind (run row17503Orientation.signs 14 0x84104098905292a1a98184a021a0958050a89184908484a1a0818031) = box17503_14_gram2183_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x84104098905292a1a98184a021a0958050a89184908484a1a0818031 box17503_14_gram2183_run0_eq (box17503_14_gram2183_run8_eq)

def box17503_14_gram2183 : Tree 11 := .close 14 0x84104098905292a1a98184a021a0958050a89184908484a1a0818031
private theorem box17503_14_gram2183_checked : box17503_14_gram2183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2182_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2183_run (by decide +kernel)

private def box17503_14_gram2184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2182_right.bind (run row17503Orientation.signs 8 0x809490a290529285a943954354a1a9819381438182a053a891a851a850a8918484a1a38140818031))).map Grid.toRows)
private def box17503_14_gram2184_run0 : Option (Grid 11) := box17503_14_gram2184_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2184_run0_eq : (box17503_14_gram2182_right.bind (run row17503Orientation.signs 8 0x809490a290529285a943954354a1a9819381438182a053a891a851a850a8918484a1a38140818031)) = box17503_14_gram2184_run0 := by decide +kernel

private def box17503_14_gram2184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2184_run0.bind (run row17503Orientation.signs 8 0x809490a290529285a943954354a1a9819381438182a053a8))).map Grid.toRows)
private def box17503_14_gram2184_run8 : Option (Grid 11) := box17503_14_gram2184_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2184_run8_eq : (box17503_14_gram2184_run0.bind (run row17503Orientation.signs 8 0x809490a290529285a943954354a1a9819381438182a053a8)) = box17503_14_gram2184_run8 := by decide +kernel

private def box17503_14_gram2184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2184_run8.bind (run row17503Orientation.signs 4 0x809490a290529285))).map Grid.toRows)
private def box17503_14_gram2184_run16 : Option (Grid 11) := box17503_14_gram2184_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2184_run16_eq : (box17503_14_gram2184_run8.bind (run row17503Orientation.signs 4 0x809490a290529285)) = box17503_14_gram2184_run16 := by decide +kernel

private theorem box17503_14_gram2184_run : box17503_14_gram2182_right.bind (run row17503Orientation.signs 20 0x809490a290529285a943954354a1a9819381438182a053a891a851a850a8918484a1a38140818031) = box17503_14_gram2184_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a290529285a943954354a1a9819381438182a053a891a851a850a8918484a1a38140818031 box17503_14_gram2184_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a290529285a943954354a1a9819381438182a053a8 box17503_14_gram2184_run8_eq (box17503_14_gram2184_run16_eq))

def box17503_14_gram2184 : Tree 11 := .close 20 0x809490a290529285a943954354a1a9819381438182a053a891a851a850a8918484a1a38140818031
private theorem box17503_14_gram2184_checked : box17503_14_gram2184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2182_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2184_run (by decide +kernel)

def box17503_14_gram2182 : Tree 11 := .split 13 0x9041408184a0a28582a0a28582a0a28582a04081a25151a8a081 1 8 (116816701597386) box17503_14_gram2183 box17503_14_gram2184
private theorem box17503_14_gram2182_checked : box17503_14_gram2182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2178_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2182_run box17503_14_gram2182_left_eq box17503_14_gram2182_right_eq box17503_14_gram2183_checked box17503_14_gram2184_checked

def box17503_14_gram2178 : Tree 11 := .split 4 0x91a451a4a081a031 8 10 (-89710961707705) box17503_14_gram2179 box17503_14_gram2182
private theorem box17503_14_gram2178_checked : box17503_14_gram2178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2177_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2178_run box17503_14_gram2178_left_eq box17503_14_gram2178_right_eq box17503_14_gram2179_checked box17503_14_gram2182_checked

private def box17503_14_gram2185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2177_right.bind (run row17503Orientation.signs 7 0x91a451a4a98191a4a98191a4a041))).map Grid.toRows)
private def box17503_14_gram2185_run0 : Option (Grid 11) := box17503_14_gram2185_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2185_run0_eq : (box17503_14_gram2177_right.bind (run row17503Orientation.signs 7 0x91a451a4a98191a4a98191a4a041)) = box17503_14_gram2185_run0 := by decide +kernel

private theorem box17503_14_gram2185_run : box17503_14_gram2177_right.bind (run row17503Orientation.signs 7 0x91a451a4a98191a4a98191a4a041) = box17503_14_gram2185_run0 :=
  box17503_14_gram2185_run0_eq

private def box17503_14_gram2185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2185_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram2185_left : Option (Grid 11) := box17503_14_gram2185_leftRows.map Grid.ofRows
private theorem box17503_14_gram2185_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2185_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram2185_left := by decide +kernel

private def box17503_14_gram2185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2185_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram2185_right : Option (Grid 11) := box17503_14_gram2185_rightRows.map Grid.ofRows
private theorem box17503_14_gram2185_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2185_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram2185_right := by decide +kernel

private def box17503_14_gram2186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2185_left.bind (run row17503Orientation.signs 6 0x54a153a851a886a787a184a1))).map Grid.toRows)
private def box17503_14_gram2186_run0 : Option (Grid 11) := box17503_14_gram2186_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2186_run0_eq : (box17503_14_gram2185_left.bind (run row17503Orientation.signs 6 0x54a153a851a886a787a184a1)) = box17503_14_gram2186_run0 := by decide +kernel

private theorem box17503_14_gram2186_run : box17503_14_gram2185_left.bind (run row17503Orientation.signs 6 0x54a153a851a886a787a184a1) = box17503_14_gram2186_run0 :=
  box17503_14_gram2186_run0_eq

private def box17503_14_gram2186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2186_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram2186_left : Option (Grid 11) := box17503_14_gram2186_leftRows.map Grid.ofRows
private theorem box17503_14_gram2186_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2186_run0 0 0 1 8 (116816701597386) false = box17503_14_gram2186_left := by decide +kernel

private def box17503_14_gram2186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2186_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram2186_right : Option (Grid 11) := box17503_14_gram2186_rightRows.map Grid.ofRows
private theorem box17503_14_gram2186_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2186_run0 0 0 1 8 (116816701597386) true = box17503_14_gram2186_right := by decide +kernel

private def box17503_14_gram2187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2186_left.bind (run row17503Orientation.signs 8 0x50424296928582a042a06480a2859543605254a193814381408182a0a25053a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2187_run0 : Option (Grid 11) := box17503_14_gram2187_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2187_run0_eq : (box17503_14_gram2186_left.bind (run row17503Orientation.signs 8 0x50424296928582a042a06480a2859543605254a193814381408182a0a25053a851a850a884a1a381a0818031)) = box17503_14_gram2187_run0 := by decide +kernel

private def box17503_14_gram2187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2187_run0.bind (run row17503Orientation.signs 8 0x50424296928582a042a06480a2859543605254a193814381408182a0))).map Grid.toRows)
private def box17503_14_gram2187_run8 : Option (Grid 11) := box17503_14_gram2187_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2187_run8_eq : (box17503_14_gram2187_run0.bind (run row17503Orientation.signs 8 0x50424296928582a042a06480a2859543605254a193814381408182a0)) = box17503_14_gram2187_run8 := by decide +kernel

private def box17503_14_gram2187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2187_run8.bind (run row17503Orientation.signs 6 0x50424296928582a042a06480))).map Grid.toRows)
private def box17503_14_gram2187_run16 : Option (Grid 11) := box17503_14_gram2187_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2187_run16_eq : (box17503_14_gram2187_run8.bind (run row17503Orientation.signs 6 0x50424296928582a042a06480)) = box17503_14_gram2187_run16 := by decide +kernel

private theorem box17503_14_gram2187_run : box17503_14_gram2186_left.bind (run row17503Orientation.signs 22 0x50424296928582a042a06480a2859543605254a193814381408182a0a25053a851a850a884a1a381a0818031) = box17503_14_gram2187_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x50424296928582a042a06480a2859543605254a193814381408182a0a25053a851a850a884a1a381a0818031 box17503_14_gram2187_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x50424296928582a042a06480a2859543605254a193814381408182a0 box17503_14_gram2187_run8_eq (box17503_14_gram2187_run16_eq))

def box17503_14_gram2187 : Tree 11 := .close 22 0x50424296928582a042a06480a2859543605254a193814381408182a0a25053a851a850a884a1a381a0818031
private theorem box17503_14_gram2187_checked : box17503_14_gram2187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2186_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2187_run (by decide +kernel)

private def box17503_14_gram2188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2186_right.bind (run row17503Orientation.signs 8 0x108551a4543232404296928582a0648095a8a9439543605254a1938143814081a2514251215053a891a851a850a886a791a454a3a94387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_14_gram2188_run0 : Option (Grid 11) := box17503_14_gram2188_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2188_run0_eq : (box17503_14_gram2186_right.bind (run row17503Orientation.signs 8 0x108551a4543232404296928582a0648095a8a9439543605254a1938143814081a2514251215053a891a851a850a886a791a454a3a94387a184a1a38193814381a0818031)) = box17503_14_gram2188_run0 := by decide +kernel

private def box17503_14_gram2188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2188_run0.bind (run row17503Orientation.signs 8 0x108551a4543232404296928582a0648095a8a9439543605254a1938143814081a2514251215053a891a851a850a886a791a454a3))).map Grid.toRows)
private def box17503_14_gram2188_run8 : Option (Grid 11) := box17503_14_gram2188_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2188_run8_eq : (box17503_14_gram2188_run0.bind (run row17503Orientation.signs 8 0x108551a4543232404296928582a0648095a8a9439543605254a1938143814081a2514251215053a891a851a850a886a791a454a3)) = box17503_14_gram2188_run8 := by decide +kernel

private def box17503_14_gram2188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2188_run8.bind (run row17503Orientation.signs 8 0x108551a4543232404296928582a0648095a8a9439543605254a1938143814081a2514251))).map Grid.toRows)
private def box17503_14_gram2188_run16 : Option (Grid 11) := box17503_14_gram2188_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2188_run16_eq : (box17503_14_gram2188_run8.bind (run row17503Orientation.signs 8 0x108551a4543232404296928582a0648095a8a9439543605254a1938143814081a2514251)) = box17503_14_gram2188_run16 := by decide +kernel

private def box17503_14_gram2188_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2188_run16.bind (run row17503Orientation.signs 8 0x108551a4543232404296928582a0648095a8a943))).map Grid.toRows)
private def box17503_14_gram2188_run24 : Option (Grid 11) := box17503_14_gram2188_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2188_run24_eq : (box17503_14_gram2188_run16.bind (run row17503Orientation.signs 8 0x108551a4543232404296928582a0648095a8a943)) = box17503_14_gram2188_run24 := by decide +kernel

private def box17503_14_gram2188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2188_run24.bind (run row17503Orientation.signs 2 0x108551a4))).map Grid.toRows)
private def box17503_14_gram2188_run32 : Option (Grid 11) := box17503_14_gram2188_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2188_run32_eq : (box17503_14_gram2188_run24.bind (run row17503Orientation.signs 2 0x108551a4)) = box17503_14_gram2188_run32 := by decide +kernel

private theorem box17503_14_gram2188_run : box17503_14_gram2186_right.bind (run row17503Orientation.signs 34 0x108551a4543232404296928582a0648095a8a9439543605254a1938143814081a2514251215053a891a851a850a886a791a454a3a94387a184a1a38193814381a0818031) = box17503_14_gram2188_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x108551a4543232404296928582a0648095a8a9439543605254a1938143814081a2514251215053a891a851a850a886a791a454a3a94387a184a1a38193814381a0818031 box17503_14_gram2188_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x108551a4543232404296928582a0648095a8a9439543605254a1938143814081a2514251215053a891a851a850a886a791a454a3 box17503_14_gram2188_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x108551a4543232404296928582a0648095a8a9439543605254a1938143814081a2514251 box17503_14_gram2188_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x108551a4543232404296928582a0648095a8a943 box17503_14_gram2188_run24_eq (box17503_14_gram2188_run32_eq))))

def box17503_14_gram2188 : Tree 11 := .close 34 0x108551a4543232404296928582a0648095a8a9439543605254a1938143814081a2514251215053a891a851a850a886a791a454a3a94387a184a1a38193814381a0818031
private theorem box17503_14_gram2188_checked : box17503_14_gram2188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2186_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2188_run (by decide +kernel)

def box17503_14_gram2186 : Tree 11 := .split 6 0x54a153a851a886a787a184a1 1 8 (116816701597386) box17503_14_gram2187 box17503_14_gram2188
private theorem box17503_14_gram2186_checked : box17503_14_gram2186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2185_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2186_run box17503_14_gram2186_left_eq box17503_14_gram2186_right_eq box17503_14_gram2187_checked box17503_14_gram2188_checked

private def box17503_14_gram2189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2185_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a04081a25151a884a1a081))).map Grid.toRows)
private def box17503_14_gram2189_run0 : Option (Grid 11) := box17503_14_gram2189_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2189_run0_eq : (box17503_14_gram2185_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a04081a25151a884a1a081)) = box17503_14_gram2189_run0 := by decide +kernel

private def box17503_14_gram2189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2189_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2189_run8 : Option (Grid 11) := box17503_14_gram2189_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2189_run8_eq : (box17503_14_gram2189_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_14_gram2189_run8 := by decide +kernel

private theorem box17503_14_gram2189_run : box17503_14_gram2185_right.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a285904182a04081a25151a884a1a081) = box17503_14_gram2189_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a285904182a04081a25151a884a1a081 box17503_14_gram2189_run0_eq (box17503_14_gram2189_run8_eq)

private def box17503_14_gram2189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2189_run8 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram2189_left : Option (Grid 11) := box17503_14_gram2189_leftRows.map Grid.ofRows
private theorem box17503_14_gram2189_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2189_run8 0 0 1 8 (116816701597386) false = box17503_14_gram2189_left := by decide +kernel

private def box17503_14_gram2189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2189_run8 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram2189_right : Option (Grid 11) := box17503_14_gram2189_rightRows.map Grid.ofRows
private theorem box17503_14_gram2189_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2189_run8 0 0 1 8 (116816701597386) true = box17503_14_gram2189_right := by decide +kernel

private def box17503_14_gram2190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2189_left.bind (run row17503Orientation.signs 8 0xa19491a221a0a920a2859285a94395439062605254a192a193814381908182a021a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2190_run0 : Option (Grid 11) := box17503_14_gram2190_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2190_run0_eq : (box17503_14_gram2189_left.bind (run row17503Orientation.signs 8 0xa19491a221a0a920a2859285a94395439062605254a192a193814381908182a021a053a851a850a8918484a1a381a0818031)) = box17503_14_gram2190_run0 := by decide +kernel

private def box17503_14_gram2190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2190_run0.bind (run row17503Orientation.signs 8 0xa19491a221a0a920a2859285a94395439062605254a192a193814381908182a021a0))).map Grid.toRows)
private def box17503_14_gram2190_run8 : Option (Grid 11) := box17503_14_gram2190_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2190_run8_eq : (box17503_14_gram2190_run0.bind (run row17503Orientation.signs 8 0xa19491a221a0a920a2859285a94395439062605254a192a193814381908182a021a0)) = box17503_14_gram2190_run8 := by decide +kernel

private def box17503_14_gram2190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2190_run8.bind (run row17503Orientation.signs 8 0xa19491a221a0a920a2859285a94395439062))).map Grid.toRows)
private def box17503_14_gram2190_run16 : Option (Grid 11) := box17503_14_gram2190_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2190_run16_eq : (box17503_14_gram2190_run8.bind (run row17503Orientation.signs 8 0xa19491a221a0a920a2859285a94395439062)) = box17503_14_gram2190_run16 := by decide +kernel

private def box17503_14_gram2190_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2190_run16.bind (run row17503Orientation.signs 1 0xa194))).map Grid.toRows)
private def box17503_14_gram2190_run24 : Option (Grid 11) := box17503_14_gram2190_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2190_run24_eq : (box17503_14_gram2190_run16.bind (run row17503Orientation.signs 1 0xa194)) = box17503_14_gram2190_run24 := by decide +kernel

private theorem box17503_14_gram2190_run : box17503_14_gram2189_left.bind (run row17503Orientation.signs 25 0xa19491a221a0a920a2859285a94395439062605254a192a193814381908182a021a053a851a850a8918484a1a381a0818031) = box17503_14_gram2190_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa19491a221a0a920a2859285a94395439062605254a192a193814381908182a021a053a851a850a8918484a1a381a0818031 box17503_14_gram2190_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa19491a221a0a920a2859285a94395439062605254a192a193814381908182a021a0 box17503_14_gram2190_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa19491a221a0a920a2859285a94395439062 box17503_14_gram2190_run16_eq (box17503_14_gram2190_run24_eq)))

def box17503_14_gram2190 : Tree 11 := .close 25 0xa19491a221a0a920a2859285a94395439062605254a192a193814381908182a021a053a851a850a8918484a1a381a0818031
private theorem box17503_14_gram2190_checked : box17503_14_gram2190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2189_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2190_run (by decide +kernel)

private def box17503_14_gram2191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2189_right.bind (run row17503Orientation.signs 8 0xa0929052a042504242a1908121a0a2404296928591a4648095a8a285a9439543605254a193814381408182a053a891a851a850a886a787a184a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2191_run0 : Option (Grid 11) := box17503_14_gram2191_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2191_run0_eq : (box17503_14_gram2189_right.bind (run row17503Orientation.signs 8 0xa0929052a042504242a1908121a0a2404296928591a4648095a8a285a9439543605254a193814381408182a053a891a851a850a886a787a184a1a381a0818031)) = box17503_14_gram2191_run0 := by decide +kernel

private def box17503_14_gram2191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2191_run0.bind (run row17503Orientation.signs 8 0xa0929052a042504242a1908121a0a2404296928591a4648095a8a285a9439543605254a193814381408182a053a891a8))).map Grid.toRows)
private def box17503_14_gram2191_run8 : Option (Grid 11) := box17503_14_gram2191_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2191_run8_eq : (box17503_14_gram2191_run0.bind (run row17503Orientation.signs 8 0xa0929052a042504242a1908121a0a2404296928591a4648095a8a285a9439543605254a193814381408182a053a891a8)) = box17503_14_gram2191_run8 := by decide +kernel

private def box17503_14_gram2191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2191_run8.bind (run row17503Orientation.signs 8 0xa0929052a042504242a1908121a0a2404296928591a4648095a8a285a9439543))).map Grid.toRows)
private def box17503_14_gram2191_run16 : Option (Grid 11) := box17503_14_gram2191_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2191_run16_eq : (box17503_14_gram2191_run8.bind (run row17503Orientation.signs 8 0xa0929052a042504242a1908121a0a2404296928591a4648095a8a285a9439543)) = box17503_14_gram2191_run16 := by decide +kernel

private def box17503_14_gram2191_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2191_run16.bind (run row17503Orientation.signs 8 0xa0929052a042504242a1908121a0a240))).map Grid.toRows)
private def box17503_14_gram2191_run24 : Option (Grid 11) := box17503_14_gram2191_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2191_run24_eq : (box17503_14_gram2191_run16.bind (run row17503Orientation.signs 8 0xa0929052a042504242a1908121a0a240)) = box17503_14_gram2191_run24 := by decide +kernel

private theorem box17503_14_gram2191_run : box17503_14_gram2189_right.bind (run row17503Orientation.signs 32 0xa0929052a042504242a1908121a0a2404296928591a4648095a8a285a9439543605254a193814381408182a053a891a851a850a886a787a184a1a381a0818031) = box17503_14_gram2191_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa0929052a042504242a1908121a0a2404296928591a4648095a8a285a9439543605254a193814381408182a053a891a851a850a886a787a184a1a381a0818031 box17503_14_gram2191_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa0929052a042504242a1908121a0a2404296928591a4648095a8a285a9439543605254a193814381408182a053a891a8 box17503_14_gram2191_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa0929052a042504242a1908121a0a2404296928591a4648095a8a285a9439543 box17503_14_gram2191_run16_eq (box17503_14_gram2191_run24_eq)))

def box17503_14_gram2191 : Tree 11 := .close 32 0xa0929052a042504242a1908121a0a2404296928591a4648095a8a285a9439543605254a193814381408182a053a891a851a850a886a787a184a1a381a0818031
private theorem box17503_14_gram2191_checked : box17503_14_gram2191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2189_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2191_run (by decide +kernel)

def box17503_14_gram2189 : Tree 11 := .split 12 0xa28582a0a28582a0a285904182a04081a25151a884a1a081 1 8 (116816701597386) box17503_14_gram2190 box17503_14_gram2191
private theorem box17503_14_gram2189_checked : box17503_14_gram2189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2185_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2189_run box17503_14_gram2189_left_eq box17503_14_gram2189_right_eq box17503_14_gram2190_checked box17503_14_gram2191_checked

def box17503_14_gram2185 : Tree 11 := .split 7 0x91a451a4a98191a4a98191a4a041 8 10 (-89710961707705) box17503_14_gram2186 box17503_14_gram2189
private theorem box17503_14_gram2185_checked : box17503_14_gram2185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2177_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2185_run box17503_14_gram2185_left_eq box17503_14_gram2185_right_eq box17503_14_gram2186_checked box17503_14_gram2189_checked

def box17503_14_gram2177 : Tree 11 := .split 1 0x8031 1 10 (163680793849423) box17503_14_gram2178 box17503_14_gram2185
private theorem box17503_14_gram2177_checked : box17503_14_gram2177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2176_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2177_run box17503_14_gram2177_left_eq box17503_14_gram2177_right_eq box17503_14_gram2178_checked box17503_14_gram2185_checked

private def box17503_14_gram2192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2176_right.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_14_gram2192_run0 : Option (Grid 11) := box17503_14_gram2192_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2192_run0_eq : (box17503_14_gram2176_right.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_14_gram2192_run0 := by decide +kernel

private theorem box17503_14_gram2192_run : box17503_14_gram2176_right.bind (run row17503Orientation.signs 2 0x93818031) = box17503_14_gram2192_run0 :=
  box17503_14_gram2192_run0_eq

private def box17503_14_gram2192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2192_run0 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram2192_left : Option (Grid 11) := box17503_14_gram2192_leftRows.map Grid.ofRows
private theorem box17503_14_gram2192_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2192_run0 0 0 1 10 (163680793849423) false = box17503_14_gram2192_left := by decide +kernel

private def box17503_14_gram2192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2192_run0 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram2192_right : Option (Grid 11) := box17503_14_gram2192_rightRows.map Grid.ofRows
private theorem box17503_14_gram2192_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2192_run0 0 0 1 10 (163680793849423) true = box17503_14_gram2192_right := by decide +kernel

private def box17503_14_gram2193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2192_left.bind (run row17503Orientation.signs 3 0x91a451a4a031))).map Grid.toRows)
private def box17503_14_gram2193_run0 : Option (Grid 11) := box17503_14_gram2193_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2193_run0_eq : (box17503_14_gram2192_left.bind (run row17503Orientation.signs 3 0x91a451a4a031)) = box17503_14_gram2193_run0 := by decide +kernel

private theorem box17503_14_gram2193_run : box17503_14_gram2192_left.bind (run row17503Orientation.signs 3 0x91a451a4a031) = box17503_14_gram2193_run0 :=
  box17503_14_gram2193_run0_eq

private def box17503_14_gram2193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2193_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram2193_left : Option (Grid 11) := box17503_14_gram2193_leftRows.map Grid.ofRows
private theorem box17503_14_gram2193_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2193_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram2193_left := by decide +kernel

private def box17503_14_gram2193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2193_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram2193_right : Option (Grid 11) := box17503_14_gram2193_rightRows.map Grid.ofRows
private theorem box17503_14_gram2193_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2193_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram2193_right := by decide +kernel

private def box17503_14_gram2194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2193_left.bind (run row17503Orientation.signs 8 0x9031503153a891a851a886a791a487a140a1a981a381a081))).map Grid.toRows)
private def box17503_14_gram2194_run0 : Option (Grid 11) := box17503_14_gram2194_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2194_run0_eq : (box17503_14_gram2193_left.bind (run row17503Orientation.signs 8 0x9031503153a891a851a886a791a487a140a1a981a381a081)) = box17503_14_gram2194_run0 := by decide +kernel

private def box17503_14_gram2194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2194_run0.bind (run row17503Orientation.signs 4 0x9031503153a891a8))).map Grid.toRows)
private def box17503_14_gram2194_run8 : Option (Grid 11) := box17503_14_gram2194_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2194_run8_eq : (box17503_14_gram2194_run0.bind (run row17503Orientation.signs 4 0x9031503153a891a8)) = box17503_14_gram2194_run8 := by decide +kernel

private theorem box17503_14_gram2194_run : box17503_14_gram2193_left.bind (run row17503Orientation.signs 12 0x9031503153a891a851a886a791a487a140a1a981a381a081) = box17503_14_gram2194_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9031503153a891a851a886a791a487a140a1a981a381a081 box17503_14_gram2194_run0_eq (box17503_14_gram2194_run8_eq)

private def box17503_14_gram2194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2194_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2194_left : Option (Grid 11) := box17503_14_gram2194_leftRows.map Grid.ofRows
private theorem box17503_14_gram2194_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2194_run8 0 0 1 8 (140773561118213) false = box17503_14_gram2194_left := by decide +kernel

private def box17503_14_gram2194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2194_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2194_right : Option (Grid 11) := box17503_14_gram2194_rightRows.map Grid.ofRows
private theorem box17503_14_gram2194_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2194_run8 0 0 1 8 (140773561118213) true = box17503_14_gram2194_right := by decide +kernel

private def box17503_14_gram2195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2194_left.bind (run row17503Orientation.signs 8 0x95a8a285a9439381908182a0a28582a091a4a9439543605254a193814381a25151a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2195_run0 : Option (Grid 11) := box17503_14_gram2195_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2195_run0_eq : (box17503_14_gram2194_left.bind (run row17503Orientation.signs 8 0x95a8a285a9439381908182a0a28582a091a4a9439543605254a193814381a25151a850a884a1a381a0818031)) = box17503_14_gram2195_run0 := by decide +kernel

private def box17503_14_gram2195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2195_run0.bind (run row17503Orientation.signs 8 0x95a8a285a9439381908182a0a28582a091a4a9439543605254a19381))).map Grid.toRows)
private def box17503_14_gram2195_run8 : Option (Grid 11) := box17503_14_gram2195_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2195_run8_eq : (box17503_14_gram2195_run0.bind (run row17503Orientation.signs 8 0x95a8a285a9439381908182a0a28582a091a4a9439543605254a19381)) = box17503_14_gram2195_run8 := by decide +kernel

private def box17503_14_gram2195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2195_run8.bind (run row17503Orientation.signs 6 0x95a8a285a9439381908182a0))).map Grid.toRows)
private def box17503_14_gram2195_run16 : Option (Grid 11) := box17503_14_gram2195_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2195_run16_eq : (box17503_14_gram2195_run8.bind (run row17503Orientation.signs 6 0x95a8a285a9439381908182a0)) = box17503_14_gram2195_run16 := by decide +kernel

private theorem box17503_14_gram2195_run : box17503_14_gram2194_left.bind (run row17503Orientation.signs 22 0x95a8a285a9439381908182a0a28582a091a4a9439543605254a193814381a25151a850a884a1a381a0818031) = box17503_14_gram2195_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x95a8a285a9439381908182a0a28582a091a4a9439543605254a193814381a25151a850a884a1a381a0818031 box17503_14_gram2195_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x95a8a285a9439381908182a0a28582a091a4a9439543605254a19381 box17503_14_gram2195_run8_eq (box17503_14_gram2195_run16_eq))

private def box17503_14_gram2195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2195_run16 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2195_left : Option (Grid 11) := box17503_14_gram2195_leftRows.map Grid.ofRows
private theorem box17503_14_gram2195_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2195_run16 0 0 1 10 (157516641170946) false = box17503_14_gram2195_left := by decide +kernel

private def box17503_14_gram2195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2195_run16 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2195_right : Option (Grid 11) := box17503_14_gram2195_rightRows.map Grid.ofRows
private theorem box17503_14_gram2195_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2195_run16 0 0 1 10 (157516641170946) true = box17503_14_gram2195_right := by decide +kernel

private def box17503_14_gram2196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2195_left.bind (run row17503Orientation.signs 8 0x9052504292a19081425191802130a920321032a94296a28591a4a943905254a192a1938143819081408182a021a06480918051a850a891a4a943905284a192a140a1a381a08121a0))).map Grid.toRows)
private def box17503_14_gram2196_run0 : Option (Grid 11) := box17503_14_gram2196_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2196_run0_eq : (box17503_14_gram2195_left.bind (run row17503Orientation.signs 8 0x9052504292a19081425191802130a920321032a94296a28591a4a943905254a192a1938143819081408182a021a06480918051a850a891a4a943905284a192a140a1a381a08121a0)) = box17503_14_gram2196_run0 := by decide +kernel

private def box17503_14_gram2196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2196_run0.bind (run row17503Orientation.signs 8 0x9052504292a19081425191802130a920321032a94296a28591a4a943905254a192a1938143819081408182a021a06480918051a850a891a4))).map Grid.toRows)
private def box17503_14_gram2196_run8 : Option (Grid 11) := box17503_14_gram2196_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2196_run8_eq : (box17503_14_gram2196_run0.bind (run row17503Orientation.signs 8 0x9052504292a19081425191802130a920321032a94296a28591a4a943905254a192a1938143819081408182a021a06480918051a850a891a4)) = box17503_14_gram2196_run8 := by decide +kernel

private def box17503_14_gram2196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2196_run8.bind (run row17503Orientation.signs 8 0x9052504292a19081425191802130a920321032a94296a28591a4a943905254a192a1938143819081))).map Grid.toRows)
private def box17503_14_gram2196_run16 : Option (Grid 11) := box17503_14_gram2196_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2196_run16_eq : (box17503_14_gram2196_run8.bind (run row17503Orientation.signs 8 0x9052504292a19081425191802130a920321032a94296a28591a4a943905254a192a1938143819081)) = box17503_14_gram2196_run16 := by decide +kernel

private def box17503_14_gram2196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2196_run16.bind (run row17503Orientation.signs 8 0x9052504292a19081425191802130a920321032a94296a285))).map Grid.toRows)
private def box17503_14_gram2196_run24 : Option (Grid 11) := box17503_14_gram2196_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2196_run24_eq : (box17503_14_gram2196_run16.bind (run row17503Orientation.signs 8 0x9052504292a19081425191802130a920321032a94296a285)) = box17503_14_gram2196_run24 := by decide +kernel

private def box17503_14_gram2196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2196_run24.bind (run row17503Orientation.signs 4 0x9052504292a19081))).map Grid.toRows)
private def box17503_14_gram2196_run32 : Option (Grid 11) := box17503_14_gram2196_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2196_run32_eq : (box17503_14_gram2196_run24.bind (run row17503Orientation.signs 4 0x9052504292a19081)) = box17503_14_gram2196_run32 := by decide +kernel

private theorem box17503_14_gram2196_run : box17503_14_gram2195_left.bind (run row17503Orientation.signs 36 0x9052504292a19081425191802130a920321032a94296a28591a4a943905254a192a1938143819081408182a021a06480918051a850a891a4a943905284a192a140a1a381a08121a0) = box17503_14_gram2196_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9052504292a19081425191802130a920321032a94296a28591a4a943905254a192a1938143819081408182a021a06480918051a850a891a4a943905284a192a140a1a381a08121a0 box17503_14_gram2196_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9052504292a19081425191802130a920321032a94296a28591a4a943905254a192a1938143819081408182a021a06480918051a850a891a4 box17503_14_gram2196_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9052504292a19081425191802130a920321032a94296a28591a4a943905254a192a1938143819081 box17503_14_gram2196_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9052504292a19081425191802130a920321032a94296a285 box17503_14_gram2196_run24_eq (box17503_14_gram2196_run32_eq))))

def box17503_14_gram2196 : Tree 11 := .close 36 0x9052504292a19081425191802130a920321032a94296a28591a4a943905254a192a1938143819081408182a021a06480918051a850a891a4a943905284a192a140a1a381a08121a0
private theorem box17503_14_gram2196_checked : box17503_14_gram2196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2195_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2196_run (by decide +kernel)

private def box17503_14_gram2197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2195_right.bind (run row17503Orientation.signs 8 0x504242a1429654a192a121a0648051a850a886a791a4a94387a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2197_run0 : Option (Grid 11) := box17503_14_gram2197_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2197_run0_eq : (box17503_14_gram2195_right.bind (run row17503Orientation.signs 8 0x504242a1429654a192a121a0648051a850a886a791a4a94387a140a1a381a081)) = box17503_14_gram2197_run0 := by decide +kernel

private def box17503_14_gram2197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2197_run0.bind (run row17503Orientation.signs 8 0x504242a1429654a192a121a0648051a8))).map Grid.toRows)
private def box17503_14_gram2197_run8 : Option (Grid 11) := box17503_14_gram2197_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2197_run8_eq : (box17503_14_gram2197_run0.bind (run row17503Orientation.signs 8 0x504242a1429654a192a121a0648051a8)) = box17503_14_gram2197_run8 := by decide +kernel

private theorem box17503_14_gram2197_run : box17503_14_gram2195_right.bind (run row17503Orientation.signs 16 0x504242a1429654a192a121a0648051a850a886a791a4a94387a140a1a381a081) = box17503_14_gram2197_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x504242a1429654a192a121a0648051a850a886a791a4a94387a140a1a381a081 box17503_14_gram2197_run0_eq (box17503_14_gram2197_run8_eq)

def box17503_14_gram2197 : Tree 11 := .close 16 0x504242a1429654a192a121a0648051a850a886a791a4a94387a140a1a381a081
private theorem box17503_14_gram2197_checked : box17503_14_gram2197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2195_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2197_run (by decide +kernel)

def box17503_14_gram2195 : Tree 11 := .split 22 0x95a8a285a9439381908182a0a28582a091a4a9439543605254a193814381a25151a850a884a1a381a0818031 1 10 (157516641170946) box17503_14_gram2196 box17503_14_gram2197
private theorem box17503_14_gram2195_checked : box17503_14_gram2195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2194_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2195_run box17503_14_gram2195_left_eq box17503_14_gram2195_right_eq box17503_14_gram2196_checked box17503_14_gram2197_checked

private def box17503_14_gram2198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2194_right.bind (run row17503Orientation.signs 8 0x8671619464804381867142513210619464802150519891a4605254a18491a94195a891a850a886a795a3718387a184a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram2198_run0 : Option (Grid 11) := box17503_14_gram2198_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2198_run0_eq : (box17503_14_gram2194_right.bind (run row17503Orientation.signs 8 0x8671619464804381867142513210619464802150519891a4605254a18491a94195a891a850a886a795a3718387a184a1a981a3819381a0818031)) = box17503_14_gram2198_run0 := by decide +kernel

private def box17503_14_gram2198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2198_run0.bind (run row17503Orientation.signs 8 0x8671619464804381867142513210619464802150519891a4605254a18491a94195a891a850a886a795a3))).map Grid.toRows)
private def box17503_14_gram2198_run8 : Option (Grid 11) := box17503_14_gram2198_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2198_run8_eq : (box17503_14_gram2198_run0.bind (run row17503Orientation.signs 8 0x8671619464804381867142513210619464802150519891a4605254a18491a94195a891a850a886a795a3)) = box17503_14_gram2198_run8 := by decide +kernel

private def box17503_14_gram2198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2198_run8.bind (run row17503Orientation.signs 8 0x8671619464804381867142513210619464802150519891a46052))).map Grid.toRows)
private def box17503_14_gram2198_run16 : Option (Grid 11) := box17503_14_gram2198_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2198_run16_eq : (box17503_14_gram2198_run8.bind (run row17503Orientation.signs 8 0x8671619464804381867142513210619464802150519891a46052)) = box17503_14_gram2198_run16 := by decide +kernel

private def box17503_14_gram2198_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2198_run16.bind (run row17503Orientation.signs 5 0x86716194648043818671))).map Grid.toRows)
private def box17503_14_gram2198_run24 : Option (Grid 11) := box17503_14_gram2198_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2198_run24_eq : (box17503_14_gram2198_run16.bind (run row17503Orientation.signs 5 0x86716194648043818671)) = box17503_14_gram2198_run24 := by decide +kernel

private theorem box17503_14_gram2198_run : box17503_14_gram2194_right.bind (run row17503Orientation.signs 29 0x8671619464804381867142513210619464802150519891a4605254a18491a94195a891a850a886a795a3718387a184a1a981a3819381a0818031) = box17503_14_gram2198_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8671619464804381867142513210619464802150519891a4605254a18491a94195a891a850a886a795a3718387a184a1a981a3819381a0818031 box17503_14_gram2198_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8671619464804381867142513210619464802150519891a4605254a18491a94195a891a850a886a795a3 box17503_14_gram2198_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8671619464804381867142513210619464802150519891a46052 box17503_14_gram2198_run16_eq (box17503_14_gram2198_run24_eq)))

private def box17503_14_gram2198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2198_run24 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2198_left : Option (Grid 11) := box17503_14_gram2198_leftRows.map Grid.ofRows
private theorem box17503_14_gram2198_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2198_run24 0 0 1 10 (157516641170946) false = box17503_14_gram2198_left := by decide +kernel

private def box17503_14_gram2198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2198_run24 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2198_right : Option (Grid 11) := box17503_14_gram2198_rightRows.map Grid.ofRows
private theorem box17503_14_gram2198_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2198_run24 0 0 1 10 (157516641170946) true = box17503_14_gram2198_right := by decide +kernel

private def box17503_14_gram2199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2198_left.bind (run row17503Orientation.signs 8 0xa08550424296924354a193814381425164802150324051a850a8429684a154a192a140a1a081a251a9416480))).map Grid.toRows)
private def box17503_14_gram2199_run0 : Option (Grid 11) := box17503_14_gram2199_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2199_run0_eq : (box17503_14_gram2198_left.bind (run row17503Orientation.signs 8 0xa08550424296924354a193814381425164802150324051a850a8429684a154a192a140a1a081a251a9416480)) = box17503_14_gram2199_run0 := by decide +kernel

private def box17503_14_gram2199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2199_run0.bind (run row17503Orientation.signs 8 0xa08550424296924354a193814381425164802150324051a850a84296))).map Grid.toRows)
private def box17503_14_gram2199_run8 : Option (Grid 11) := box17503_14_gram2199_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2199_run8_eq : (box17503_14_gram2199_run0.bind (run row17503Orientation.signs 8 0xa08550424296924354a193814381425164802150324051a850a84296)) = box17503_14_gram2199_run8 := by decide +kernel

private def box17503_14_gram2199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2199_run8.bind (run row17503Orientation.signs 6 0xa08550424296924354a19381))).map Grid.toRows)
private def box17503_14_gram2199_run16 : Option (Grid 11) := box17503_14_gram2199_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2199_run16_eq : (box17503_14_gram2199_run8.bind (run row17503Orientation.signs 6 0xa08550424296924354a19381)) = box17503_14_gram2199_run16 := by decide +kernel

private theorem box17503_14_gram2199_run : box17503_14_gram2198_left.bind (run row17503Orientation.signs 22 0xa08550424296924354a193814381425164802150324051a850a8429684a154a192a140a1a081a251a9416480) = box17503_14_gram2199_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa08550424296924354a193814381425164802150324051a850a8429684a154a192a140a1a081a251a9416480 box17503_14_gram2199_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa08550424296924354a193814381425164802150324051a850a84296 box17503_14_gram2199_run8_eq (box17503_14_gram2199_run16_eq))

def box17503_14_gram2199 : Tree 11 := .close 22 0xa08550424296924354a193814381425164802150324051a850a8429684a154a192a140a1a081a251a9416480
private theorem box17503_14_gram2199_checked : box17503_14_gram2199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2198_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2199_run (by decide +kernel)

private def box17503_14_gram2200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2198_right.bind (run row17503Orientation.signs 8 0xa085504254a15198429692a1a2516480215091a851a850a8519891a440a1a081a031))).map Grid.toRows)
private def box17503_14_gram2200_run0 : Option (Grid 11) := box17503_14_gram2200_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2200_run0_eq : (box17503_14_gram2198_right.bind (run row17503Orientation.signs 8 0xa085504254a15198429692a1a2516480215091a851a850a8519891a440a1a081a031)) = box17503_14_gram2200_run0 := by decide +kernel

private def box17503_14_gram2200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2200_run0.bind (run row17503Orientation.signs 8 0xa085504254a15198429692a1a25164802150))).map Grid.toRows)
private def box17503_14_gram2200_run8 : Option (Grid 11) := box17503_14_gram2200_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2200_run8_eq : (box17503_14_gram2200_run0.bind (run row17503Orientation.signs 8 0xa085504254a15198429692a1a25164802150)) = box17503_14_gram2200_run8 := by decide +kernel

private def box17503_14_gram2200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2200_run8.bind (run row17503Orientation.signs 1 0xa085))).map Grid.toRows)
private def box17503_14_gram2200_run16 : Option (Grid 11) := box17503_14_gram2200_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2200_run16_eq : (box17503_14_gram2200_run8.bind (run row17503Orientation.signs 1 0xa085)) = box17503_14_gram2200_run16 := by decide +kernel

private theorem box17503_14_gram2200_run : box17503_14_gram2198_right.bind (run row17503Orientation.signs 17 0xa085504254a15198429692a1a2516480215091a851a850a8519891a440a1a081a031) = box17503_14_gram2200_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa085504254a15198429692a1a2516480215091a851a850a8519891a440a1a081a031 box17503_14_gram2200_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa085504254a15198429692a1a25164802150 box17503_14_gram2200_run8_eq (box17503_14_gram2200_run16_eq))

def box17503_14_gram2200 : Tree 11 := .close 17 0xa085504254a15198429692a1a2516480215091a851a850a8519891a440a1a081a031
private theorem box17503_14_gram2200_checked : box17503_14_gram2200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2198_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2200_run (by decide +kernel)

def box17503_14_gram2198 : Tree 11 := .split 29 0x8671619464804381867142513210619464802150519891a4605254a18491a94195a891a850a886a795a3718387a184a1a981a3819381a0818031 1 10 (157516641170946) box17503_14_gram2199 box17503_14_gram2200
private theorem box17503_14_gram2198_checked : box17503_14_gram2198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2194_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2198_run box17503_14_gram2198_left_eq box17503_14_gram2198_right_eq box17503_14_gram2199_checked box17503_14_gram2200_checked

def box17503_14_gram2194 : Tree 11 := .split 12 0x9031503153a891a851a886a791a487a140a1a981a381a081 1 8 (140773561118213) box17503_14_gram2195 box17503_14_gram2198
private theorem box17503_14_gram2194_checked : box17503_14_gram2194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2193_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2194_run box17503_14_gram2194_left_eq box17503_14_gram2194_right_eq box17503_14_gram2195_checked box17503_14_gram2198_checked

private def box17503_14_gram2201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2193_right.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_14_gram2201_run0 : Option (Grid 11) := box17503_14_gram2201_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2201_run0_eq : (box17503_14_gram2193_right.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_14_gram2201_run0 := by decide +kernel

private theorem box17503_14_gram2201_run : box17503_14_gram2193_right.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_14_gram2201_run0 :=
  box17503_14_gram2201_run0_eq

private def box17503_14_gram2201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2201_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2201_left : Option (Grid 11) := box17503_14_gram2201_leftRows.map Grid.ofRows
private theorem box17503_14_gram2201_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2201_run0 0 0 1 8 (140773561118213) false = box17503_14_gram2201_left := by decide +kernel

private def box17503_14_gram2201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2201_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2201_right : Option (Grid 11) := box17503_14_gram2201_rightRows.map Grid.ofRows
private theorem box17503_14_gram2201_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2201_run0 0 0 1 8 (140773561118213) true = box17503_14_gram2201_right := by decide +kernel

private def box17503_14_gram2202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2201_left.bind (run row17503Orientation.signs 8 0x809490a24081a94191809052a285928582a095a8a28582a0a943954354a193814381a25153a851a850a891a484a1a981a381a08190818031))).map Grid.toRows)
private def box17503_14_gram2202_run0 : Option (Grid 11) := box17503_14_gram2202_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2202_run0_eq : (box17503_14_gram2201_left.bind (run row17503Orientation.signs 8 0x809490a24081a94191809052a285928582a095a8a28582a0a943954354a193814381a25153a851a850a891a484a1a981a381a08190818031)) = box17503_14_gram2202_run0 := by decide +kernel

private def box17503_14_gram2202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2202_run0.bind (run row17503Orientation.signs 8 0x809490a24081a94191809052a285928582a095a8a28582a0a943954354a193814381a25153a851a8))).map Grid.toRows)
private def box17503_14_gram2202_run8 : Option (Grid 11) := box17503_14_gram2202_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2202_run8_eq : (box17503_14_gram2202_run0.bind (run row17503Orientation.signs 8 0x809490a24081a94191809052a285928582a095a8a28582a0a943954354a193814381a25153a851a8)) = box17503_14_gram2202_run8 := by decide +kernel

private def box17503_14_gram2202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2202_run8.bind (run row17503Orientation.signs 8 0x809490a24081a94191809052a285928582a095a8a28582a0))).map Grid.toRows)
private def box17503_14_gram2202_run16 : Option (Grid 11) := box17503_14_gram2202_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2202_run16_eq : (box17503_14_gram2202_run8.bind (run row17503Orientation.signs 8 0x809490a24081a94191809052a285928582a095a8a28582a0)) = box17503_14_gram2202_run16 := by decide +kernel

private def box17503_14_gram2202_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2202_run16.bind (run row17503Orientation.signs 4 0x809490a24081a941))).map Grid.toRows)
private def box17503_14_gram2202_run24 : Option (Grid 11) := box17503_14_gram2202_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2202_run24_eq : (box17503_14_gram2202_run16.bind (run row17503Orientation.signs 4 0x809490a24081a941)) = box17503_14_gram2202_run24 := by decide +kernel

private theorem box17503_14_gram2202_run : box17503_14_gram2201_left.bind (run row17503Orientation.signs 28 0x809490a24081a94191809052a285928582a095a8a28582a0a943954354a193814381a25153a851a850a891a484a1a981a381a08190818031) = box17503_14_gram2202_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809490a24081a94191809052a285928582a095a8a28582a0a943954354a193814381a25153a851a850a891a484a1a981a381a08190818031 box17503_14_gram2202_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a24081a94191809052a285928582a095a8a28582a0a943954354a193814381a25153a851a8 box17503_14_gram2202_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a24081a94191809052a285928582a095a8a28582a0 box17503_14_gram2202_run16_eq (box17503_14_gram2202_run24_eq)))

def box17503_14_gram2202 : Tree 11 := .close 28 0x809490a24081a94191809052a285928582a095a8a28582a0a943954354a193814381a25153a851a850a891a484a1a981a381a08190818031
private theorem box17503_14_gram2202_checked : box17503_14_gram2202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2201_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2202_run (by decide +kernel)

private def box17503_14_gram2203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2201_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a09543605254a14381a25153a891a851a850a886a791a487a184a1a981a381a0818031))).map Grid.toRows)
private def box17503_14_gram2203_run0 : Option (Grid 11) := box17503_14_gram2203_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2203_run0_eq : (box17503_14_gram2201_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a09543605254a14381a25153a891a851a850a886a791a487a184a1a981a381a0818031)) = box17503_14_gram2203_run0 := by decide +kernel

private def box17503_14_gram2203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2203_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a09543605254a14381a25153a891a851a850a8))).map Grid.toRows)
private def box17503_14_gram2203_run8 : Option (Grid 11) := box17503_14_gram2203_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2203_run8_eq : (box17503_14_gram2203_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a09543605254a14381a25153a891a851a850a8)) = box17503_14_gram2203_run8 := by decide +kernel

private def box17503_14_gram2203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2203_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a09543))).map Grid.toRows)
private def box17503_14_gram2203_run16 : Option (Grid 11) := box17503_14_gram2203_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2203_run16_eq : (box17503_14_gram2203_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a09543)) = box17503_14_gram2203_run16 := by decide +kernel

private theorem box17503_14_gram2203_run : box17503_14_gram2201_right.bind (run row17503Orientation.signs 21 0xa28582a0a28582a09543605254a14381a25153a891a851a850a886a791a487a184a1a981a381a0818031) = box17503_14_gram2203_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa28582a0a28582a09543605254a14381a25153a891a851a850a886a791a487a184a1a981a381a0818031 box17503_14_gram2203_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a09543605254a14381a25153a891a851a850a8 box17503_14_gram2203_run8_eq (box17503_14_gram2203_run16_eq))

private def box17503_14_gram2203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2203_run16 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2203_left : Option (Grid 11) := box17503_14_gram2203_leftRows.map Grid.ofRows
private theorem box17503_14_gram2203_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2203_run16 0 0 1 10 (157516641170946) false = box17503_14_gram2203_left := by decide +kernel

private def box17503_14_gram2203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2203_run16 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2203_right : Option (Grid 11) := box17503_14_gram2203_rightRows.map Grid.ofRows
private theorem box17503_14_gram2203_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2203_run16 0 0 1 10 (157516641170946) true = box17503_14_gram2203_right := by decide +kernel

private def box17503_14_gram2204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2203_left.bind (run row17503Orientation.signs 8 0x40989052504292a12130321032a993a84296a94342516480213064a932a993a8a285928591a4a943605254a1438182a095a893a851a850a8a94384a140a1a3819381a081))).map Grid.toRows)
private def box17503_14_gram2204_run0 : Option (Grid 11) := box17503_14_gram2204_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2204_run0_eq : (box17503_14_gram2203_left.bind (run row17503Orientation.signs 8 0x40989052504292a12130321032a993a84296a94342516480213064a932a993a8a285928591a4a943605254a1438182a095a893a851a850a8a94384a140a1a3819381a081)) = box17503_14_gram2204_run0 := by decide +kernel

private def box17503_14_gram2204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2204_run0.bind (run row17503Orientation.signs 8 0x40989052504292a12130321032a993a84296a94342516480213064a932a993a8a285928591a4a943605254a1438182a095a893a8))).map Grid.toRows)
private def box17503_14_gram2204_run8 : Option (Grid 11) := box17503_14_gram2204_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2204_run8_eq : (box17503_14_gram2204_run0.bind (run row17503Orientation.signs 8 0x40989052504292a12130321032a993a84296a94342516480213064a932a993a8a285928591a4a943605254a1438182a095a893a8)) = box17503_14_gram2204_run8 := by decide +kernel

private def box17503_14_gram2204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2204_run8.bind (run row17503Orientation.signs 8 0x40989052504292a12130321032a993a84296a94342516480213064a932a993a8a2859285))).map Grid.toRows)
private def box17503_14_gram2204_run16 : Option (Grid 11) := box17503_14_gram2204_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2204_run16_eq : (box17503_14_gram2204_run8.bind (run row17503Orientation.signs 8 0x40989052504292a12130321032a993a84296a94342516480213064a932a993a8a2859285)) = box17503_14_gram2204_run16 := by decide +kernel

private def box17503_14_gram2204_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2204_run16.bind (run row17503Orientation.signs 8 0x40989052504292a12130321032a993a84296a943))).map Grid.toRows)
private def box17503_14_gram2204_run24 : Option (Grid 11) := box17503_14_gram2204_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2204_run24_eq : (box17503_14_gram2204_run16.bind (run row17503Orientation.signs 8 0x40989052504292a12130321032a993a84296a943)) = box17503_14_gram2204_run24 := by decide +kernel

private def box17503_14_gram2204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2204_run24.bind (run row17503Orientation.signs 2 0x40989052))).map Grid.toRows)
private def box17503_14_gram2204_run32 : Option (Grid 11) := box17503_14_gram2204_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2204_run32_eq : (box17503_14_gram2204_run24.bind (run row17503Orientation.signs 2 0x40989052)) = box17503_14_gram2204_run32 := by decide +kernel

private theorem box17503_14_gram2204_run : box17503_14_gram2203_left.bind (run row17503Orientation.signs 34 0x40989052504292a12130321032a993a84296a94342516480213064a932a993a8a285928591a4a943605254a1438182a095a893a851a850a8a94384a140a1a3819381a081) = box17503_14_gram2204_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x40989052504292a12130321032a993a84296a94342516480213064a932a993a8a285928591a4a943605254a1438182a095a893a851a850a8a94384a140a1a3819381a081 box17503_14_gram2204_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x40989052504292a12130321032a993a84296a94342516480213064a932a993a8a285928591a4a943605254a1438182a095a893a8 box17503_14_gram2204_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x40989052504292a12130321032a993a84296a94342516480213064a932a993a8a2859285 box17503_14_gram2204_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x40989052504292a12130321032a993a84296a943 box17503_14_gram2204_run24_eq (box17503_14_gram2204_run32_eq))))

def box17503_14_gram2204 : Tree 11 := .close 34 0x40989052504292a12130321032a993a84296a94342516480213064a932a993a8a285928591a4a943605254a1438182a095a893a851a850a8a94384a140a1a3819381a081
private theorem box17503_14_gram2204_checked : box17503_14_gram2204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2203_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2204_run (by decide +kernel)

private def box17503_14_gram2205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2203_right.bind (run row17503Orientation.signs 8 0x405340525042425153a84296928554a1a37182a0648095a851a850a886a77183a94387a184a140a1a3819381a081))).map Grid.toRows)
private def box17503_14_gram2205_run0 : Option (Grid 11) := box17503_14_gram2205_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2205_run0_eq : (box17503_14_gram2203_right.bind (run row17503Orientation.signs 8 0x405340525042425153a84296928554a1a37182a0648095a851a850a886a77183a94387a184a140a1a3819381a081)) = box17503_14_gram2205_run0 := by decide +kernel

private def box17503_14_gram2205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2205_run0.bind (run row17503Orientation.signs 8 0x405340525042425153a84296928554a1a37182a0648095a851a850a886a7))).map Grid.toRows)
private def box17503_14_gram2205_run8 : Option (Grid 11) := box17503_14_gram2205_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2205_run8_eq : (box17503_14_gram2205_run0.bind (run row17503Orientation.signs 8 0x405340525042425153a84296928554a1a37182a0648095a851a850a886a7)) = box17503_14_gram2205_run8 := by decide +kernel

private def box17503_14_gram2205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2205_run8.bind (run row17503Orientation.signs 7 0x405340525042425153a842969285))).map Grid.toRows)
private def box17503_14_gram2205_run16 : Option (Grid 11) := box17503_14_gram2205_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2205_run16_eq : (box17503_14_gram2205_run8.bind (run row17503Orientation.signs 7 0x405340525042425153a842969285)) = box17503_14_gram2205_run16 := by decide +kernel

private theorem box17503_14_gram2205_run : box17503_14_gram2203_right.bind (run row17503Orientation.signs 23 0x405340525042425153a84296928554a1a37182a0648095a851a850a886a77183a94387a184a140a1a3819381a081) = box17503_14_gram2205_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x405340525042425153a84296928554a1a37182a0648095a851a850a886a77183a94387a184a140a1a3819381a081 box17503_14_gram2205_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x405340525042425153a84296928554a1a37182a0648095a851a850a886a7 box17503_14_gram2205_run8_eq (box17503_14_gram2205_run16_eq))

def box17503_14_gram2205 : Tree 11 := .close 23 0x405340525042425153a84296928554a1a37182a0648095a851a850a886a77183a94387a184a140a1a3819381a081
private theorem box17503_14_gram2205_checked : box17503_14_gram2205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2203_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2205_run (by decide +kernel)

def box17503_14_gram2203 : Tree 11 := .split 21 0xa28582a0a28582a09543605254a14381a25153a891a851a850a886a791a487a184a1a981a381a0818031 1 10 (157516641170946) box17503_14_gram2204 box17503_14_gram2205
private theorem box17503_14_gram2203_checked : box17503_14_gram2203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2201_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2203_run box17503_14_gram2203_left_eq box17503_14_gram2203_right_eq box17503_14_gram2204_checked box17503_14_gram2205_checked

def box17503_14_gram2201 : Tree 11 := .split 3 0x9031938191a8 1 8 (140773561118213) box17503_14_gram2202 box17503_14_gram2203
private theorem box17503_14_gram2201_checked : box17503_14_gram2201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2193_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2201_run box17503_14_gram2201_left_eq box17503_14_gram2201_right_eq box17503_14_gram2202_checked box17503_14_gram2203_checked

def box17503_14_gram2193 : Tree 11 := .split 3 0x91a451a4a031 8 10 (-89710961707705) box17503_14_gram2194 box17503_14_gram2201
private theorem box17503_14_gram2193_checked : box17503_14_gram2193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2192_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2193_run box17503_14_gram2193_left_eq box17503_14_gram2193_right_eq box17503_14_gram2194_checked box17503_14_gram2201_checked

private def box17503_14_gram2206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2192_right.bind (run row17503Orientation.signs 8 0x504354a14381a371903153a891a851a891a451a4718387a184a140a1a981a371a031))).map Grid.toRows)
private def box17503_14_gram2206_run0 : Option (Grid 11) := box17503_14_gram2206_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2206_run0_eq : (box17503_14_gram2192_right.bind (run row17503Orientation.signs 8 0x504354a14381a371903153a891a851a891a451a4718387a184a140a1a981a371a031)) = box17503_14_gram2206_run0 := by decide +kernel

private def box17503_14_gram2206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2206_run0.bind (run row17503Orientation.signs 8 0x504354a14381a371903153a891a851a891a4))).map Grid.toRows)
private def box17503_14_gram2206_run8 : Option (Grid 11) := box17503_14_gram2206_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2206_run8_eq : (box17503_14_gram2206_run0.bind (run row17503Orientation.signs 8 0x504354a14381a371903153a891a851a891a4)) = box17503_14_gram2206_run8 := by decide +kernel

private def box17503_14_gram2206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2206_run8.bind (run row17503Orientation.signs 1 0x5043))).map Grid.toRows)
private def box17503_14_gram2206_run16 : Option (Grid 11) := box17503_14_gram2206_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2206_run16_eq : (box17503_14_gram2206_run8.bind (run row17503Orientation.signs 1 0x5043)) = box17503_14_gram2206_run16 := by decide +kernel

private theorem box17503_14_gram2206_run : box17503_14_gram2192_right.bind (run row17503Orientation.signs 17 0x504354a14381a371903153a891a851a891a451a4718387a184a140a1a981a371a031) = box17503_14_gram2206_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x504354a14381a371903153a891a851a891a451a4718387a184a140a1a981a371a031 box17503_14_gram2206_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x504354a14381a371903153a891a851a891a4 box17503_14_gram2206_run8_eq (box17503_14_gram2206_run16_eq))

private def box17503_14_gram2206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2206_run16 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram2206_left : Option (Grid 11) := box17503_14_gram2206_leftRows.map Grid.ofRows
private theorem box17503_14_gram2206_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2206_run16 0 0 8 10 (-89710961707705) false = box17503_14_gram2206_left := by decide +kernel

private def box17503_14_gram2206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2206_run16 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram2206_right : Option (Grid 11) := box17503_14_gram2206_rightRows.map Grid.ofRows
private theorem box17503_14_gram2206_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2206_run16 0 0 8 10 (-89710961707705) true = box17503_14_gram2206_right := by decide +kernel

private def box17503_14_gram2207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2206_left.bind (run row17503Orientation.signs 8 0x95a891a46194a941648091a49543605254a1849193814381a94153a891a861a851a850a886a791a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_14_gram2207_run0 : Option (Grid 11) := box17503_14_gram2207_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2207_run0_eq : (box17503_14_gram2206_left.bind (run row17503Orientation.signs 8 0x95a891a46194a941648091a49543605254a1849193814381a94153a891a861a851a850a886a791a4718387a184a140a1a981a081)) = box17503_14_gram2207_run0 := by decide +kernel

private def box17503_14_gram2207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2207_run0.bind (run row17503Orientation.signs 8 0x95a891a46194a941648091a49543605254a1849193814381a94153a891a861a851a850a8))).map Grid.toRows)
private def box17503_14_gram2207_run8 : Option (Grid 11) := box17503_14_gram2207_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2207_run8_eq : (box17503_14_gram2207_run0.bind (run row17503Orientation.signs 8 0x95a891a46194a941648091a49543605254a1849193814381a94153a891a861a851a850a8)) = box17503_14_gram2207_run8 := by decide +kernel

private def box17503_14_gram2207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2207_run8.bind (run row17503Orientation.signs 8 0x95a891a46194a941648091a49543605254a18491))).map Grid.toRows)
private def box17503_14_gram2207_run16 : Option (Grid 11) := box17503_14_gram2207_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2207_run16_eq : (box17503_14_gram2207_run8.bind (run row17503Orientation.signs 8 0x95a891a46194a941648091a49543605254a18491)) = box17503_14_gram2207_run16 := by decide +kernel

private def box17503_14_gram2207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2207_run16.bind (run row17503Orientation.signs 2 0x95a891a4))).map Grid.toRows)
private def box17503_14_gram2207_run24 : Option (Grid 11) := box17503_14_gram2207_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2207_run24_eq : (box17503_14_gram2207_run16.bind (run row17503Orientation.signs 2 0x95a891a4)) = box17503_14_gram2207_run24 := by decide +kernel

private theorem box17503_14_gram2207_run : box17503_14_gram2206_left.bind (run row17503Orientation.signs 26 0x95a891a46194a941648091a49543605254a1849193814381a94153a891a861a851a850a886a791a4718387a184a140a1a981a081) = box17503_14_gram2207_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x95a891a46194a941648091a49543605254a1849193814381a94153a891a861a851a850a886a791a4718387a184a140a1a981a081 box17503_14_gram2207_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x95a891a46194a941648091a49543605254a1849193814381a94153a891a861a851a850a8 box17503_14_gram2207_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x95a891a46194a941648091a49543605254a18491 box17503_14_gram2207_run16_eq (box17503_14_gram2207_run24_eq)))

private def box17503_14_gram2207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2207_run24 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2207_left : Option (Grid 11) := box17503_14_gram2207_leftRows.map Grid.ofRows
private theorem box17503_14_gram2207_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2207_run24 0 0 1 8 (140773561118213) false = box17503_14_gram2207_left := by decide +kernel

private def box17503_14_gram2207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2207_run24 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2207_right : Option (Grid 11) := box17503_14_gram2207_rightRows.map Grid.ofRows
private theorem box17503_14_gram2207_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2207_run24 0 0 1 8 (140773561118213) true = box17503_14_gram2207_right := by decide +kernel

private def box17503_14_gram2208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2207_left.bind (run row17503Orientation.signs 8 0xa098a08590625042a941923193809180215032405198429691a4609454a3a943906260524381a371927142516480215053a850a851986084718384a184919781a3819381a081908186718031))).map Grid.toRows)
private def box17503_14_gram2208_run0 : Option (Grid 11) := box17503_14_gram2208_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2208_run0_eq : (box17503_14_gram2207_left.bind (run row17503Orientation.signs 8 0xa098a08590625042a941923193809180215032405198429691a4609454a3a943906260524381a371927142516480215053a850a851986084718384a184919781a3819381a081908186718031)) = box17503_14_gram2208_run0 := by decide +kernel

private def box17503_14_gram2208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2208_run0.bind (run row17503Orientation.signs 8 0xa098a08590625042a941923193809180215032405198429691a4609454a3a943906260524381a371927142516480215053a850a851986084718384a1))).map Grid.toRows)
private def box17503_14_gram2208_run8 : Option (Grid 11) := box17503_14_gram2208_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2208_run8_eq : (box17503_14_gram2208_run0.bind (run row17503Orientation.signs 8 0xa098a08590625042a941923193809180215032405198429691a4609454a3a943906260524381a371927142516480215053a850a851986084718384a1)) = box17503_14_gram2208_run8 := by decide +kernel

private def box17503_14_gram2208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2208_run8.bind (run row17503Orientation.signs 8 0xa098a08590625042a941923193809180215032405198429691a4609454a3a943906260524381a37192714251))).map Grid.toRows)
private def box17503_14_gram2208_run16 : Option (Grid 11) := box17503_14_gram2208_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2208_run16_eq : (box17503_14_gram2208_run8.bind (run row17503Orientation.signs 8 0xa098a08590625042a941923193809180215032405198429691a4609454a3a943906260524381a37192714251)) = box17503_14_gram2208_run16 := by decide +kernel

private def box17503_14_gram2208_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2208_run16.bind (run row17503Orientation.signs 8 0xa098a08590625042a941923193809180215032405198429691a46094))).map Grid.toRows)
private def box17503_14_gram2208_run24 : Option (Grid 11) := box17503_14_gram2208_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2208_run24_eq : (box17503_14_gram2208_run16.bind (run row17503Orientation.signs 8 0xa098a08590625042a941923193809180215032405198429691a46094)) = box17503_14_gram2208_run24 := by decide +kernel

private def box17503_14_gram2208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2208_run24.bind (run row17503Orientation.signs 6 0xa098a08590625042a9419231))).map Grid.toRows)
private def box17503_14_gram2208_run32 : Option (Grid 11) := box17503_14_gram2208_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2208_run32_eq : (box17503_14_gram2208_run24.bind (run row17503Orientation.signs 6 0xa098a08590625042a9419231)) = box17503_14_gram2208_run32 := by decide +kernel

private theorem box17503_14_gram2208_run : box17503_14_gram2207_left.bind (run row17503Orientation.signs 38 0xa098a08590625042a941923193809180215032405198429691a4609454a3a943906260524381a371927142516480215053a850a851986084718384a184919781a3819381a081908186718031) = box17503_14_gram2208_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa098a08590625042a941923193809180215032405198429691a4609454a3a943906260524381a371927142516480215053a850a851986084718384a184919781a3819381a081908186718031 box17503_14_gram2208_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa098a08590625042a941923193809180215032405198429691a4609454a3a943906260524381a371927142516480215053a850a851986084718384a1 box17503_14_gram2208_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa098a08590625042a941923193809180215032405198429691a4609454a3a943906260524381a37192714251 box17503_14_gram2208_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa098a08590625042a941923193809180215032405198429691a46094 box17503_14_gram2208_run24_eq (box17503_14_gram2208_run32_eq))))

def box17503_14_gram2208 : Tree 11 := .close 38 0xa098a08590625042a941923193809180215032405198429691a4609454a3a943906260524381a371927142516480215053a850a851986084718384a184919781a3819381a081908186718031
private theorem box17503_14_gram2208_checked : box17503_14_gram2208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2207_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2208_run (by decide +kernel)

private def box17503_14_gram2209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2207_right.bind (run row17503Orientation.signs 8 0x109891a49062605292717251a9412150652097a875a891a851a850a891a451a4608454a387a184a18491a981a381a08186718031))).map Grid.toRows)
private def box17503_14_gram2209_run0 : Option (Grid 11) := box17503_14_gram2209_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2209_run0_eq : (box17503_14_gram2207_right.bind (run row17503Orientation.signs 8 0x109891a49062605292717251a9412150652097a875a891a851a850a891a451a4608454a387a184a18491a981a381a08186718031)) = box17503_14_gram2209_run0 := by decide +kernel

private def box17503_14_gram2209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2209_run0.bind (run row17503Orientation.signs 8 0x109891a49062605292717251a9412150652097a875a891a851a850a891a451a4608454a3))).map Grid.toRows)
private def box17503_14_gram2209_run8 : Option (Grid 11) := box17503_14_gram2209_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2209_run8_eq : (box17503_14_gram2209_run0.bind (run row17503Orientation.signs 8 0x109891a49062605292717251a9412150652097a875a891a851a850a891a451a4608454a3)) = box17503_14_gram2209_run8 := by decide +kernel

private def box17503_14_gram2209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2209_run8.bind (run row17503Orientation.signs 8 0x109891a49062605292717251a9412150652097a8))).map Grid.toRows)
private def box17503_14_gram2209_run16 : Option (Grid 11) := box17503_14_gram2209_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2209_run16_eq : (box17503_14_gram2209_run8.bind (run row17503Orientation.signs 8 0x109891a49062605292717251a9412150652097a8)) = box17503_14_gram2209_run16 := by decide +kernel

private def box17503_14_gram2209_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2209_run16.bind (run row17503Orientation.signs 2 0x109891a4))).map Grid.toRows)
private def box17503_14_gram2209_run24 : Option (Grid 11) := box17503_14_gram2209_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2209_run24_eq : (box17503_14_gram2209_run16.bind (run row17503Orientation.signs 2 0x109891a4)) = box17503_14_gram2209_run24 := by decide +kernel

private theorem box17503_14_gram2209_run : box17503_14_gram2207_right.bind (run row17503Orientation.signs 26 0x109891a49062605292717251a9412150652097a875a891a851a850a891a451a4608454a387a184a18491a981a381a08186718031) = box17503_14_gram2209_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x109891a49062605292717251a9412150652097a875a891a851a850a891a451a4608454a387a184a18491a981a381a08186718031 box17503_14_gram2209_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x109891a49062605292717251a9412150652097a875a891a851a850a891a451a4608454a3 box17503_14_gram2209_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x109891a49062605292717251a9412150652097a8 box17503_14_gram2209_run16_eq (box17503_14_gram2209_run24_eq)))

def box17503_14_gram2209 : Tree 11 := .close 26 0x109891a49062605292717251a9412150652097a875a891a851a850a891a451a4608454a387a184a18491a981a381a08186718031
private theorem box17503_14_gram2209_checked : box17503_14_gram2209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2207_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2209_run (by decide +kernel)

def box17503_14_gram2207 : Tree 11 := .split 26 0x95a891a46194a941648091a49543605254a1849193814381a94153a891a861a851a850a886a791a4718387a184a140a1a981a081 1 8 (140773561118213) box17503_14_gram2208 box17503_14_gram2209
private theorem box17503_14_gram2207_checked : box17503_14_gram2207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2206_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2207_run box17503_14_gram2207_left_eq box17503_14_gram2207_right_eq box17503_14_gram2208_checked box17503_14_gram2209_checked

private def box17503_14_gram2210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2206_right.bind (run row17503Orientation.signs 2 0x53a886a7))).map Grid.toRows)
private def box17503_14_gram2210_run0 : Option (Grid 11) := box17503_14_gram2210_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2210_run0_eq : (box17503_14_gram2206_right.bind (run row17503Orientation.signs 2 0x53a886a7)) = box17503_14_gram2210_run0 := by decide +kernel

private theorem box17503_14_gram2210_run : box17503_14_gram2206_right.bind (run row17503Orientation.signs 2 0x53a886a7) = box17503_14_gram2210_run0 :=
  box17503_14_gram2210_run0_eq

private def box17503_14_gram2210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2210_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2210_left : Option (Grid 11) := box17503_14_gram2210_leftRows.map Grid.ofRows
private theorem box17503_14_gram2210_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2210_run0 0 0 1 8 (140773561118213) false = box17503_14_gram2210_left := by decide +kernel

private def box17503_14_gram2210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2210_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2210_right : Option (Grid 11) := box17503_14_gram2210_rightRows.map Grid.ofRows
private theorem box17503_14_gram2210_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2210_run0 0 0 1 8 (140773561118213) true = box17503_14_gram2210_right := by decide +kernel

private def box17503_14_gram2211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2210_left.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a253925342539243324093a842969285a94382a0648095a893a8a9436052938143814081a2514251215051a850a891a495a354a3a94384a193814381a0818031))).map Grid.toRows)
private def box17503_14_gram2211_run0 : Option (Grid 11) := box17503_14_gram2211_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2211_run0_eq : (box17503_14_gram2210_left.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a253925342539243324093a842969285a94382a0648095a893a8a9436052938143814081a2514251215051a850a891a495a354a3a94384a193814381a0818031)) = box17503_14_gram2211_run0 := by decide +kernel

private def box17503_14_gram2211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2211_run0.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a253925342539243324093a842969285a94382a0648095a893a8a9436052938143814081a2514251215051a850a891a4))).map Grid.toRows)
private def box17503_14_gram2211_run8 : Option (Grid 11) := box17503_14_gram2211_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2211_run8_eq : (box17503_14_gram2211_run0.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a253925342539243324093a842969285a94382a0648095a893a8a9436052938143814081a2514251215051a850a891a4)) = box17503_14_gram2211_run8 := by decide +kernel

private def box17503_14_gram2211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2211_run8.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a253925342539243324093a842969285a94382a0648095a893a8a94360529381))).map Grid.toRows)
private def box17503_14_gram2211_run16 : Option (Grid 11) := box17503_14_gram2211_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2211_run16_eq : (box17503_14_gram2211_run8.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a253925342539243324093a842969285a94382a0648095a893a8a94360529381)) = box17503_14_gram2211_run16 := by decide +kernel

private def box17503_14_gram2211_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2211_run16.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a253925342539243324093a842969285))).map Grid.toRows)
private def box17503_14_gram2211_run24 : Option (Grid 11) := box17503_14_gram2211_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2211_run24_eq : (box17503_14_gram2211_run16.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a253925342539243324093a842969285)) = box17503_14_gram2211_run24 := by decide +kernel

private def box17503_14_gram2211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2211_run24.bind (run row17503Orientation.signs 7 0x321032a9a28521a482a3a2934293))).map Grid.toRows)
private def box17503_14_gram2211_run32 : Option (Grid 11) := box17503_14_gram2211_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2211_run32_eq : (box17503_14_gram2211_run24.bind (run row17503Orientation.signs 7 0x321032a9a28521a482a3a2934293)) = box17503_14_gram2211_run32 := by decide +kernel

private theorem box17503_14_gram2211_run : box17503_14_gram2210_left.bind (run row17503Orientation.signs 39 0x321032a9a28521a482a3a2934293a253925342539243324093a842969285a94382a0648095a893a8a9436052938143814081a2514251215051a850a891a495a354a3a94384a193814381a0818031) = box17503_14_gram2211_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x321032a9a28521a482a3a2934293a253925342539243324093a842969285a94382a0648095a893a8a9436052938143814081a2514251215051a850a891a495a354a3a94384a193814381a0818031 box17503_14_gram2211_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a9a28521a482a3a2934293a253925342539243324093a842969285a94382a0648095a893a8a9436052938143814081a2514251215051a850a891a4 box17503_14_gram2211_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a9a28521a482a3a2934293a253925342539243324093a842969285a94382a0648095a893a8a94360529381 box17503_14_gram2211_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a9a28521a482a3a2934293a253925342539243324093a842969285 box17503_14_gram2211_run24_eq (box17503_14_gram2211_run32_eq))))

def box17503_14_gram2211 : Tree 11 := .close 39 0x321032a9a28521a482a3a2934293a253925342539243324093a842969285a94382a0648095a893a8a9436052938143814081a2514251215051a850a891a495a354a3a94384a193814381a0818031
private theorem box17503_14_gram2211_checked : box17503_14_gram2211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2210_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2211_run (by decide +kernel)

private def box17503_14_gram2212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2210_right.bind (run row17503Orientation.signs 8 0x20a882a5a285a08582a3a293a25350429381a94191803240429654a39062438190819271a251725142516480215091a451a4608484a354a3a943605275a1978193814381648091a851a890a850a886a791a484a37183a94387a184a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_14_gram2212_run0 : Option (Grid 11) := box17503_14_gram2212_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2212_run0_eq : (box17503_14_gram2210_right.bind (run row17503Orientation.signs 8 0x20a882a5a285a08582a3a293a25350429381a94191803240429654a39062438190819271a251725142516480215091a451a4608484a354a3a943605275a1978193814381648091a851a890a850a886a791a484a37183a94387a184a140a1a38193814381a0818031)) = box17503_14_gram2212_run0 := by decide +kernel

private def box17503_14_gram2212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2212_run0.bind (run row17503Orientation.signs 8 0x20a882a5a285a08582a3a293a25350429381a94191803240429654a39062438190819271a251725142516480215091a451a4608484a354a3a943605275a1978193814381648091a851a890a850a886a791a484a37183a943))).map Grid.toRows)
private def box17503_14_gram2212_run8 : Option (Grid 11) := box17503_14_gram2212_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2212_run8_eq : (box17503_14_gram2212_run0.bind (run row17503Orientation.signs 8 0x20a882a5a285a08582a3a293a25350429381a94191803240429654a39062438190819271a251725142516480215091a451a4608484a354a3a943605275a1978193814381648091a851a890a850a886a791a484a37183a943)) = box17503_14_gram2212_run8 := by decide +kernel

private def box17503_14_gram2212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2212_run8.bind (run row17503Orientation.signs 8 0x20a882a5a285a08582a3a293a25350429381a94191803240429654a39062438190819271a251725142516480215091a451a4608484a354a3a943605275a1978193814381648091a8))).map Grid.toRows)
private def box17503_14_gram2212_run16 : Option (Grid 11) := box17503_14_gram2212_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2212_run16_eq : (box17503_14_gram2212_run8.bind (run row17503Orientation.signs 8 0x20a882a5a285a08582a3a293a25350429381a94191803240429654a39062438190819271a251725142516480215091a451a4608484a354a3a943605275a1978193814381648091a8)) = box17503_14_gram2212_run16 := by decide +kernel

private def box17503_14_gram2212_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2212_run16.bind (run row17503Orientation.signs 8 0x20a882a5a285a08582a3a293a25350429381a94191803240429654a39062438190819271a251725142516480215091a451a4608484a354a3))).map Grid.toRows)
private def box17503_14_gram2212_run24 : Option (Grid 11) := box17503_14_gram2212_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2212_run24_eq : (box17503_14_gram2212_run16.bind (run row17503Orientation.signs 8 0x20a882a5a285a08582a3a293a25350429381a94191803240429654a39062438190819271a251725142516480215091a451a4608484a354a3)) = box17503_14_gram2212_run24 := by decide +kernel

private def box17503_14_gram2212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2212_run24.bind (run row17503Orientation.signs 8 0x20a882a5a285a08582a3a293a25350429381a94191803240429654a39062438190819271a2517251))).map Grid.toRows)
private def box17503_14_gram2212_run32 : Option (Grid 11) := box17503_14_gram2212_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2212_run32_eq : (box17503_14_gram2212_run24.bind (run row17503Orientation.signs 8 0x20a882a5a285a08582a3a293a25350429381a94191803240429654a39062438190819271a2517251)) = box17503_14_gram2212_run32 := by decide +kernel

private def box17503_14_gram2212_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2212_run32.bind (run row17503Orientation.signs 8 0x20a882a5a285a08582a3a293a25350429381a94191803240))).map Grid.toRows)
private def box17503_14_gram2212_run40 : Option (Grid 11) := box17503_14_gram2212_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2212_run40_eq : (box17503_14_gram2212_run32.bind (run row17503Orientation.signs 8 0x20a882a5a285a08582a3a293a25350429381a94191803240)) = box17503_14_gram2212_run40 := by decide +kernel

private def box17503_14_gram2212_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2212_run40.bind (run row17503Orientation.signs 4 0x20a882a5a285a085))).map Grid.toRows)
private def box17503_14_gram2212_run48 : Option (Grid 11) := box17503_14_gram2212_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2212_run48_eq : (box17503_14_gram2212_run40.bind (run row17503Orientation.signs 4 0x20a882a5a285a085)) = box17503_14_gram2212_run48 := by decide +kernel

private theorem box17503_14_gram2212_run : box17503_14_gram2210_right.bind (run row17503Orientation.signs 52 0x20a882a5a285a08582a3a293a25350429381a94191803240429654a39062438190819271a251725142516480215091a451a4608484a354a3a943605275a1978193814381648091a851a890a850a886a791a484a37183a94387a184a140a1a38193814381a0818031) = box17503_14_gram2212_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x20a882a5a285a08582a3a293a25350429381a94191803240429654a39062438190819271a251725142516480215091a451a4608484a354a3a943605275a1978193814381648091a851a890a850a886a791a484a37183a94387a184a140a1a38193814381a0818031 box17503_14_gram2212_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x20a882a5a285a08582a3a293a25350429381a94191803240429654a39062438190819271a251725142516480215091a451a4608484a354a3a943605275a1978193814381648091a851a890a850a886a791a484a37183a943 box17503_14_gram2212_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x20a882a5a285a08582a3a293a25350429381a94191803240429654a39062438190819271a251725142516480215091a451a4608484a354a3a943605275a1978193814381648091a8 box17503_14_gram2212_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x20a882a5a285a08582a3a293a25350429381a94191803240429654a39062438190819271a251725142516480215091a451a4608484a354a3 box17503_14_gram2212_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x20a882a5a285a08582a3a293a25350429381a94191803240429654a39062438190819271a2517251 box17503_14_gram2212_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x20a882a5a285a08582a3a293a25350429381a94191803240 box17503_14_gram2212_run40_eq (box17503_14_gram2212_run48_eq))))))

def box17503_14_gram2212 : Tree 11 := .close 52 0x20a882a5a285a08582a3a293a25350429381a94191803240429654a39062438190819271a251725142516480215091a451a4608484a354a3a943605275a1978193814381648091a851a890a850a886a791a484a37183a94387a184a140a1a38193814381a0818031
private theorem box17503_14_gram2212_checked : box17503_14_gram2212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2210_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2212_run (by decide +kernel)

def box17503_14_gram2210 : Tree 11 := .split 2 0x53a886a7 1 8 (140773561118213) box17503_14_gram2211 box17503_14_gram2212
private theorem box17503_14_gram2210_checked : box17503_14_gram2210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2206_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2210_run box17503_14_gram2210_left_eq box17503_14_gram2210_right_eq box17503_14_gram2211_checked box17503_14_gram2212_checked

def box17503_14_gram2206 : Tree 11 := .split 17 0x504354a14381a371903153a891a851a891a451a4718387a184a140a1a981a371a031 8 10 (-89710961707705) box17503_14_gram2207 box17503_14_gram2210
private theorem box17503_14_gram2206_checked : box17503_14_gram2206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2192_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2206_run box17503_14_gram2206_left_eq box17503_14_gram2206_right_eq box17503_14_gram2207_checked box17503_14_gram2210_checked

def box17503_14_gram2192 : Tree 11 := .split 2 0x93818031 1 10 (163680793849423) box17503_14_gram2193 box17503_14_gram2206
private theorem box17503_14_gram2192_checked : box17503_14_gram2192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2176_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2192_run box17503_14_gram2192_left_eq box17503_14_gram2192_right_eq box17503_14_gram2193_checked box17503_14_gram2206_checked

def box17503_14_gram2176 : Tree 11 := .split 0 0x0 1 8 (128795131357800) box17503_14_gram2177 box17503_14_gram2192
theorem box17503_14_gram2176_checked : box17503_14_gram2176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2175_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2176_run box17503_14_gram2176_left_eq box17503_14_gram2176_right_eq box17503_14_gram2177_checked box17503_14_gram2192_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
