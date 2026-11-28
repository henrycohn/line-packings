module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1186_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram1187_run0 : Option (Grid 11) := box17503_10_gram1187_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1187_run0_eq : (box17503_10_gram1186_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram1187_run0 := by decide +kernel

private theorem box17503_10_gram1187_run : box17503_10_gram1186_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram1187_run0 :=
  box17503_10_gram1187_run0_eq

private def box17503_10_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1187_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram1187_left : Option (Grid 11) := box17503_10_gram1187_leftRows.map Grid.ofRows
private theorem box17503_10_gram1187_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1187_run0 0 0 1 10 (111268983051703) false = box17503_10_gram1187_left := by decide +kernel

private def box17503_10_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1187_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram1187_right : Option (Grid 11) := box17503_10_gram1187_rightRows.map Grid.ofRows
private theorem box17503_10_gram1187_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1187_run0 0 0 1 10 (111268983051703) true = box17503_10_gram1187_right := by decide +kernel

private def box17503_10_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1187_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_10_gram1188_run0 : Option (Grid 11) := box17503_10_gram1188_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1188_run0_eq : (box17503_10_gram1187_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_10_gram1188_run0 := by decide +kernel

private theorem box17503_10_gram1188_run : box17503_10_gram1187_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_10_gram1188_run0 :=
  box17503_10_gram1188_run0_eq

private def box17503_10_gram1188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1188_run0 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1188_left : Option (Grid 11) := box17503_10_gram1188_leftRows.map Grid.ofRows
private theorem box17503_10_gram1188_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1188_run0 0 0 8 10 (-86218335450391) false = box17503_10_gram1188_left := by decide +kernel

private def box17503_10_gram1188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1188_run0 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1188_right : Option (Grid 11) := box17503_10_gram1188_rightRows.map Grid.ofRows
private theorem box17503_10_gram1188_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1188_run0 0 0 8 10 (-86218335450391) true = box17503_10_gram1188_right := by decide +kernel

private def box17503_10_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1188_left.bind (run row17503Orientation.signs 8 0x745187a582a575a154a1a25191a851a8))).map Grid.toRows)
private def box17503_10_gram1189_run0 : Option (Grid 11) := box17503_10_gram1189_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1189_run0_eq : (box17503_10_gram1188_left.bind (run row17503Orientation.signs 8 0x745187a582a575a154a1a25191a851a8)) = box17503_10_gram1189_run0 := by decide +kernel

private theorem box17503_10_gram1189_run : box17503_10_gram1188_left.bind (run row17503Orientation.signs 8 0x745187a582a575a154a1a25191a851a8) = box17503_10_gram1189_run0 :=
  box17503_10_gram1189_run0_eq

private def box17503_10_gram1189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1189_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1189_left : Option (Grid 11) := box17503_10_gram1189_leftRows.map Grid.ofRows
private theorem box17503_10_gram1189_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1189_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1189_left := by decide +kernel

private def box17503_10_gram1189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1189_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1189_right : Option (Grid 11) := box17503_10_gram1189_rightRows.map Grid.ofRows
private theorem box17503_10_gram1189_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1189_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1189_right := by decide +kernel

private def box17503_10_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1189_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a0215053a851a850a8918487a184a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1190_run0 : Option (Grid 11) := box17503_10_gram1190_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1190_run0_eq : (box17503_10_gram1189_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a0215053a851a850a8918487a184a1a381a0818031)) = box17503_10_gram1190_run0 := by decide +kernel

private def box17503_10_gram1190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1190_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a0215053a8))).map Grid.toRows)
private def box17503_10_gram1190_run8 : Option (Grid 11) := box17503_10_gram1190_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1190_run8_eq : (box17503_10_gram1190_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a0215053a8)) = box17503_10_gram1190_run8 := by decide +kernel

private def box17503_10_gram1190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1190_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a981))).map Grid.toRows)
private def box17503_10_gram1190_run16 : Option (Grid 11) := box17503_10_gram1190_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1190_run16_eq : (box17503_10_gram1190_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a981)) = box17503_10_gram1190_run16 := by decide +kernel

private def box17503_10_gram1190_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1190_run16.bind (run row17503Orientation.signs 3 0x429882a742a7))).map Grid.toRows)
private def box17503_10_gram1190_run24 : Option (Grid 11) := box17503_10_gram1190_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1190_run24_eq : (box17503_10_gram1190_run16.bind (run row17503Orientation.signs 3 0x429882a742a7)) = box17503_10_gram1190_run24 := by decide +kernel

private theorem box17503_10_gram1190_run : box17503_10_gram1189_left.bind (run row17503Orientation.signs 27 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a0215053a851a850a8918487a184a1a381a0818031) = box17503_10_gram1190_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a0215053a851a850a8918487a184a1a381a0818031 box17503_10_gram1190_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a0215053a8 box17503_10_gram1190_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x429882a742a772969276a2859285954397a154a1a981 box17503_10_gram1190_run16_eq (box17503_10_gram1190_run24_eq)))

def box17503_10_gram1190 : Tree 11 := .close 27 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a0215053a851a850a8918487a184a1a381a0818031
private theorem box17503_10_gram1190_checked : box17503_10_gram1190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1189_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1190_run (by decide +kernel)

private def box17503_10_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1189_right.bind (run row17503Orientation.signs 8 0xa973976292a19381a9419180a9207296927691a2905292a172a121a09276a285725182a021a0a980a2859084954375a154a1938143814081903182a091a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1191_run0 : Option (Grid 11) := box17503_10_gram1191_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1191_run0_eq : (box17503_10_gram1189_right.bind (run row17503Orientation.signs 8 0xa973976292a19381a9419180a9207296927691a2905292a172a121a09276a285725182a021a0a980a2859084954375a154a1938143814081903182a091a851a850a8918484a1a3819381a0818031)) = box17503_10_gram1191_run0 := by decide +kernel

private def box17503_10_gram1191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1191_run0.bind (run row17503Orientation.signs 8 0xa973976292a19381a9419180a9207296927691a2905292a172a121a09276a285725182a021a0a980a2859084954375a154a1938143814081903182a091a8))).map Grid.toRows)
private def box17503_10_gram1191_run8 : Option (Grid 11) := box17503_10_gram1191_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1191_run8_eq : (box17503_10_gram1191_run0.bind (run row17503Orientation.signs 8 0xa973976292a19381a9419180a9207296927691a2905292a172a121a09276a285725182a021a0a980a2859084954375a154a1938143814081903182a091a8)) = box17503_10_gram1191_run8 := by decide +kernel

private def box17503_10_gram1191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1191_run8.bind (run row17503Orientation.signs 8 0xa973976292a19381a9419180a9207296927691a2905292a172a121a09276a285725182a021a0a980a28590849543))).map Grid.toRows)
private def box17503_10_gram1191_run16 : Option (Grid 11) := box17503_10_gram1191_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1191_run16_eq : (box17503_10_gram1191_run8.bind (run row17503Orientation.signs 8 0xa973976292a19381a9419180a9207296927691a2905292a172a121a09276a285725182a021a0a980a28590849543)) = box17503_10_gram1191_run16 := by decide +kernel

private def box17503_10_gram1191_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1191_run16.bind (run row17503Orientation.signs 8 0xa973976292a19381a9419180a9207296927691a2905292a172a121a09276))).map Grid.toRows)
private def box17503_10_gram1191_run24 : Option (Grid 11) := box17503_10_gram1191_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1191_run24_eq : (box17503_10_gram1191_run16.bind (run row17503Orientation.signs 8 0xa973976292a19381a9419180a9207296927691a2905292a172a121a09276)) = box17503_10_gram1191_run24 := by decide +kernel

private def box17503_10_gram1191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1191_run24.bind (run row17503Orientation.signs 7 0xa973976292a19381a9419180a920))).map Grid.toRows)
private def box17503_10_gram1191_run32 : Option (Grid 11) := box17503_10_gram1191_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1191_run32_eq : (box17503_10_gram1191_run24.bind (run row17503Orientation.signs 7 0xa973976292a19381a9419180a920)) = box17503_10_gram1191_run32 := by decide +kernel

private theorem box17503_10_gram1191_run : box17503_10_gram1189_right.bind (run row17503Orientation.signs 39 0xa973976292a19381a9419180a9207296927691a2905292a172a121a09276a285725182a021a0a980a2859084954375a154a1938143814081903182a091a851a850a8918484a1a3819381a0818031) = box17503_10_gram1191_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa973976292a19381a9419180a9207296927691a2905292a172a121a09276a285725182a021a0a980a2859084954375a154a1938143814081903182a091a851a850a8918484a1a3819381a0818031 box17503_10_gram1191_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa973976292a19381a9419180a9207296927691a2905292a172a121a09276a285725182a021a0a980a2859084954375a154a1938143814081903182a091a8 box17503_10_gram1191_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa973976292a19381a9419180a9207296927691a2905292a172a121a09276a285725182a021a0a980a28590849543 box17503_10_gram1191_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa973976292a19381a9419180a9207296927691a2905292a172a121a09276 box17503_10_gram1191_run24_eq (box17503_10_gram1191_run32_eq))))

def box17503_10_gram1191 : Tree 11 := .close 39 0xa973976292a19381a9419180a9207296927691a2905292a172a121a09276a285725182a021a0a980a2859084954375a154a1938143814081903182a091a851a850a8918484a1a3819381a0818031
private theorem box17503_10_gram1191_checked : box17503_10_gram1191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1189_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1191_run (by decide +kernel)

def box17503_10_gram1189 : Tree 11 := .split 8 0x745187a582a575a154a1a25191a851a8 1 8 (162490318342379) box17503_10_gram1190 box17503_10_gram1191
private theorem box17503_10_gram1189_checked : box17503_10_gram1189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1188_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1189_run box17503_10_gram1189_left_eq box17503_10_gram1189_right_eq box17503_10_gram1190_checked box17503_10_gram1191_checked

private def box17503_10_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1188_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a087a5918375a154a19381a25153a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_10_gram1192_run0 : Option (Grid 11) := box17503_10_gram1192_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1192_run0_eq : (box17503_10_gram1188_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a087a5918375a154a19381a25153a851a8918484a1a381a081)) = box17503_10_gram1192_run0 := by decide +kernel

private def box17503_10_gram1192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1192_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a087a5918375a154a1))).map Grid.toRows)
private def box17503_10_gram1192_run8 : Option (Grid 11) := box17503_10_gram1192_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1192_run8_eq : (box17503_10_gram1192_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a087a5918375a154a1)) = box17503_10_gram1192_run8 := by decide +kernel

private def box17503_10_gram1192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1192_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0))).map Grid.toRows)
private def box17503_10_gram1192_run16 : Option (Grid 11) := box17503_10_gram1192_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1192_run16_eq : (box17503_10_gram1192_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0)) = box17503_10_gram1192_run16 := by decide +kernel

private def box17503_10_gram1192_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1192_run16.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_10_gram1192_run24 : Option (Grid 11) := box17503_10_gram1192_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1192_run24_eq : (box17503_10_gram1192_run16.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_10_gram1192_run24 := by decide +kernel

private theorem box17503_10_gram1192_run : box17503_10_gram1188_right.bind (run row17503Orientation.signs 30 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a087a5918375a154a19381a25153a851a8918484a1a381a081) = box17503_10_gram1192_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a087a5918375a154a19381a25153a851a8918484a1a381a081 box17503_10_gram1192_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a087a5918375a154a1 box17503_10_gram1192_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0 box17503_10_gram1192_run16_eq (box17503_10_gram1192_run24_eq)))

private def box17503_10_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1192_run24 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1192_left : Option (Grid 11) := box17503_10_gram1192_leftRows.map Grid.ofRows
private theorem box17503_10_gram1192_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1192_run24 0 0 1 8 (162490318342379) false = box17503_10_gram1192_left := by decide +kernel

private def box17503_10_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1192_run24 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1192_right : Option (Grid 11) := box17503_10_gram1192_rightRows.map Grid.ofRows
private theorem box17503_10_gram1192_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1192_run24 0 0 1 8 (162490318342379) true = box17503_10_gram1192_right := by decide +kernel

private def box17503_10_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1192_left.bind (run row17503Orientation.signs 8 0x927697a192a1a9819781725121a0918487a184a1a081))).map Grid.toRows)
private def box17503_10_gram1193_run0 : Option (Grid 11) := box17503_10_gram1193_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1193_run0_eq : (box17503_10_gram1192_left.bind (run row17503Orientation.signs 8 0x927697a192a1a9819781725121a0918487a184a1a081)) = box17503_10_gram1193_run0 := by decide +kernel

private def box17503_10_gram1193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1193_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_10_gram1193_run8 : Option (Grid 11) := box17503_10_gram1193_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1193_run8_eq : (box17503_10_gram1193_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_10_gram1193_run8 := by decide +kernel

private theorem box17503_10_gram1193_run : box17503_10_gram1192_left.bind (run row17503Orientation.signs 11 0x927697a192a1a9819781725121a0918487a184a1a081) = box17503_10_gram1193_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a1a9819781725121a0918487a184a1a081 box17503_10_gram1193_run0_eq (box17503_10_gram1193_run8_eq)

def box17503_10_gram1193 : Tree 11 := .close 11 0x927697a192a1a9819781725121a0918487a184a1a081
private theorem box17503_10_gram1193_checked : box17503_10_gram1193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1192_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1193_run (by decide +kernel)

private def box17503_10_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1192_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92191a021a0a940a920409872969276a2859285908495439762905254a192a1a9819381438140817251903182a021a053a891a851a850a8a2859184954384a1a38193814381a081803182a0))).map Grid.toRows)
private def box17503_10_gram1194_run0 : Option (Grid 11) := box17503_10_gram1194_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1194_run0_eq : (box17503_10_gram1192_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92191a021a0a940a920409872969276a2859285908495439762905254a192a1a9819381438140817251903182a021a053a891a851a850a8a2859184954384a1a38193814381a081803182a0)) = box17503_10_gram1194_run0 := by decide +kernel

private def box17503_10_gram1194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1194_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92191a021a0a940a920409872969276a2859285908495439762905254a192a1a9819381438140817251903182a021a053a891a851a850a8a2859184))).map Grid.toRows)
private def box17503_10_gram1194_run8 : Option (Grid 11) := box17503_10_gram1194_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1194_run8_eq : (box17503_10_gram1194_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92191a021a0a940a920409872969276a2859285908495439762905254a192a1a9819381438140817251903182a021a053a891a851a850a8a2859184)) = box17503_10_gram1194_run8 := by decide +kernel

private def box17503_10_gram1194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1194_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92191a021a0a940a920409872969276a2859285908495439762905254a192a1a98193814381408172519031))).map Grid.toRows)
private def box17503_10_gram1194_run16 : Option (Grid 11) := box17503_10_gram1194_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1194_run16_eq : (box17503_10_gram1194_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92191a021a0a940a920409872969276a2859285908495439762905254a192a1a98193814381408172519031)) = box17503_10_gram1194_run16 := by decide +kernel

private def box17503_10_gram1194_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1194_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92191a021a0a940a920409872969276a28592859084954397629052))).map Grid.toRows)
private def box17503_10_gram1194_run24 : Option (Grid 11) := box17503_10_gram1194_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1194_run24_eq : (box17503_10_gram1194_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92191a021a0a940a920409872969276a28592859084954397629052)) = box17503_10_gram1194_run24 := by decide +kernel

private def box17503_10_gram1194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1194_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92191a021a0a940a9204098))).map Grid.toRows)
private def box17503_10_gram1194_run32 : Option (Grid 11) := box17503_10_gram1194_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1194_run32_eq : (box17503_10_gram1194_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92191a021a0a940a9204098)) = box17503_10_gram1194_run32 := by decide +kernel

private def box17503_10_gram1194_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1194_run32.bind (run row17503Orientation.signs 2 0x976297a1))).map Grid.toRows)
private def box17503_10_gram1194_run40 : Option (Grid 11) := box17503_10_gram1194_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1194_run40_eq : (box17503_10_gram1194_run32.bind (run row17503Orientation.signs 2 0x976297a1)) = box17503_10_gram1194_run40 := by decide +kernel

private theorem box17503_10_gram1194_run : box17503_10_gram1192_right.bind (run row17503Orientation.signs 42 0x976297a192a172a1a92191a021a0a940a920409872969276a2859285908495439762905254a192a1a9819381438140817251903182a021a053a891a851a850a8a2859184954384a1a38193814381a081803182a0) = box17503_10_gram1194_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x976297a192a172a1a92191a021a0a940a920409872969276a2859285908495439762905254a192a1a9819381438140817251903182a021a053a891a851a850a8a2859184954384a1a38193814381a081803182a0 box17503_10_gram1194_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x976297a192a172a1a92191a021a0a940a920409872969276a2859285908495439762905254a192a1a9819381438140817251903182a021a053a891a851a850a8a2859184 box17503_10_gram1194_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x976297a192a172a1a92191a021a0a940a920409872969276a2859285908495439762905254a192a1a98193814381408172519031 box17503_10_gram1194_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x976297a192a172a1a92191a021a0a940a920409872969276a28592859084954397629052 box17503_10_gram1194_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x976297a192a172a1a92191a021a0a940a9204098 box17503_10_gram1194_run32_eq (box17503_10_gram1194_run40_eq)))))

def box17503_10_gram1194 : Tree 11 := .close 42 0x976297a192a172a1a92191a021a0a940a920409872969276a2859285908495439762905254a192a1a9819381438140817251903182a021a053a891a851a850a8a2859184954384a1a38193814381a081803182a0
private theorem box17503_10_gram1194_checked : box17503_10_gram1194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1192_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1194_run (by decide +kernel)

def box17503_10_gram1192 : Tree 11 := .split 30 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a087a5918375a154a19381a25153a851a8918484a1a381a081 1 8 (162490318342379) box17503_10_gram1193 box17503_10_gram1194
private theorem box17503_10_gram1192_checked : box17503_10_gram1192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1188_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1192_run box17503_10_gram1192_left_eq box17503_10_gram1192_right_eq box17503_10_gram1193_checked box17503_10_gram1194_checked

def box17503_10_gram1188 : Tree 11 := .split 2 0xa083a381 8 10 (-86218335450391) box17503_10_gram1189 box17503_10_gram1192
private theorem box17503_10_gram1188_checked : box17503_10_gram1188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1187_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1188_run box17503_10_gram1188_left_eq box17503_10_gram1188_right_eq box17503_10_gram1189_checked box17503_10_gram1192_checked

private def box17503_10_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1187_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_10_gram1195_run0 : Option (Grid 11) := box17503_10_gram1195_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1195_run0_eq : (box17503_10_gram1187_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_10_gram1195_run0 := by decide +kernel

private theorem box17503_10_gram1195_run : box17503_10_gram1187_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_10_gram1195_run0 :=
  box17503_10_gram1195_run0_eq

private def box17503_10_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1195_run0 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1195_left : Option (Grid 11) := box17503_10_gram1195_leftRows.map Grid.ofRows
private theorem box17503_10_gram1195_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1195_run0 0 0 8 10 (-86218335450391) false = box17503_10_gram1195_left := by decide +kernel

private def box17503_10_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1195_run0 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1195_right : Option (Grid 11) := box17503_10_gram1195_rightRows.map Grid.ofRows
private theorem box17503_10_gram1195_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1195_run0 0 0 8 10 (-86218335450391) true = box17503_10_gram1195_right := by decide +kernel

private def box17503_10_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1195_left.bind (run row17503Orientation.signs 7 0x90319381a251a03191a851a8a381))).map Grid.toRows)
private def box17503_10_gram1196_run0 : Option (Grid 11) := box17503_10_gram1196_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1196_run0_eq : (box17503_10_gram1195_left.bind (run row17503Orientation.signs 7 0x90319381a251a03191a851a8a381)) = box17503_10_gram1196_run0 := by decide +kernel

private theorem box17503_10_gram1196_run : box17503_10_gram1195_left.bind (run row17503Orientation.signs 7 0x90319381a251a03191a851a8a381) = box17503_10_gram1196_run0 :=
  box17503_10_gram1196_run0_eq

private def box17503_10_gram1196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1196_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1196_left : Option (Grid 11) := box17503_10_gram1196_leftRows.map Grid.ofRows
private theorem box17503_10_gram1196_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1196_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1196_left := by decide +kernel

private def box17503_10_gram1196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1196_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1196_right : Option (Grid 11) := box17503_10_gram1196_rightRows.map Grid.ofRows
private theorem box17503_10_gram1196_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1196_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1196_right := by decide +kernel

private def box17503_10_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1196_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a0a285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1197_run0 : Option (Grid 11) := box17503_10_gram1197_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1197_run0_eq : (box17503_10_gram1196_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a0a285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_10_gram1197_run0 := by decide +kernel

private def box17503_10_gram1197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1197_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a0a285a943954354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_10_gram1197_run8 : Option (Grid 11) := box17503_10_gram1197_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1197_run8_eq : (box17503_10_gram1197_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a0a285a943954354a1a98193814381408182a0)) = box17503_10_gram1197_run8 := by decide +kernel

private def box17503_10_gram1197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1197_run8.bind (run row17503Orientation.signs 7 0x809490a29052a285928582a0a285))).map Grid.toRows)
private def box17503_10_gram1197_run16 : Option (Grid 11) := box17503_10_gram1197_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1197_run16_eq : (box17503_10_gram1197_run8.bind (run row17503Orientation.signs 7 0x809490a29052a285928582a0a285)) = box17503_10_gram1197_run16 := by decide +kernel

private theorem box17503_10_gram1197_run : box17503_10_gram1196_left.bind (run row17503Orientation.signs 23 0x809490a29052a285928582a0a285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031) = box17503_10_gram1197_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a29052a285928582a0a285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031 box17503_10_gram1197_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a29052a285928582a0a285a943954354a1a98193814381408182a0 box17503_10_gram1197_run8_eq (box17503_10_gram1197_run16_eq))

def box17503_10_gram1197 : Tree 11 := .close 23 0x809490a29052a285928582a0a285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_10_gram1197_checked : box17503_10_gram1197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1196_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1197_run (by decide +kernel)

private def box17503_10_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1196_right.bind (run row17503Orientation.signs 8 0xa28582a0a28593814381a94182a091a851a884a1a0818031))).map Grid.toRows)
private def box17503_10_gram1198_run0 : Option (Grid 11) := box17503_10_gram1198_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1198_run0_eq : (box17503_10_gram1196_right.bind (run row17503Orientation.signs 8 0xa28582a0a28593814381a94182a091a851a884a1a0818031)) = box17503_10_gram1198_run0 := by decide +kernel

private def box17503_10_gram1198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1198_run0.bind (run row17503Orientation.signs 4 0xa28582a0a2859381))).map Grid.toRows)
private def box17503_10_gram1198_run8 : Option (Grid 11) := box17503_10_gram1198_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1198_run8_eq : (box17503_10_gram1198_run0.bind (run row17503Orientation.signs 4 0xa28582a0a2859381)) = box17503_10_gram1198_run8 := by decide +kernel

private theorem box17503_10_gram1198_run : box17503_10_gram1196_right.bind (run row17503Orientation.signs 12 0xa28582a0a28593814381a94182a091a851a884a1a0818031) = box17503_10_gram1198_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28593814381a94182a091a851a884a1a0818031 box17503_10_gram1198_run0_eq (box17503_10_gram1198_run8_eq)

private def box17503_10_gram1198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1198_run8 0 0 1 10 (117531644952031) false).map Grid.toRows)
private def box17503_10_gram1198_left : Option (Grid 11) := box17503_10_gram1198_leftRows.map Grid.ofRows
private theorem box17503_10_gram1198_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1198_run8 0 0 1 10 (117531644952031) false = box17503_10_gram1198_left := by decide +kernel

private def box17503_10_gram1198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1198_run8 0 0 1 10 (117531644952031) true).map Grid.toRows)
private def box17503_10_gram1198_right : Option (Grid 11) := box17503_10_gram1198_rightRows.map Grid.ofRows
private theorem box17503_10_gram1198_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1198_run8 0 0 1 10 (117531644952031) true = box17503_10_gram1198_right := by decide +kernel

private def box17503_10_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1198_left.bind (run row17503Orientation.signs 8 0x927697a192a1a251725121a051a89184a94375a184a1a381a081))).map Grid.toRows)
private def box17503_10_gram1199_run0 : Option (Grid 11) := box17503_10_gram1199_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1199_run0_eq : (box17503_10_gram1198_left.bind (run row17503Orientation.signs 8 0x927697a192a1a251725121a051a89184a94375a184a1a381a081)) = box17503_10_gram1199_run0 := by decide +kernel

private def box17503_10_gram1199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1199_run0.bind (run row17503Orientation.signs 5 0x927697a192a1a2517251))).map Grid.toRows)
private def box17503_10_gram1199_run8 : Option (Grid 11) := box17503_10_gram1199_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1199_run8_eq : (box17503_10_gram1199_run0.bind (run row17503Orientation.signs 5 0x927697a192a1a2517251)) = box17503_10_gram1199_run8 := by decide +kernel

private theorem box17503_10_gram1199_run : box17503_10_gram1198_left.bind (run row17503Orientation.signs 13 0x927697a192a1a251725121a051a89184a94375a184a1a381a081) = box17503_10_gram1199_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a1a251725121a051a89184a94375a184a1a381a081 box17503_10_gram1199_run0_eq (box17503_10_gram1199_run8_eq)

def box17503_10_gram1199 : Tree 11 := .close 13 0x927697a192a1a251725121a051a89184a94375a184a1a381a081
private theorem box17503_10_gram1199_checked : box17503_10_gram1199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1198_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1199_run (by decide +kernel)

private def box17503_10_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1198_right.bind (run row17503Orientation.signs 8 0x4098809490a29052a94191809276a285905297a192a1725182a021a091a850a891849084a943954375a184a154a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1200_run0 : Option (Grid 11) := box17503_10_gram1200_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1200_run0_eq : (box17503_10_gram1198_right.bind (run row17503Orientation.signs 8 0x4098809490a29052a94191809276a285905297a192a1725182a021a091a850a891849084a943954375a184a154a140a1a381a081)) = box17503_10_gram1200_run0 := by decide +kernel

private def box17503_10_gram1200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1200_run0.bind (run row17503Orientation.signs 8 0x4098809490a29052a94191809276a285905297a192a1725182a021a091a850a891849084))).map Grid.toRows)
private def box17503_10_gram1200_run8 : Option (Grid 11) := box17503_10_gram1200_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1200_run8_eq : (box17503_10_gram1200_run0.bind (run row17503Orientation.signs 8 0x4098809490a29052a94191809276a285905297a192a1725182a021a091a850a891849084)) = box17503_10_gram1200_run8 := by decide +kernel

private def box17503_10_gram1200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1200_run8.bind (run row17503Orientation.signs 8 0x4098809490a29052a94191809276a285905297a1))).map Grid.toRows)
private def box17503_10_gram1200_run16 : Option (Grid 11) := box17503_10_gram1200_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1200_run16_eq : (box17503_10_gram1200_run8.bind (run row17503Orientation.signs 8 0x4098809490a29052a94191809276a285905297a1)) = box17503_10_gram1200_run16 := by decide +kernel

private def box17503_10_gram1200_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1200_run16.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_10_gram1200_run24 : Option (Grid 11) := box17503_10_gram1200_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1200_run24_eq : (box17503_10_gram1200_run16.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_10_gram1200_run24 := by decide +kernel

private theorem box17503_10_gram1200_run : box17503_10_gram1198_right.bind (run row17503Orientation.signs 26 0x4098809490a29052a94191809276a285905297a192a1725182a021a091a850a891849084a943954375a184a154a140a1a381a081) = box17503_10_gram1200_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x4098809490a29052a94191809276a285905297a192a1725182a021a091a850a891849084a943954375a184a154a140a1a381a081 box17503_10_gram1200_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x4098809490a29052a94191809276a285905297a192a1725182a021a091a850a891849084 box17503_10_gram1200_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x4098809490a29052a94191809276a285905297a1 box17503_10_gram1200_run16_eq (box17503_10_gram1200_run24_eq)))

def box17503_10_gram1200 : Tree 11 := .close 26 0x4098809490a29052a94191809276a285905297a192a1725182a021a091a850a891849084a943954375a184a154a140a1a381a081
private theorem box17503_10_gram1200_checked : box17503_10_gram1200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1198_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1200_run (by decide +kernel)

def box17503_10_gram1198 : Tree 11 := .split 12 0xa28582a0a28593814381a94182a091a851a884a1a0818031 1 10 (117531644952031) box17503_10_gram1199 box17503_10_gram1200
private theorem box17503_10_gram1198_checked : box17503_10_gram1198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1196_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1198_run box17503_10_gram1198_left_eq box17503_10_gram1198_right_eq box17503_10_gram1199_checked box17503_10_gram1200_checked

def box17503_10_gram1196 : Tree 11 := .split 7 0x90319381a251a03191a851a8a381 1 8 (162490318342379) box17503_10_gram1197 box17503_10_gram1198
private theorem box17503_10_gram1196_checked : box17503_10_gram1196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1195_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1196_run box17503_10_gram1196_left_eq box17503_10_gram1196_right_eq box17503_10_gram1197_checked box17503_10_gram1198_checked

private def box17503_10_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1195_right.bind (run row17503Orientation.signs 3 0xa25191a851a8))).map Grid.toRows)
private def box17503_10_gram1201_run0 : Option (Grid 11) := box17503_10_gram1201_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1201_run0_eq : (box17503_10_gram1195_right.bind (run row17503Orientation.signs 3 0xa25191a851a8)) = box17503_10_gram1201_run0 := by decide +kernel

private theorem box17503_10_gram1201_run : box17503_10_gram1195_right.bind (run row17503Orientation.signs 3 0xa25191a851a8) = box17503_10_gram1201_run0 :=
  box17503_10_gram1201_run0_eq

private def box17503_10_gram1201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1201_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1201_left : Option (Grid 11) := box17503_10_gram1201_leftRows.map Grid.ofRows
private theorem box17503_10_gram1201_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1201_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1201_left := by decide +kernel

private def box17503_10_gram1201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1201_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1201_right : Option (Grid 11) := box17503_10_gram1201_rightRows.map Grid.ofRows
private theorem box17503_10_gram1201_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1201_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1201_right := by decide +kernel

private def box17503_10_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1201_left.bind (run row17503Orientation.signs 8 0x908490a2a092905292a191a021a08490a940a9204098a285905292a182a021a0a2859084954354a1a981938143814081903182a053a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1202_run0 : Option (Grid 11) := box17503_10_gram1202_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1202_run0_eq : (box17503_10_gram1201_left.bind (run row17503Orientation.signs 8 0x908490a2a092905292a191a021a08490a940a9204098a285905292a182a021a0a2859084954354a1a981938143814081903182a053a850a8918484a1a3819381a0818031)) = box17503_10_gram1202_run0 := by decide +kernel

private def box17503_10_gram1202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1202_run0.bind (run row17503Orientation.signs 8 0x908490a2a092905292a191a021a08490a940a9204098a285905292a182a021a0a2859084954354a1a981938143814081903182a0))).map Grid.toRows)
private def box17503_10_gram1202_run8 : Option (Grid 11) := box17503_10_gram1202_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1202_run8_eq : (box17503_10_gram1202_run0.bind (run row17503Orientation.signs 8 0x908490a2a092905292a191a021a08490a940a9204098a285905292a182a021a0a2859084954354a1a981938143814081903182a0)) = box17503_10_gram1202_run8 := by decide +kernel

private def box17503_10_gram1202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1202_run8.bind (run row17503Orientation.signs 8 0x908490a2a092905292a191a021a08490a940a9204098a285905292a182a021a0a2859084))).map Grid.toRows)
private def box17503_10_gram1202_run16 : Option (Grid 11) := box17503_10_gram1202_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1202_run16_eq : (box17503_10_gram1202_run8.bind (run row17503Orientation.signs 8 0x908490a2a092905292a191a021a08490a940a9204098a285905292a182a021a0a2859084)) = box17503_10_gram1202_run16 := by decide +kernel

private def box17503_10_gram1202_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1202_run16.bind (run row17503Orientation.signs 8 0x908490a2a092905292a191a021a08490a940a920))).map Grid.toRows)
private def box17503_10_gram1202_run24 : Option (Grid 11) := box17503_10_gram1202_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1202_run24_eq : (box17503_10_gram1202_run16.bind (run row17503Orientation.signs 8 0x908490a2a092905292a191a021a08490a940a920)) = box17503_10_gram1202_run24 := by decide +kernel

private def box17503_10_gram1202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1202_run24.bind (run row17503Orientation.signs 2 0x908490a2))).map Grid.toRows)
private def box17503_10_gram1202_run32 : Option (Grid 11) := box17503_10_gram1202_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1202_run32_eq : (box17503_10_gram1202_run24.bind (run row17503Orientation.signs 2 0x908490a2)) = box17503_10_gram1202_run32 := by decide +kernel

private theorem box17503_10_gram1202_run : box17503_10_gram1201_left.bind (run row17503Orientation.signs 34 0x908490a2a092905292a191a021a08490a940a9204098a285905292a182a021a0a2859084954354a1a981938143814081903182a053a850a8918484a1a3819381a0818031) = box17503_10_gram1202_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x908490a2a092905292a191a021a08490a940a9204098a285905292a182a021a0a2859084954354a1a981938143814081903182a053a850a8918484a1a3819381a0818031 box17503_10_gram1202_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x908490a2a092905292a191a021a08490a940a9204098a285905292a182a021a0a2859084954354a1a981938143814081903182a0 box17503_10_gram1202_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x908490a2a092905292a191a021a08490a940a9204098a285905292a182a021a0a2859084 box17503_10_gram1202_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x908490a2a092905292a191a021a08490a940a920 box17503_10_gram1202_run24_eq (box17503_10_gram1202_run32_eq))))

def box17503_10_gram1202 : Tree 11 := .close 34 0x908490a2a092905292a191a021a08490a940a9204098a285905292a182a021a0a2859084954354a1a981938143814081903182a053a850a8918484a1a3819381a0818031
private theorem box17503_10_gram1202_checked : box17503_10_gram1202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1201_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1202_run (by decide +kernel)

private def box17503_10_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1201_right.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a9814081849092859184954390529381438140818490928591849543905243814081849092859543905293819285918495434381408184909052725121a0a285928582a0a285954375a154a1938143814081903182a053a891a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1203_run0 : Option (Grid 11) := box17503_10_gram1203_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1203_run0_eq : (box17503_10_gram1201_right.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a9814081849092859184954390529381438140818490928591849543905243814081849092859543905293819285918495434381408184909052725121a0a285928582a0a285954375a154a1938143814081903182a053a891a851a850a8918484a1a3819381a0818031)) = box17503_10_gram1203_run0 := by decide +kernel

private def box17503_10_gram1203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1203_run0.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a9814081849092859184954390529381438140818490928591849543905243814081849092859543905293819285918495434381408184909052725121a0a285928582a0a285954375a154a1938143814081903182a053a891a8))).map Grid.toRows)
private def box17503_10_gram1203_run8 : Option (Grid 11) := box17503_10_gram1203_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1203_run8_eq : (box17503_10_gram1203_run0.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a9814081849092859184954390529381438140818490928591849543905243814081849092859543905293819285918495434381408184909052725121a0a285928582a0a285954375a154a1938143814081903182a053a891a8)) = box17503_10_gram1203_run8 := by decide +kernel

private def box17503_10_gram1203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1203_run8.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a9814081849092859184954390529381438140818490928591849543905243814081849092859543905293819285918495434381408184909052725121a0a285928582a0a285954375a1))).map Grid.toRows)
private def box17503_10_gram1203_run16 : Option (Grid 11) := box17503_10_gram1203_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1203_run16_eq : (box17503_10_gram1203_run8.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a9814081849092859184954390529381438140818490928591849543905243814081849092859543905293819285918495434381408184909052725121a0a285928582a0a285954375a1)) = box17503_10_gram1203_run16 := by decide +kernel

private def box17503_10_gram1203_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1203_run16.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a9814081849092859184954390529381438140818490928591849543905243814081849092859543905293819285918495434381408184909052))).map Grid.toRows)
private def box17503_10_gram1203_run24 : Option (Grid 11) := box17503_10_gram1203_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1203_run24_eq : (box17503_10_gram1203_run16.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a9814081849092859184954390529381438140818490928591849543905243814081849092859543905293819285918495434381408184909052)) = box17503_10_gram1203_run24 := by decide +kernel

private def box17503_10_gram1203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1203_run24.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a98140818490928591849543905293814381408184909285918495439052438140818490928595439052))).map Grid.toRows)
private def box17503_10_gram1203_run32 : Option (Grid 11) := box17503_10_gram1203_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1203_run32_eq : (box17503_10_gram1203_run24.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a98140818490928591849543905293814381408184909285918495439052438140818490928595439052)) = box17503_10_gram1203_run32 := by decide +kernel

private def box17503_10_gram1203_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1203_run32.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a981408184909285918495439052938143814081849092859184))).map Grid.toRows)
private def box17503_10_gram1203_run40 : Option (Grid 11) := box17503_10_gram1203_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1203_run40_eq : (box17503_10_gram1203_run32.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a981408184909285918495439052938143814081849092859184)) = box17503_10_gram1203_run40 := by decide +kernel

private def box17503_10_gram1203_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1203_run40.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a9814081849092859184))).map Grid.toRows)
private def box17503_10_gram1203_run48 : Option (Grid 11) := box17503_10_gram1203_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1203_run48_eq : (box17503_10_gram1203_run40.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a9814081849092859184)) = box17503_10_gram1203_run48 := by decide +kernel

private def box17503_10_gram1203_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1203_run48.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098))).map Grid.toRows)
private def box17503_10_gram1203_run56 : Option (Grid 11) := box17503_10_gram1203_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1203_run56_eq : (box17503_10_gram1203_run48.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098)) = box17503_10_gram1203_run56 := by decide +kernel

private def box17503_10_gram1203_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1203_run56.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a7729692769184))).map Grid.toRows)
private def box17503_10_gram1203_run64 : Option (Grid 11) := box17503_10_gram1203_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1203_run64_eq : (box17503_10_gram1203_run56.bind (run row17503Orientation.signs 8 0xa941a9219180a92021a921a7729692769184)) = box17503_10_gram1203_run64 := by decide +kernel

private def box17503_10_gram1203_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1203_run64.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_10_gram1203_run72 : Option (Grid 11) := box17503_10_gram1203_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1203_run72_eq : (box17503_10_gram1203_run64.bind (run row17503Orientation.signs 1 0xa941)) = box17503_10_gram1203_run72 := by decide +kernel

private theorem box17503_10_gram1203_run : box17503_10_gram1201_right.bind (run row17503Orientation.signs 73 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a9814081849092859184954390529381438140818490928591849543905243814081849092859543905293819285918495434381408184909052725121a0a285928582a0a285954375a154a1938143814081903182a053a891a851a850a8918484a1a3819381a0818031) = box17503_10_gram1203_run72 :=
  run_from_eq row17503Orientation.signs 8 65 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a9814081849092859184954390529381438140818490928591849543905243814081849092859543905293819285918495434381408184909052725121a0a285928582a0a285954375a154a1938143814081903182a053a891a851a850a8918484a1a3819381a0818031 box17503_10_gram1203_run0_eq (run_from_eq row17503Orientation.signs 8 57 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a9814081849092859184954390529381438140818490928591849543905243814081849092859543905293819285918495434381408184909052725121a0a285928582a0a285954375a154a1938143814081903182a053a891a8 box17503_10_gram1203_run8_eq (run_from_eq row17503Orientation.signs 8 49 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a9814081849092859184954390529381438140818490928591849543905243814081849092859543905293819285918495434381408184909052725121a0a285928582a0a285954375a1 box17503_10_gram1203_run16_eq (run_from_eq row17503Orientation.signs 8 41 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a9814081849092859184954390529381438140818490928591849543905243814081849092859543905293819285918495434381408184909052 box17503_10_gram1203_run24_eq (run_from_eq row17503Orientation.signs 8 33 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a98140818490928591849543905293814381408184909285918495439052438140818490928595439052 box17503_10_gram1203_run32_eq (run_from_eq row17503Orientation.signs 8 25 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a981408184909285918495439052938143814081849092859184 box17503_10_gram1203_run40_eq (run_from_eq row17503Orientation.signs 8 17 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a9814081849092859184 box17503_10_gram1203_run48_eq (run_from_eq row17503Orientation.signs 8 9 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098 box17503_10_gram1203_run56_eq (run_from_eq row17503Orientation.signs 8 1 0xa941a9219180a92021a921a7729692769184 box17503_10_gram1203_run64_eq (box17503_10_gram1203_run72_eq)))))))))

def box17503_10_gram1203 : Tree 11 := .close 73 0xa941a9219180a92021a921a772969276918491a29762905297a192a18490a9404098918490849052a9814081849092859184954390529381438140818490928591849543905243814081849092859543905293819285918495434381408184909052725121a0a285928582a0a285954375a154a1938143814081903182a053a891a851a850a8918484a1a3819381a0818031
private theorem box17503_10_gram1203_checked : box17503_10_gram1203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1201_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1203_run (by decide +kernel)

def box17503_10_gram1201 : Tree 11 := .split 3 0xa25191a851a8 1 8 (162490318342379) box17503_10_gram1202 box17503_10_gram1203
private theorem box17503_10_gram1201_checked : box17503_10_gram1201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1195_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1201_run box17503_10_gram1201_left_eq box17503_10_gram1201_right_eq box17503_10_gram1202_checked box17503_10_gram1203_checked

def box17503_10_gram1195 : Tree 11 := .split 2 0x91a451a4 8 10 (-86218335450391) box17503_10_gram1196 box17503_10_gram1201
private theorem box17503_10_gram1195_checked : box17503_10_gram1195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1187_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1195_run box17503_10_gram1195_left_eq box17503_10_gram1195_right_eq box17503_10_gram1196_checked box17503_10_gram1201_checked

def box17503_10_gram1187 : Tree 11 := .split 1 0x8031 1 10 (111268983051703) box17503_10_gram1188 box17503_10_gram1195
theorem box17503_10_gram1187_checked : box17503_10_gram1187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1186_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1187_run box17503_10_gram1187_left_eq box17503_10_gram1187_right_eq box17503_10_gram1188_checked box17503_10_gram1195_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
