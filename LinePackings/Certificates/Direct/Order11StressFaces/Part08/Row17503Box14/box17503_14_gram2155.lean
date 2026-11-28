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
private def box17503_14_gram2155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2131_right.bind (run row17503Orientation.signs 8 0x91839381918393819183438191a451a4a371))).map Grid.toRows)
private def box17503_14_gram2155_run0 : Option (Grid 11) := box17503_14_gram2155_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2155_run0_eq : (box17503_14_gram2131_right.bind (run row17503Orientation.signs 8 0x91839381918393819183438191a451a4a371)) = box17503_14_gram2155_run0 := by decide +kernel

private def box17503_14_gram2155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2155_run0.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_14_gram2155_run8 : Option (Grid 11) := box17503_14_gram2155_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2155_run8_eq : (box17503_14_gram2155_run0.bind (run row17503Orientation.signs 1 0x9183)) = box17503_14_gram2155_run8 := by decide +kernel

private theorem box17503_14_gram2155_run : box17503_14_gram2131_right.bind (run row17503Orientation.signs 9 0x91839381918393819183438191a451a4a371) = box17503_14_gram2155_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91839381918393819183438191a451a4a371 box17503_14_gram2155_run0_eq (box17503_14_gram2155_run8_eq)

private def box17503_14_gram2155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2155_run8 0 0 8 10 (-15741129565987) false).map Grid.toRows)
private def box17503_14_gram2155_left : Option (Grid 11) := box17503_14_gram2155_leftRows.map Grid.ofRows
private theorem box17503_14_gram2155_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2155_run8 0 0 8 10 (-15741129565987) false = box17503_14_gram2155_left := by decide +kernel

private def box17503_14_gram2155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2155_run8 0 0 8 10 (-15741129565987) true).map Grid.toRows)
private def box17503_14_gram2155_right : Option (Grid 11) := box17503_14_gram2155_rightRows.map Grid.ofRows
private theorem box17503_14_gram2155_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2155_run8 0 0 8 10 (-15741129565987) true = box17503_14_gram2155_right := by decide +kernel

private def box17503_14_gram2156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2155_left.bind (run row17503Orientation.signs 1 0x95a8))).map Grid.toRows)
private def box17503_14_gram2156_run0 : Option (Grid 11) := box17503_14_gram2156_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2156_run0_eq : (box17503_14_gram2155_left.bind (run row17503Orientation.signs 1 0x95a8)) = box17503_14_gram2156_run0 := by decide +kernel

private theorem box17503_14_gram2156_run : box17503_14_gram2155_left.bind (run row17503Orientation.signs 1 0x95a8) = box17503_14_gram2156_run0 :=
  box17503_14_gram2156_run0_eq

private def box17503_14_gram2156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2156_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram2156_left : Option (Grid 11) := box17503_14_gram2156_leftRows.map Grid.ofRows
private theorem box17503_14_gram2156_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2156_run0 0 0 1 8 (188687280159868) false = box17503_14_gram2156_left := by decide +kernel

private def box17503_14_gram2156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2156_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram2156_right : Option (Grid 11) := box17503_14_gram2156_rightRows.map Grid.ofRows
private theorem box17503_14_gram2156_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2156_run0 0 0 1 8 (188687280159868) true = box17503_14_gram2156_right := by decide +kernel

private def box17503_14_gram2157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2156_left.bind (run row17503Orientation.signs 2 0x90318031))).map Grid.toRows)
private def box17503_14_gram2157_run0 : Option (Grid 11) := box17503_14_gram2157_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2157_run0_eq : (box17503_14_gram2156_left.bind (run row17503Orientation.signs 2 0x90318031)) = box17503_14_gram2157_run0 := by decide +kernel

private theorem box17503_14_gram2157_run : box17503_14_gram2156_left.bind (run row17503Orientation.signs 2 0x90318031) = box17503_14_gram2157_run0 :=
  box17503_14_gram2157_run0_eq

private def box17503_14_gram2157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2157_run0 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram2157_left : Option (Grid 11) := box17503_14_gram2157_leftRows.map Grid.ofRows
private theorem box17503_14_gram2157_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2157_run0 0 0 1 10 (145188335813993) false = box17503_14_gram2157_left := by decide +kernel

private def box17503_14_gram2157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2157_run0 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram2157_right : Option (Grid 11) := box17503_14_gram2157_rightRows.map Grid.ofRows
private theorem box17503_14_gram2157_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2157_run0 0 0 1 10 (145188335813993) true = box17503_14_gram2157_right := by decide +kernel

private def box17503_14_gram2158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2157_left.bind (run row17503Orientation.signs 8 0x612093a8a251a941213032549183425154a1438193a853a851a8918484a1a381a941))).map Grid.toRows)
private def box17503_14_gram2158_run0 : Option (Grid 11) := box17503_14_gram2158_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2158_run0_eq : (box17503_14_gram2157_left.bind (run row17503Orientation.signs 8 0x612093a8a251a941213032549183425154a1438193a853a851a8918484a1a381a941)) = box17503_14_gram2158_run0 := by decide +kernel

private def box17503_14_gram2158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2158_run0.bind (run row17503Orientation.signs 8 0x612093a8a251a941213032549183425154a1))).map Grid.toRows)
private def box17503_14_gram2158_run8 : Option (Grid 11) := box17503_14_gram2158_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2158_run8_eq : (box17503_14_gram2158_run0.bind (run row17503Orientation.signs 8 0x612093a8a251a941213032549183425154a1)) = box17503_14_gram2158_run8 := by decide +kernel

private def box17503_14_gram2158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2158_run8.bind (run row17503Orientation.signs 1 0x6120))).map Grid.toRows)
private def box17503_14_gram2158_run16 : Option (Grid 11) := box17503_14_gram2158_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2158_run16_eq : (box17503_14_gram2158_run8.bind (run row17503Orientation.signs 1 0x6120)) = box17503_14_gram2158_run16 := by decide +kernel

private theorem box17503_14_gram2158_run : box17503_14_gram2157_left.bind (run row17503Orientation.signs 17 0x612093a8a251a941213032549183425154a1438193a853a851a8918484a1a381a941) = box17503_14_gram2158_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x612093a8a251a941213032549183425154a1438193a853a851a8918484a1a381a941 box17503_14_gram2158_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x612093a8a251a941213032549183425154a1 box17503_14_gram2158_run8_eq (box17503_14_gram2158_run16_eq))

private def box17503_14_gram2158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2158_run16 0 0 8 10 (-21905282244464) false).map Grid.toRows)
private def box17503_14_gram2158_left : Option (Grid 11) := box17503_14_gram2158_leftRows.map Grid.ofRows
private theorem box17503_14_gram2158_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2158_run16 0 0 8 10 (-21905282244464) false = box17503_14_gram2158_left := by decide +kernel

private def box17503_14_gram2158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2158_run16 0 0 8 10 (-21905282244464) true).map Grid.toRows)
private def box17503_14_gram2158_right : Option (Grid 11) := box17503_14_gram2158_rightRows.map Grid.ofRows
private theorem box17503_14_gram2158_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2158_run16 0 0 8 10 (-21905282244464) true = box17503_14_gram2158_right := by decide +kernel

private def box17503_14_gram2159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2158_left.bind (run row17503Orientation.signs 2 0x53a884a1))).map Grid.toRows)
private def box17503_14_gram2159_run0 : Option (Grid 11) := box17503_14_gram2159_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2159_run0_eq : (box17503_14_gram2158_left.bind (run row17503Orientation.signs 2 0x53a884a1)) = box17503_14_gram2159_run0 := by decide +kernel

private theorem box17503_14_gram2159_run : box17503_14_gram2158_left.bind (run row17503Orientation.signs 2 0x53a884a1) = box17503_14_gram2159_run0 :=
  box17503_14_gram2159_run0_eq

private def box17503_14_gram2159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2159_run0 0 0 1 8 (182698065279661) false).map Grid.toRows)
private def box17503_14_gram2159_left : Option (Grid 11) := box17503_14_gram2159_leftRows.map Grid.ofRows
private theorem box17503_14_gram2159_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2159_run0 0 0 1 8 (182698065279661) false = box17503_14_gram2159_left := by decide +kernel

private def box17503_14_gram2159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2159_run0 0 0 1 8 (182698065279661) true).map Grid.toRows)
private def box17503_14_gram2159_right : Option (Grid 11) := box17503_14_gram2159_rightRows.map Grid.ofRows
private theorem box17503_14_gram2159_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2159_run0 0 0 1 8 (182698065279661) true = box17503_14_gram2159_right := by decide +kernel

private def box17503_14_gram2160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2159_left.bind (run row17503Orientation.signs 8 0x905292a1a251215091a890a850a8a9439543a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram2160_run0 : Option (Grid 11) := box17503_14_gram2160_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2160_run0_eq : (box17503_14_gram2159_left.bind (run row17503Orientation.signs 8 0x905292a1a251215091a890a850a8a9439543a3814381a0818031)) = box17503_14_gram2160_run0 := by decide +kernel

private def box17503_14_gram2160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2160_run0.bind (run row17503Orientation.signs 5 0x905292a1a251215091a8))).map Grid.toRows)
private def box17503_14_gram2160_run8 : Option (Grid 11) := box17503_14_gram2160_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2160_run8_eq : (box17503_14_gram2160_run0.bind (run row17503Orientation.signs 5 0x905292a1a251215091a8)) = box17503_14_gram2160_run8 := by decide +kernel

private theorem box17503_14_gram2160_run : box17503_14_gram2159_left.bind (run row17503Orientation.signs 13 0x905292a1a251215091a890a850a8a9439543a3814381a0818031) = box17503_14_gram2160_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x905292a1a251215091a890a850a8a9439543a3814381a0818031 box17503_14_gram2160_run0_eq (box17503_14_gram2160_run8_eq)

def box17503_14_gram2160 : Tree 11 := .close 13 0x905292a1a251215091a890a850a8a9439543a3814381a0818031
private theorem box17503_14_gram2160_checked : box17503_14_gram2160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2159_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2160_run (by decide +kernel)

private def box17503_14_gram2161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2159_right.bind (run row17503Orientation.signs 8 0x905292a1a251215095a891a890a850a8a9439543a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram2161_run0 : Option (Grid 11) := box17503_14_gram2161_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2161_run0_eq : (box17503_14_gram2159_right.bind (run row17503Orientation.signs 8 0x905292a1a251215095a891a890a850a8a9439543a3814381a0818031)) = box17503_14_gram2161_run0 := by decide +kernel

private def box17503_14_gram2161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2161_run0.bind (run row17503Orientation.signs 6 0x905292a1a251215095a891a8))).map Grid.toRows)
private def box17503_14_gram2161_run8 : Option (Grid 11) := box17503_14_gram2161_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2161_run8_eq : (box17503_14_gram2161_run0.bind (run row17503Orientation.signs 6 0x905292a1a251215095a891a8)) = box17503_14_gram2161_run8 := by decide +kernel

private theorem box17503_14_gram2161_run : box17503_14_gram2159_right.bind (run row17503Orientation.signs 14 0x905292a1a251215095a891a890a850a8a9439543a3814381a0818031) = box17503_14_gram2161_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x905292a1a251215095a891a890a850a8a9439543a3814381a0818031 box17503_14_gram2161_run0_eq (box17503_14_gram2161_run8_eq)

def box17503_14_gram2161 : Tree 11 := .close 14 0x905292a1a251215095a891a890a850a8a9439543a3814381a0818031
private theorem box17503_14_gram2161_checked : box17503_14_gram2161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2159_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2161_run (by decide +kernel)

def box17503_14_gram2159 : Tree 11 := .split 2 0x53a884a1 1 8 (182698065279661) box17503_14_gram2160 box17503_14_gram2161
private theorem box17503_14_gram2159_checked : box17503_14_gram2159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2158_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2159_run box17503_14_gram2159_left_eq box17503_14_gram2159_right_eq box17503_14_gram2160_checked box17503_14_gram2161_checked

private def box17503_14_gram2162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2158_right.bind (run row17503Orientation.signs 8 0xa841849090a89062925140519541213091a892853254605454a165714251a941954182a095a875a853a851a850a8918487a3918384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2162_run0 : Option (Grid 11) := box17503_14_gram2162_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2162_run0_eq : (box17503_14_gram2158_right.bind (run row17503Orientation.signs 8 0xa841849090a89062925140519541213091a892853254605454a165714251a941954182a095a875a853a851a850a8918487a3918384a140a1a381a081)) = box17503_14_gram2162_run0 := by decide +kernel

private def box17503_14_gram2162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2162_run0.bind (run row17503Orientation.signs 8 0xa841849090a89062925140519541213091a892853254605454a165714251a941954182a095a875a853a851a8))).map Grid.toRows)
private def box17503_14_gram2162_run8 : Option (Grid 11) := box17503_14_gram2162_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2162_run8_eq : (box17503_14_gram2162_run0.bind (run row17503Orientation.signs 8 0xa841849090a89062925140519541213091a892853254605454a165714251a941954182a095a875a853a851a8)) = box17503_14_gram2162_run8 := by decide +kernel

private def box17503_14_gram2162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2162_run8.bind (run row17503Orientation.signs 8 0xa841849090a89062925140519541213091a892853254605454a16571))).map Grid.toRows)
private def box17503_14_gram2162_run16 : Option (Grid 11) := box17503_14_gram2162_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2162_run16_eq : (box17503_14_gram2162_run8.bind (run row17503Orientation.signs 8 0xa841849090a89062925140519541213091a892853254605454a16571)) = box17503_14_gram2162_run16 := by decide +kernel

private def box17503_14_gram2162_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2162_run16.bind (run row17503Orientation.signs 6 0xa841849090a8906292514051))).map Grid.toRows)
private def box17503_14_gram2162_run24 : Option (Grid 11) := box17503_14_gram2162_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2162_run24_eq : (box17503_14_gram2162_run16.bind (run row17503Orientation.signs 6 0xa841849090a8906292514051)) = box17503_14_gram2162_run24 := by decide +kernel

private theorem box17503_14_gram2162_run : box17503_14_gram2158_right.bind (run row17503Orientation.signs 30 0xa841849090a89062925140519541213091a892853254605454a165714251a941954182a095a875a853a851a850a8918487a3918384a140a1a381a081) = box17503_14_gram2162_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa841849090a89062925140519541213091a892853254605454a165714251a941954182a095a875a853a851a850a8918487a3918384a140a1a381a081 box17503_14_gram2162_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa841849090a89062925140519541213091a892853254605454a165714251a941954182a095a875a853a851a8 box17503_14_gram2162_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa841849090a89062925140519541213091a892853254605454a16571 box17503_14_gram2162_run16_eq (box17503_14_gram2162_run24_eq)))

def box17503_14_gram2162 : Tree 11 := .close 30 0xa841849090a89062925140519541213091a892853254605454a165714251a941954182a095a875a853a851a850a8918487a3918384a140a1a381a081
private theorem box17503_14_gram2162_checked : box17503_14_gram2162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2158_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2162_run (by decide +kernel)

def box17503_14_gram2158 : Tree 11 := .split 17 0x612093a8a251a941213032549183425154a1438193a853a851a8918484a1a381a941 8 10 (-21905282244464) box17503_14_gram2159 box17503_14_gram2162
private theorem box17503_14_gram2158_checked : box17503_14_gram2158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2157_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2158_run box17503_14_gram2158_left_eq box17503_14_gram2158_right_eq box17503_14_gram2159_checked box17503_14_gram2162_checked

private def box17503_14_gram2163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2157_right.bind (run row17503Orientation.signs 8 0x93a854a143815081a251a94151a851a4918484a154a1))).map Grid.toRows)
private def box17503_14_gram2163_run0 : Option (Grid 11) := box17503_14_gram2163_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2163_run0_eq : (box17503_14_gram2157_right.bind (run row17503Orientation.signs 8 0x93a854a143815081a251a94151a851a4918484a154a1)) = box17503_14_gram2163_run0 := by decide +kernel

private def box17503_14_gram2163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2163_run0.bind (run row17503Orientation.signs 3 0x93a854a14381))).map Grid.toRows)
private def box17503_14_gram2163_run8 : Option (Grid 11) := box17503_14_gram2163_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2163_run8_eq : (box17503_14_gram2163_run0.bind (run row17503Orientation.signs 3 0x93a854a14381)) = box17503_14_gram2163_run8 := by decide +kernel

private theorem box17503_14_gram2163_run : box17503_14_gram2157_right.bind (run row17503Orientation.signs 11 0x93a854a143815081a251a94151a851a4918484a154a1) = box17503_14_gram2163_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93a854a143815081a251a94151a851a4918484a154a1 box17503_14_gram2163_run0_eq (box17503_14_gram2163_run8_eq)

private def box17503_14_gram2163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2163_run8 0 0 8 10 (-21905282244464) false).map Grid.toRows)
private def box17503_14_gram2163_left : Option (Grid 11) := box17503_14_gram2163_leftRows.map Grid.ofRows
private theorem box17503_14_gram2163_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2163_run8 0 0 8 10 (-21905282244464) false = box17503_14_gram2163_left := by decide +kernel

private def box17503_14_gram2163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2163_run8 0 0 8 10 (-21905282244464) true).map Grid.toRows)
private def box17503_14_gram2163_right : Option (Grid 11) := box17503_14_gram2163_rightRows.map Grid.ofRows
private theorem box17503_14_gram2163_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2163_run8 0 0 8 10 (-21905282244464) true = box17503_14_gram2163_right := by decide +kernel

private def box17503_14_gram2164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2163_left.bind (run row17503Orientation.signs 8 0x8490905295a89285a943954354a1438182a093a853a851a890a850a884a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2164_run0 : Option (Grid 11) := box17503_14_gram2164_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2164_run0_eq : (box17503_14_gram2163_left.bind (run row17503Orientation.signs 8 0x8490905295a89285a943954354a1438182a093a853a851a890a850a884a140a1a381a081)) = box17503_14_gram2164_run0 := by decide +kernel

private def box17503_14_gram2164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2164_run0.bind (run row17503Orientation.signs 8 0x8490905295a89285a943954354a1438182a093a8))).map Grid.toRows)
private def box17503_14_gram2164_run8 : Option (Grid 11) := box17503_14_gram2164_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2164_run8_eq : (box17503_14_gram2164_run0.bind (run row17503Orientation.signs 8 0x8490905295a89285a943954354a1438182a093a8)) = box17503_14_gram2164_run8 := by decide +kernel

private def box17503_14_gram2164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2164_run8.bind (run row17503Orientation.signs 2 0x84909052))).map Grid.toRows)
private def box17503_14_gram2164_run16 : Option (Grid 11) := box17503_14_gram2164_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2164_run16_eq : (box17503_14_gram2164_run8.bind (run row17503Orientation.signs 2 0x84909052)) = box17503_14_gram2164_run16 := by decide +kernel

private theorem box17503_14_gram2164_run : box17503_14_gram2163_left.bind (run row17503Orientation.signs 18 0x8490905295a89285a943954354a1438182a093a853a851a890a850a884a140a1a381a081) = box17503_14_gram2164_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8490905295a89285a943954354a1438182a093a853a851a890a850a884a140a1a381a081 box17503_14_gram2164_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8490905295a89285a943954354a1438182a093a8 box17503_14_gram2164_run8_eq (box17503_14_gram2164_run16_eq))

def box17503_14_gram2164 : Tree 11 := .close 18 0x8490905295a89285a943954354a1438182a093a853a851a890a850a884a140a1a381a081
private theorem box17503_14_gram2164_checked : box17503_14_gram2164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2163_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2164_run (by decide +kernel)

private def box17503_14_gram2165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2163_right.bind (run row17503Orientation.signs 8 0x84908410409890629251405195412130928551a432546054918354a1657142514051954182a095a875a893a853a851a850a8918487a3918384a1a381a081))).map Grid.toRows)
private def box17503_14_gram2165_run0 : Option (Grid 11) := box17503_14_gram2165_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2165_run0_eq : (box17503_14_gram2163_right.bind (run row17503Orientation.signs 8 0x84908410409890629251405195412130928551a432546054918354a1657142514051954182a095a875a893a853a851a850a8918487a3918384a1a381a081)) = box17503_14_gram2165_run0 := by decide +kernel

private def box17503_14_gram2165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2165_run0.bind (run row17503Orientation.signs 8 0x84908410409890629251405195412130928551a432546054918354a1657142514051954182a095a875a893a853a8))).map Grid.toRows)
private def box17503_14_gram2165_run8 : Option (Grid 11) := box17503_14_gram2165_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2165_run8_eq : (box17503_14_gram2165_run0.bind (run row17503Orientation.signs 8 0x84908410409890629251405195412130928551a432546054918354a1657142514051954182a095a875a893a853a8)) = box17503_14_gram2165_run8 := by decide +kernel

private def box17503_14_gram2165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2165_run8.bind (run row17503Orientation.signs 8 0x84908410409890629251405195412130928551a432546054918354a16571))).map Grid.toRows)
private def box17503_14_gram2165_run16 : Option (Grid 11) := box17503_14_gram2165_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2165_run16_eq : (box17503_14_gram2165_run8.bind (run row17503Orientation.signs 8 0x84908410409890629251405195412130928551a432546054918354a16571)) = box17503_14_gram2165_run16 := by decide +kernel

private def box17503_14_gram2165_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2165_run16.bind (run row17503Orientation.signs 7 0x8490841040989062925140519541))).map Grid.toRows)
private def box17503_14_gram2165_run24 : Option (Grid 11) := box17503_14_gram2165_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2165_run24_eq : (box17503_14_gram2165_run16.bind (run row17503Orientation.signs 7 0x8490841040989062925140519541)) = box17503_14_gram2165_run24 := by decide +kernel

private theorem box17503_14_gram2165_run : box17503_14_gram2163_right.bind (run row17503Orientation.signs 31 0x84908410409890629251405195412130928551a432546054918354a1657142514051954182a095a875a893a853a851a850a8918487a3918384a1a381a081) = box17503_14_gram2165_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x84908410409890629251405195412130928551a432546054918354a1657142514051954182a095a875a893a853a851a850a8918487a3918384a1a381a081 box17503_14_gram2165_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x84908410409890629251405195412130928551a432546054918354a1657142514051954182a095a875a893a853a8 box17503_14_gram2165_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x84908410409890629251405195412130928551a432546054918354a16571 box17503_14_gram2165_run16_eq (box17503_14_gram2165_run24_eq)))

def box17503_14_gram2165 : Tree 11 := .close 31 0x84908410409890629251405195412130928551a432546054918354a1657142514051954182a095a875a893a853a851a850a8918487a3918384a1a381a081
private theorem box17503_14_gram2165_checked : box17503_14_gram2165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2163_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2165_run (by decide +kernel)

def box17503_14_gram2163 : Tree 11 := .split 11 0x93a854a143815081a251a94151a851a4918484a154a1 8 10 (-21905282244464) box17503_14_gram2164 box17503_14_gram2165
private theorem box17503_14_gram2163_checked : box17503_14_gram2163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2157_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2163_run box17503_14_gram2163_left_eq box17503_14_gram2163_right_eq box17503_14_gram2164_checked box17503_14_gram2165_checked

def box17503_14_gram2157 : Tree 11 := .split 2 0x90318031 1 10 (145188335813993) box17503_14_gram2158 box17503_14_gram2163
private theorem box17503_14_gram2157_checked : box17503_14_gram2157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2156_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2157_run box17503_14_gram2157_left_eq box17503_14_gram2157_right_eq box17503_14_gram2158_checked box17503_14_gram2163_checked

private def box17503_14_gram2166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2156_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94182a5918354a1a25193a851a8a3815081a94190318031))).map Grid.toRows)
private def box17503_14_gram2166_run0 : Option (Grid 11) := box17503_14_gram2166_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2166_run0_eq : (box17503_14_gram2156_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94182a5918354a1a25193a851a8a3815081a94190318031)) = box17503_14_gram2166_run0 := by decide +kernel

private def box17503_14_gram2166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2166_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94182a5918354a1))).map Grid.toRows)
private def box17503_14_gram2166_run8 : Option (Grid 11) := box17503_14_gram2166_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2166_run8_eq : (box17503_14_gram2166_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94182a5918354a1)) = box17503_14_gram2166_run8 := by decide +kernel

private theorem box17503_14_gram2166_run : box17503_14_gram2156_right.bind (run row17503Orientation.signs 16 0x93a8a941918393a8a94182a5918354a1a25193a851a8a3815081a94190318031) = box17503_14_gram2166_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93a8a941918393a8a94182a5918354a1a25193a851a8a3815081a94190318031 box17503_14_gram2166_run0_eq (box17503_14_gram2166_run8_eq)

private def box17503_14_gram2166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2166_run8 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram2166_left : Option (Grid 11) := box17503_14_gram2166_leftRows.map Grid.ofRows
private theorem box17503_14_gram2166_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2166_run8 0 0 1 10 (145188335813993) false = box17503_14_gram2166_left := by decide +kernel

private def box17503_14_gram2166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2166_run8 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram2166_right : Option (Grid 11) := box17503_14_gram2166_rightRows.map Grid.ofRows
private theorem box17503_14_gram2166_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2166_run8 0 0 1 10 (145188335813993) true = box17503_14_gram2166_right := by decide +kernel

private def box17503_14_gram2167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2166_left.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849090a84098905295419285918354a1503193a853a851a884a140a1a381a081a9419541))).map Grid.toRows)
private def box17503_14_gram2167_run0 : Option (Grid 11) := box17503_14_gram2167_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2167_run0_eq : (box17503_14_gram2166_left.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849090a84098905295419285918354a1503193a853a851a884a140a1a381a081a9419541)) = box17503_14_gram2167_run0 := by decide +kernel

private def box17503_14_gram2167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2167_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849090a84098905295419285918354a1503193a8))).map Grid.toRows)
private def box17503_14_gram2167_run8 : Option (Grid 11) := box17503_14_gram2167_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2167_run8_eq : (box17503_14_gram2167_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849090a84098905295419285918354a1503193a8)) = box17503_14_gram2167_run8 := by decide +kernel

private def box17503_14_gram2167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2167_run8.bind (run row17503Orientation.signs 7 0x8094905250a140a1a041849090a8))).map Grid.toRows)
private def box17503_14_gram2167_run16 : Option (Grid 11) := box17503_14_gram2167_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2167_run16_eq : (box17503_14_gram2167_run8.bind (run row17503Orientation.signs 7 0x8094905250a140a1a041849090a8)) = box17503_14_gram2167_run16 := by decide +kernel

private theorem box17503_14_gram2167_run : box17503_14_gram2166_left.bind (run row17503Orientation.signs 23 0x8094905250a140a1a041849090a84098905295419285918354a1503193a853a851a884a140a1a381a081a9419541) = box17503_14_gram2167_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8094905250a140a1a041849090a84098905295419285918354a1503193a853a851a884a140a1a381a081a9419541 box17503_14_gram2167_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905250a140a1a041849090a84098905295419285918354a1503193a8 box17503_14_gram2167_run8_eq (box17503_14_gram2167_run16_eq))

def box17503_14_gram2167 : Tree 11 := .close 23 0x8094905250a140a1a041849090a84098905295419285918354a1503193a853a851a884a140a1a381a081a9419541
private theorem box17503_14_gram2167_checked : box17503_14_gram2167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2166_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2167_run (by decide +kernel)

private def box17503_14_gram2168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2166_right.bind (run row17503Orientation.signs 8 0x8490905240a15081a0519541503153a851a8928591a451a4918384a154a1a381a0819541))).map Grid.toRows)
private def box17503_14_gram2168_run0 : Option (Grid 11) := box17503_14_gram2168_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2168_run0_eq : (box17503_14_gram2166_right.bind (run row17503Orientation.signs 8 0x8490905240a15081a0519541503153a851a8928591a451a4918384a154a1a381a0819541)) = box17503_14_gram2168_run0 := by decide +kernel

private def box17503_14_gram2168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2168_run0.bind (run row17503Orientation.signs 8 0x8490905240a15081a0519541503153a851a89285))).map Grid.toRows)
private def box17503_14_gram2168_run8 : Option (Grid 11) := box17503_14_gram2168_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2168_run8_eq : (box17503_14_gram2168_run0.bind (run row17503Orientation.signs 8 0x8490905240a15081a0519541503153a851a89285)) = box17503_14_gram2168_run8 := by decide +kernel

private def box17503_14_gram2168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2168_run8.bind (run row17503Orientation.signs 2 0x84909052))).map Grid.toRows)
private def box17503_14_gram2168_run16 : Option (Grid 11) := box17503_14_gram2168_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2168_run16_eq : (box17503_14_gram2168_run8.bind (run row17503Orientation.signs 2 0x84909052)) = box17503_14_gram2168_run16 := by decide +kernel

private theorem box17503_14_gram2168_run : box17503_14_gram2166_right.bind (run row17503Orientation.signs 18 0x8490905240a15081a0519541503153a851a8928591a451a4918384a154a1a381a0819541) = box17503_14_gram2168_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8490905240a15081a0519541503153a851a8928591a451a4918384a154a1a381a0819541 box17503_14_gram2168_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8490905240a15081a0519541503153a851a89285 box17503_14_gram2168_run8_eq (box17503_14_gram2168_run16_eq))

def box17503_14_gram2168 : Tree 11 := .close 18 0x8490905240a15081a0519541503153a851a8928591a451a4918384a154a1a381a0819541
private theorem box17503_14_gram2168_checked : box17503_14_gram2168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2166_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2168_run (by decide +kernel)

def box17503_14_gram2166 : Tree 11 := .split 16 0x93a8a941918393a8a94182a5918354a1a25193a851a8a3815081a94190318031 1 10 (145188335813993) box17503_14_gram2167 box17503_14_gram2168
private theorem box17503_14_gram2166_checked : box17503_14_gram2166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2156_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2166_run box17503_14_gram2166_left_eq box17503_14_gram2166_right_eq box17503_14_gram2167_checked box17503_14_gram2168_checked

def box17503_14_gram2156 : Tree 11 := .split 1 0x95a8 1 8 (188687280159868) box17503_14_gram2157 box17503_14_gram2166
private theorem box17503_14_gram2156_checked : box17503_14_gram2156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2155_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2156_run box17503_14_gram2156_left_eq box17503_14_gram2156_right_eq box17503_14_gram2157_checked box17503_14_gram2166_checked

private def box17503_14_gram2169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2155_right.bind (run row17503Orientation.signs 8 0x9183213093a882a53254a2514251a941918354a1903195a893a853a851a89381a941))).map Grid.toRows)
private def box17503_14_gram2169_run0 : Option (Grid 11) := box17503_14_gram2169_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2169_run0_eq : (box17503_14_gram2155_right.bind (run row17503Orientation.signs 8 0x9183213093a882a53254a2514251a941918354a1903195a893a853a851a89381a941)) = box17503_14_gram2169_run0 := by decide +kernel

private def box17503_14_gram2169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2169_run0.bind (run row17503Orientation.signs 8 0x9183213093a882a53254a2514251a9419183))).map Grid.toRows)
private def box17503_14_gram2169_run8 : Option (Grid 11) := box17503_14_gram2169_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2169_run8_eq : (box17503_14_gram2169_run0.bind (run row17503Orientation.signs 8 0x9183213093a882a53254a2514251a9419183)) = box17503_14_gram2169_run8 := by decide +kernel

private def box17503_14_gram2169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2169_run8.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_14_gram2169_run16 : Option (Grid 11) := box17503_14_gram2169_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2169_run16_eq : (box17503_14_gram2169_run8.bind (run row17503Orientation.signs 1 0x9183)) = box17503_14_gram2169_run16 := by decide +kernel

private theorem box17503_14_gram2169_run : box17503_14_gram2155_right.bind (run row17503Orientation.signs 17 0x9183213093a882a53254a2514251a941918354a1903195a893a853a851a89381a941) = box17503_14_gram2169_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9183213093a882a53254a2514251a941918354a1903195a893a853a851a89381a941 box17503_14_gram2169_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9183213093a882a53254a2514251a9419183 box17503_14_gram2169_run8_eq (box17503_14_gram2169_run16_eq))

private def box17503_14_gram2169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2169_run16 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram2169_left : Option (Grid 11) := box17503_14_gram2169_leftRows.map Grid.ofRows
private theorem box17503_14_gram2169_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2169_run16 0 0 1 8 (188687280159868) false = box17503_14_gram2169_left := by decide +kernel

private def box17503_14_gram2169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2169_run16 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram2169_right : Option (Grid 11) := box17503_14_gram2169_rightRows.map Grid.ofRows
private theorem box17503_14_gram2169_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2169_run16 0 0 1 8 (188687280159868) true = box17503_14_gram2169_right := by decide +kernel

private def box17503_14_gram2170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2169_left.bind (run row17503Orientation.signs 8 0x9084905250a140a192519541a04184909580918091a890a850a8a098409890629251a94195412130928532546054918354a16571425140519541213075a893a853a851a850a8439882a59184325487a384a1a3814381a0815081a2514251a94180316120))).map Grid.toRows)
private def box17503_14_gram2170_run0 : Option (Grid 11) := box17503_14_gram2170_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2170_run0_eq : (box17503_14_gram2169_left.bind (run row17503Orientation.signs 8 0x9084905250a140a192519541a04184909580918091a890a850a8a098409890629251a94195412130928532546054918354a16571425140519541213075a893a853a851a850a8439882a59184325487a384a1a3814381a0815081a2514251a94180316120)) = box17503_14_gram2170_run0 := by decide +kernel

private def box17503_14_gram2170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2170_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a192519541a04184909580918091a890a850a8a098409890629251a94195412130928532546054918354a16571425140519541213075a893a853a851a850a8439882a59184325487a384a1a381))).map Grid.toRows)
private def box17503_14_gram2170_run8 : Option (Grid 11) := box17503_14_gram2170_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2170_run8_eq : (box17503_14_gram2170_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a192519541a04184909580918091a890a850a8a098409890629251a94195412130928532546054918354a16571425140519541213075a893a853a851a850a8439882a59184325487a384a1a381)) = box17503_14_gram2170_run8 := by decide +kernel

private def box17503_14_gram2170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2170_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a192519541a04184909580918091a890a850a8a098409890629251a94195412130928532546054918354a16571425140519541213075a893a853a851a8))).map Grid.toRows)
private def box17503_14_gram2170_run16 : Option (Grid 11) := box17503_14_gram2170_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2170_run16_eq : (box17503_14_gram2170_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a192519541a04184909580918091a890a850a8a098409890629251a94195412130928532546054918354a16571425140519541213075a893a853a851a8)) = box17503_14_gram2170_run16 := by decide +kernel

private def box17503_14_gram2170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2170_run16.bind (run row17503Orientation.signs 8 0x9084905250a140a192519541a04184909580918091a890a850a8a098409890629251a94195412130928532546054918354a16571))).map Grid.toRows)
private def box17503_14_gram2170_run24 : Option (Grid 11) := box17503_14_gram2170_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2170_run24_eq : (box17503_14_gram2170_run16.bind (run row17503Orientation.signs 8 0x9084905250a140a192519541a04184909580918091a890a850a8a098409890629251a94195412130928532546054918354a16571)) = box17503_14_gram2170_run24 := by decide +kernel

private def box17503_14_gram2170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2170_run24.bind (run row17503Orientation.signs 8 0x9084905250a140a192519541a04184909580918091a890a850a8a098409890629251a941))).map Grid.toRows)
private def box17503_14_gram2170_run32 : Option (Grid 11) := box17503_14_gram2170_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2170_run32_eq : (box17503_14_gram2170_run24.bind (run row17503Orientation.signs 8 0x9084905250a140a192519541a04184909580918091a890a850a8a098409890629251a941)) = box17503_14_gram2170_run32 := by decide +kernel

private def box17503_14_gram2170_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2170_run32.bind (run row17503Orientation.signs 8 0x9084905250a140a192519541a041849095809180))).map Grid.toRows)
private def box17503_14_gram2170_run40 : Option (Grid 11) := box17503_14_gram2170_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2170_run40_eq : (box17503_14_gram2170_run32.bind (run row17503Orientation.signs 8 0x9084905250a140a192519541a041849095809180)) = box17503_14_gram2170_run40 := by decide +kernel

private def box17503_14_gram2170_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2170_run40.bind (run row17503Orientation.signs 2 0x90849052))).map Grid.toRows)
private def box17503_14_gram2170_run48 : Option (Grid 11) := box17503_14_gram2170_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2170_run48_eq : (box17503_14_gram2170_run40.bind (run row17503Orientation.signs 2 0x90849052)) = box17503_14_gram2170_run48 := by decide +kernel

private theorem box17503_14_gram2170_run : box17503_14_gram2169_left.bind (run row17503Orientation.signs 50 0x9084905250a140a192519541a04184909580918091a890a850a8a098409890629251a94195412130928532546054918354a16571425140519541213075a893a853a851a850a8439882a59184325487a384a1a3814381a0815081a2514251a94180316120) = box17503_14_gram2170_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x9084905250a140a192519541a04184909580918091a890a850a8a098409890629251a94195412130928532546054918354a16571425140519541213075a893a853a851a850a8439882a59184325487a384a1a3814381a0815081a2514251a94180316120 box17503_14_gram2170_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x9084905250a140a192519541a04184909580918091a890a850a8a098409890629251a94195412130928532546054918354a16571425140519541213075a893a853a851a850a8439882a59184325487a384a1a381 box17503_14_gram2170_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x9084905250a140a192519541a04184909580918091a890a850a8a098409890629251a94195412130928532546054918354a16571425140519541213075a893a853a851a8 box17503_14_gram2170_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x9084905250a140a192519541a04184909580918091a890a850a8a098409890629251a94195412130928532546054918354a16571 box17503_14_gram2170_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x9084905250a140a192519541a04184909580918091a890a850a8a098409890629251a941 box17503_14_gram2170_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x9084905250a140a192519541a041849095809180 box17503_14_gram2170_run40_eq (box17503_14_gram2170_run48_eq))))))

def box17503_14_gram2170 : Tree 11 := .close 50 0x9084905250a140a192519541a04184909580918091a890a850a8a098409890629251a94195412130928532546054918354a16571425140519541213075a893a853a851a850a8439882a59184325487a384a1a3814381a0815081a2514251a94180316120
private theorem box17503_14_gram2170_checked : box17503_14_gram2170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2169_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2170_run (by decide +kernel)

private def box17503_14_gram2171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2169_right.bind (run row17503Orientation.signs 8 0x905290a150a19251a051a9419541a0415031a9802150913093a853a891a851a890a84098a385a18551a4a154905284a154a1a38153819251a9419541215051a850a89285a185a0859184918384a1a081508195418031))).map Grid.toRows)
private def box17503_14_gram2171_run0 : Option (Grid 11) := box17503_14_gram2171_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2171_run0_eq : (box17503_14_gram2169_right.bind (run row17503Orientation.signs 8 0x905290a150a19251a051a9419541a0415031a9802150913093a853a891a851a890a84098a385a18551a4a154905284a154a1a38153819251a9419541215051a850a89285a185a0859184918384a1a081508195418031)) = box17503_14_gram2171_run0 := by decide +kernel

private def box17503_14_gram2171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2171_run0.bind (run row17503Orientation.signs 8 0x905290a150a19251a051a9419541a0415031a9802150913093a853a891a851a890a84098a385a18551a4a154905284a154a1a38153819251a9419541215051a850a89285a185))).map Grid.toRows)
private def box17503_14_gram2171_run8 : Option (Grid 11) := box17503_14_gram2171_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2171_run8_eq : (box17503_14_gram2171_run0.bind (run row17503Orientation.signs 8 0x905290a150a19251a051a9419541a0415031a9802150913093a853a891a851a890a84098a385a18551a4a154905284a154a1a38153819251a9419541215051a850a89285a185)) = box17503_14_gram2171_run8 := by decide +kernel

private def box17503_14_gram2171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2171_run8.bind (run row17503Orientation.signs 8 0x905290a150a19251a051a9419541a0415031a9802150913093a853a891a851a890a84098a385a18551a4a154905284a154a1a3815381))).map Grid.toRows)
private def box17503_14_gram2171_run16 : Option (Grid 11) := box17503_14_gram2171_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2171_run16_eq : (box17503_14_gram2171_run8.bind (run row17503Orientation.signs 8 0x905290a150a19251a051a9419541a0415031a9802150913093a853a891a851a890a84098a385a18551a4a154905284a154a1a3815381)) = box17503_14_gram2171_run16 := by decide +kernel

private def box17503_14_gram2171_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2171_run16.bind (run row17503Orientation.signs 8 0x905290a150a19251a051a9419541a0415031a9802150913093a853a891a851a890a84098a385))).map Grid.toRows)
private def box17503_14_gram2171_run24 : Option (Grid 11) := box17503_14_gram2171_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2171_run24_eq : (box17503_14_gram2171_run16.bind (run row17503Orientation.signs 8 0x905290a150a19251a051a9419541a0415031a9802150913093a853a891a851a890a84098a385)) = box17503_14_gram2171_run24 := by decide +kernel

private def box17503_14_gram2171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2171_run24.bind (run row17503Orientation.signs 8 0x905290a150a19251a051a9419541a0415031a9802150))).map Grid.toRows)
private def box17503_14_gram2171_run32 : Option (Grid 11) := box17503_14_gram2171_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2171_run32_eq : (box17503_14_gram2171_run24.bind (run row17503Orientation.signs 8 0x905290a150a19251a051a9419541a0415031a9802150)) = box17503_14_gram2171_run32 := by decide +kernel

private def box17503_14_gram2171_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2171_run32.bind (run row17503Orientation.signs 3 0x905290a150a1))).map Grid.toRows)
private def box17503_14_gram2171_run40 : Option (Grid 11) := box17503_14_gram2171_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2171_run40_eq : (box17503_14_gram2171_run32.bind (run row17503Orientation.signs 3 0x905290a150a1)) = box17503_14_gram2171_run40 := by decide +kernel

private theorem box17503_14_gram2171_run : box17503_14_gram2169_right.bind (run row17503Orientation.signs 43 0x905290a150a19251a051a9419541a0415031a9802150913093a853a891a851a890a84098a385a18551a4a154905284a154a1a38153819251a9419541215051a850a89285a185a0859184918384a1a081508195418031) = box17503_14_gram2171_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x905290a150a19251a051a9419541a0415031a9802150913093a853a891a851a890a84098a385a18551a4a154905284a154a1a38153819251a9419541215051a850a89285a185a0859184918384a1a081508195418031 box17503_14_gram2171_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x905290a150a19251a051a9419541a0415031a9802150913093a853a891a851a890a84098a385a18551a4a154905284a154a1a38153819251a9419541215051a850a89285a185 box17503_14_gram2171_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x905290a150a19251a051a9419541a0415031a9802150913093a853a891a851a890a84098a385a18551a4a154905284a154a1a3815381 box17503_14_gram2171_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x905290a150a19251a051a9419541a0415031a9802150913093a853a891a851a890a84098a385 box17503_14_gram2171_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x905290a150a19251a051a9419541a0415031a9802150 box17503_14_gram2171_run32_eq (box17503_14_gram2171_run40_eq)))))

def box17503_14_gram2171 : Tree 11 := .close 43 0x905290a150a19251a051a9419541a0415031a9802150913093a853a891a851a890a84098a385a18551a4a154905284a154a1a38153819251a9419541215051a850a89285a185a0859184918384a1a081508195418031
private theorem box17503_14_gram2171_checked : box17503_14_gram2171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2169_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2171_run (by decide +kernel)

def box17503_14_gram2169 : Tree 11 := .split 17 0x9183213093a882a53254a2514251a941918354a1903195a893a853a851a89381a941 1 8 (188687280159868) box17503_14_gram2170 box17503_14_gram2171
private theorem box17503_14_gram2169_checked : box17503_14_gram2169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2155_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2169_run box17503_14_gram2169_left_eq box17503_14_gram2169_right_eq box17503_14_gram2170_checked box17503_14_gram2171_checked

def box17503_14_gram2155 : Tree 11 := .split 9 0x91839381918393819183438191a451a4a371 8 10 (-15741129565987) box17503_14_gram2156 box17503_14_gram2169
theorem box17503_14_gram2155_checked : box17503_14_gram2155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2131_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2155_run box17503_14_gram2155_left_eq box17503_14_gram2155_right_eq box17503_14_gram2156_checked box17503_14_gram2169_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
