module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram907_run : box17503_6_gram906_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram906_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram906_left

private def box17503_6_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram906_left 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram907_left : Option (Grid 11) := box17503_6_gram907_leftRows.map Grid.ofRows
private theorem box17503_6_gram907_left_eq : splitChild? row17503Orientation.signs box17503_6_gram906_left 0 0 1 8 (172583114980650) false = box17503_6_gram907_left := by decide +kernel

private def box17503_6_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram906_left 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram907_right : Option (Grid 11) := box17503_6_gram907_rightRows.map Grid.ofRows
private theorem box17503_6_gram907_right_eq : splitChild? row17503Orientation.signs box17503_6_gram906_left 0 0 1 8 (172583114980650) true = box17503_6_gram907_right := by decide +kernel

private theorem box17503_6_gram908_run : box17503_6_gram907_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram907_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram907_left

private def box17503_6_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram907_left 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram908_left : Option (Grid 11) := box17503_6_gram908_leftRows.map Grid.ofRows
private theorem box17503_6_gram908_left_eq : splitChild? row17503Orientation.signs box17503_6_gram907_left 0 0 1 10 (133628207861626) false = box17503_6_gram908_left := by decide +kernel

private def box17503_6_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram907_left 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram908_right : Option (Grid 11) := box17503_6_gram908_rightRows.map Grid.ofRows
private theorem box17503_6_gram908_right_eq : splitChild? row17503Orientation.signs box17503_6_gram907_left 0 0 1 10 (133628207861626) true = box17503_6_gram908_right := by decide +kernel

private theorem box17503_6_gram909_run : box17503_6_gram908_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram908_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram908_left

private def box17503_6_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram908_left 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram909_left : Option (Grid 11) := box17503_6_gram909_leftRows.map Grid.ofRows
private theorem box17503_6_gram909_left_eq : splitChild? row17503Orientation.signs box17503_6_gram908_left 0 0 8 10 (-82749342637074) false = box17503_6_gram909_left := by decide +kernel

private def box17503_6_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram908_left 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram909_right : Option (Grid 11) := box17503_6_gram909_rightRows.map Grid.ofRows
private theorem box17503_6_gram909_right_eq : splitChild? row17503Orientation.signs box17503_6_gram908_left 0 0 8 10 (-82749342637074) true = box17503_6_gram909_right := by decide +kernel

private def box17503_6_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram909_left.bind (run row17503Orientation.signs 7 0x74a1745175a154a1a25175a851a8))).map Grid.toRows)
private def box17503_6_gram910_run0 : Option (Grid 11) := box17503_6_gram910_run0Rows.map Grid.ofRows
private theorem box17503_6_gram910_run0_eq : (box17503_6_gram909_left.bind (run row17503Orientation.signs 7 0x74a1745175a154a1a25175a851a8)) = box17503_6_gram910_run0 := by decide +kernel

private theorem box17503_6_gram910_run : box17503_6_gram909_left.bind (run row17503Orientation.signs 7 0x74a1745175a154a1a25175a851a8) = box17503_6_gram910_run0 :=
  box17503_6_gram910_run0_eq

private def box17503_6_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram910_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram910_left : Option (Grid 11) := box17503_6_gram910_leftRows.map Grid.ofRows
private theorem box17503_6_gram910_left_eq : splitChild? row17503Orientation.signs box17503_6_gram910_run0 0 0 1 8 (160261277774816) false = box17503_6_gram910_left := by decide +kernel

private def box17503_6_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram910_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram910_right : Option (Grid 11) := box17503_6_gram910_rightRows.map Grid.ofRows
private theorem box17503_6_gram910_right_eq : splitChild? row17503Orientation.signs box17503_6_gram910_run0 0 0 1 8 (160261277774816) true = box17503_6_gram910_right := by decide +kernel

private def box17503_6_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram910_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4976292a1725182a021a0a985a285a943954375a154a1a9819381438182a053a891a851a884a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram911_run0 : Option (Grid 11) := box17503_6_gram911_run0Rows.map Grid.ofRows
private theorem box17503_6_gram911_run0_eq : (box17503_6_gram910_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4976292a1725182a021a0a985a285a943954375a154a1a9819381438182a053a891a851a884a1a381a0818031)) = box17503_6_gram911_run0 := by decide +kernel

private def box17503_6_gram911_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram911_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4976292a1725182a021a0a985a285a943954375a154a1a98193814381))).map Grid.toRows)
private def box17503_6_gram911_run8 : Option (Grid 11) := box17503_6_gram911_run8Rows.map Grid.ofRows
private theorem box17503_6_gram911_run8_eq : (box17503_6_gram911_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4976292a1725182a021a0a985a285a943954375a154a1a98193814381)) = box17503_6_gram911_run8 := by decide +kernel

private def box17503_6_gram911_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram911_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4976292a1725182a021a0a985))).map Grid.toRows)
private def box17503_6_gram911_run16 : Option (Grid 11) := box17503_6_gram911_run16Rows.map Grid.ofRows
private theorem box17503_6_gram911_run16_eq : (box17503_6_gram911_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4976292a1725182a021a0a985)) = box17503_6_gram911_run16 := by decide +kernel

private def box17503_6_gram911_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram911_run16.bind (run row17503Orientation.signs 6 0x21a7219772969276a2859285))).map Grid.toRows)
private def box17503_6_gram911_run24 : Option (Grid 11) := box17503_6_gram911_run24Rows.map Grid.ofRows
private theorem box17503_6_gram911_run24_eq : (box17503_6_gram911_run16.bind (run row17503Orientation.signs 6 0x21a7219772969276a2859285)) = box17503_6_gram911_run24 := by decide +kernel

private theorem box17503_6_gram911_run : box17503_6_gram910_left.bind (run row17503Orientation.signs 30 0x21a7219772969276a285928597a491a4976292a1725182a021a0a985a285a943954375a154a1a9819381438182a053a891a851a884a1a381a0818031) = box17503_6_gram911_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a7219772969276a285928597a491a4976292a1725182a021a0a985a285a943954375a154a1a9819381438182a053a891a851a884a1a381a0818031 box17503_6_gram911_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a7219772969276a285928597a491a4976292a1725182a021a0a985a285a943954375a154a1a98193814381 box17503_6_gram911_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a7219772969276a285928597a491a4976292a1725182a021a0a985 box17503_6_gram911_run16_eq (box17503_6_gram911_run24_eq)))

def box17503_6_gram911 : Tree 11 := .close 30 0x21a7219772969276a285928597a491a4976292a1725182a021a0a985a285a943954375a154a1a9819381438182a053a891a851a884a1a381a0818031
private theorem box17503_6_gram911_checked : box17503_6_gram911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram910_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram911_run (by decide +kernel)

private def box17503_6_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram910_right.bind (run row17503Orientation.signs 8 0x953292a19381a251325121a05120a210321021a99276a28597a491a4a943725182a021a093a891a8a985a285a943954375a19381438182a053a891a851a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_6_gram912_run0 : Option (Grid 11) := box17503_6_gram912_run0Rows.map Grid.ofRows
private theorem box17503_6_gram912_run0_eq : (box17503_6_gram910_right.bind (run row17503Orientation.signs 8 0x953292a19381a251325121a05120a210321021a99276a28597a491a4a943725182a021a093a891a8a985a285a943954375a19381438182a053a891a851a850a884a1a981a381a0818031)) = box17503_6_gram912_run0 := by decide +kernel

private def box17503_6_gram912_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram912_run0.bind (run row17503Orientation.signs 8 0x953292a19381a251325121a05120a210321021a99276a28597a491a4a943725182a021a093a891a8a985a285a943954375a19381438182a053a8))).map Grid.toRows)
private def box17503_6_gram912_run8 : Option (Grid 11) := box17503_6_gram912_run8Rows.map Grid.ofRows
private theorem box17503_6_gram912_run8_eq : (box17503_6_gram912_run0.bind (run row17503Orientation.signs 8 0x953292a19381a251325121a05120a210321021a99276a28597a491a4a943725182a021a093a891a8a985a285a943954375a19381438182a053a8)) = box17503_6_gram912_run8 := by decide +kernel

private def box17503_6_gram912_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram912_run8.bind (run row17503Orientation.signs 8 0x953292a19381a251325121a05120a210321021a99276a28597a491a4a943725182a021a093a891a8a985))).map Grid.toRows)
private def box17503_6_gram912_run16 : Option (Grid 11) := box17503_6_gram912_run16Rows.map Grid.ofRows
private theorem box17503_6_gram912_run16_eq : (box17503_6_gram912_run8.bind (run row17503Orientation.signs 8 0x953292a19381a251325121a05120a210321021a99276a28597a491a4a943725182a021a093a891a8a985)) = box17503_6_gram912_run16 := by decide +kernel

private def box17503_6_gram912_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram912_run16.bind (run row17503Orientation.signs 8 0x953292a19381a251325121a05120a210321021a99276a28597a4))).map Grid.toRows)
private def box17503_6_gram912_run24 : Option (Grid 11) := box17503_6_gram912_run24Rows.map Grid.ofRows
private theorem box17503_6_gram912_run24_eq : (box17503_6_gram912_run16.bind (run row17503Orientation.signs 8 0x953292a19381a251325121a05120a210321021a99276a28597a4)) = box17503_6_gram912_run24 := by decide +kernel

private def box17503_6_gram912_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram912_run24.bind (run row17503Orientation.signs 5 0x953292a19381a2513251))).map Grid.toRows)
private def box17503_6_gram912_run32 : Option (Grid 11) := box17503_6_gram912_run32Rows.map Grid.ofRows
private theorem box17503_6_gram912_run32_eq : (box17503_6_gram912_run24.bind (run row17503Orientation.signs 5 0x953292a19381a2513251)) = box17503_6_gram912_run32 := by decide +kernel

private theorem box17503_6_gram912_run : box17503_6_gram910_right.bind (run row17503Orientation.signs 37 0x953292a19381a251325121a05120a210321021a99276a28597a491a4a943725182a021a093a891a8a985a285a943954375a19381438182a053a891a851a850a884a1a981a381a0818031) = box17503_6_gram912_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x953292a19381a251325121a05120a210321021a99276a28597a491a4a943725182a021a093a891a8a985a285a943954375a19381438182a053a891a851a850a884a1a981a381a0818031 box17503_6_gram912_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x953292a19381a251325121a05120a210321021a99276a28597a491a4a943725182a021a093a891a8a985a285a943954375a19381438182a053a8 box17503_6_gram912_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x953292a19381a251325121a05120a210321021a99276a28597a491a4a943725182a021a093a891a8a985 box17503_6_gram912_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x953292a19381a251325121a05120a210321021a99276a28597a4 box17503_6_gram912_run24_eq (box17503_6_gram912_run32_eq))))

def box17503_6_gram912 : Tree 11 := .close 37 0x953292a19381a251325121a05120a210321021a99276a28597a491a4a943725182a021a093a891a8a985a285a943954375a19381438182a053a891a851a850a884a1a981a381a0818031
private theorem box17503_6_gram912_checked : box17503_6_gram912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram910_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram912_run (by decide +kernel)

def box17503_6_gram910 : Tree 11 := .split 7 0x74a1745175a154a1a25175a851a8 1 8 (160261277774816) box17503_6_gram911 box17503_6_gram912
private theorem box17503_6_gram910_checked : box17503_6_gram910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram909_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram910_run box17503_6_gram910_left_eq box17503_6_gram910_right_eq box17503_6_gram911_checked box17503_6_gram912_checked

private def box17503_6_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram909_right.bind (run row17503Orientation.signs 4 0x54a1a25191a851a8))).map Grid.toRows)
private def box17503_6_gram913_run0 : Option (Grid 11) := box17503_6_gram913_run0Rows.map Grid.ofRows
private theorem box17503_6_gram913_run0_eq : (box17503_6_gram909_right.bind (run row17503Orientation.signs 4 0x54a1a25191a851a8)) = box17503_6_gram913_run0 := by decide +kernel

private theorem box17503_6_gram913_run : box17503_6_gram909_right.bind (run row17503Orientation.signs 4 0x54a1a25191a851a8) = box17503_6_gram913_run0 :=
  box17503_6_gram913_run0_eq

private def box17503_6_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram913_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram913_left : Option (Grid 11) := box17503_6_gram913_leftRows.map Grid.ofRows
private theorem box17503_6_gram913_left_eq : splitChild? row17503Orientation.signs box17503_6_gram913_run0 0 0 1 8 (160261277774816) false = box17503_6_gram913_left := by decide +kernel

private def box17503_6_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram913_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram913_right : Option (Grid 11) := box17503_6_gram913_rightRows.map Grid.ofRows
private theorem box17503_6_gram913_right_eq : splitChild? row17503Orientation.signs box17503_6_gram913_run0 0 0 1 8 (160261277774816) true = box17503_6_gram913_right := by decide +kernel

private def box17503_6_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram913_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a9439543a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram914_run0 : Option (Grid 11) := box17503_6_gram914_run0Rows.map Grid.ofRows
private theorem box17503_6_gram914_run0_eq : (box17503_6_gram913_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a9439543a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_6_gram914_run0 := by decide +kernel

private def box17503_6_gram914_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram914_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a9439543a981938143814081))).map Grid.toRows)
private def box17503_6_gram914_run8 : Option (Grid 11) := box17503_6_gram914_run8Rows.map Grid.ofRows
private theorem box17503_6_gram914_run8_eq : (box17503_6_gram914_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a285a9439543a981938143814081)) = box17503_6_gram914_run8 := by decide +kernel

private def box17503_6_gram914_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram914_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_6_gram914_run16 : Option (Grid 11) := box17503_6_gram914_run16Rows.map Grid.ofRows
private theorem box17503_6_gram914_run16_eq : (box17503_6_gram914_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_6_gram914_run16 := by decide +kernel

private theorem box17503_6_gram914_run : box17503_6_gram913_left.bind (run row17503Orientation.signs 20 0x809490a2905292a121a0a285a9439543a98193814381408182a053a850a8918484a1a381a0818031) = box17503_6_gram914_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a121a0a285a9439543a98193814381408182a053a850a8918484a1a381a0818031 box17503_6_gram914_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a121a0a285a9439543a981938143814081 box17503_6_gram914_run8_eq (box17503_6_gram914_run16_eq))

def box17503_6_gram914 : Tree 11 := .close 20 0x809490a2905292a121a0a285a9439543a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_6_gram914_checked : box17503_6_gram914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram913_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram914_run (by decide +kernel)

private def box17503_6_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram913_right.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a285928597a491a4a9439543976292a1725182a021a093a87296a985a2859285a943954375a174a154a1938143817451a94182a075a853a891a851a887a384a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram915_run0 : Option (Grid 11) := box17503_6_gram915_run0Rows.map Grid.ofRows
private theorem box17503_6_gram915_run0_eq : (box17503_6_gram913_right.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a285928597a491a4a9439543976292a1725182a021a093a87296a985a2859285a943954375a174a154a1938143817451a94182a075a853a891a851a887a384a1a381a0818031)) = box17503_6_gram915_run0 := by decide +kernel

private def box17503_6_gram915_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram915_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a285928597a491a4a9439543976292a1725182a021a093a87296a985a2859285a943954375a174a154a1938143817451a94182a075a8))).map Grid.toRows)
private def box17503_6_gram915_run8 : Option (Grid 11) := box17503_6_gram915_run8Rows.map Grid.ofRows
private theorem box17503_6_gram915_run8_eq : (box17503_6_gram915_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a285928597a491a4a9439543976292a1725182a021a093a87296a985a2859285a943954375a174a154a1938143817451a94182a075a8)) = box17503_6_gram915_run8 := by decide +kernel

private def box17503_6_gram915_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram915_run8.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a285928597a491a4a9439543976292a1725182a021a093a87296a985a2859285a943954375a1))).map Grid.toRows)
private def box17503_6_gram915_run16 : Option (Grid 11) := box17503_6_gram915_run16Rows.map Grid.ofRows
private theorem box17503_6_gram915_run16_eq : (box17503_6_gram915_run8.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a285928597a491a4a9439543976292a1725182a021a093a87296a985a2859285a943954375a1)) = box17503_6_gram915_run16 := by decide +kernel

private def box17503_6_gram915_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram915_run16.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a285928597a491a4a9439543976292a1725182a021a0))).map Grid.toRows)
private def box17503_6_gram915_run24 : Option (Grid 11) := box17503_6_gram915_run24Rows.map Grid.ofRows
private theorem box17503_6_gram915_run24_eq : (box17503_6_gram915_run16.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a285928597a491a4a9439543976292a1725182a021a0)) = box17503_6_gram915_run24 := by decide +kernel

private def box17503_6_gram915_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram915_run24.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a285928597a4))).map Grid.toRows)
private def box17503_6_gram915_run32 : Option (Grid 11) := box17503_6_gram915_run32Rows.map Grid.ofRows
private theorem box17503_6_gram915_run32_eq : (box17503_6_gram915_run24.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a285928597a4)) = box17503_6_gram915_run32 := by decide +kernel

private def box17503_6_gram915_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram915_run32.bind (run row17503Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box17503_6_gram915_run40 : Option (Grid 11) := box17503_6_gram915_run40Rows.map Grid.ofRows
private theorem box17503_6_gram915_run40_eq : (box17503_6_gram915_run32.bind (run row17503Orientation.signs 1 0x21a9)) = box17503_6_gram915_run40 := by decide +kernel

private theorem box17503_6_gram915_run : box17503_6_gram913_right.bind (run row17503Orientation.signs 41 0x21a9a29882a721a772969276a285928597a491a4a9439543976292a1725182a021a093a87296a985a2859285a943954375a174a154a1938143817451a94182a075a853a891a851a887a384a1a381a0818031) = box17503_6_gram915_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x21a9a29882a721a772969276a285928597a491a4a9439543976292a1725182a021a093a87296a985a2859285a943954375a174a154a1938143817451a94182a075a853a891a851a887a384a1a381a0818031 box17503_6_gram915_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x21a9a29882a721a772969276a285928597a491a4a9439543976292a1725182a021a093a87296a985a2859285a943954375a174a154a1938143817451a94182a075a8 box17503_6_gram915_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x21a9a29882a721a772969276a285928597a491a4a9439543976292a1725182a021a093a87296a985a2859285a943954375a1 box17503_6_gram915_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x21a9a29882a721a772969276a285928597a491a4a9439543976292a1725182a021a0 box17503_6_gram915_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x21a9a29882a721a772969276a285928597a4 box17503_6_gram915_run32_eq (box17503_6_gram915_run40_eq)))))

def box17503_6_gram915 : Tree 11 := .close 41 0x21a9a29882a721a772969276a285928597a491a4a9439543976292a1725182a021a093a87296a985a2859285a943954375a174a154a1938143817451a94182a075a853a891a851a887a384a1a381a0818031
private theorem box17503_6_gram915_checked : box17503_6_gram915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram913_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram915_run (by decide +kernel)

def box17503_6_gram913 : Tree 11 := .split 4 0x54a1a25191a851a8 1 8 (160261277774816) box17503_6_gram914 box17503_6_gram915
private theorem box17503_6_gram913_checked : box17503_6_gram913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram909_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram913_run box17503_6_gram913_left_eq box17503_6_gram913_right_eq box17503_6_gram914_checked box17503_6_gram915_checked

def box17503_6_gram909 : Tree 11 := .split 0 0x0 8 10 (-82749342637074) box17503_6_gram910 box17503_6_gram913
private theorem box17503_6_gram909_checked : box17503_6_gram909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram908_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram909_run box17503_6_gram909_left_eq box17503_6_gram909_right_eq box17503_6_gram910_checked box17503_6_gram913_checked

private def box17503_6_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram908_right.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
private def box17503_6_gram916_run0 : Option (Grid 11) := box17503_6_gram916_run0Rows.map Grid.ofRows
private theorem box17503_6_gram916_run0_eq : (box17503_6_gram908_right.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_6_gram916_run0 := by decide +kernel

private theorem box17503_6_gram916_run : box17503_6_gram908_right.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_6_gram916_run0 :=
  box17503_6_gram916_run0_eq

private def box17503_6_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram916_run0 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram916_left : Option (Grid 11) := box17503_6_gram916_leftRows.map Grid.ofRows
private theorem box17503_6_gram916_left_eq : splitChild? row17503Orientation.signs box17503_6_gram916_run0 0 0 8 10 (-82749342637074) false = box17503_6_gram916_left := by decide +kernel

private def box17503_6_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram916_run0 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram916_right : Option (Grid 11) := box17503_6_gram916_rightRows.map Grid.ofRows
private theorem box17503_6_gram916_right_eq : splitChild? row17503Orientation.signs box17503_6_gram916_run0 0 0 8 10 (-82749342637074) true = box17503_6_gram916_right := by decide +kernel

private def box17503_6_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram916_left.bind (run row17503Orientation.signs 6 0x54a1a94153a891a851a884a1))).map Grid.toRows)
private def box17503_6_gram917_run0 : Option (Grid 11) := box17503_6_gram917_run0Rows.map Grid.ofRows
private theorem box17503_6_gram917_run0_eq : (box17503_6_gram916_left.bind (run row17503Orientation.signs 6 0x54a1a94153a891a851a884a1)) = box17503_6_gram917_run0 := by decide +kernel

private theorem box17503_6_gram917_run : box17503_6_gram916_left.bind (run row17503Orientation.signs 6 0x54a1a94153a891a851a884a1) = box17503_6_gram917_run0 :=
  box17503_6_gram917_run0_eq

private def box17503_6_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram917_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram917_left : Option (Grid 11) := box17503_6_gram917_leftRows.map Grid.ofRows
private theorem box17503_6_gram917_left_eq : splitChild? row17503Orientation.signs box17503_6_gram917_run0 0 0 1 8 (160261277774816) false = box17503_6_gram917_left := by decide +kernel

private def box17503_6_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram917_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram917_right : Option (Grid 11) := box17503_6_gram917_rightRows.map Grid.ofRows
private theorem box17503_6_gram917_right_eq : splitChild? row17503Orientation.signs box17503_6_gram917_run0 0 0 1 8 (160261277774816) true = box17503_6_gram917_right := by decide +kernel

private def box17503_6_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram917_left.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a8a28591a4a94382a093a8a985a94395434381a251215051a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram918_run0 : Option (Grid 11) := box17503_6_gram918_run0Rows.map Grid.ofRows
private theorem box17503_6_gram918_run0_eq : (box17503_6_gram917_left.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a8a28591a4a94382a093a8a985a94395434381a251215051a850a884a1a3819381a0818031)) = box17503_6_gram918_run0 := by decide +kernel

private def box17503_6_gram918_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram918_run0.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a8a28591a4a94382a093a8a985a94395434381a251))).map Grid.toRows)
private def box17503_6_gram918_run8 : Option (Grid 11) := box17503_6_gram918_run8Rows.map Grid.ofRows
private theorem box17503_6_gram918_run8_eq : (box17503_6_gram918_run0.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a8a28591a4a94382a093a8a985a94395434381a251)) = box17503_6_gram918_run8 := by decide +kernel

private def box17503_6_gram918_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram918_run8.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a8a28591a4))).map Grid.toRows)
private def box17503_6_gram918_run16 : Option (Grid 11) := box17503_6_gram918_run16Rows.map Grid.ofRows
private theorem box17503_6_gram918_run16_eq : (box17503_6_gram918_run8.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a8a28591a4)) = box17503_6_gram918_run16 := by decide +kernel

private theorem box17503_6_gram918_run : box17503_6_gram917_left.bind (run row17503Orientation.signs 24 0xa9212130321032a921a993a8a28591a4a94382a093a8a985a94395434381a251215051a850a884a1a3819381a0818031) = box17503_6_gram918_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa9212130321032a921a993a8a28591a4a94382a093a8a985a94395434381a251215051a850a884a1a3819381a0818031 box17503_6_gram918_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa9212130321032a921a993a8a28591a4a94382a093a8a985a94395434381a251 box17503_6_gram918_run8_eq (box17503_6_gram918_run16_eq))

def box17503_6_gram918 : Tree 11 := .close 24 0xa9212130321032a921a993a8a28591a4a94382a093a8a985a94395434381a251215051a850a884a1a3819381a0818031
private theorem box17503_6_gram918_checked : box17503_6_gram918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram917_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram918_run (by decide +kernel)

private def box17503_6_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram917_right.bind (run row17503Orientation.signs 8 0x907660929052605297a192a1a251a941903191802130321050983295905292a19381a2519031215095a8519891a4a943938195a891a8a985a9439381438195a853a891a851a870a850a8954384a150a1a981a38193814381a08184318031))).map Grid.toRows)
private def box17503_6_gram919_run0 : Option (Grid 11) := box17503_6_gram919_run0Rows.map Grid.ofRows
private theorem box17503_6_gram919_run0_eq : (box17503_6_gram917_right.bind (run row17503Orientation.signs 8 0x907660929052605297a192a1a251a941903191802130321050983295905292a19381a2519031215095a8519891a4a943938195a891a8a985a9439381438195a853a891a851a870a850a8954384a150a1a981a38193814381a08184318031)) = box17503_6_gram919_run0 := by decide +kernel

private def box17503_6_gram919_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram919_run0.bind (run row17503Orientation.signs 8 0x907660929052605297a192a1a251a941903191802130321050983295905292a19381a2519031215095a8519891a4a943938195a891a8a985a9439381438195a853a891a851a870a850a8954384a1))).map Grid.toRows)
private def box17503_6_gram919_run8 : Option (Grid 11) := box17503_6_gram919_run8Rows.map Grid.ofRows
private theorem box17503_6_gram919_run8_eq : (box17503_6_gram919_run0.bind (run row17503Orientation.signs 8 0x907660929052605297a192a1a251a941903191802130321050983295905292a19381a2519031215095a8519891a4a943938195a891a8a985a9439381438195a853a891a851a870a850a8954384a1)) = box17503_6_gram919_run8 := by decide +kernel

private def box17503_6_gram919_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram919_run8.bind (run row17503Orientation.signs 8 0x907660929052605297a192a1a251a941903191802130321050983295905292a19381a2519031215095a8519891a4a943938195a891a8a985a94393814381))).map Grid.toRows)
private def box17503_6_gram919_run16 : Option (Grid 11) := box17503_6_gram919_run16Rows.map Grid.ofRows
private theorem box17503_6_gram919_run16_eq : (box17503_6_gram919_run8.bind (run row17503Orientation.signs 8 0x907660929052605297a192a1a251a941903191802130321050983295905292a19381a2519031215095a8519891a4a943938195a891a8a985a94393814381)) = box17503_6_gram919_run16 := by decide +kernel

private def box17503_6_gram919_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram919_run16.bind (run row17503Orientation.signs 8 0x907660929052605297a192a1a251a941903191802130321050983295905292a19381a2519031215095a8519891a4))).map Grid.toRows)
private def box17503_6_gram919_run24 : Option (Grid 11) := box17503_6_gram919_run24Rows.map Grid.ofRows
private theorem box17503_6_gram919_run24_eq : (box17503_6_gram919_run16.bind (run row17503Orientation.signs 8 0x907660929052605297a192a1a251a941903191802130321050983295905292a19381a2519031215095a8519891a4)) = box17503_6_gram919_run24 := by decide +kernel

private def box17503_6_gram919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram919_run24.bind (run row17503Orientation.signs 8 0x907660929052605297a192a1a251a9419031918021303210509832959052))).map Grid.toRows)
private def box17503_6_gram919_run32 : Option (Grid 11) := box17503_6_gram919_run32Rows.map Grid.ofRows
private theorem box17503_6_gram919_run32_eq : (box17503_6_gram919_run24.bind (run row17503Orientation.signs 8 0x907660929052605297a192a1a251a9419031918021303210509832959052)) = box17503_6_gram919_run32 := by decide +kernel

private def box17503_6_gram919_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram919_run32.bind (run row17503Orientation.signs 7 0x907660929052605297a192a1a251))).map Grid.toRows)
private def box17503_6_gram919_run40 : Option (Grid 11) := box17503_6_gram919_run40Rows.map Grid.ofRows
private theorem box17503_6_gram919_run40_eq : (box17503_6_gram919_run32.bind (run row17503Orientation.signs 7 0x907660929052605297a192a1a251)) = box17503_6_gram919_run40 := by decide +kernel

private theorem box17503_6_gram919_run : box17503_6_gram917_right.bind (run row17503Orientation.signs 47 0x907660929052605297a192a1a251a941903191802130321050983295905292a19381a2519031215095a8519891a4a943938195a891a8a985a9439381438195a853a891a851a870a850a8954384a150a1a981a38193814381a08184318031) = box17503_6_gram919_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x907660929052605297a192a1a251a941903191802130321050983295905292a19381a2519031215095a8519891a4a943938195a891a8a985a9439381438195a853a891a851a870a850a8954384a150a1a981a38193814381a08184318031 box17503_6_gram919_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x907660929052605297a192a1a251a941903191802130321050983295905292a19381a2519031215095a8519891a4a943938195a891a8a985a9439381438195a853a891a851a870a850a8954384a1 box17503_6_gram919_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x907660929052605297a192a1a251a941903191802130321050983295905292a19381a2519031215095a8519891a4a943938195a891a8a985a94393814381 box17503_6_gram919_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x907660929052605297a192a1a251a941903191802130321050983295905292a19381a2519031215095a8519891a4 box17503_6_gram919_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x907660929052605297a192a1a251a9419031918021303210509832959052 box17503_6_gram919_run32_eq (box17503_6_gram919_run40_eq)))))

def box17503_6_gram919 : Tree 11 := .close 47 0x907660929052605297a192a1a251a941903191802130321050983295905292a19381a2519031215095a8519891a4a943938195a891a8a985a9439381438195a853a891a851a870a850a8954384a150a1a981a38193814381a08184318031
private theorem box17503_6_gram919_checked : box17503_6_gram919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram917_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram919_run (by decide +kernel)

def box17503_6_gram917 : Tree 11 := .split 6 0x54a1a94153a891a851a884a1 1 8 (160261277774816) box17503_6_gram918 box17503_6_gram919
private theorem box17503_6_gram917_checked : box17503_6_gram917.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram916_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram917_run box17503_6_gram917_left_eq box17503_6_gram917_right_eq box17503_6_gram918_checked box17503_6_gram919_checked

private def box17503_6_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram916_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_6_gram920_run0 : Option (Grid 11) := box17503_6_gram920_run0Rows.map Grid.ofRows
private theorem box17503_6_gram920_run0_eq : (box17503_6_gram916_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_6_gram920_run0 := by decide +kernel

private theorem box17503_6_gram920_run : box17503_6_gram916_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_6_gram920_run0 :=
  box17503_6_gram920_run0_eq

private def box17503_6_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram920_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram920_left : Option (Grid 11) := box17503_6_gram920_leftRows.map Grid.ofRows
private theorem box17503_6_gram920_left_eq : splitChild? row17503Orientation.signs box17503_6_gram920_run0 0 0 1 8 (160261277774816) false = box17503_6_gram920_left := by decide +kernel

private def box17503_6_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram920_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram920_right : Option (Grid 11) := box17503_6_gram920_rightRows.map Grid.ofRows
private theorem box17503_6_gram920_right_eq : splitChild? row17503Orientation.signs box17503_6_gram920_run0 0 0 1 8 (160261277774816) true = box17503_6_gram920_right := by decide +kernel

private def box17503_6_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram920_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a19381438182a053a851a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_6_gram921_run0 : Option (Grid 11) := box17503_6_gram921_run0Rows.map Grid.ofRows
private theorem box17503_6_gram921_run0_eq : (box17503_6_gram920_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a19381438182a053a851a884a1a981a381a0818031)) = box17503_6_gram921_run0 := by decide +kernel

private def box17503_6_gram921_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram921_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a193814381))).map Grid.toRows)
private def box17503_6_gram921_run8 : Option (Grid 11) := box17503_6_gram921_run8Rows.map Grid.ofRows
private theorem box17503_6_gram921_run8_eq : (box17503_6_gram921_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a193814381)) = box17503_6_gram921_run8 := by decide +kernel

private def box17503_6_gram921_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram921_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a94382a0))).map Grid.toRows)
private def box17503_6_gram921_run16 : Option (Grid 11) := box17503_6_gram921_run16Rows.map Grid.ofRows
private theorem box17503_6_gram921_run16_eq : (box17503_6_gram921_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a94382a0)) = box17503_6_gram921_run16 := by decide +kernel

private theorem box17503_6_gram921_run : box17503_6_gram920_left.bind (run row17503Orientation.signs 24 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a19381438182a053a851a884a1a981a381a0818031) = box17503_6_gram921_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a19381438182a053a851a884a1a981a381a0818031 box17503_6_gram921_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a193814381 box17503_6_gram921_run8_eq (box17503_6_gram921_run16_eq))

def box17503_6_gram921 : Tree 11 := .close 24 0x312032a921a993a8a28591a4a94382a093a8a985a285a943954354a19381438182a053a851a884a1a981a381a0818031
private theorem box17503_6_gram921_checked : box17503_6_gram921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram920_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram921_run (by decide +kernel)

private def box17503_6_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram920_right.bind (run row17503Orientation.signs 8 0x421021a94098a285a293a943905292a142a19381a25182312130321021a932a88295a285928591a4a943425182a021a095a893a891a8a985a285a943954354a193814381a94182a053a891a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram922_run0 : Option (Grid 11) := box17503_6_gram922_run0Rows.map Grid.ofRows
private theorem box17503_6_gram922_run0_eq : (box17503_6_gram920_right.bind (run row17503Orientation.signs 8 0x421021a94098a285a293a943905292a142a19381a25182312130321021a932a88295a285928591a4a943425182a021a095a893a891a8a985a285a943954354a193814381a94182a053a891a851a850a884a1a381a0818031)) = box17503_6_gram922_run0 := by decide +kernel

private def box17503_6_gram922_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram922_run0.bind (run row17503Orientation.signs 8 0x421021a94098a285a293a943905292a142a19381a25182312130321021a932a88295a285928591a4a943425182a021a095a893a891a8a985a285a943954354a193814381a94182a0))).map Grid.toRows)
private def box17503_6_gram922_run8 : Option (Grid 11) := box17503_6_gram922_run8Rows.map Grid.ofRows
private theorem box17503_6_gram922_run8_eq : (box17503_6_gram922_run0.bind (run row17503Orientation.signs 8 0x421021a94098a285a293a943905292a142a19381a25182312130321021a932a88295a285928591a4a943425182a021a095a893a891a8a985a285a943954354a193814381a94182a0)) = box17503_6_gram922_run8 := by decide +kernel

private def box17503_6_gram922_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram922_run8.bind (run row17503Orientation.signs 8 0x421021a94098a285a293a943905292a142a19381a25182312130321021a932a88295a285928591a4a943425182a021a095a893a891a8a985))).map Grid.toRows)
private def box17503_6_gram922_run16 : Option (Grid 11) := box17503_6_gram922_run16Rows.map Grid.ofRows
private theorem box17503_6_gram922_run16_eq : (box17503_6_gram922_run8.bind (run row17503Orientation.signs 8 0x421021a94098a285a293a943905292a142a19381a25182312130321021a932a88295a285928591a4a943425182a021a095a893a891a8a985)) = box17503_6_gram922_run16 := by decide +kernel

private def box17503_6_gram922_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram922_run16.bind (run row17503Orientation.signs 8 0x421021a94098a285a293a943905292a142a19381a25182312130321021a932a88295a285928591a4))).map Grid.toRows)
private def box17503_6_gram922_run24 : Option (Grid 11) := box17503_6_gram922_run24Rows.map Grid.ofRows
private theorem box17503_6_gram922_run24_eq : (box17503_6_gram922_run16.bind (run row17503Orientation.signs 8 0x421021a94098a285a293a943905292a142a19381a25182312130321021a932a88295a285928591a4)) = box17503_6_gram922_run24 := by decide +kernel

private def box17503_6_gram922_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram922_run24.bind (run row17503Orientation.signs 8 0x421021a94098a285a293a943905292a142a19381a2518231))).map Grid.toRows)
private def box17503_6_gram922_run32 : Option (Grid 11) := box17503_6_gram922_run32Rows.map Grid.ofRows
private theorem box17503_6_gram922_run32_eq : (box17503_6_gram922_run24.bind (run row17503Orientation.signs 8 0x421021a94098a285a293a943905292a142a19381a2518231)) = box17503_6_gram922_run32 := by decide +kernel

private def box17503_6_gram922_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram922_run32.bind (run row17503Orientation.signs 4 0x421021a94098a285))).map Grid.toRows)
private def box17503_6_gram922_run40 : Option (Grid 11) := box17503_6_gram922_run40Rows.map Grid.ofRows
private theorem box17503_6_gram922_run40_eq : (box17503_6_gram922_run32.bind (run row17503Orientation.signs 4 0x421021a94098a285)) = box17503_6_gram922_run40 := by decide +kernel

private theorem box17503_6_gram922_run : box17503_6_gram920_right.bind (run row17503Orientation.signs 44 0x421021a94098a285a293a943905292a142a19381a25182312130321021a932a88295a285928591a4a943425182a021a095a893a891a8a985a285a943954354a193814381a94182a053a891a851a850a884a1a381a0818031) = box17503_6_gram922_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x421021a94098a285a293a943905292a142a19381a25182312130321021a932a88295a285928591a4a943425182a021a095a893a891a8a985a285a943954354a193814381a94182a053a891a851a850a884a1a381a0818031 box17503_6_gram922_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x421021a94098a285a293a943905292a142a19381a25182312130321021a932a88295a285928591a4a943425182a021a095a893a891a8a985a285a943954354a193814381a94182a0 box17503_6_gram922_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x421021a94098a285a293a943905292a142a19381a25182312130321021a932a88295a285928591a4a943425182a021a095a893a891a8a985 box17503_6_gram922_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x421021a94098a285a293a943905292a142a19381a25182312130321021a932a88295a285928591a4 box17503_6_gram922_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x421021a94098a285a293a943905292a142a19381a2518231 box17503_6_gram922_run32_eq (box17503_6_gram922_run40_eq)))))

def box17503_6_gram922 : Tree 11 := .close 44 0x421021a94098a285a293a943905292a142a19381a25182312130321021a932a88295a285928591a4a943425182a021a095a893a891a8a985a285a943954354a193814381a94182a053a891a851a850a884a1a381a0818031
private theorem box17503_6_gram922_checked : box17503_6_gram922.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram920_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram922_run (by decide +kernel)

def box17503_6_gram920 : Tree 11 := .split 2 0xa25151a8 1 8 (160261277774816) box17503_6_gram921 box17503_6_gram922
private theorem box17503_6_gram920_checked : box17503_6_gram920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram916_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram920_run box17503_6_gram920_left_eq box17503_6_gram920_right_eq box17503_6_gram921_checked box17503_6_gram922_checked

def box17503_6_gram916 : Tree 11 := .split 3 0x91a451a4a371 8 10 (-82749342637074) box17503_6_gram917 box17503_6_gram920
private theorem box17503_6_gram916_checked : box17503_6_gram916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram908_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram916_run box17503_6_gram916_left_eq box17503_6_gram916_right_eq box17503_6_gram917_checked box17503_6_gram920_checked

def box17503_6_gram908 : Tree 11 := .split 0 0x0 1 10 (133628207861626) box17503_6_gram909 box17503_6_gram916
private theorem box17503_6_gram908_checked : box17503_6_gram908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram907_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram908_run box17503_6_gram908_left_eq box17503_6_gram908_right_eq box17503_6_gram909_checked box17503_6_gram916_checked

private def box17503_6_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram907_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_6_gram923_run0 : Option (Grid 11) := box17503_6_gram923_run0Rows.map Grid.ofRows
private theorem box17503_6_gram923_run0_eq : (box17503_6_gram907_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_6_gram923_run0 := by decide +kernel

private theorem box17503_6_gram923_run : box17503_6_gram907_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_6_gram923_run0 :=
  box17503_6_gram923_run0_eq

private def box17503_6_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram923_run0 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram923_left : Option (Grid 11) := box17503_6_gram923_leftRows.map Grid.ofRows
private theorem box17503_6_gram923_left_eq : splitChild? row17503Orientation.signs box17503_6_gram923_run0 0 0 1 10 (133628207861626) false = box17503_6_gram923_left := by decide +kernel

private def box17503_6_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram923_run0 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram923_right : Option (Grid 11) := box17503_6_gram923_rightRows.map Grid.ofRows
private theorem box17503_6_gram923_right_eq : splitChild? row17503Orientation.signs box17503_6_gram923_run0 0 0 1 10 (133628207861626) true = box17503_6_gram923_right := by decide +kernel

private def box17503_6_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram923_left.bind (run row17503Orientation.signs 2 0x84a1a371))).map Grid.toRows)
private def box17503_6_gram924_run0 : Option (Grid 11) := box17503_6_gram924_run0Rows.map Grid.ofRows
private theorem box17503_6_gram924_run0_eq : (box17503_6_gram923_left.bind (run row17503Orientation.signs 2 0x84a1a371)) = box17503_6_gram924_run0 := by decide +kernel

private theorem box17503_6_gram924_run : box17503_6_gram923_left.bind (run row17503Orientation.signs 2 0x84a1a371) = box17503_6_gram924_run0 :=
  box17503_6_gram924_run0_eq

private def box17503_6_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram924_run0 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram924_left : Option (Grid 11) := box17503_6_gram924_leftRows.map Grid.ofRows
private theorem box17503_6_gram924_left_eq : splitChild? row17503Orientation.signs box17503_6_gram924_run0 0 0 8 10 (-82749342637074) false = box17503_6_gram924_left := by decide +kernel

private def box17503_6_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram924_run0 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram924_right : Option (Grid 11) := box17503_6_gram924_rightRows.map Grid.ofRows
private theorem box17503_6_gram924_right_eq : splitChild? row17503Orientation.signs box17503_6_gram924_run0 0 0 8 10 (-82749342637074) true = box17503_6_gram924_right := by decide +kernel

private def box17503_6_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram924_left.bind (run row17503Orientation.signs 8 0x5098a285905292a1a251215050988295a285905275a192a1a251659851985098829561949052903164a995a893a892a1a94191a491a8a98595a850a8954354a193814381a251a941503175a853a891a851a8a081))).map Grid.toRows)
private def box17503_6_gram925_run0 : Option (Grid 11) := box17503_6_gram925_run0Rows.map Grid.ofRows
private theorem box17503_6_gram925_run0_eq : (box17503_6_gram924_left.bind (run row17503Orientation.signs 8 0x5098a285905292a1a251215050988295a285905275a192a1a251659851985098829561949052903164a995a893a892a1a94191a491a8a98595a850a8954354a193814381a251a941503175a853a891a851a8a081)) = box17503_6_gram925_run0 := by decide +kernel

private def box17503_6_gram925_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram925_run0.bind (run row17503Orientation.signs 8 0x5098a285905292a1a251215050988295a285905275a192a1a251659851985098829561949052903164a995a893a892a1a94191a491a8a98595a850a8954354a193814381))).map Grid.toRows)
private def box17503_6_gram925_run8 : Option (Grid 11) := box17503_6_gram925_run8Rows.map Grid.ofRows
private theorem box17503_6_gram925_run8_eq : (box17503_6_gram925_run0.bind (run row17503Orientation.signs 8 0x5098a285905292a1a251215050988295a285905275a192a1a251659851985098829561949052903164a995a893a892a1a94191a491a8a98595a850a8954354a193814381)) = box17503_6_gram925_run8 := by decide +kernel

private def box17503_6_gram925_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram925_run8.bind (run row17503Orientation.signs 8 0x5098a285905292a1a251215050988295a285905275a192a1a251659851985098829561949052903164a995a893a892a1a94191a4))).map Grid.toRows)
private def box17503_6_gram925_run16 : Option (Grid 11) := box17503_6_gram925_run16Rows.map Grid.ofRows
private theorem box17503_6_gram925_run16_eq : (box17503_6_gram925_run8.bind (run row17503Orientation.signs 8 0x5098a285905292a1a251215050988295a285905275a192a1a251659851985098829561949052903164a995a893a892a1a94191a4)) = box17503_6_gram925_run16 := by decide +kernel

private def box17503_6_gram925_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram925_run16.bind (run row17503Orientation.signs 8 0x5098a285905292a1a251215050988295a285905275a192a1a25165985198509882956194))).map Grid.toRows)
private def box17503_6_gram925_run24 : Option (Grid 11) := box17503_6_gram925_run24Rows.map Grid.ofRows
private theorem box17503_6_gram925_run24_eq : (box17503_6_gram925_run16.bind (run row17503Orientation.signs 8 0x5098a285905292a1a251215050988295a285905275a192a1a25165985198509882956194)) = box17503_6_gram925_run24 := by decide +kernel

private def box17503_6_gram925_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram925_run24.bind (run row17503Orientation.signs 8 0x5098a285905292a1a251215050988295a2859052))).map Grid.toRows)
private def box17503_6_gram925_run32 : Option (Grid 11) := box17503_6_gram925_run32Rows.map Grid.ofRows
private theorem box17503_6_gram925_run32_eq : (box17503_6_gram925_run24.bind (run row17503Orientation.signs 8 0x5098a285905292a1a251215050988295a2859052)) = box17503_6_gram925_run32 := by decide +kernel

private def box17503_6_gram925_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram925_run32.bind (run row17503Orientation.signs 2 0x5098a285))).map Grid.toRows)
private def box17503_6_gram925_run40 : Option (Grid 11) := box17503_6_gram925_run40Rows.map Grid.ofRows
private theorem box17503_6_gram925_run40_eq : (box17503_6_gram925_run32.bind (run row17503Orientation.signs 2 0x5098a285)) = box17503_6_gram925_run40 := by decide +kernel

private theorem box17503_6_gram925_run : box17503_6_gram924_left.bind (run row17503Orientation.signs 42 0x5098a285905292a1a251215050988295a285905275a192a1a251659851985098829561949052903164a995a893a892a1a94191a491a8a98595a850a8954354a193814381a251a941503175a853a891a851a8a081) = box17503_6_gram925_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x5098a285905292a1a251215050988295a285905275a192a1a251659851985098829561949052903164a995a893a892a1a94191a491a8a98595a850a8954354a193814381a251a941503175a853a891a851a8a081 box17503_6_gram925_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x5098a285905292a1a251215050988295a285905275a192a1a251659851985098829561949052903164a995a893a892a1a94191a491a8a98595a850a8954354a193814381 box17503_6_gram925_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x5098a285905292a1a251215050988295a285905275a192a1a251659851985098829561949052903164a995a893a892a1a94191a4 box17503_6_gram925_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x5098a285905292a1a251215050988295a285905275a192a1a25165985198509882956194 box17503_6_gram925_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x5098a285905292a1a251215050988295a2859052 box17503_6_gram925_run32_eq (box17503_6_gram925_run40_eq)))))

private def box17503_6_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram925_run40 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram925_left : Option (Grid 11) := box17503_6_gram925_leftRows.map Grid.ofRows
private theorem box17503_6_gram925_left_eq : splitChild? row17503Orientation.signs box17503_6_gram925_run40 0 0 1 8 (184904952186484) false = box17503_6_gram925_left := by decide +kernel

private def box17503_6_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram925_run40 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram925_right : Option (Grid 11) := box17503_6_gram925_rightRows.map Grid.ofRows
private theorem box17503_6_gram925_right_eq : splitChild? row17503Orientation.signs box17503_6_gram925_run40 0 0 1 8 (184904952186484) true = box17503_6_gram925_right := by decide +kernel

private def box17503_6_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram925_left.bind (run row17503Orientation.signs 8 0x9321329092302130321021a932a882a58295905292a1a3919381a251a94190319180215095a851a851985098905292a1a38193819081a251a941803191802150))).map Grid.toRows)
private def box17503_6_gram926_run0 : Option (Grid 11) := box17503_6_gram926_run0Rows.map Grid.ofRows
private theorem box17503_6_gram926_run0_eq : (box17503_6_gram925_left.bind (run row17503Orientation.signs 8 0x9321329092302130321021a932a882a58295905292a1a3919381a251a94190319180215095a851a851985098905292a1a38193819081a251a941803191802150)) = box17503_6_gram926_run0 := by decide +kernel

private def box17503_6_gram926_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram926_run0.bind (run row17503Orientation.signs 8 0x9321329092302130321021a932a882a58295905292a1a3919381a251a94190319180215095a851a851985098905292a1))).map Grid.toRows)
private def box17503_6_gram926_run8 : Option (Grid 11) := box17503_6_gram926_run8Rows.map Grid.ofRows
private theorem box17503_6_gram926_run8_eq : (box17503_6_gram926_run0.bind (run row17503Orientation.signs 8 0x9321329092302130321021a932a882a58295905292a1a3919381a251a94190319180215095a851a851985098905292a1)) = box17503_6_gram926_run8 := by decide +kernel

private def box17503_6_gram926_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram926_run8.bind (run row17503Orientation.signs 8 0x9321329092302130321021a932a882a58295905292a1a3919381a251a9419031))).map Grid.toRows)
private def box17503_6_gram926_run16 : Option (Grid 11) := box17503_6_gram926_run16Rows.map Grid.ofRows
private theorem box17503_6_gram926_run16_eq : (box17503_6_gram926_run8.bind (run row17503Orientation.signs 8 0x9321329092302130321021a932a882a58295905292a1a3919381a251a9419031)) = box17503_6_gram926_run16 := by decide +kernel

private def box17503_6_gram926_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram926_run16.bind (run row17503Orientation.signs 8 0x9321329092302130321021a932a882a5))).map Grid.toRows)
private def box17503_6_gram926_run24 : Option (Grid 11) := box17503_6_gram926_run24Rows.map Grid.ofRows
private theorem box17503_6_gram926_run24_eq : (box17503_6_gram926_run16.bind (run row17503Orientation.signs 8 0x9321329092302130321021a932a882a5)) = box17503_6_gram926_run24 := by decide +kernel

private theorem box17503_6_gram926_run : box17503_6_gram925_left.bind (run row17503Orientation.signs 32 0x9321329092302130321021a932a882a58295905292a1a3919381a251a94190319180215095a851a851985098905292a1a38193819081a251a941803191802150) = box17503_6_gram926_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9321329092302130321021a932a882a58295905292a1a3919381a251a94190319180215095a851a851985098905292a1a38193819081a251a941803191802150 box17503_6_gram926_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9321329092302130321021a932a882a58295905292a1a3919381a251a94190319180215095a851a851985098905292a1 box17503_6_gram926_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9321329092302130321021a932a882a58295905292a1a3919381a251a9419031 box17503_6_gram926_run16_eq (box17503_6_gram926_run24_eq)))

def box17503_6_gram926 : Tree 11 := .close 32 0x9321329092302130321021a932a882a58295905292a1a3919381a251a94190319180215095a851a851985098905292a1a38193819081a251a941803191802150
private theorem box17503_6_gram926_checked : box17503_6_gram926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram925_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram926_run (by decide +kernel)

private def box17503_6_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram925_right.bind (run row17503Orientation.signs 8 0x93109076605297a193816571612097a851a8605287a170a1a081))).map Grid.toRows)
private def box17503_6_gram927_run0 : Option (Grid 11) := box17503_6_gram927_run0Rows.map Grid.ofRows
private theorem box17503_6_gram927_run0_eq : (box17503_6_gram925_right.bind (run row17503Orientation.signs 8 0x93109076605297a193816571612097a851a8605287a170a1a081)) = box17503_6_gram927_run0 := by decide +kernel

private def box17503_6_gram927_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram927_run0.bind (run row17503Orientation.signs 5 0x93109076605297a19381))).map Grid.toRows)
private def box17503_6_gram927_run8 : Option (Grid 11) := box17503_6_gram927_run8Rows.map Grid.ofRows
private theorem box17503_6_gram927_run8_eq : (box17503_6_gram927_run0.bind (run row17503Orientation.signs 5 0x93109076605297a19381)) = box17503_6_gram927_run8 := by decide +kernel

private theorem box17503_6_gram927_run : box17503_6_gram925_right.bind (run row17503Orientation.signs 13 0x93109076605297a193816571612097a851a8605287a170a1a081) = box17503_6_gram927_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93109076605297a193816571612097a851a8605287a170a1a081 box17503_6_gram927_run0_eq (box17503_6_gram927_run8_eq)

def box17503_6_gram927 : Tree 11 := .close 13 0x93109076605297a193816571612097a851a8605287a170a1a081
private theorem box17503_6_gram927_checked : box17503_6_gram927.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram925_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram927_run (by decide +kernel)

def box17503_6_gram925 : Tree 11 := .split 42 0x5098a285905292a1a251215050988295a285905275a192a1a251659851985098829561949052903164a995a893a892a1a94191a491a8a98595a850a8954354a193814381a251a941503175a853a891a851a8a081 1 8 (184904952186484) box17503_6_gram926 box17503_6_gram927
private theorem box17503_6_gram925_checked : box17503_6_gram925.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram924_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram925_run box17503_6_gram925_left_eq box17503_6_gram925_right_eq box17503_6_gram926_checked box17503_6_gram927_checked

private def box17503_6_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram924_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8))).map Grid.toRows)
private def box17503_6_gram928_run0 : Option (Grid 11) := box17503_6_gram928_run0Rows.map Grid.ofRows
private theorem box17503_6_gram928_run0_eq : (box17503_6_gram924_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8)) = box17503_6_gram928_run0 := by decide +kernel

private theorem box17503_6_gram928_run : box17503_6_gram924_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8) = box17503_6_gram928_run0 :=
  box17503_6_gram928_run0_eq

private def box17503_6_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram928_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram928_left : Option (Grid 11) := box17503_6_gram928_leftRows.map Grid.ofRows
private theorem box17503_6_gram928_left_eq : splitChild? row17503Orientation.signs box17503_6_gram928_run0 0 0 1 8 (184904952186484) false = box17503_6_gram928_left := by decide +kernel

private def box17503_6_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram928_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram928_right : Option (Grid 11) := box17503_6_gram928_rightRows.map Grid.ofRows
private theorem box17503_6_gram928_right_eq : splitChild? row17503Orientation.signs box17503_6_gram928_run0 0 0 1 8 (184904952186484) true = box17503_6_gram928_right := by decide +kernel

private def box17503_6_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram928_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a3919381a94191809276905292a1725121a095a89276a28597a190a17251a941903182a021a091a4a25121a091a850a8a98575a1a081a25195a851a8a0839543a381938143818031))).map Grid.toRows)
private def box17503_6_gram929_run0 : Option (Grid 11) := box17503_6_gram929_run0Rows.map Grid.ofRows
private theorem box17503_6_gram929_run0_eq : (box17503_6_gram928_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a3919381a94191809276905292a1725121a095a89276a28597a190a17251a941903182a021a091a4a25121a091a850a8a98575a1a081a25195a851a8a0839543a381938143818031)) = box17503_6_gram929_run0 := by decide +kernel

private def box17503_6_gram929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram929_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a3919381a94191809276905292a1725121a095a89276a28597a190a17251a941903182a021a091a4a25121a091a850a8a98575a1a081a251))).map Grid.toRows)
private def box17503_6_gram929_run8 : Option (Grid 11) := box17503_6_gram929_run8Rows.map Grid.ofRows
private theorem box17503_6_gram929_run8_eq : (box17503_6_gram929_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a3919381a94191809276905292a1725121a095a89276a28597a190a17251a941903182a021a091a4a25121a091a850a8a98575a1a081a251)) = box17503_6_gram929_run8 := by decide +kernel

private def box17503_6_gram929_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram929_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a3919381a94191809276905292a1725121a095a89276a28597a190a17251a941903182a021a091a4))).map Grid.toRows)
private def box17503_6_gram929_run16 : Option (Grid 11) := box17503_6_gram929_run16Rows.map Grid.ofRows
private theorem box17503_6_gram929_run16_eq : (box17503_6_gram929_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a3919381a94191809276905292a1725121a095a89276a28597a190a17251a941903182a021a091a4)) = box17503_6_gram929_run16 := by decide +kernel

private def box17503_6_gram929_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram929_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a3919381a94191809276905292a1725121a095a89276a285))).map Grid.toRows)
private def box17503_6_gram929_run24 : Option (Grid 11) := box17503_6_gram929_run24Rows.map Grid.ofRows
private theorem box17503_6_gram929_run24_eq : (box17503_6_gram929_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a3919381a94191809276905292a1725121a095a89276a285)) = box17503_6_gram929_run24 := by decide +kernel

private def box17503_6_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram929_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a8a3919381a9419180))).map Grid.toRows)
private def box17503_6_gram929_run32 : Option (Grid 11) := box17503_6_gram929_run32Rows.map Grid.ofRows
private theorem box17503_6_gram929_run32_eq : (box17503_6_gram929_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a8a3919381a9419180)) = box17503_6_gram929_run32 := by decide +kernel

private theorem box17503_6_gram929_run : box17503_6_gram928_left.bind (run row17503Orientation.signs 40 0x312032a921a993a8a3919381a94191809276905292a1725121a095a89276a28597a190a17251a941903182a021a091a4a25121a091a850a8a98575a1a081a25195a851a8a0839543a381938143818031) = box17503_6_gram929_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x312032a921a993a8a3919381a94191809276905292a1725121a095a89276a28597a190a17251a941903182a021a091a4a25121a091a850a8a98575a1a081a25195a851a8a0839543a381938143818031 box17503_6_gram929_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x312032a921a993a8a3919381a94191809276905292a1725121a095a89276a28597a190a17251a941903182a021a091a4a25121a091a850a8a98575a1a081a251 box17503_6_gram929_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x312032a921a993a8a3919381a94191809276905292a1725121a095a89276a28597a190a17251a941903182a021a091a4 box17503_6_gram929_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921a993a8a3919381a94191809276905292a1725121a095a89276a285 box17503_6_gram929_run24_eq (box17503_6_gram929_run32_eq))))

def box17503_6_gram929 : Tree 11 := .close 40 0x312032a921a993a8a3919381a94191809276905292a1725121a095a89276a28597a190a17251a941903182a021a091a4a25121a091a850a8a98575a1a081a25195a851a8a0839543a381938143818031
private theorem box17503_6_gram929_checked : box17503_6_gram929.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram928_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram929_run (by decide +kernel)

private def box17503_6_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram928_right.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a19381a25172519180213065985198509872963295905297a175a192a1a2519031215095a893a853a85198a94195a891a4a94191a8a98595a851a850a8954350a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_6_gram930_run0 : Option (Grid 11) := box17503_6_gram930_run0Rows.map Grid.ofRows
private theorem box17503_6_gram930_run0_eq : (box17503_6_gram928_right.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a19381a25172519180213065985198509872963295905297a175a192a1a2519031215095a893a853a85198a94195a891a4a94191a8a98595a851a850a8954350a1a38193814381a08184318031)) = box17503_6_gram930_run0 := by decide +kernel

private def box17503_6_gram930_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram930_run0.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a19381a25172519180213065985198509872963295905297a175a192a1a2519031215095a893a853a85198a94195a891a4a94191a8a98595a851a850a8))).map Grid.toRows)
private def box17503_6_gram930_run8 : Option (Grid 11) := box17503_6_gram930_run8Rows.map Grid.ofRows
private theorem box17503_6_gram930_run8_eq : (box17503_6_gram930_run0.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a19381a25172519180213065985198509872963295905297a175a192a1a2519031215095a893a853a85198a94195a891a4a94191a8a98595a851a850a8)) = box17503_6_gram930_run8 := by decide +kernel

private def box17503_6_gram930_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram930_run8.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a19381a25172519180213065985198509872963295905297a175a192a1a2519031215095a893a853a85198a941))).map Grid.toRows)
private def box17503_6_gram930_run16 : Option (Grid 11) := box17503_6_gram930_run16Rows.map Grid.ofRows
private theorem box17503_6_gram930_run16_eq : (box17503_6_gram930_run8.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a19381a25172519180213065985198509872963295905297a175a192a1a2519031215095a893a853a85198a941)) = box17503_6_gram930_run16 := by decide +kernel

private def box17503_6_gram930_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram930_run16.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a19381a25172519180213065985198509872963295905297a175a192a1))).map Grid.toRows)
private def box17503_6_gram930_run24 : Option (Grid 11) := box17503_6_gram930_run24Rows.map Grid.ofRows
private theorem box17503_6_gram930_run24_eq : (box17503_6_gram930_run16.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a19381a25172519180213065985198509872963295905297a175a192a1)) = box17503_6_gram930_run24 := by decide +kernel

private def box17503_6_gram930_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram930_run24.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a19381a2517251918021306598))).map Grid.toRows)
private def box17503_6_gram930_run32 : Option (Grid 11) := box17503_6_gram930_run32Rows.map Grid.ofRows
private theorem box17503_6_gram930_run32_eq : (box17503_6_gram930_run24.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a19381a2517251918021306598)) = box17503_6_gram930_run32 := by decide +kernel

private def box17503_6_gram930_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram930_run32.bind (run row17503Orientation.signs 5 0x90767093609297629052))).map Grid.toRows)
private def box17503_6_gram930_run40 : Option (Grid 11) := box17503_6_gram930_run40Rows.map Grid.ofRows
private theorem box17503_6_gram930_run40_eq : (box17503_6_gram930_run32.bind (run row17503Orientation.signs 5 0x90767093609297629052)) = box17503_6_gram930_run40 := by decide +kernel

private theorem box17503_6_gram930_run : box17503_6_gram928_right.bind (run row17503Orientation.signs 45 0x90767093609297629052605292a19381a25172519180213065985198509872963295905297a175a192a1a2519031215095a893a853a85198a94195a891a4a94191a8a98595a851a850a8954350a1a38193814381a08184318031) = box17503_6_gram930_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x90767093609297629052605292a19381a25172519180213065985198509872963295905297a175a192a1a2519031215095a893a853a85198a94195a891a4a94191a8a98595a851a850a8954350a1a38193814381a08184318031 box17503_6_gram930_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x90767093609297629052605292a19381a25172519180213065985198509872963295905297a175a192a1a2519031215095a893a853a85198a94195a891a4a94191a8a98595a851a850a8 box17503_6_gram930_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x90767093609297629052605292a19381a25172519180213065985198509872963295905297a175a192a1a2519031215095a893a853a85198a941 box17503_6_gram930_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x90767093609297629052605292a19381a25172519180213065985198509872963295905297a175a192a1 box17503_6_gram930_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x90767093609297629052605292a19381a2517251918021306598 box17503_6_gram930_run32_eq (box17503_6_gram930_run40_eq)))))

def box17503_6_gram930 : Tree 11 := .close 45 0x90767093609297629052605292a19381a25172519180213065985198509872963295905297a175a192a1a2519031215095a893a853a85198a94195a891a4a94191a8a98595a851a850a8954350a1a38193814381a08184318031
private theorem box17503_6_gram930_checked : box17503_6_gram930.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram928_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram930_run (by decide +kernel)

def box17503_6_gram928 : Tree 11 := .split 5 0x54a1a94153a891a851a8 1 8 (184904952186484) box17503_6_gram929 box17503_6_gram930
private theorem box17503_6_gram928_checked : box17503_6_gram928.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram924_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram928_run box17503_6_gram928_left_eq box17503_6_gram928_right_eq box17503_6_gram929_checked box17503_6_gram930_checked

def box17503_6_gram924 : Tree 11 := .split 2 0x84a1a371 8 10 (-82749342637074) box17503_6_gram925 box17503_6_gram928
private theorem box17503_6_gram924_checked : box17503_6_gram924.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram923_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram924_run box17503_6_gram924_left_eq box17503_6_gram924_right_eq box17503_6_gram925_checked box17503_6_gram928_checked

private def box17503_6_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram923_right.bind (run row17503Orientation.signs 8 0x95a89543504354a153a893814381a941a31091a851a891a451a484a140a1a081))).map Grid.toRows)
private def box17503_6_gram931_run0 : Option (Grid 11) := box17503_6_gram931_run0Rows.map Grid.ofRows
private theorem box17503_6_gram931_run0_eq : (box17503_6_gram923_right.bind (run row17503Orientation.signs 8 0x95a89543504354a153a893814381a941a31091a851a891a451a484a140a1a081)) = box17503_6_gram931_run0 := by decide +kernel

private def box17503_6_gram931_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram931_run0.bind (run row17503Orientation.signs 8 0x95a89543504354a153a893814381a941))).map Grid.toRows)
private def box17503_6_gram931_run8 : Option (Grid 11) := box17503_6_gram931_run8Rows.map Grid.ofRows
private theorem box17503_6_gram931_run8_eq : (box17503_6_gram931_run0.bind (run row17503Orientation.signs 8 0x95a89543504354a153a893814381a941)) = box17503_6_gram931_run8 := by decide +kernel

private theorem box17503_6_gram931_run : box17503_6_gram923_right.bind (run row17503Orientation.signs 16 0x95a89543504354a153a893814381a941a31091a851a891a451a484a140a1a081) = box17503_6_gram931_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x95a89543504354a153a893814381a941a31091a851a891a451a484a140a1a081 box17503_6_gram931_run0_eq (box17503_6_gram931_run8_eq)

private def box17503_6_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram931_run8 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram931_left : Option (Grid 11) := box17503_6_gram931_leftRows.map Grid.ofRows
private theorem box17503_6_gram931_left_eq : splitChild? row17503Orientation.signs box17503_6_gram931_run8 0 0 8 10 (-82749342637074) false = box17503_6_gram931_left := by decide +kernel

private def box17503_6_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram931_run8 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram931_right : Option (Grid 11) := box17503_6_gram931_rightRows.map Grid.ofRows
private theorem box17503_6_gram931_right_eq : splitChild? row17503Orientation.signs box17503_6_gram931_run8 0 0 8 10 (-82749342637074) true = box17503_6_gram931_right := by decide +kernel

private def box17503_6_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram931_left.bind (run row17503Orientation.signs 8 0x31909130931093a8905292a1a391a941903195a893a891a4a251a94191a851a850a8a985a081))).map Grid.toRows)
private def box17503_6_gram932_run0 : Option (Grid 11) := box17503_6_gram932_run0Rows.map Grid.ofRows
private theorem box17503_6_gram932_run0_eq : (box17503_6_gram931_left.bind (run row17503Orientation.signs 8 0x31909130931093a8905292a1a391a941903195a893a891a4a251a94191a851a850a8a985a081)) = box17503_6_gram932_run0 := by decide +kernel

private def box17503_6_gram932_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram932_run0.bind (run row17503Orientation.signs 8 0x31909130931093a8905292a1a391a941903195a893a8))).map Grid.toRows)
private def box17503_6_gram932_run8 : Option (Grid 11) := box17503_6_gram932_run8Rows.map Grid.ofRows
private theorem box17503_6_gram932_run8_eq : (box17503_6_gram932_run0.bind (run row17503Orientation.signs 8 0x31909130931093a8905292a1a391a941903195a893a8)) = box17503_6_gram932_run8 := by decide +kernel

private def box17503_6_gram932_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram932_run8.bind (run row17503Orientation.signs 3 0x319091309310))).map Grid.toRows)
private def box17503_6_gram932_run16 : Option (Grid 11) := box17503_6_gram932_run16Rows.map Grid.ofRows
private theorem box17503_6_gram932_run16_eq : (box17503_6_gram932_run8.bind (run row17503Orientation.signs 3 0x319091309310)) = box17503_6_gram932_run16 := by decide +kernel

private theorem box17503_6_gram932_run : box17503_6_gram931_left.bind (run row17503Orientation.signs 19 0x31909130931093a8905292a1a391a941903195a893a891a4a251a94191a851a850a8a985a081) = box17503_6_gram932_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x31909130931093a8905292a1a391a941903195a893a891a4a251a94191a851a850a8a985a081 box17503_6_gram932_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x31909130931093a8905292a1a391a941903195a893a8 box17503_6_gram932_run8_eq (box17503_6_gram932_run16_eq))

def box17503_6_gram932 : Tree 11 := .close 19 0x31909130931093a8905292a1a391a941903195a893a891a4a251a94191a851a850a8a985a081
private theorem box17503_6_gram932_checked : box17503_6_gram932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram931_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram932_run (by decide +kernel)

private def box17503_6_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram931_right.bind (run row17503Orientation.signs 8 0x931093a8905292a190312130329592a1a25195a853a8a3919381a94191a491a851a850a8a985))).map Grid.toRows)
private def box17503_6_gram933_run0 : Option (Grid 11) := box17503_6_gram933_run0Rows.map Grid.ofRows
private theorem box17503_6_gram933_run0_eq : (box17503_6_gram931_right.bind (run row17503Orientation.signs 8 0x931093a8905292a190312130329592a1a25195a853a8a3919381a94191a491a851a850a8a985)) = box17503_6_gram933_run0 := by decide +kernel

private def box17503_6_gram933_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram933_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a190312130329592a1a25195a853a8))).map Grid.toRows)
private def box17503_6_gram933_run8 : Option (Grid 11) := box17503_6_gram933_run8Rows.map Grid.ofRows
private theorem box17503_6_gram933_run8_eq : (box17503_6_gram933_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a190312130329592a1a25195a853a8)) = box17503_6_gram933_run8 := by decide +kernel

private def box17503_6_gram933_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram933_run8.bind (run row17503Orientation.signs 3 0x931093a89052))).map Grid.toRows)
private def box17503_6_gram933_run16 : Option (Grid 11) := box17503_6_gram933_run16Rows.map Grid.ofRows
private theorem box17503_6_gram933_run16_eq : (box17503_6_gram933_run8.bind (run row17503Orientation.signs 3 0x931093a89052)) = box17503_6_gram933_run16 := by decide +kernel

private theorem box17503_6_gram933_run : box17503_6_gram931_right.bind (run row17503Orientation.signs 19 0x931093a8905292a190312130329592a1a25195a853a8a3919381a94191a491a851a850a8a985) = box17503_6_gram933_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x931093a8905292a190312130329592a1a25195a853a8a3919381a94191a491a851a850a8a985 box17503_6_gram933_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x931093a8905292a190312130329592a1a25195a853a8 box17503_6_gram933_run8_eq (box17503_6_gram933_run16_eq))

def box17503_6_gram933 : Tree 11 := .close 19 0x931093a8905292a190312130329592a1a25195a853a8a3919381a94191a491a851a850a8a985
private theorem box17503_6_gram933_checked : box17503_6_gram933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram931_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram933_run (by decide +kernel)

def box17503_6_gram931 : Tree 11 := .split 16 0x95a89543504354a153a893814381a941a31091a851a891a451a484a140a1a081 8 10 (-82749342637074) box17503_6_gram932 box17503_6_gram933
private theorem box17503_6_gram931_checked : box17503_6_gram931.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram923_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram931_run box17503_6_gram931_left_eq box17503_6_gram931_right_eq box17503_6_gram932_checked box17503_6_gram933_checked

def box17503_6_gram923 : Tree 11 := .split 2 0x84318031 1 10 (133628207861626) box17503_6_gram924 box17503_6_gram931
private theorem box17503_6_gram923_checked : box17503_6_gram923.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram907_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram923_run box17503_6_gram923_left_eq box17503_6_gram923_right_eq box17503_6_gram924_checked box17503_6_gram931_checked

def box17503_6_gram907 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram908 box17503_6_gram923
theorem box17503_6_gram907_checked : box17503_6_gram907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram906_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram907_run box17503_6_gram907_left_eq box17503_6_gram907_right_eq box17503_6_gram908_checked box17503_6_gram923_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
