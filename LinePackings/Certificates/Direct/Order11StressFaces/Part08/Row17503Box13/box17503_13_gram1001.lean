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
private theorem box17503_13_gram1001_run : box17503_13_gram971_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram971_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram971_right

private def box17503_13_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram971_right 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram1001_left : Option (Grid 11) := box17503_13_gram1001_leftRows.map Grid.ofRows
private theorem box17503_13_gram1001_left_eq : splitChild? row17503Orientation.signs box17503_13_gram971_right 0 0 1 8 (128102879811978) false = box17503_13_gram1001_left := by decide +kernel

private def box17503_13_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram971_right 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram1001_right : Option (Grid 11) := box17503_13_gram1001_rightRows.map Grid.ofRows
private theorem box17503_13_gram1001_right_eq : splitChild? row17503Orientation.signs box17503_13_gram971_right 0 0 1 8 (128102879811978) true = box17503_13_gram1001_right := by decide +kernel

private def box17503_13_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1001_left.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_13_gram1002_run0 : Option (Grid 11) := box17503_13_gram1002_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1002_run0_eq : (box17503_13_gram1001_left.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_13_gram1002_run0 := by decide +kernel

private theorem box17503_13_gram1002_run : box17503_13_gram1001_left.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_13_gram1002_run0 :=
  box17503_13_gram1002_run0_eq

private def box17503_13_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1002_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram1002_left : Option (Grid 11) := box17503_13_gram1002_leftRows.map Grid.ofRows
private theorem box17503_13_gram1002_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1002_run0 0 0 1 10 (138346814106349) false = box17503_13_gram1002_left := by decide +kernel

private def box17503_13_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1002_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram1002_right : Option (Grid 11) := box17503_13_gram1002_rightRows.map Grid.ofRows
private theorem box17503_13_gram1002_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1002_run0 0 0 1 10 (138346814106349) true = box17503_13_gram1002_right := by decide +kernel

private def box17503_13_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1002_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_13_gram1003_run0 : Option (Grid 11) := box17503_13_gram1003_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1003_run0_eq : (box17503_13_gram1002_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_13_gram1003_run0 := by decide +kernel

private theorem box17503_13_gram1003_run : box17503_13_gram1002_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_13_gram1003_run0 :=
  box17503_13_gram1003_run0_eq

private def box17503_13_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1003_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram1003_left : Option (Grid 11) := box17503_13_gram1003_leftRows.map Grid.ofRows
private theorem box17503_13_gram1003_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1003_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram1003_left := by decide +kernel

private def box17503_13_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1003_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram1003_right : Option (Grid 11) := box17503_13_gram1003_rightRows.map Grid.ofRows
private theorem box17503_13_gram1003_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1003_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram1003_right := by decide +kernel

private def box17503_13_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1003_left.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809180409890a2905292a1a941954391a2a94153a891a221a0a980a28582a0a28582a0a2854381904184a082a054a193814081a25184a051a850a8a381a081))).map Grid.toRows)
private def box17503_13_gram1004_run0 : Option (Grid 11) := box17503_13_gram1004_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1004_run0_eq : (box17503_13_gram1003_left.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809180409890a2905292a1a941954391a2a94153a891a221a0a980a28582a0a28582a0a2854381904184a082a054a193814081a25184a051a850a8a381a081)) = box17503_13_gram1004_run0 := by decide +kernel

private def box17503_13_gram1004_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1004_run0.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809180409890a2905292a1a941954391a2a94153a891a221a0a980a28582a0a28582a0a2854381904184a082a054a1))).map Grid.toRows)
private def box17503_13_gram1004_run8 : Option (Grid 11) := box17503_13_gram1004_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1004_run8_eq : (box17503_13_gram1004_run0.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809180409890a2905292a1a941954391a2a94153a891a221a0a980a28582a0a28582a0a2854381904184a082a054a1)) = box17503_13_gram1004_run8 := by decide +kernel

private def box17503_13_gram1004_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1004_run8.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809180409890a2905292a1a941954391a2a94153a891a221a0a980a28582a0))).map Grid.toRows)
private def box17503_13_gram1004_run16 : Option (Grid 11) := box17503_13_gram1004_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1004_run16_eq : (box17503_13_gram1004_run8.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809180409890a2905292a1a941954391a2a94153a891a221a0a980a28582a0)) = box17503_13_gram1004_run16 := by decide +kernel

private def box17503_13_gram1004_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1004_run16.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809180409890a2905292a1a9419543))).map Grid.toRows)
private def box17503_13_gram1004_run24 : Option (Grid 11) := box17503_13_gram1004_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1004_run24_eq : (box17503_13_gram1004_run16.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809180409890a2905292a1a9419543)) = box17503_13_gram1004_run24 := by decide +kernel

private def box17503_13_gram1004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1004_run24.bind (run row17503Orientation.signs 4 0x90a290a1a941a041))).map Grid.toRows)
private def box17503_13_gram1004_run32 : Option (Grid 11) := box17503_13_gram1004_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1004_run32_eq : (box17503_13_gram1004_run24.bind (run row17503Orientation.signs 4 0x90a290a1a941a041)) = box17503_13_gram1004_run32 := by decide +kernel

private theorem box17503_13_gram1004_run : box17503_13_gram1003_left.bind (run row17503Orientation.signs 36 0x90a290a1a941a041a9809180409890a2905292a1a941954391a2a94153a891a221a0a980a28582a0a28582a0a2854381904184a082a054a193814081a25184a051a850a8a381a081) = box17503_13_gram1004_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x90a290a1a941a041a9809180409890a2905292a1a941954391a2a94153a891a221a0a980a28582a0a28582a0a2854381904184a082a054a193814081a25184a051a850a8a381a081 box17503_13_gram1004_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x90a290a1a941a041a9809180409890a2905292a1a941954391a2a94153a891a221a0a980a28582a0a28582a0a2854381904184a082a054a1 box17503_13_gram1004_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x90a290a1a941a041a9809180409890a2905292a1a941954391a2a94153a891a221a0a980a28582a0 box17503_13_gram1004_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x90a290a1a941a041a9809180409890a2905292a1a9419543 box17503_13_gram1004_run24_eq (box17503_13_gram1004_run32_eq))))

def box17503_13_gram1004 : Tree 11 := .close 36 0x90a290a1a941a041a9809180409890a2905292a1a941954391a2a94153a891a221a0a980a28582a0a28582a0a2854381904184a082a054a193814081a25184a051a850a8a381a081
private theorem box17503_13_gram1004_checked : box17503_13_gram1004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1003_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1004_run (by decide +kernel)

private def box17503_13_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1003_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419580a285918491a292a1408184a082a021a0a980a2859084906292a1408184a082a021a0a980a285918490844081904184a082a060524081a25151a850a884a1a081))).map Grid.toRows)
private def box17503_13_gram1005_run0 : Option (Grid 11) := box17503_13_gram1005_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1005_run0_eq : (box17503_13_gram1003_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419580a285918491a292a1408184a082a021a0a980a2859084906292a1408184a082a021a0a980a285918490844081904184a082a060524081a25151a850a884a1a081)) = box17503_13_gram1005_run0 := by decide +kernel

private def box17503_13_gram1005_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1005_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419580a285918491a292a1408184a082a021a0a980a2859084906292a1408184a082a021a0a980a285918490844081904184a0))).map Grid.toRows)
private def box17503_13_gram1005_run8 : Option (Grid 11) := box17503_13_gram1005_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1005_run8_eq : (box17503_13_gram1005_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419580a285918491a292a1408184a082a021a0a980a2859084906292a1408184a082a021a0a980a285918490844081904184a0)) = box17503_13_gram1005_run8 := by decide +kernel

private def box17503_13_gram1005_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1005_run8.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419580a285918491a292a1408184a082a021a0a980a2859084906292a1408184a082a0))).map Grid.toRows)
private def box17503_13_gram1005_run16 : Option (Grid 11) := box17503_13_gram1005_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1005_run16_eq : (box17503_13_gram1005_run8.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419580a285918491a292a1408184a082a021a0a980a2859084906292a1408184a082a0)) = box17503_13_gram1005_run16 := by decide +kernel

private def box17503_13_gram1005_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1005_run16.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419580a285918491a292a1408184a082a021a0))).map Grid.toRows)
private def box17503_13_gram1005_run24 : Option (Grid 11) := box17503_13_gram1005_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1005_run24_eq : (box17503_13_gram1005_run16.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419580a285918491a292a1408184a082a021a0)) = box17503_13_gram1005_run24 := by decide +kernel

private def box17503_13_gram1005_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1005_run24.bind (run row17503Orientation.signs 7 0x4098809490a2905292a1a9419580))).map Grid.toRows)
private def box17503_13_gram1005_run32 : Option (Grid 11) := box17503_13_gram1005_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1005_run32_eq : (box17503_13_gram1005_run24.bind (run row17503Orientation.signs 7 0x4098809490a2905292a1a9419580)) = box17503_13_gram1005_run32 := by decide +kernel

private theorem box17503_13_gram1005_run : box17503_13_gram1003_right.bind (run row17503Orientation.signs 39 0x4098809490a2905292a1a9419580a285918491a292a1408184a082a021a0a980a2859084906292a1408184a082a021a0a980a285918490844081904184a082a060524081a25151a850a884a1a081) = box17503_13_gram1005_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x4098809490a2905292a1a9419580a285918491a292a1408184a082a021a0a980a2859084906292a1408184a082a021a0a980a285918490844081904184a082a060524081a25151a850a884a1a081 box17503_13_gram1005_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x4098809490a2905292a1a9419580a285918491a292a1408184a082a021a0a980a2859084906292a1408184a082a021a0a980a285918490844081904184a0 box17503_13_gram1005_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x4098809490a2905292a1a9419580a285918491a292a1408184a082a021a0a980a2859084906292a1408184a082a0 box17503_13_gram1005_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x4098809490a2905292a1a9419580a285918491a292a1408184a082a021a0 box17503_13_gram1005_run24_eq (box17503_13_gram1005_run32_eq))))

def box17503_13_gram1005 : Tree 11 := .close 39 0x4098809490a2905292a1a9419580a285918491a292a1408184a082a021a0a980a2859084906292a1408184a082a021a0a980a285918490844081904184a082a060524081a25151a850a884a1a081
private theorem box17503_13_gram1005_checked : box17503_13_gram1005.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1003_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1005_run (by decide +kernel)

def box17503_13_gram1003 : Tree 11 := .split 1 0xa041 8 10 (-113591201807177) box17503_13_gram1004 box17503_13_gram1005
private theorem box17503_13_gram1003_checked : box17503_13_gram1003.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1002_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1003_run box17503_13_gram1003_left_eq box17503_13_gram1003_right_eq box17503_13_gram1004_checked box17503_13_gram1005_checked

private def box17503_13_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1002_right.bind (run row17503Orientation.signs 5 0xa0419041a98191a451a4))).map Grid.toRows)
private def box17503_13_gram1006_run0 : Option (Grid 11) := box17503_13_gram1006_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1006_run0_eq : (box17503_13_gram1002_right.bind (run row17503Orientation.signs 5 0xa0419041a98191a451a4)) = box17503_13_gram1006_run0 := by decide +kernel

private theorem box17503_13_gram1006_run : box17503_13_gram1002_right.bind (run row17503Orientation.signs 5 0xa0419041a98191a451a4) = box17503_13_gram1006_run0 :=
  box17503_13_gram1006_run0_eq

private def box17503_13_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1006_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram1006_left : Option (Grid 11) := box17503_13_gram1006_leftRows.map Grid.ofRows
private theorem box17503_13_gram1006_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1006_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram1006_left := by decide +kernel

private def box17503_13_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1006_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram1006_right : Option (Grid 11) := box17503_13_gram1006_rightRows.map Grid.ofRows
private theorem box17503_13_gram1006_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1006_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram1006_right := by decide +kernel

private def box17503_13_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1006_left.bind (run row17503Orientation.signs 6 0x91a882a5a28590a1a981a081))).map Grid.toRows)
private def box17503_13_gram1007_run0 : Option (Grid 11) := box17503_13_gram1007_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1007_run0_eq : (box17503_13_gram1006_left.bind (run row17503Orientation.signs 6 0x91a882a5a28590a1a981a081)) = box17503_13_gram1007_run0 := by decide +kernel

private theorem box17503_13_gram1007_run : box17503_13_gram1006_left.bind (run row17503Orientation.signs 6 0x91a882a5a28590a1a981a081) = box17503_13_gram1007_run0 :=
  box17503_13_gram1007_run0_eq

private def box17503_13_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1007_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram1007_left : Option (Grid 11) := box17503_13_gram1007_leftRows.map Grid.ofRows
private theorem box17503_13_gram1007_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1007_run0 0 0 1 8 (116080718971593) false = box17503_13_gram1007_left := by decide +kernel

private def box17503_13_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1007_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram1007_right : Option (Grid 11) := box17503_13_gram1007_rightRows.map Grid.ofRows
private theorem box17503_13_gram1007_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1007_run0 0 0 1 8 (116080718971593) true = box17503_13_gram1007_right := by decide +kernel

private def box17503_13_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1007_left.bind (run row17503Orientation.signs 8 0xa092905292a12180a940a920a285905292a182a021a0a285408182a0a980958050a884a1a08190818031))).map Grid.toRows)
private def box17503_13_gram1008_run0 : Option (Grid 11) := box17503_13_gram1008_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1008_run0_eq : (box17503_13_gram1007_left.bind (run row17503Orientation.signs 8 0xa092905292a12180a940a920a285905292a182a021a0a285408182a0a980958050a884a1a08190818031)) = box17503_13_gram1008_run0 := by decide +kernel

private def box17503_13_gram1008_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1008_run0.bind (run row17503Orientation.signs 8 0xa092905292a12180a940a920a285905292a182a021a0a2854081))).map Grid.toRows)
private def box17503_13_gram1008_run8 : Option (Grid 11) := box17503_13_gram1008_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1008_run8_eq : (box17503_13_gram1008_run0.bind (run row17503Orientation.signs 8 0xa092905292a12180a940a920a285905292a182a021a0a2854081)) = box17503_13_gram1008_run8 := by decide +kernel

private def box17503_13_gram1008_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1008_run8.bind (run row17503Orientation.signs 5 0xa092905292a12180a940))).map Grid.toRows)
private def box17503_13_gram1008_run16 : Option (Grid 11) := box17503_13_gram1008_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1008_run16_eq : (box17503_13_gram1008_run8.bind (run row17503Orientation.signs 5 0xa092905292a12180a940)) = box17503_13_gram1008_run16 := by decide +kernel

private theorem box17503_13_gram1008_run : box17503_13_gram1007_left.bind (run row17503Orientation.signs 21 0xa092905292a12180a940a920a285905292a182a021a0a285408182a0a980958050a884a1a08190818031) = box17503_13_gram1008_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa092905292a12180a940a920a285905292a182a021a0a285408182a0a980958050a884a1a08190818031 box17503_13_gram1008_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa092905292a12180a940a920a285905292a182a021a0a2854081 box17503_13_gram1008_run8_eq (box17503_13_gram1008_run16_eq))

def box17503_13_gram1008 : Tree 11 := .close 21 0xa092905292a12180a940a920a285905292a182a021a0a285408182a0a980958050a884a1a08190818031
private theorem box17503_13_gram1008_checked : box17503_13_gram1008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1007_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1008_run (by decide +kernel)

private def box17503_13_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1007_right.bind (run row17503Orientation.signs 8 0xa940a920409890a2a092905292a121a0a28582a0a285954354a19381438182a0a98053a851a850a884a1a08190818031))).map Grid.toRows)
private def box17503_13_gram1009_run0 : Option (Grid 11) := box17503_13_gram1009_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1009_run0_eq : (box17503_13_gram1007_right.bind (run row17503Orientation.signs 8 0xa940a920409890a2a092905292a121a0a28582a0a285954354a19381438182a0a98053a851a850a884a1a08190818031)) = box17503_13_gram1009_run0 := by decide +kernel

private def box17503_13_gram1009_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1009_run0.bind (run row17503Orientation.signs 8 0xa940a920409890a2a092905292a121a0a28582a0a285954354a19381438182a0))).map Grid.toRows)
private def box17503_13_gram1009_run8 : Option (Grid 11) := box17503_13_gram1009_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1009_run8_eq : (box17503_13_gram1009_run0.bind (run row17503Orientation.signs 8 0xa940a920409890a2a092905292a121a0a28582a0a285954354a19381438182a0)) = box17503_13_gram1009_run8 := by decide +kernel

private def box17503_13_gram1009_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1009_run8.bind (run row17503Orientation.signs 8 0xa940a920409890a2a092905292a121a0))).map Grid.toRows)
private def box17503_13_gram1009_run16 : Option (Grid 11) := box17503_13_gram1009_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1009_run16_eq : (box17503_13_gram1009_run8.bind (run row17503Orientation.signs 8 0xa940a920409890a2a092905292a121a0)) = box17503_13_gram1009_run16 := by decide +kernel

private theorem box17503_13_gram1009_run : box17503_13_gram1007_right.bind (run row17503Orientation.signs 24 0xa940a920409890a2a092905292a121a0a28582a0a285954354a19381438182a0a98053a851a850a884a1a08190818031) = box17503_13_gram1009_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa940a920409890a2a092905292a121a0a28582a0a285954354a19381438182a0a98053a851a850a884a1a08190818031 box17503_13_gram1009_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa940a920409890a2a092905292a121a0a28582a0a285954354a19381438182a0 box17503_13_gram1009_run8_eq (box17503_13_gram1009_run16_eq))

def box17503_13_gram1009 : Tree 11 := .close 24 0xa940a920409890a2a092905292a121a0a28582a0a285954354a19381438182a0a98053a851a850a884a1a08190818031
private theorem box17503_13_gram1009_checked : box17503_13_gram1009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1007_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1009_run (by decide +kernel)

def box17503_13_gram1007 : Tree 11 := .split 6 0x91a882a5a28590a1a981a081 1 8 (116080718971593) box17503_13_gram1008 box17503_13_gram1009
private theorem box17503_13_gram1007_checked : box17503_13_gram1007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1006_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1007_run box17503_13_gram1007_left_eq box17503_13_gram1007_right_eq box17503_13_gram1008_checked box17503_13_gram1009_checked

private def box17503_13_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1006_right.bind (run row17503Orientation.signs 8 0xa98095809081903191a221a0a28582a0a28582a0a28582a09381a25191a851a850a884a1a081))).map Grid.toRows)
private def box17503_13_gram1010_run0 : Option (Grid 11) := box17503_13_gram1010_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1010_run0_eq : (box17503_13_gram1006_right.bind (run row17503Orientation.signs 8 0xa98095809081903191a221a0a28582a0a28582a0a28582a09381a25191a851a850a884a1a081)) = box17503_13_gram1010_run0 := by decide +kernel

private def box17503_13_gram1010_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1010_run0.bind (run row17503Orientation.signs 8 0xa98095809081903191a221a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram1010_run8 : Option (Grid 11) := box17503_13_gram1010_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1010_run8_eq : (box17503_13_gram1010_run0.bind (run row17503Orientation.signs 8 0xa98095809081903191a221a0a28582a0a28582a0a285)) = box17503_13_gram1010_run8 := by decide +kernel

private def box17503_13_gram1010_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1010_run8.bind (run row17503Orientation.signs 3 0xa98095809081))).map Grid.toRows)
private def box17503_13_gram1010_run16 : Option (Grid 11) := box17503_13_gram1010_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1010_run16_eq : (box17503_13_gram1010_run8.bind (run row17503Orientation.signs 3 0xa98095809081)) = box17503_13_gram1010_run16 := by decide +kernel

private theorem box17503_13_gram1010_run : box17503_13_gram1006_right.bind (run row17503Orientation.signs 19 0xa98095809081903191a221a0a28582a0a28582a0a28582a09381a25191a851a850a884a1a081) = box17503_13_gram1010_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa98095809081903191a221a0a28582a0a28582a0a28582a09381a25191a851a850a884a1a081 box17503_13_gram1010_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa98095809081903191a221a0a28582a0a28582a0a285 box17503_13_gram1010_run8_eq (box17503_13_gram1010_run16_eq))

private def box17503_13_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1010_run16 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram1010_left : Option (Grid 11) := box17503_13_gram1010_leftRows.map Grid.ofRows
private theorem box17503_13_gram1010_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1010_run16 0 0 1 8 (116080718971593) false = box17503_13_gram1010_left := by decide +kernel

private def box17503_13_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1010_run16 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram1010_right : Option (Grid 11) := box17503_13_gram1010_rightRows.map Grid.ofRows
private theorem box17503_13_gram1010_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1010_run16 0 0 1 8 (116080718971593) true = box17503_13_gram1010_right := by decide +kernel

private def box17503_13_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1010_left.bind (run row17503Orientation.signs 8 0xa092905292a1908121a09180a9409184905284a192a1a08140818031))).map Grid.toRows)
private def box17503_13_gram1011_run0 : Option (Grid 11) := box17503_13_gram1011_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1011_run0_eq : (box17503_13_gram1010_left.bind (run row17503Orientation.signs 8 0xa092905292a1908121a09180a9409184905284a192a1a08140818031)) = box17503_13_gram1011_run0 := by decide +kernel

private def box17503_13_gram1011_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1011_run0.bind (run row17503Orientation.signs 6 0xa092905292a1908121a09180))).map Grid.toRows)
private def box17503_13_gram1011_run8 : Option (Grid 11) := box17503_13_gram1011_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1011_run8_eq : (box17503_13_gram1011_run0.bind (run row17503Orientation.signs 6 0xa092905292a1908121a09180)) = box17503_13_gram1011_run8 := by decide +kernel

private theorem box17503_13_gram1011_run : box17503_13_gram1010_left.bind (run row17503Orientation.signs 14 0xa092905292a1908121a09180a9409184905284a192a1a08140818031) = box17503_13_gram1011_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa092905292a1908121a09180a9409184905284a192a1a08140818031 box17503_13_gram1011_run0_eq (box17503_13_gram1011_run8_eq)

def box17503_13_gram1011 : Tree 11 := .close 14 0xa092905292a1908121a09180a9409184905284a192a1a08140818031
private theorem box17503_13_gram1011_checked : box17503_13_gram1011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1010_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1011_run (by decide +kernel)

private def box17503_13_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1010_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a084a1a081))).map Grid.toRows)
private def box17503_13_gram1012_run0 : Option (Grid 11) := box17503_13_gram1012_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1012_run0_eq : (box17503_13_gram1010_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a084a1a081)) = box17503_13_gram1012_run0 := by decide +kernel

private theorem box17503_13_gram1012_run : box17503_13_gram1010_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a084a1a081) = box17503_13_gram1012_run0 :=
  box17503_13_gram1012_run0_eq

def box17503_13_gram1012 : Tree 11 := .close 8 0x809490a2905292a1408121a084a1a081
private theorem box17503_13_gram1012_checked : box17503_13_gram1012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1010_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1012_run (by decide +kernel)

def box17503_13_gram1010 : Tree 11 := .split 19 0xa98095809081903191a221a0a28582a0a28582a0a28582a09381a25191a851a850a884a1a081 1 8 (116080718971593) box17503_13_gram1011 box17503_13_gram1012
private theorem box17503_13_gram1010_checked : box17503_13_gram1010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1006_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1010_run box17503_13_gram1010_left_eq box17503_13_gram1010_right_eq box17503_13_gram1011_checked box17503_13_gram1012_checked

def box17503_13_gram1006 : Tree 11 := .split 5 0xa0419041a98191a451a4 8 10 (-113591201807177) box17503_13_gram1007 box17503_13_gram1010
private theorem box17503_13_gram1006_checked : box17503_13_gram1006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1002_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1006_run box17503_13_gram1006_left_eq box17503_13_gram1006_right_eq box17503_13_gram1007_checked box17503_13_gram1010_checked

def box17503_13_gram1002 : Tree 11 := .split 3 0x408184a18031 1 10 (138346814106349) box17503_13_gram1003 box17503_13_gram1006
private theorem box17503_13_gram1002_checked : box17503_13_gram1002.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1001_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1002_run box17503_13_gram1002_left_eq box17503_13_gram1002_right_eq box17503_13_gram1003_checked box17503_13_gram1006_checked

private def box17503_13_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1001_right.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_13_gram1013_run0 : Option (Grid 11) := box17503_13_gram1013_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1013_run0_eq : (box17503_13_gram1001_right.bind (run row17503Orientation.signs 1 0x9381)) = box17503_13_gram1013_run0 := by decide +kernel

private theorem box17503_13_gram1013_run : box17503_13_gram1001_right.bind (run row17503Orientation.signs 1 0x9381) = box17503_13_gram1013_run0 :=
  box17503_13_gram1013_run0_eq

private def box17503_13_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1013_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram1013_left : Option (Grid 11) := box17503_13_gram1013_leftRows.map Grid.ofRows
private theorem box17503_13_gram1013_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1013_run0 0 0 1 10 (138346814106349) false = box17503_13_gram1013_left := by decide +kernel

private def box17503_13_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1013_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram1013_right : Option (Grid 11) := box17503_13_gram1013_rightRows.map Grid.ofRows
private theorem box17503_13_gram1013_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1013_run0 0 0 1 10 (138346814106349) true = box17503_13_gram1013_right := by decide +kernel

private theorem box17503_13_gram1014_run : box17503_13_gram1013_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1013_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1013_left

private def box17503_13_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1013_left 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram1014_left : Option (Grid 11) := box17503_13_gram1014_leftRows.map Grid.ofRows
private theorem box17503_13_gram1014_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1013_left 0 0 8 10 (-113591201807177) false = box17503_13_gram1014_left := by decide +kernel

private def box17503_13_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1013_left 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram1014_right : Option (Grid 11) := box17503_13_gram1014_rightRows.map Grid.ofRows
private theorem box17503_13_gram1014_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1013_left 0 0 8 10 (-113591201807177) true = box17503_13_gram1014_right := by decide +kernel

private def box17503_13_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1014_left.bind (run row17503Orientation.signs 6 0x903175a891a882a5718387a1))).map Grid.toRows)
private def box17503_13_gram1015_run0 : Option (Grid 11) := box17503_13_gram1015_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1015_run0_eq : (box17503_13_gram1014_left.bind (run row17503Orientation.signs 6 0x903175a891a882a5718387a1)) = box17503_13_gram1015_run0 := by decide +kernel

private theorem box17503_13_gram1015_run : box17503_13_gram1014_left.bind (run row17503Orientation.signs 6 0x903175a891a882a5718387a1) = box17503_13_gram1015_run0 :=
  box17503_13_gram1015_run0_eq

private def box17503_13_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1015_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1015_left : Option (Grid 11) := box17503_13_gram1015_leftRows.map Grid.ofRows
private theorem box17503_13_gram1015_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1015_run0 0 0 1 8 (140125040652363) false = box17503_13_gram1015_left := by decide +kernel

private def box17503_13_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1015_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1015_right : Option (Grid 11) := box17503_13_gram1015_rightRows.map Grid.ofRows
private theorem box17503_13_gram1015_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1015_run0 0 0 1 8 (140125040652363) true = box17503_13_gram1015_right := by decide +kernel

private def box17503_13_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1015_left.bind (run row17503Orientation.signs 8 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a941648091806120729686929762905292a172a142a121a091807296a285905292a182a042a021a0a285605274a182a050a87453954375a154a14381a0814081a251a031a98053a851a884a1a381a08190818031))).map Grid.toRows)
private def box17503_13_gram1016_run0 : Option (Grid 11) := box17503_13_gram1016_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1016_run0_eq : (box17503_13_gram1015_left.bind (run row17503Orientation.signs 8 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a941648091806120729686929762905292a172a142a121a091807296a285905292a182a042a021a0a285605274a182a050a87453954375a154a14381a0814081a251a031a98053a851a884a1a381a08190818031)) = box17503_13_gram1016_run0 := by decide +kernel

private def box17503_13_gram1016_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1016_run0.bind (run row17503Orientation.signs 8 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a941648091806120729686929762905292a172a142a121a091807296a285905292a182a042a021a0a285605274a182a050a87453954375a154a14381a0814081a251a031))).map Grid.toRows)
private def box17503_13_gram1016_run8 : Option (Grid 11) := box17503_13_gram1016_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1016_run8_eq : (box17503_13_gram1016_run0.bind (run row17503Orientation.signs 8 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a941648091806120729686929762905292a172a142a121a091807296a285905292a182a042a021a0a285605274a182a050a87453954375a154a14381a0814081a251a031)) = box17503_13_gram1016_run8 := by decide +kernel

private def box17503_13_gram1016_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1016_run8.bind (run row17503Orientation.signs 8 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a941648091806120729686929762905292a172a142a121a091807296a285905292a182a042a021a0a285605274a182a050a87453))).map Grid.toRows)
private def box17503_13_gram1016_run16 : Option (Grid 11) := box17503_13_gram1016_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1016_run16_eq : (box17503_13_gram1016_run8.bind (run row17503Orientation.signs 8 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a941648091806120729686929762905292a172a142a121a091807296a285905292a182a042a021a0a285605274a182a050a87453)) = box17503_13_gram1016_run16 := by decide +kernel

private def box17503_13_gram1016_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1016_run16.bind (run row17503Orientation.signs 8 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a941648091806120729686929762905292a172a142a121a091807296a285905292a182a0))).map Grid.toRows)
private def box17503_13_gram1016_run24 : Option (Grid 11) := box17503_13_gram1016_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1016_run24_eq : (box17503_13_gram1016_run16.bind (run row17503Orientation.signs 8 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a941648091806120729686929762905292a172a142a121a091807296a285905292a182a0)) = box17503_13_gram1016_run24 := by decide +kernel

private def box17503_13_gram1016_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1016_run24.bind (run row17503Orientation.signs 8 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a941648091806120729686929762905292a172a1))).map Grid.toRows)
private def box17503_13_gram1016_run32 : Option (Grid 11) := box17503_13_gram1016_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1016_run32_eq : (box17503_13_gram1016_run24.bind (run row17503Orientation.signs 8 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a941648091806120729686929762905292a172a1)) = box17503_13_gram1016_run32 := by decide +kernel

private def box17503_13_gram1016_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1016_run32.bind (run row17503Orientation.signs 8 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a9416480))).map Grid.toRows)
private def box17503_13_gram1016_run40 : Option (Grid 11) := box17503_13_gram1016_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1016_run40_eq : (box17503_13_gram1016_run32.bind (run row17503Orientation.signs 8 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a9416480)) = box17503_13_gram1016_run40 := by decide +kernel

private def box17503_13_gram1016_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1016_run40.bind (run row17503Orientation.signs 8 0x90a2a04292a1a2717261a941a041a9809180))).map Grid.toRows)
private def box17503_13_gram1016_run48 : Option (Grid 11) := box17503_13_gram1016_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1016_run48_eq : (box17503_13_gram1016_run40.bind (run row17503Orientation.signs 8 0x90a2a04292a1a2717261a941a041a9809180)) = box17503_13_gram1016_run48 := by decide +kernel

private def box17503_13_gram1016_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1016_run48.bind (run row17503Orientation.signs 1 0x90a2))).map Grid.toRows)
private def box17503_13_gram1016_run56 : Option (Grid 11) := box17503_13_gram1016_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1016_run56_eq : (box17503_13_gram1016_run48.bind (run row17503Orientation.signs 1 0x90a2)) = box17503_13_gram1016_run56 := by decide +kernel

private theorem box17503_13_gram1016_run : box17503_13_gram1015_left.bind (run row17503Orientation.signs 57 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a941648091806120729686929762905292a172a142a121a091807296a285905292a182a042a021a0a285605274a182a050a87453954375a154a14381a0814081a251a031a98053a851a884a1a381a08190818031) = box17503_13_gram1016_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a941648091806120729686929762905292a172a142a121a091807296a285905292a182a042a021a0a285605274a182a050a87453954375a154a14381a0814081a251a031a98053a851a884a1a381a08190818031 box17503_13_gram1016_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a941648091806120729686929762905292a172a142a121a091807296a285905292a182a042a021a0a285605274a182a050a87453954375a154a14381a0814081a251a031 box17503_13_gram1016_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a941648091806120729686929762905292a172a142a121a091807296a285905292a182a042a021a0a285605274a182a050a87453 box17503_13_gram1016_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a941648091806120729686929762905292a172a142a121a091807296a285905292a182a0 box17503_13_gram1016_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a941648091806120729686929762905292a172a1 box17503_13_gram1016_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a9416480 box17503_13_gram1016_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x90a2a04292a1a2717261a941a041a9809180 box17503_13_gram1016_run48_eq (box17503_13_gram1016_run56_eq)))))))

def box17503_13_gram1016 : Tree 11 := .close 57 0x90a2a04292a1a2717261a941a041a98091802140409842762176619490a2a941648091806120729686929762905292a172a142a121a091807296a285905292a182a042a021a0a285605274a182a050a87453954375a154a14381a0814081a251a031a98053a851a884a1a381a08190818031
private theorem box17503_13_gram1016_checked : box17503_13_gram1016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1015_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1016_run (by decide +kernel)

private def box17503_13_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1015_right.bind (run row17503Orientation.signs 8 0x519895a8954354a15198954354a1748193814381a94153a891a851a8718387a184a1a3818031))).map Grid.toRows)
private def box17503_13_gram1017_run0 : Option (Grid 11) := box17503_13_gram1017_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1017_run0_eq : (box17503_13_gram1015_right.bind (run row17503Orientation.signs 8 0x519895a8954354a15198954354a1748193814381a94153a891a851a8718387a184a1a3818031)) = box17503_13_gram1017_run0 := by decide +kernel

private def box17503_13_gram1017_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1017_run0.bind (run row17503Orientation.signs 8 0x519895a8954354a15198954354a1748193814381a941))).map Grid.toRows)
private def box17503_13_gram1017_run8 : Option (Grid 11) := box17503_13_gram1017_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1017_run8_eq : (box17503_13_gram1017_run0.bind (run row17503Orientation.signs 8 0x519895a8954354a15198954354a1748193814381a941)) = box17503_13_gram1017_run8 := by decide +kernel

private def box17503_13_gram1017_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1017_run8.bind (run row17503Orientation.signs 3 0x519895a89543))).map Grid.toRows)
private def box17503_13_gram1017_run16 : Option (Grid 11) := box17503_13_gram1017_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1017_run16_eq : (box17503_13_gram1017_run8.bind (run row17503Orientation.signs 3 0x519895a89543)) = box17503_13_gram1017_run16 := by decide +kernel

private theorem box17503_13_gram1017_run : box17503_13_gram1015_right.bind (run row17503Orientation.signs 19 0x519895a8954354a15198954354a1748193814381a94153a891a851a8718387a184a1a3818031) = box17503_13_gram1017_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x519895a8954354a15198954354a1748193814381a94153a891a851a8718387a184a1a3818031 box17503_13_gram1017_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x519895a8954354a15198954354a1748193814381a941 box17503_13_gram1017_run8_eq (box17503_13_gram1017_run16_eq))

private def box17503_13_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1017_run16 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1017_left : Option (Grid 11) := box17503_13_gram1017_leftRows.map Grid.ofRows
private theorem box17503_13_gram1017_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1017_run16 0 0 1 10 (132157911031555) false = box17503_13_gram1017_left := by decide +kernel

private def box17503_13_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1017_run16 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1017_right : Option (Grid 11) := box17503_13_gram1017_rightRows.map Grid.ofRows
private theorem box17503_13_gram1017_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1017_run16 0 0 1 10 (132157911031555) true = box17503_13_gram1017_right := by decide +kernel

private def box17503_13_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1017_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1725121a0321021a9729642969276a285718387a175a192a14381a2517251425182a021a051a864a787a597a175a184a174a1a081a251a941a031))).map Grid.toRows)
private def box17503_13_gram1018_run0 : Option (Grid 11) := box17503_13_gram1018_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1018_run0_eq : (box17503_13_gram1017_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1725121a0321021a9729642969276a285718387a175a192a14381a2517251425182a021a051a864a787a597a175a184a174a1a081a251a941a031)) = box17503_13_gram1018_run0 := by decide +kernel

private def box17503_13_gram1018_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1018_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1725121a0321021a9729642969276a285718387a175a192a14381a2517251425182a021a051a864a787a5))).map Grid.toRows)
private def box17503_13_gram1018_run8 : Option (Grid 11) := box17503_13_gram1018_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1018_run8_eq : (box17503_13_gram1018_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1725121a0321021a9729642969276a285718387a175a192a14381a2517251425182a021a051a864a787a5)) = box17503_13_gram1018_run8 := by decide +kernel

private def box17503_13_gram1018_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1018_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1725121a0321021a9729642969276a285718387a175a192a14381))).map Grid.toRows)
private def box17503_13_gram1018_run16 : Option (Grid 11) := box17503_13_gram1018_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1018_run16_eq : (box17503_13_gram1018_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1725121a0321021a9729642969276a285718387a175a192a14381)) = box17503_13_gram1018_run16 := by decide +kernel

private def box17503_13_gram1018_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1018_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1725121a0321021a97296))).map Grid.toRows)
private def box17503_13_gram1018_run24 : Option (Grid 11) := box17503_13_gram1018_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1018_run24_eq : (box17503_13_gram1018_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976297a192a142a1725121a0321021a97296)) = box17503_13_gram1018_run24 := by decide +kernel

private def box17503_13_gram1018_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1018_run24.bind (run row17503Orientation.signs 7 0x21a7219772969276a28582439762))).map Grid.toRows)
private def box17503_13_gram1018_run32 : Option (Grid 11) := box17503_13_gram1018_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1018_run32_eq : (box17503_13_gram1018_run24.bind (run row17503Orientation.signs 7 0x21a7219772969276a28582439762)) = box17503_13_gram1018_run32 := by decide +kernel

private theorem box17503_13_gram1018_run : box17503_13_gram1017_left.bind (run row17503Orientation.signs 39 0x21a7219772969276a2858243976297a192a142a1725121a0321021a9729642969276a285718387a175a192a14381a2517251425182a021a051a864a787a597a175a184a174a1a081a251a941a031) = box17503_13_gram1018_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x21a7219772969276a2858243976297a192a142a1725121a0321021a9729642969276a285718387a175a192a14381a2517251425182a021a051a864a787a597a175a184a174a1a081a251a941a031 box17503_13_gram1018_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x21a7219772969276a2858243976297a192a142a1725121a0321021a9729642969276a285718387a175a192a14381a2517251425182a021a051a864a787a5 box17503_13_gram1018_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276a2858243976297a192a142a1725121a0321021a9729642969276a285718387a175a192a14381 box17503_13_gram1018_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276a2858243976297a192a142a1725121a0321021a97296 box17503_13_gram1018_run24_eq (box17503_13_gram1018_run32_eq))))

def box17503_13_gram1018 : Tree 11 := .close 39 0x21a7219772969276a2858243976297a192a142a1725121a0321021a9729642969276a285718387a175a192a14381a2517251425182a021a051a864a787a597a175a184a174a1a081a251a941a031
private theorem box17503_13_gram1018_checked : box17503_13_gram1018.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1017_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1018_run (by decide +kernel)

private def box17503_13_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1017_right.bind (run row17503Orientation.signs 8 0x90525042953254a192a12130321032a921a94296927692a1a2517251425121a064a995a897a175a140a19381a0819081a251a941a031215091a851a850a8519891a47183504387a1a381a081a031))).map Grid.toRows)
private def box17503_13_gram1019_run0 : Option (Grid 11) := box17503_13_gram1019_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1019_run0_eq : (box17503_13_gram1017_right.bind (run row17503Orientation.signs 8 0x90525042953254a192a12130321032a921a94296927692a1a2517251425121a064a995a897a175a140a19381a0819081a251a941a031215091a851a850a8519891a47183504387a1a381a081a031)) = box17503_13_gram1019_run0 := by decide +kernel

private def box17503_13_gram1019_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1019_run0.bind (run row17503Orientation.signs 8 0x90525042953254a192a12130321032a921a94296927692a1a2517251425121a064a995a897a175a140a19381a0819081a251a941a031215091a851a850a8))).map Grid.toRows)
private def box17503_13_gram1019_run8 : Option (Grid 11) := box17503_13_gram1019_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1019_run8_eq : (box17503_13_gram1019_run0.bind (run row17503Orientation.signs 8 0x90525042953254a192a12130321032a921a94296927692a1a2517251425121a064a995a897a175a140a19381a0819081a251a941a031215091a851a850a8)) = box17503_13_gram1019_run8 := by decide +kernel

private def box17503_13_gram1019_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1019_run8.bind (run row17503Orientation.signs 8 0x90525042953254a192a12130321032a921a94296927692a1a2517251425121a064a995a897a175a140a19381a081))).map Grid.toRows)
private def box17503_13_gram1019_run16 : Option (Grid 11) := box17503_13_gram1019_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1019_run16_eq : (box17503_13_gram1019_run8.bind (run row17503Orientation.signs 8 0x90525042953254a192a12130321032a921a94296927692a1a2517251425121a064a995a897a175a140a19381a081)) = box17503_13_gram1019_run16 := by decide +kernel

private def box17503_13_gram1019_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1019_run16.bind (run row17503Orientation.signs 8 0x90525042953254a192a12130321032a921a94296927692a1a25172514251))).map Grid.toRows)
private def box17503_13_gram1019_run24 : Option (Grid 11) := box17503_13_gram1019_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1019_run24_eq : (box17503_13_gram1019_run16.bind (run row17503Orientation.signs 8 0x90525042953254a192a12130321032a921a94296927692a1a25172514251)) = box17503_13_gram1019_run24 := by decide +kernel

private def box17503_13_gram1019_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1019_run24.bind (run row17503Orientation.signs 7 0x90525042953254a192a121303210))).map Grid.toRows)
private def box17503_13_gram1019_run32 : Option (Grid 11) := box17503_13_gram1019_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1019_run32_eq : (box17503_13_gram1019_run24.bind (run row17503Orientation.signs 7 0x90525042953254a192a121303210)) = box17503_13_gram1019_run32 := by decide +kernel

private theorem box17503_13_gram1019_run : box17503_13_gram1017_right.bind (run row17503Orientation.signs 39 0x90525042953254a192a12130321032a921a94296927692a1a2517251425121a064a995a897a175a140a19381a0819081a251a941a031215091a851a850a8519891a47183504387a1a381a081a031) = box17503_13_gram1019_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x90525042953254a192a12130321032a921a94296927692a1a2517251425121a064a995a897a175a140a19381a0819081a251a941a031215091a851a850a8519891a47183504387a1a381a081a031 box17503_13_gram1019_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x90525042953254a192a12130321032a921a94296927692a1a2517251425121a064a995a897a175a140a19381a0819081a251a941a031215091a851a850a8 box17503_13_gram1019_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x90525042953254a192a12130321032a921a94296927692a1a2517251425121a064a995a897a175a140a19381a081 box17503_13_gram1019_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x90525042953254a192a12130321032a921a94296927692a1a25172514251 box17503_13_gram1019_run24_eq (box17503_13_gram1019_run32_eq))))

def box17503_13_gram1019 : Tree 11 := .close 39 0x90525042953254a192a12130321032a921a94296927692a1a2517251425121a064a995a897a175a140a19381a0819081a251a941a031215091a851a850a8519891a47183504387a1a381a081a031
private theorem box17503_13_gram1019_checked : box17503_13_gram1019.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1017_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1019_run (by decide +kernel)

def box17503_13_gram1017 : Tree 11 := .split 19 0x519895a8954354a15198954354a1748193814381a94153a891a851a8718387a184a1a3818031 1 10 (132157911031555) box17503_13_gram1018 box17503_13_gram1019
private theorem box17503_13_gram1017_checked : box17503_13_gram1017.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1015_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1017_run box17503_13_gram1017_left_eq box17503_13_gram1017_right_eq box17503_13_gram1018_checked box17503_13_gram1019_checked

def box17503_13_gram1015 : Tree 11 := .split 6 0x903175a891a882a5718387a1 1 8 (140125040652363) box17503_13_gram1016 box17503_13_gram1017
private theorem box17503_13_gram1015_checked : box17503_13_gram1015.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1014_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1015_run box17503_13_gram1015_left_eq box17503_13_gram1015_right_eq box17503_13_gram1016_checked box17503_13_gram1017_checked

private def box17503_13_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1014_right.bind (run row17503Orientation.signs 5 0xa251a031903191a851a8))).map Grid.toRows)
private def box17503_13_gram1020_run0 : Option (Grid 11) := box17503_13_gram1020_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1020_run0_eq : (box17503_13_gram1014_right.bind (run row17503Orientation.signs 5 0xa251a031903191a851a8)) = box17503_13_gram1020_run0 := by decide +kernel

private theorem box17503_13_gram1020_run : box17503_13_gram1014_right.bind (run row17503Orientation.signs 5 0xa251a031903191a851a8) = box17503_13_gram1020_run0 :=
  box17503_13_gram1020_run0_eq

private def box17503_13_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1020_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1020_left : Option (Grid 11) := box17503_13_gram1020_leftRows.map Grid.ofRows
private theorem box17503_13_gram1020_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1020_run0 0 0 1 8 (140125040652363) false = box17503_13_gram1020_left := by decide +kernel

private def box17503_13_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1020_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1020_right : Option (Grid 11) := box17503_13_gram1020_rightRows.map Grid.ofRows
private theorem box17503_13_gram1020_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1020_run0 0 0 1 8 (140125040652363) true = box17503_13_gram1020_right := by decide +kernel

private def box17503_13_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1020_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285954354a193814381408182a053a850a8918484a1a981a0818031))).map Grid.toRows)
private def box17503_13_gram1021_run0 : Option (Grid 11) := box17503_13_gram1021_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1021_run0_eq : (box17503_13_gram1020_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285954354a193814381408182a053a850a8918484a1a981a0818031)) = box17503_13_gram1021_run0 := by decide +kernel

private def box17503_13_gram1021_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1021_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285954354a1938143814081))).map Grid.toRows)
private def box17503_13_gram1021_run8 : Option (Grid 11) := box17503_13_gram1021_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1021_run8_eq : (box17503_13_gram1021_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285954354a1938143814081)) = box17503_13_gram1021_run8 := by decide +kernel

private def box17503_13_gram1021_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1021_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0))).map Grid.toRows)
private def box17503_13_gram1021_run16 : Option (Grid 11) := box17503_13_gram1021_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1021_run16_eq : (box17503_13_gram1021_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0)) = box17503_13_gram1021_run16 := by decide +kernel

private theorem box17503_13_gram1021_run : box17503_13_gram1020_left.bind (run row17503Orientation.signs 21 0x809490a2905292a121a0a28582a0a285954354a193814381408182a053a850a8918484a1a981a0818031) = box17503_13_gram1021_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a121a0a28582a0a285954354a193814381408182a053a850a8918484a1a981a0818031 box17503_13_gram1021_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a121a0a28582a0a285954354a1938143814081 box17503_13_gram1021_run8_eq (box17503_13_gram1021_run16_eq))

def box17503_13_gram1021 : Tree 11 := .close 21 0x809490a2905292a121a0a28582a0a285954354a193814381408182a053a850a8918484a1a981a0818031
private theorem box17503_13_gram1021_checked : box17503_13_gram1021.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1020_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1021_run (by decide +kernel)

private def box17503_13_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1020_right.bind (run row17503Orientation.signs 8 0x905292a19180a943905292a193819180a943905292a193819180a943905292a193819180905292a121a0a28582a0a285a943954354a1938143819081408182a053a891a850a884a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_13_gram1022_run0 : Option (Grid 11) := box17503_13_gram1022_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1022_run0_eq : (box17503_13_gram1020_right.bind (run row17503Orientation.signs 8 0x905292a19180a943905292a193819180a943905292a193819180a943905292a193819180905292a121a0a28582a0a285a943954354a1938143819081408182a053a891a850a884a190a1a981a381a0818031)) = box17503_13_gram1022_run0 := by decide +kernel

private def box17503_13_gram1022_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1022_run0.bind (run row17503Orientation.signs 8 0x905292a19180a943905292a193819180a943905292a193819180a943905292a193819180905292a121a0a28582a0a285a943954354a1938143819081408182a053a8))).map Grid.toRows)
private def box17503_13_gram1022_run8 : Option (Grid 11) := box17503_13_gram1022_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1022_run8_eq : (box17503_13_gram1022_run0.bind (run row17503Orientation.signs 8 0x905292a19180a943905292a193819180a943905292a193819180a943905292a193819180905292a121a0a28582a0a285a943954354a1938143819081408182a053a8)) = box17503_13_gram1022_run8 := by decide +kernel

private def box17503_13_gram1022_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1022_run8.bind (run row17503Orientation.signs 8 0x905292a19180a943905292a193819180a943905292a193819180a943905292a193819180905292a121a0a28582a0a285a943))).map Grid.toRows)
private def box17503_13_gram1022_run16 : Option (Grid 11) := box17503_13_gram1022_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1022_run16_eq : (box17503_13_gram1022_run8.bind (run row17503Orientation.signs 8 0x905292a19180a943905292a193819180a943905292a193819180a943905292a193819180905292a121a0a28582a0a285a943)) = box17503_13_gram1022_run16 := by decide +kernel

private def box17503_13_gram1022_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1022_run16.bind (run row17503Orientation.signs 8 0x905292a19180a943905292a193819180a943905292a193819180a943905292a19381))).map Grid.toRows)
private def box17503_13_gram1022_run24 : Option (Grid 11) := box17503_13_gram1022_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1022_run24_eq : (box17503_13_gram1022_run16.bind (run row17503Orientation.signs 8 0x905292a19180a943905292a193819180a943905292a193819180a943905292a19381)) = box17503_13_gram1022_run24 := by decide +kernel

private def box17503_13_gram1022_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1022_run24.bind (run row17503Orientation.signs 8 0x905292a19180a943905292a193819180a943))).map Grid.toRows)
private def box17503_13_gram1022_run32 : Option (Grid 11) := box17503_13_gram1022_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1022_run32_eq : (box17503_13_gram1022_run24.bind (run row17503Orientation.signs 8 0x905292a19180a943905292a193819180a943)) = box17503_13_gram1022_run32 := by decide +kernel

private def box17503_13_gram1022_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1022_run32.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_13_gram1022_run40 : Option (Grid 11) := box17503_13_gram1022_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1022_run40_eq : (box17503_13_gram1022_run32.bind (run row17503Orientation.signs 1 0x9052)) = box17503_13_gram1022_run40 := by decide +kernel

private theorem box17503_13_gram1022_run : box17503_13_gram1020_right.bind (run row17503Orientation.signs 41 0x905292a19180a943905292a193819180a943905292a193819180a943905292a193819180905292a121a0a28582a0a285a943954354a1938143819081408182a053a891a850a884a190a1a981a381a0818031) = box17503_13_gram1022_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x905292a19180a943905292a193819180a943905292a193819180a943905292a193819180905292a121a0a28582a0a285a943954354a1938143819081408182a053a891a850a884a190a1a981a381a0818031 box17503_13_gram1022_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x905292a19180a943905292a193819180a943905292a193819180a943905292a193819180905292a121a0a28582a0a285a943954354a1938143819081408182a053a8 box17503_13_gram1022_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x905292a19180a943905292a193819180a943905292a193819180a943905292a193819180905292a121a0a28582a0a285a943 box17503_13_gram1022_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a19180a943905292a193819180a943905292a193819180a943905292a19381 box17503_13_gram1022_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a19180a943905292a193819180a943 box17503_13_gram1022_run32_eq (box17503_13_gram1022_run40_eq)))))

private def box17503_13_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1022_run40 0 0 8 10 (-107402298732383) false).map Grid.toRows)
private def box17503_13_gram1022_left : Option (Grid 11) := box17503_13_gram1022_leftRows.map Grid.ofRows
private theorem box17503_13_gram1022_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1022_run40 0 0 8 10 (-107402298732383) false = box17503_13_gram1022_left := by decide +kernel

private def box17503_13_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1022_run40 0 0 8 10 (-107402298732383) true).map Grid.toRows)
private def box17503_13_gram1022_right : Option (Grid 11) := box17503_13_gram1022_rightRows.map Grid.ofRows
private theorem box17503_13_gram1022_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1022_run40 0 0 8 10 (-107402298732383) true = box17503_13_gram1022_right := by decide +kernel

private def box17503_13_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1022_left.bind (run row17503Orientation.signs 8 0x90a4a094a984a084908490a292a140a1a941a0418490a9809180409890a2905292a1a9419180a285905292a182a021a091a8a285a943a3819381a0819180))).map Grid.toRows)
private def box17503_13_gram1023_run0 : Option (Grid 11) := box17503_13_gram1023_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1023_run0_eq : (box17503_13_gram1022_left.bind (run row17503Orientation.signs 8 0x90a4a094a984a084908490a292a140a1a941a0418490a9809180409890a2905292a1a9419180a285905292a182a021a091a8a285a943a3819381a0819180)) = box17503_13_gram1023_run0 := by decide +kernel

private def box17503_13_gram1023_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1023_run0.bind (run row17503Orientation.signs 8 0x90a4a094a984a084908490a292a140a1a941a0418490a9809180409890a2905292a1a9419180a285905292a182a0))).map Grid.toRows)
private def box17503_13_gram1023_run8 : Option (Grid 11) := box17503_13_gram1023_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1023_run8_eq : (box17503_13_gram1023_run0.bind (run row17503Orientation.signs 8 0x90a4a094a984a084908490a292a140a1a941a0418490a9809180409890a2905292a1a9419180a285905292a182a0)) = box17503_13_gram1023_run8 := by decide +kernel

private def box17503_13_gram1023_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1023_run8.bind (run row17503Orientation.signs 8 0x90a4a094a984a084908490a292a140a1a941a0418490a9809180409890a2))).map Grid.toRows)
private def box17503_13_gram1023_run16 : Option (Grid 11) := box17503_13_gram1023_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1023_run16_eq : (box17503_13_gram1023_run8.bind (run row17503Orientation.signs 8 0x90a4a094a984a084908490a292a140a1a941a0418490a9809180409890a2)) = box17503_13_gram1023_run16 := by decide +kernel

private def box17503_13_gram1023_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1023_run16.bind (run row17503Orientation.signs 7 0x90a4a094a984a084908490a292a1))).map Grid.toRows)
private def box17503_13_gram1023_run24 : Option (Grid 11) := box17503_13_gram1023_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1023_run24_eq : (box17503_13_gram1023_run16.bind (run row17503Orientation.signs 7 0x90a4a094a984a084908490a292a1)) = box17503_13_gram1023_run24 := by decide +kernel

private theorem box17503_13_gram1023_run : box17503_13_gram1022_left.bind (run row17503Orientation.signs 31 0x90a4a094a984a084908490a292a140a1a941a0418490a9809180409890a2905292a1a9419180a285905292a182a021a091a8a285a943a3819381a0819180) = box17503_13_gram1023_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x90a4a094a984a084908490a292a140a1a941a0418490a9809180409890a2905292a1a9419180a285905292a182a021a091a8a285a943a3819381a0819180 box17503_13_gram1023_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x90a4a094a984a084908490a292a140a1a941a0418490a9809180409890a2905292a1a9419180a285905292a182a0 box17503_13_gram1023_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x90a4a094a984a084908490a292a140a1a941a0418490a9809180409890a2 box17503_13_gram1023_run16_eq (box17503_13_gram1023_run24_eq)))

def box17503_13_gram1023 : Tree 11 := .close 31 0x90a4a094a984a084908490a292a140a1a941a0418490a9809180409890a2905292a1a9419180a285905292a182a021a091a8a285a943a3819381a0819180
private theorem box17503_13_gram1023_checked : box17503_13_gram1023.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1022_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1023_run (by decide +kernel)

private def box17503_13_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1022_right.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285905292a1408182a021a0a28584a1a08182a0))).map Grid.toRows)
private def box17503_13_gram1024_run0 : Option (Grid 11) := box17503_13_gram1024_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1024_run0_eq : (box17503_13_gram1022_right.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285905292a1408182a021a0a28584a1a08182a0)) = box17503_13_gram1024_run0 := by decide +kernel

private def box17503_13_gram1024_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1024_run0.bind (run row17503Orientation.signs 6 0x809490a2a9419180a2859052))).map Grid.toRows)
private def box17503_13_gram1024_run8 : Option (Grid 11) := box17503_13_gram1024_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1024_run8_eq : (box17503_13_gram1024_run0.bind (run row17503Orientation.signs 6 0x809490a2a9419180a2859052)) = box17503_13_gram1024_run8 := by decide +kernel

private theorem box17503_13_gram1024_run : box17503_13_gram1022_right.bind (run row17503Orientation.signs 14 0x809490a2a9419180a285905292a1408182a021a0a28584a1a08182a0) = box17503_13_gram1024_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490a2a9419180a285905292a1408182a021a0a28584a1a08182a0 box17503_13_gram1024_run0_eq (box17503_13_gram1024_run8_eq)

def box17503_13_gram1024 : Tree 11 := .close 14 0x809490a2a9419180a285905292a1408182a021a0a28584a1a08182a0
private theorem box17503_13_gram1024_checked : box17503_13_gram1024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1022_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1024_run (by decide +kernel)

def box17503_13_gram1022 : Tree 11 := .split 41 0x905292a19180a943905292a193819180a943905292a193819180a943905292a193819180905292a121a0a28582a0a285a943954354a1938143819081408182a053a891a850a884a190a1a981a381a0818031 8 10 (-107402298732383) box17503_13_gram1023 box17503_13_gram1024
private theorem box17503_13_gram1022_checked : box17503_13_gram1022.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1020_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1022_run box17503_13_gram1022_left_eq box17503_13_gram1022_right_eq box17503_13_gram1023_checked box17503_13_gram1024_checked

def box17503_13_gram1020 : Tree 11 := .split 5 0xa251a031903191a851a8 1 8 (140125040652363) box17503_13_gram1021 box17503_13_gram1022
private theorem box17503_13_gram1020_checked : box17503_13_gram1020.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1014_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1020_run box17503_13_gram1020_left_eq box17503_13_gram1020_right_eq box17503_13_gram1021_checked box17503_13_gram1022_checked

def box17503_13_gram1014 : Tree 11 := .split 0 0x0 8 10 (-113591201807177) box17503_13_gram1015 box17503_13_gram1020
private theorem box17503_13_gram1014_checked : box17503_13_gram1014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1013_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1014_run box17503_13_gram1014_left_eq box17503_13_gram1014_right_eq box17503_13_gram1015_checked box17503_13_gram1020_checked

private def box17503_13_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1013_right.bind (run row17503Orientation.signs 8 0x4381a371903191a891a4718387a184a140a1a081a031))).map Grid.toRows)
private def box17503_13_gram1025_run0 : Option (Grid 11) := box17503_13_gram1025_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1025_run0_eq : (box17503_13_gram1013_right.bind (run row17503Orientation.signs 8 0x4381a371903191a891a4718387a184a140a1a081a031)) = box17503_13_gram1025_run0 := by decide +kernel

private def box17503_13_gram1025_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1025_run0.bind (run row17503Orientation.signs 3 0x4381a3719031))).map Grid.toRows)
private def box17503_13_gram1025_run8 : Option (Grid 11) := box17503_13_gram1025_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1025_run8_eq : (box17503_13_gram1025_run0.bind (run row17503Orientation.signs 3 0x4381a3719031)) = box17503_13_gram1025_run8 := by decide +kernel

private theorem box17503_13_gram1025_run : box17503_13_gram1013_right.bind (run row17503Orientation.signs 11 0x4381a371903191a891a4718387a184a140a1a081a031) = box17503_13_gram1025_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x4381a371903191a891a4718387a184a140a1a081a031 box17503_13_gram1025_run0_eq (box17503_13_gram1025_run8_eq)

private def box17503_13_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1025_run8 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram1025_left : Option (Grid 11) := box17503_13_gram1025_leftRows.map Grid.ofRows
private theorem box17503_13_gram1025_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1025_run8 0 0 8 10 (-113591201807177) false = box17503_13_gram1025_left := by decide +kernel

private def box17503_13_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1025_run8 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram1025_right : Option (Grid 11) := box17503_13_gram1025_rightRows.map Grid.ofRows
private theorem box17503_13_gram1025_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1025_run8 0 0 8 10 (-113591201807177) true = box17503_13_gram1025_right := by decide +kernel

private def box17503_13_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1025_left.bind (run row17503Orientation.signs 8 0x54a15198619464a995a895a39381a371a94153a891a8718387a1))).map Grid.toRows)
private def box17503_13_gram1026_run0 : Option (Grid 11) := box17503_13_gram1026_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1026_run0_eq : (box17503_13_gram1025_left.bind (run row17503Orientation.signs 8 0x54a15198619464a995a895a39381a371a94153a891a8718387a1)) = box17503_13_gram1026_run0 := by decide +kernel

private def box17503_13_gram1026_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1026_run0.bind (run row17503Orientation.signs 5 0x54a15198619464a995a8))).map Grid.toRows)
private def box17503_13_gram1026_run8 : Option (Grid 11) := box17503_13_gram1026_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1026_run8_eq : (box17503_13_gram1026_run0.bind (run row17503Orientation.signs 5 0x54a15198619464a995a8)) = box17503_13_gram1026_run8 := by decide +kernel

private theorem box17503_13_gram1026_run : box17503_13_gram1025_left.bind (run row17503Orientation.signs 13 0x54a15198619464a995a895a39381a371a94153a891a8718387a1) = box17503_13_gram1026_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x54a15198619464a995a895a39381a371a94153a891a8718387a1 box17503_13_gram1026_run0_eq (box17503_13_gram1026_run8_eq)

private def box17503_13_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1026_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1026_left : Option (Grid 11) := box17503_13_gram1026_leftRows.map Grid.ofRows
private theorem box17503_13_gram1026_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1026_run8 0 0 1 8 (140125040652363) false = box17503_13_gram1026_left := by decide +kernel

private def box17503_13_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1026_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1026_right : Option (Grid 11) := box17503_13_gram1026_rightRows.map Grid.ofRows
private theorem box17503_13_gram1026_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1026_run8 0 0 1 8 (140125040652363) true = box17503_13_gram1026_right := by decide +kernel

private def box17503_13_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1026_left.bind (run row17503Orientation.signs 7 0x8671605250a851985043a0818031))).map Grid.toRows)
private def box17503_13_gram1027_run0 : Option (Grid 11) := box17503_13_gram1027_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1027_run0_eq : (box17503_13_gram1026_left.bind (run row17503Orientation.signs 7 0x8671605250a851985043a0818031)) = box17503_13_gram1027_run0 := by decide +kernel

private theorem box17503_13_gram1027_run : box17503_13_gram1026_left.bind (run row17503Orientation.signs 7 0x8671605250a851985043a0818031) = box17503_13_gram1027_run0 :=
  box17503_13_gram1027_run0_eq

private def box17503_13_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1027_run0 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1027_left : Option (Grid 11) := box17503_13_gram1027_leftRows.map Grid.ofRows
private theorem box17503_13_gram1027_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1027_run0 0 0 1 10 (144535717181143) false = box17503_13_gram1027_left := by decide +kernel

private def box17503_13_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1027_run0 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1027_right : Option (Grid 11) := box17503_13_gram1027_rightRows.map Grid.ofRows
private theorem box17503_13_gram1027_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1027_run0 0 0 1 10 (144535717181143) true = box17503_13_gram1027_right := by decide +kernel

private def box17503_13_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1027_left.bind (run row17503Orientation.signs 8 0x321032a992762176a2856194725182a021a064806120a285605275a182a0215051a850a897a140a1a081a251a941))).map Grid.toRows)
private def box17503_13_gram1028_run0 : Option (Grid 11) := box17503_13_gram1028_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1028_run0_eq : (box17503_13_gram1027_left.bind (run row17503Orientation.signs 8 0x321032a992762176a2856194725182a021a064806120a285605275a182a0215051a850a897a140a1a081a251a941)) = box17503_13_gram1028_run0 := by decide +kernel

private def box17503_13_gram1028_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1028_run0.bind (run row17503Orientation.signs 8 0x321032a992762176a2856194725182a021a064806120a285605275a182a0))).map Grid.toRows)
private def box17503_13_gram1028_run8 : Option (Grid 11) := box17503_13_gram1028_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1028_run8_eq : (box17503_13_gram1028_run0.bind (run row17503Orientation.signs 8 0x321032a992762176a2856194725182a021a064806120a285605275a182a0)) = box17503_13_gram1028_run8 := by decide +kernel

private def box17503_13_gram1028_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1028_run8.bind (run row17503Orientation.signs 7 0x321032a992762176a28561947251))).map Grid.toRows)
private def box17503_13_gram1028_run16 : Option (Grid 11) := box17503_13_gram1028_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1028_run16_eq : (box17503_13_gram1028_run8.bind (run row17503Orientation.signs 7 0x321032a992762176a28561947251)) = box17503_13_gram1028_run16 := by decide +kernel

private theorem box17503_13_gram1028_run : box17503_13_gram1027_left.bind (run row17503Orientation.signs 23 0x321032a992762176a2856194725182a021a064806120a285605275a182a0215051a850a897a140a1a081a251a941) = box17503_13_gram1028_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a992762176a2856194725182a021a064806120a285605275a182a0215051a850a897a140a1a081a251a941 box17503_13_gram1028_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a992762176a2856194725182a021a064806120a285605275a182a0 box17503_13_gram1028_run8_eq (box17503_13_gram1028_run16_eq))

def box17503_13_gram1028 : Tree 11 := .close 23 0x321032a992762176a2856194725182a021a064806120a285605275a182a0215051a850a897a140a1a081a251a941
private theorem box17503_13_gram1028_checked : box17503_13_gram1028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1027_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1028_run (by decide +kernel)

private def box17503_13_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1027_right.bind (run row17503Orientation.signs 8 0x20969076609460849062605297a192a1908186716571a2516480612061946084605275a170316480215091a851a850a8519886a791a4718387a184a140a1a081a031))).map Grid.toRows)
private def box17503_13_gram1029_run0 : Option (Grid 11) := box17503_13_gram1029_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1029_run0_eq : (box17503_13_gram1027_right.bind (run row17503Orientation.signs 8 0x20969076609460849062605297a192a1908186716571a2516480612061946084605275a170316480215091a851a850a8519886a791a4718387a184a140a1a081a031)) = box17503_13_gram1029_run0 := by decide +kernel

private def box17503_13_gram1029_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1029_run0.bind (run row17503Orientation.signs 8 0x20969076609460849062605297a192a1908186716571a2516480612061946084605275a170316480215091a851a850a85198))).map Grid.toRows)
private def box17503_13_gram1029_run8 : Option (Grid 11) := box17503_13_gram1029_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1029_run8_eq : (box17503_13_gram1029_run0.bind (run row17503Orientation.signs 8 0x20969076609460849062605297a192a1908186716571a2516480612061946084605275a170316480215091a851a850a85198)) = box17503_13_gram1029_run8 := by decide +kernel

private def box17503_13_gram1029_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1029_run8.bind (run row17503Orientation.signs 8 0x20969076609460849062605297a192a1908186716571a25164806120619460846052))).map Grid.toRows)
private def box17503_13_gram1029_run16 : Option (Grid 11) := box17503_13_gram1029_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1029_run16_eq : (box17503_13_gram1029_run8.bind (run row17503Orientation.signs 8 0x20969076609460849062605297a192a1908186716571a25164806120619460846052)) = box17503_13_gram1029_run16 := by decide +kernel

private def box17503_13_gram1029_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1029_run16.bind (run row17503Orientation.signs 8 0x20969076609460849062605297a192a19081))).map Grid.toRows)
private def box17503_13_gram1029_run24 : Option (Grid 11) := box17503_13_gram1029_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1029_run24_eq : (box17503_13_gram1029_run16.bind (run row17503Orientation.signs 8 0x20969076609460849062605297a192a19081)) = box17503_13_gram1029_run24 := by decide +kernel

private def box17503_13_gram1029_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1029_run24.bind (run row17503Orientation.signs 1 0x2096))).map Grid.toRows)
private def box17503_13_gram1029_run32 : Option (Grid 11) := box17503_13_gram1029_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1029_run32_eq : (box17503_13_gram1029_run24.bind (run row17503Orientation.signs 1 0x2096)) = box17503_13_gram1029_run32 := by decide +kernel

private theorem box17503_13_gram1029_run : box17503_13_gram1027_right.bind (run row17503Orientation.signs 33 0x20969076609460849062605297a192a1908186716571a2516480612061946084605275a170316480215091a851a850a8519886a791a4718387a184a140a1a081a031) = box17503_13_gram1029_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x20969076609460849062605297a192a1908186716571a2516480612061946084605275a170316480215091a851a850a8519886a791a4718387a184a140a1a081a031 box17503_13_gram1029_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x20969076609460849062605297a192a1908186716571a2516480612061946084605275a170316480215091a851a850a85198 box17503_13_gram1029_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x20969076609460849062605297a192a1908186716571a25164806120619460846052 box17503_13_gram1029_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x20969076609460849062605297a192a19081 box17503_13_gram1029_run24_eq (box17503_13_gram1029_run32_eq))))

def box17503_13_gram1029 : Tree 11 := .close 33 0x20969076609460849062605297a192a1908186716571a2516480612061946084605275a170316480215091a851a850a8519886a791a4718387a184a140a1a081a031
private theorem box17503_13_gram1029_checked : box17503_13_gram1029.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1027_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1029_run (by decide +kernel)

def box17503_13_gram1027 : Tree 11 := .split 7 0x8671605250a851985043a0818031 1 10 (144535717181143) box17503_13_gram1028 box17503_13_gram1029
private theorem box17503_13_gram1027_checked : box17503_13_gram1027.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1026_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1027_run box17503_13_gram1027_left_eq box17503_13_gram1027_right_eq box17503_13_gram1028_checked box17503_13_gram1029_checked

private def box17503_13_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1026_right.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021506120509861949062605292a16571a25164802150519861946084867164a995a86194605275a1a941849064a991a861a850a85198a0987183504387a184a140a1a981a08190818031))).map Grid.toRows)
private def box17503_13_gram1030_run0 : Option (Grid 11) := box17503_13_gram1030_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1030_run0_eq : (box17503_13_gram1026_right.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021506120509861949062605292a16571a25164802150519861946084867164a995a86194605275a1a941849064a991a861a850a85198a0987183504387a184a140a1a981a08190818031)) = box17503_13_gram1030_run0 := by decide +kernel

private def box17503_13_gram1030_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1030_run0.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021506120509861949062605292a16571a25164802150519861946084867164a995a86194605275a1a941849064a991a861a850a85198a0987183))).map Grid.toRows)
private def box17503_13_gram1030_run8 : Option (Grid 11) := box17503_13_gram1030_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1030_run8_eq : (box17503_13_gram1030_run0.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021506120509861949062605292a16571a25164802150519861946084867164a995a86194605275a1a941849064a991a861a850a85198a0987183)) = box17503_13_gram1030_run8 := by decide +kernel

private def box17503_13_gram1030_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1030_run8.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021506120509861949062605292a16571a25164802150519861946084867164a995a86194605275a1a941))).map Grid.toRows)
private def box17503_13_gram1030_run16 : Option (Grid 11) := box17503_13_gram1030_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1030_run16_eq : (box17503_13_gram1030_run8.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021506120509861949062605292a16571a25164802150519861946084867164a995a86194605275a1a941)) = box17503_13_gram1030_run16 := by decide +kernel

private def box17503_13_gram1030_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1030_run16.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021506120509861949062605292a16571a2516480215051986194))).map Grid.toRows)
private def box17503_13_gram1030_run24 : Option (Grid 11) := box17503_13_gram1030_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1030_run24_eq : (box17503_13_gram1030_run16.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021506120509861949062605292a16571a2516480215051986194)) = box17503_13_gram1030_run24 := by decide +kernel

private def box17503_13_gram1030_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1030_run24.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021506120509861949062))).map Grid.toRows)
private def box17503_13_gram1030_run32 : Option (Grid 11) := box17503_13_gram1030_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1030_run32_eq : (box17503_13_gram1030_run24.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021506120509861949062)) = box17503_13_gram1030_run32 := by decide +kernel

private def box17503_13_gram1030_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1030_run32.bind (run row17503Orientation.signs 3 0x9062605292a1))).map Grid.toRows)
private def box17503_13_gram1030_run40 : Option (Grid 11) := box17503_13_gram1030_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1030_run40_eq : (box17503_13_gram1030_run32.bind (run row17503Orientation.signs 3 0x9062605292a1)) = box17503_13_gram1030_run40 := by decide +kernel

private theorem box17503_13_gram1030_run : box17503_13_gram1026_right.bind (run row17503Orientation.signs 43 0x9062605292a160816571869021506120509861949062605292a16571a25164802150519861946084867164a995a86194605275a1a941849064a991a861a850a85198a0987183504387a184a140a1a981a08190818031) = box17503_13_gram1030_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x9062605292a160816571869021506120509861949062605292a16571a25164802150519861946084867164a995a86194605275a1a941849064a991a861a850a85198a0987183504387a184a140a1a981a08190818031 box17503_13_gram1030_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x9062605292a160816571869021506120509861949062605292a16571a25164802150519861946084867164a995a86194605275a1a941849064a991a861a850a85198a0987183 box17503_13_gram1030_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x9062605292a160816571869021506120509861949062605292a16571a25164802150519861946084867164a995a86194605275a1a941 box17503_13_gram1030_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x9062605292a160816571869021506120509861949062605292a16571a2516480215051986194 box17503_13_gram1030_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x9062605292a160816571869021506120509861949062 box17503_13_gram1030_run32_eq (box17503_13_gram1030_run40_eq)))))

def box17503_13_gram1030 : Tree 11 := .close 43 0x9062605292a160816571869021506120509861949062605292a16571a25164802150519861946084867164a995a86194605275a1a941849064a991a861a850a85198a0987183504387a184a140a1a981a08190818031
private theorem box17503_13_gram1030_checked : box17503_13_gram1030.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1026_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1030_run (by decide +kernel)

def box17503_13_gram1026 : Tree 11 := .split 13 0x54a15198619464a995a895a39381a371a94153a891a8718387a1 1 8 (140125040652363) box17503_13_gram1027 box17503_13_gram1030
private theorem box17503_13_gram1026_checked : box17503_13_gram1026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1025_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1026_run box17503_13_gram1026_left_eq box17503_13_gram1026_right_eq box17503_13_gram1027_checked box17503_13_gram1030_checked

private def box17503_13_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1025_right.bind (run row17503Orientation.signs 4 0x504354a153a851a8))).map Grid.toRows)
private def box17503_13_gram1031_run0 : Option (Grid 11) := box17503_13_gram1031_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1031_run0_eq : (box17503_13_gram1025_right.bind (run row17503Orientation.signs 4 0x504354a153a851a8)) = box17503_13_gram1031_run0 := by decide +kernel

private theorem box17503_13_gram1031_run : box17503_13_gram1025_right.bind (run row17503Orientation.signs 4 0x504354a153a851a8) = box17503_13_gram1031_run0 :=
  box17503_13_gram1031_run0_eq

private def box17503_13_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1031_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1031_left : Option (Grid 11) := box17503_13_gram1031_leftRows.map Grid.ofRows
private theorem box17503_13_gram1031_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1031_run0 0 0 1 8 (140125040652363) false = box17503_13_gram1031_left := by decide +kernel

private def box17503_13_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1031_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1031_right : Option (Grid 11) := box17503_13_gram1031_rightRows.map Grid.ofRows
private theorem box17503_13_gram1031_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1031_run0 0 0 1 8 (140125040652363) true = box17503_13_gram1031_right := by decide +kernel

private def box17503_13_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1031_left.bind (run row17503Orientation.signs 8 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a0929052605292a1213064a932a950a8a692a0929381a94191806592905292a121a091803210a285905292a182a021a0a28582a0a943954343814081a251a980215051a850a884a1a3819381a08190818031))).map Grid.toRows)
private def box17503_13_gram1032_run0 : Option (Grid 11) := box17503_13_gram1032_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1032_run0_eq : (box17503_13_gram1031_left.bind (run row17503Orientation.signs 8 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a0929052605292a1213064a932a950a8a692a0929381a94191806592905292a121a091803210a285905292a182a021a0a28582a0a943954343814081a251a980215051a850a884a1a3819381a08190818031)) = box17503_13_gram1032_run0 := by decide +kernel

private def box17503_13_gram1032_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1032_run0.bind (run row17503Orientation.signs 8 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a0929052605292a1213064a932a950a8a692a0929381a94191806592905292a121a091803210a285905292a182a021a0a28582a0a943954343814081a251a9802150))).map Grid.toRows)
private def box17503_13_gram1032_run8 : Option (Grid 11) := box17503_13_gram1032_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1032_run8_eq : (box17503_13_gram1032_run0.bind (run row17503Orientation.signs 8 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a0929052605292a1213064a932a950a8a692a0929381a94191806592905292a121a091803210a285905292a182a021a0a28582a0a943954343814081a251a9802150)) = box17503_13_gram1032_run8 := by decide +kernel

private def box17503_13_gram1032_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1032_run8.bind (run row17503Orientation.signs 8 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a0929052605292a1213064a932a950a8a692a0929381a94191806592905292a121a091803210a285905292a182a021a0a285))).map Grid.toRows)
private def box17503_13_gram1032_run16 : Option (Grid 11) := box17503_13_gram1032_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1032_run16_eq : (box17503_13_gram1032_run8.bind (run row17503Orientation.signs 8 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a0929052605292a1213064a932a950a8a692a0929381a94191806592905292a121a091803210a285905292a182a021a0a285)) = box17503_13_gram1032_run16 := by decide +kernel

private def box17503_13_gram1032_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1032_run16.bind (run row17503Orientation.signs 8 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a0929052605292a1213064a932a950a8a692a0929381a94191806592905292a121a0))).map Grid.toRows)
private def box17503_13_gram1032_run24 : Option (Grid 11) := box17503_13_gram1032_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1032_run24_eq : (box17503_13_gram1032_run16.bind (run row17503Orientation.signs 8 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a0929052605292a1213064a932a950a8a692a0929381a94191806592905292a121a0)) = box17503_13_gram1032_run24 := by decide +kernel

private def box17503_13_gram1032_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1032_run24.bind (run row17503Orientation.signs 8 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a0929052605292a1213064a932a950a8a692))).map Grid.toRows)
private def box17503_13_gram1032_run32 : Option (Grid 11) := box17503_13_gram1032_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1032_run32_eq : (box17503_13_gram1032_run24.bind (run row17503Orientation.signs 8 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a0929052605292a1213064a932a950a8a692)) = box17503_13_gram1032_run32 := by decide +kernel

private def box17503_13_gram1032_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1032_run32.bind (run row17503Orientation.signs 8 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a092))).map Grid.toRows)
private def box17503_13_gram1032_run40 : Option (Grid 11) := box17503_13_gram1032_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1032_run40_eq : (box17503_13_gram1032_run32.bind (run row17503Orientation.signs 8 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a092)) = box17503_13_gram1032_run40 := by decide +kernel

private def box17503_13_gram1032_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1032_run40.bind (run row17503Orientation.signs 8 0x9062605250a16081a0419041652121a08690a2909180))).map Grid.toRows)
private def box17503_13_gram1032_run48 : Option (Grid 11) := box17503_13_gram1032_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1032_run48_eq : (box17503_13_gram1032_run40.bind (run row17503Orientation.signs 8 0x9062605250a16081a0419041652121a08690a2909180)) = box17503_13_gram1032_run48 := by decide +kernel

private def box17503_13_gram1032_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1032_run48.bind (run row17503Orientation.signs 3 0x9062605250a1))).map Grid.toRows)
private def box17503_13_gram1032_run56 : Option (Grid 11) := box17503_13_gram1032_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1032_run56_eq : (box17503_13_gram1032_run48.bind (run row17503Orientation.signs 3 0x9062605250a1)) = box17503_13_gram1032_run56 := by decide +kernel

private theorem box17503_13_gram1032_run : box17503_13_gram1031_left.bind (run row17503Orientation.signs 59 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a0929052605292a1213064a932a950a8a692a0929381a94191806592905292a121a091803210a285905292a182a021a0a28582a0a943954343814081a251a980215051a850a884a1a3819381a08190818031) = box17503_13_gram1032_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a0929052605292a1213064a932a950a8a692a0929381a94191806592905292a121a091803210a285905292a182a021a0a28582a0a943954343814081a251a980215051a850a884a1a3819381a08190818031 box17503_13_gram1032_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a0929052605292a1213064a932a950a8a692a0929381a94191806592905292a121a091803210a285905292a182a021a0a28582a0a943954343814081a251a9802150 box17503_13_gram1032_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a0929052605292a1213064a932a950a8a692a0929381a94191806592905292a121a091803210a285905292a182a021a0a285 box17503_13_gram1032_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a0929052605292a1213064a932a950a8a692a0929381a94191806592905292a121a0 box17503_13_gram1032_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a0929052605292a1213064a932a950a8a692 box17503_13_gram1032_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a092 box17503_13_gram1032_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x9062605250a16081a0419041652121a08690a2909180 box17503_13_gram1032_run48_eq (box17503_13_gram1032_run56_eq)))))))

def box17503_13_gram1032 : Tree 11 := .close 59 0x9062605250a16081a0419041652121a08690a2909180a94061204098619490a286926592a0929052605292a1213064a932a950a8a692a0929381a94191806592905292a121a091803210a285905292a182a021a0a28582a0a943954343814081a251a980215051a850a884a1a3819381a08190818031
private theorem box17503_13_gram1032_checked : box17503_13_gram1032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1031_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1032_run (by decide +kernel)

private def box17503_13_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1031_right.bind (run row17503Orientation.signs 8 0x519895a89543605254a1938143817451a941849075a853a891a851a850a886a7718387a184a1a381a08190818031))).map Grid.toRows)
private def box17503_13_gram1033_run0 : Option (Grid 11) := box17503_13_gram1033_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1033_run0_eq : (box17503_13_gram1031_right.bind (run row17503Orientation.signs 8 0x519895a89543605254a1938143817451a941849075a853a891a851a850a886a7718387a184a1a381a08190818031)) = box17503_13_gram1033_run0 := by decide +kernel

private def box17503_13_gram1033_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1033_run0.bind (run row17503Orientation.signs 8 0x519895a89543605254a1938143817451a941849075a853a891a851a850a8))).map Grid.toRows)
private def box17503_13_gram1033_run8 : Option (Grid 11) := box17503_13_gram1033_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1033_run8_eq : (box17503_13_gram1033_run0.bind (run row17503Orientation.signs 8 0x519895a89543605254a1938143817451a941849075a853a891a851a850a8)) = box17503_13_gram1033_run8 := by decide +kernel

private def box17503_13_gram1033_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1033_run8.bind (run row17503Orientation.signs 7 0x519895a89543605254a193814381))).map Grid.toRows)
private def box17503_13_gram1033_run16 : Option (Grid 11) := box17503_13_gram1033_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1033_run16_eq : (box17503_13_gram1033_run8.bind (run row17503Orientation.signs 7 0x519895a89543605254a193814381)) = box17503_13_gram1033_run16 := by decide +kernel

private theorem box17503_13_gram1033_run : box17503_13_gram1031_right.bind (run row17503Orientation.signs 23 0x519895a89543605254a1938143817451a941849075a853a891a851a850a886a7718387a184a1a381a08190818031) = box17503_13_gram1033_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x519895a89543605254a1938143817451a941849075a853a891a851a850a886a7718387a184a1a381a08190818031 box17503_13_gram1033_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x519895a89543605254a1938143817451a941849075a853a891a851a850a8 box17503_13_gram1033_run8_eq (box17503_13_gram1033_run16_eq))

private def box17503_13_gram1033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1033_run16 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1033_left : Option (Grid 11) := box17503_13_gram1033_leftRows.map Grid.ofRows
private theorem box17503_13_gram1033_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1033_run16 0 0 1 10 (144535717181143) false = box17503_13_gram1033_left := by decide +kernel

private def box17503_13_gram1033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1033_run16 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1033_right : Option (Grid 11) := box17503_13_gram1033_rightRows.map Grid.ofRows
private theorem box17503_13_gram1033_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1033_run16 0 0 1 10 (144535717181143) true = box17503_13_gram1033_right := by decide +kernel

private def box17503_13_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1033_left.bind (run row17503Orientation.signs 8 0x905250429276427697a17251425121a0648095a87296a2857183605287a175a154a192a1a25182a021a051a850a864a787a597a175a184a174a140a1a081a251a941))).map Grid.toRows)
private def box17503_13_gram1034_run0 : Option (Grid 11) := box17503_13_gram1034_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1034_run0_eq : (box17503_13_gram1033_left.bind (run row17503Orientation.signs 8 0x905250429276427697a17251425121a0648095a87296a2857183605287a175a154a192a1a25182a021a051a850a864a787a597a175a184a174a140a1a081a251a941)) = box17503_13_gram1034_run0 := by decide +kernel

private def box17503_13_gram1034_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1034_run0.bind (run row17503Orientation.signs 8 0x905250429276427697a17251425121a0648095a87296a2857183605287a175a154a192a1a25182a021a051a850a864a787a5))).map Grid.toRows)
private def box17503_13_gram1034_run8 : Option (Grid 11) := box17503_13_gram1034_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1034_run8_eq : (box17503_13_gram1034_run0.bind (run row17503Orientation.signs 8 0x905250429276427697a17251425121a0648095a87296a2857183605287a175a154a192a1a25182a021a051a850a864a787a5)) = box17503_13_gram1034_run8 := by decide +kernel

private def box17503_13_gram1034_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1034_run8.bind (run row17503Orientation.signs 8 0x905250429276427697a17251425121a0648095a87296a2857183605287a175a154a1))).map Grid.toRows)
private def box17503_13_gram1034_run16 : Option (Grid 11) := box17503_13_gram1034_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1034_run16_eq : (box17503_13_gram1034_run8.bind (run row17503Orientation.signs 8 0x905250429276427697a17251425121a0648095a87296a2857183605287a175a154a1)) = box17503_13_gram1034_run16 := by decide +kernel

private def box17503_13_gram1034_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1034_run16.bind (run row17503Orientation.signs 8 0x905250429276427697a17251425121a06480))).map Grid.toRows)
private def box17503_13_gram1034_run24 : Option (Grid 11) := box17503_13_gram1034_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1034_run24_eq : (box17503_13_gram1034_run16.bind (run row17503Orientation.signs 8 0x905250429276427697a17251425121a06480)) = box17503_13_gram1034_run24 := by decide +kernel

private def box17503_13_gram1034_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1034_run24.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_13_gram1034_run32 : Option (Grid 11) := box17503_13_gram1034_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1034_run32_eq : (box17503_13_gram1034_run24.bind (run row17503Orientation.signs 1 0x9052)) = box17503_13_gram1034_run32 := by decide +kernel

private theorem box17503_13_gram1034_run : box17503_13_gram1033_left.bind (run row17503Orientation.signs 33 0x905250429276427697a17251425121a0648095a87296a2857183605287a175a154a192a1a25182a021a051a850a864a787a597a175a184a174a140a1a081a251a941) = box17503_13_gram1034_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x905250429276427697a17251425121a0648095a87296a2857183605287a175a154a192a1a25182a021a051a850a864a787a597a175a184a174a140a1a081a251a941 box17503_13_gram1034_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x905250429276427697a17251425121a0648095a87296a2857183605287a175a154a192a1a25182a021a051a850a864a787a5 box17503_13_gram1034_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x905250429276427697a17251425121a0648095a87296a2857183605287a175a154a1 box17503_13_gram1034_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x905250429276427697a17251425121a06480 box17503_13_gram1034_run24_eq (box17503_13_gram1034_run32_eq))))

def box17503_13_gram1034 : Tree 11 := .close 33 0x905250429276427697a17251425121a0648095a87296a2857183605287a175a154a192a1a25182a021a051a850a864a787a597a175a184a174a140a1a081a251a941
private theorem box17503_13_gram1034_checked : box17503_13_gram1034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1033_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1034_run (by decide +kernel)

private def box17503_13_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1033_right.bind (run row17503Orientation.signs 8 0x6052608165718690612090766194605297a1657164802150612051986194605275a170316480215091a850a8519886a791a4718387a140a1a081a941a031))).map Grid.toRows)
private def box17503_13_gram1035_run0 : Option (Grid 11) := box17503_13_gram1035_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1035_run0_eq : (box17503_13_gram1033_right.bind (run row17503Orientation.signs 8 0x6052608165718690612090766194605297a1657164802150612051986194605275a170316480215091a850a8519886a791a4718387a140a1a081a941a031)) = box17503_13_gram1035_run0 := by decide +kernel

private def box17503_13_gram1035_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1035_run0.bind (run row17503Orientation.signs 8 0x6052608165718690612090766194605297a1657164802150612051986194605275a170316480215091a850a85198))).map Grid.toRows)
private def box17503_13_gram1035_run8 : Option (Grid 11) := box17503_13_gram1035_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1035_run8_eq : (box17503_13_gram1035_run0.bind (run row17503Orientation.signs 8 0x6052608165718690612090766194605297a1657164802150612051986194605275a170316480215091a850a85198)) = box17503_13_gram1035_run8 := by decide +kernel

private def box17503_13_gram1035_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1035_run8.bind (run row17503Orientation.signs 8 0x6052608165718690612090766194605297a1657164802150612051986194))).map Grid.toRows)
private def box17503_13_gram1035_run16 : Option (Grid 11) := box17503_13_gram1035_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1035_run16_eq : (box17503_13_gram1035_run8.bind (run row17503Orientation.signs 8 0x6052608165718690612090766194605297a1657164802150612051986194)) = box17503_13_gram1035_run16 := by decide +kernel

private def box17503_13_gram1035_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1035_run16.bind (run row17503Orientation.signs 7 0x6052608165718690612090766194))).map Grid.toRows)
private def box17503_13_gram1035_run24 : Option (Grid 11) := box17503_13_gram1035_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1035_run24_eq : (box17503_13_gram1035_run16.bind (run row17503Orientation.signs 7 0x6052608165718690612090766194)) = box17503_13_gram1035_run24 := by decide +kernel

private theorem box17503_13_gram1035_run : box17503_13_gram1033_right.bind (run row17503Orientation.signs 31 0x6052608165718690612090766194605297a1657164802150612051986194605275a170316480215091a850a8519886a791a4718387a140a1a081a941a031) = box17503_13_gram1035_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x6052608165718690612090766194605297a1657164802150612051986194605275a170316480215091a850a8519886a791a4718387a140a1a081a941a031 box17503_13_gram1035_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x6052608165718690612090766194605297a1657164802150612051986194605275a170316480215091a850a85198 box17503_13_gram1035_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x6052608165718690612090766194605297a1657164802150612051986194 box17503_13_gram1035_run16_eq (box17503_13_gram1035_run24_eq)))

def box17503_13_gram1035 : Tree 11 := .close 31 0x6052608165718690612090766194605297a1657164802150612051986194605275a170316480215091a850a8519886a791a4718387a140a1a081a941a031
private theorem box17503_13_gram1035_checked : box17503_13_gram1035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1033_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1035_run (by decide +kernel)

def box17503_13_gram1033 : Tree 11 := .split 23 0x519895a89543605254a1938143817451a941849075a853a891a851a850a886a7718387a184a1a381a08190818031 1 10 (144535717181143) box17503_13_gram1034 box17503_13_gram1035
private theorem box17503_13_gram1033_checked : box17503_13_gram1033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1031_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1033_run box17503_13_gram1033_left_eq box17503_13_gram1033_right_eq box17503_13_gram1034_checked box17503_13_gram1035_checked

def box17503_13_gram1031 : Tree 11 := .split 4 0x504354a153a851a8 1 8 (140125040652363) box17503_13_gram1032 box17503_13_gram1033
private theorem box17503_13_gram1031_checked : box17503_13_gram1031.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1025_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1031_run box17503_13_gram1031_left_eq box17503_13_gram1031_right_eq box17503_13_gram1032_checked box17503_13_gram1033_checked

def box17503_13_gram1025 : Tree 11 := .split 11 0x4381a371903191a891a4718387a184a140a1a081a031 8 10 (-113591201807177) box17503_13_gram1026 box17503_13_gram1031
private theorem box17503_13_gram1025_checked : box17503_13_gram1025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1013_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1025_run box17503_13_gram1025_left_eq box17503_13_gram1025_right_eq box17503_13_gram1026_checked box17503_13_gram1031_checked

def box17503_13_gram1013 : Tree 11 := .split 1 0x9381 1 10 (138346814106349) box17503_13_gram1014 box17503_13_gram1025
private theorem box17503_13_gram1013_checked : box17503_13_gram1013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1001_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1013_run box17503_13_gram1013_left_eq box17503_13_gram1013_right_eq box17503_13_gram1014_checked box17503_13_gram1025_checked

def box17503_13_gram1001 : Tree 11 := .split 0 0x0 1 8 (128102879811978) box17503_13_gram1002 box17503_13_gram1013
theorem box17503_13_gram1001_checked : box17503_13_gram1001.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram971_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1001_run box17503_13_gram1001_left_eq box17503_13_gram1001_right_eq box17503_13_gram1002_checked box17503_13_gram1013_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
