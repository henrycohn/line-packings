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
private def box17503_13_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram912_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1))).map Grid.toRows)
private def box17503_13_gram913_run0 : Option (Grid 11) := box17503_13_gram913_run0Rows.map Grid.ofRows
private theorem box17503_13_gram913_run0_eq : (box17503_13_gram912_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1)) = box17503_13_gram913_run0 := by decide +kernel

private theorem box17503_13_gram913_run : box17503_13_gram912_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1) = box17503_13_gram913_run0 :=
  box17503_13_gram913_run0_eq

private def box17503_13_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram913_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram913_left : Option (Grid 11) := box17503_13_gram913_leftRows.map Grid.ofRows
private theorem box17503_13_gram913_left_eq : splitChild? row17503Orientation.signs box17503_13_gram913_run0 0 0 1 8 (128102879811978) false = box17503_13_gram913_left := by decide +kernel

private def box17503_13_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram913_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram913_right : Option (Grid 11) := box17503_13_gram913_rightRows.map Grid.ofRows
private theorem box17503_13_gram913_right_eq : splitChild? row17503Orientation.signs box17503_13_gram913_run0 0 0 1 8 (128102879811978) true = box17503_13_gram913_right := by decide +kernel

private def box17503_13_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram913_left.bind (run row17503Orientation.signs 3 0xa04140818031))).map Grid.toRows)
private def box17503_13_gram914_run0 : Option (Grid 11) := box17503_13_gram914_run0Rows.map Grid.ofRows
private theorem box17503_13_gram914_run0_eq : (box17503_13_gram913_left.bind (run row17503Orientation.signs 3 0xa04140818031)) = box17503_13_gram914_run0 := by decide +kernel

private theorem box17503_13_gram914_run : box17503_13_gram913_left.bind (run row17503Orientation.signs 3 0xa04140818031) = box17503_13_gram914_run0 :=
  box17503_13_gram914_run0_eq

private def box17503_13_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram914_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram914_left : Option (Grid 11) := box17503_13_gram914_leftRows.map Grid.ofRows
private theorem box17503_13_gram914_left_eq : splitChild? row17503Orientation.signs box17503_13_gram914_run0 0 0 1 10 (113591201807175) false = box17503_13_gram914_left := by decide +kernel

private def box17503_13_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram914_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram914_right : Option (Grid 11) := box17503_13_gram914_rightRows.map Grid.ofRows
private theorem box17503_13_gram914_right_eq : splitChild? row17503Orientation.signs box17503_13_gram914_run0 0 0 1 10 (113591201807175) true = box17503_13_gram914_right := by decide +kernel

private def box17503_13_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram914_left.bind (run row17503Orientation.signs 3 0x9041408184a1))).map Grid.toRows)
private def box17503_13_gram915_run0 : Option (Grid 11) := box17503_13_gram915_run0Rows.map Grid.ofRows
private theorem box17503_13_gram915_run0_eq : (box17503_13_gram914_left.bind (run row17503Orientation.signs 3 0x9041408184a1)) = box17503_13_gram915_run0 := by decide +kernel

private theorem box17503_13_gram915_run : box17503_13_gram914_left.bind (run row17503Orientation.signs 3 0x9041408184a1) = box17503_13_gram915_run0 :=
  box17503_13_gram915_run0_eq

private def box17503_13_gram915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram915_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram915_left : Option (Grid 11) := box17503_13_gram915_leftRows.map Grid.ofRows
private theorem box17503_13_gram915_left_eq : splitChild? row17503Orientation.signs box17503_13_gram915_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram915_left := by decide +kernel

private def box17503_13_gram915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram915_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram915_right : Option (Grid 11) := box17503_13_gram915_rightRows.map Grid.ofRows
private theorem box17503_13_gram915_right_eq : splitChild? row17503Orientation.signs box17503_13_gram915_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram915_right := by decide +kernel

private def box17503_13_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram915_left.bind (run row17503Orientation.signs 8 0xa25151a8918484a0a980512075a850a882a5a081))).map Grid.toRows)
private def box17503_13_gram916_run0 : Option (Grid 11) := box17503_13_gram916_run0Rows.map Grid.ofRows
private theorem box17503_13_gram916_run0_eq : (box17503_13_gram915_left.bind (run row17503Orientation.signs 8 0xa25151a8918484a0a980512075a850a882a5a081)) = box17503_13_gram916_run0 := by decide +kernel

private def box17503_13_gram916_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram916_run0.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_13_gram916_run8 : Option (Grid 11) := box17503_13_gram916_run8Rows.map Grid.ofRows
private theorem box17503_13_gram916_run8_eq : (box17503_13_gram916_run0.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_13_gram916_run8 := by decide +kernel

private theorem box17503_13_gram916_run : box17503_13_gram915_left.bind (run row17503Orientation.signs 10 0xa25151a8918484a0a980512075a850a882a5a081) = box17503_13_gram916_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa25151a8918484a0a980512075a850a882a5a081 box17503_13_gram916_run0_eq (box17503_13_gram916_run8_eq)

private def box17503_13_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram916_run8 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram916_left : Option (Grid 11) := box17503_13_gram916_leftRows.map Grid.ofRows
private theorem box17503_13_gram916_left_eq : splitChild? row17503Orientation.signs box17503_13_gram916_run8 0 0 1 8 (116080718971593) false = box17503_13_gram916_left := by decide +kernel

private def box17503_13_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram916_run8 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram916_right : Option (Grid 11) := box17503_13_gram916_rightRows.map Grid.ofRows
private theorem box17503_13_gram916_right_eq : splitChild? row17503Orientation.signs box17503_13_gram916_run8 0 0 1 8 (116080718971593) true = box17503_13_gram916_right := by decide +kernel

private def box17503_13_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram916_left.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a285918497a175a192a182a1a281a25184a0a980218051a89184908484a190a1a08140818031))).map Grid.toRows)
private def box17503_13_gram917_run0 : Option (Grid 11) := box17503_13_gram917_run0Rows.map Grid.ofRows
private theorem box17503_13_gram917_run0_eq : (box17503_13_gram916_left.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a285918497a175a192a182a1a281a25184a0a980218051a89184908484a190a1a08140818031)) = box17503_13_gram917_run0 := by decide +kernel

private def box17503_13_gram917_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram917_run0.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a285918497a175a192a182a1a281a25184a0a9802180))).map Grid.toRows)
private def box17503_13_gram917_run8 : Option (Grid 11) := box17503_13_gram917_run8Rows.map Grid.ofRows
private theorem box17503_13_gram917_run8_eq : (box17503_13_gram917_run0.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a285918497a175a192a182a1a281a25184a0a9802180)) = box17503_13_gram917_run8 := by decide +kernel

private def box17503_13_gram917_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram917_run8.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a285918497a1))).map Grid.toRows)
private def box17503_13_gram917_run16 : Option (Grid 11) := box17503_13_gram917_run16Rows.map Grid.ofRows
private theorem box17503_13_gram917_run16_eq : (box17503_13_gram917_run8.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a285918497a1)) = box17503_13_gram917_run16 := by decide +kernel

private theorem box17503_13_gram917_run : box17503_13_gram916_left.bind (run row17503Orientation.signs 24 0x219821a77296927672a5a285918497a175a192a182a1a281a25184a0a980218051a89184908484a190a1a08140818031) = box17503_13_gram917_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x219821a77296927672a5a285918497a175a192a182a1a281a25184a0a980218051a89184908484a190a1a08140818031 box17503_13_gram917_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x219821a77296927672a5a285918497a175a192a182a1a281a25184a0a9802180 box17503_13_gram917_run8_eq (box17503_13_gram917_run16_eq))

def box17503_13_gram917 : Tree 11 := .close 24 0x219821a77296927672a5a285918497a175a192a182a1a281a25184a0a980218051a89184908484a190a1a08140818031
private theorem box17503_13_gram917_checked : box17503_13_gram917.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram916_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram917_run (by decide +kernel)

private def box17503_13_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram916_right.bind (run row17503Orientation.signs 8 0xa271726121808240612084104098729642969276a285619491a290a2a08292a172a142a182a021a0a9806480a2859084a08260524081a25182a042a02180215090a850a884a190a1a0818031))).map Grid.toRows)
private def box17503_13_gram918_run0 : Option (Grid 11) := box17503_13_gram918_run0Rows.map Grid.ofRows
private theorem box17503_13_gram918_run0_eq : (box17503_13_gram916_right.bind (run row17503Orientation.signs 8 0xa271726121808240612084104098729642969276a285619491a290a2a08292a172a142a182a021a0a9806480a2859084a08260524081a25182a042a02180215090a850a884a190a1a0818031)) = box17503_13_gram918_run0 := by decide +kernel

private def box17503_13_gram918_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram918_run0.bind (run row17503Orientation.signs 8 0xa271726121808240612084104098729642969276a285619491a290a2a08292a172a142a182a021a0a9806480a2859084a08260524081a25182a042a0))).map Grid.toRows)
private def box17503_13_gram918_run8 : Option (Grid 11) := box17503_13_gram918_run8Rows.map Grid.ofRows
private theorem box17503_13_gram918_run8_eq : (box17503_13_gram918_run0.bind (run row17503Orientation.signs 8 0xa271726121808240612084104098729642969276a285619491a290a2a08292a172a142a182a021a0a9806480a2859084a08260524081a25182a042a0)) = box17503_13_gram918_run8 := by decide +kernel

private def box17503_13_gram918_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram918_run8.bind (run row17503Orientation.signs 8 0xa271726121808240612084104098729642969276a285619491a290a2a08292a172a142a182a021a0a9806480))).map Grid.toRows)
private def box17503_13_gram918_run16 : Option (Grid 11) := box17503_13_gram918_run16Rows.map Grid.ofRows
private theorem box17503_13_gram918_run16_eq : (box17503_13_gram918_run8.bind (run row17503Orientation.signs 8 0xa271726121808240612084104098729642969276a285619491a290a2a08292a172a142a182a021a0a9806480)) = box17503_13_gram918_run16 := by decide +kernel

private def box17503_13_gram918_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram918_run16.bind (run row17503Orientation.signs 8 0xa271726121808240612084104098729642969276a285619491a290a2))).map Grid.toRows)
private def box17503_13_gram918_run24 : Option (Grid 11) := box17503_13_gram918_run24Rows.map Grid.ofRows
private theorem box17503_13_gram918_run24_eq : (box17503_13_gram918_run16.bind (run row17503Orientation.signs 8 0xa271726121808240612084104098729642969276a285619491a290a2)) = box17503_13_gram918_run24 := by decide +kernel

private def box17503_13_gram918_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram918_run24.bind (run row17503Orientation.signs 6 0xa27172612180824061208410))).map Grid.toRows)
private def box17503_13_gram918_run32 : Option (Grid 11) := box17503_13_gram918_run32Rows.map Grid.ofRows
private theorem box17503_13_gram918_run32_eq : (box17503_13_gram918_run24.bind (run row17503Orientation.signs 6 0xa27172612180824061208410)) = box17503_13_gram918_run32 := by decide +kernel

private theorem box17503_13_gram918_run : box17503_13_gram916_right.bind (run row17503Orientation.signs 38 0xa271726121808240612084104098729642969276a285619491a290a2a08292a172a142a182a021a0a9806480a2859084a08260524081a25182a042a02180215090a850a884a190a1a0818031) = box17503_13_gram918_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa271726121808240612084104098729642969276a285619491a290a2a08292a172a142a182a021a0a9806480a2859084a08260524081a25182a042a02180215090a850a884a190a1a0818031 box17503_13_gram918_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa271726121808240612084104098729642969276a285619491a290a2a08292a172a142a182a021a0a9806480a2859084a08260524081a25182a042a0 box17503_13_gram918_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa271726121808240612084104098729642969276a285619491a290a2a08292a172a142a182a021a0a9806480 box17503_13_gram918_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa271726121808240612084104098729642969276a285619491a290a2 box17503_13_gram918_run24_eq (box17503_13_gram918_run32_eq))))

def box17503_13_gram918 : Tree 11 := .close 38 0xa271726121808240612084104098729642969276a285619491a290a2a08292a172a142a182a021a0a9806480a2859084a08260524081a25182a042a02180215090a850a884a190a1a0818031
private theorem box17503_13_gram918_checked : box17503_13_gram918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram916_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram918_run (by decide +kernel)

def box17503_13_gram916 : Tree 11 := .split 10 0xa25151a8918484a0a980512075a850a882a5a081 1 8 (116080718971593) box17503_13_gram917 box17503_13_gram918
private theorem box17503_13_gram916_checked : box17503_13_gram916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram915_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram916_run box17503_13_gram916_left_eq box17503_13_gram916_right_eq box17503_13_gram917_checked box17503_13_gram918_checked

private def box17503_13_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram915_right.bind (run row17503Orientation.signs 8 0x4098809490a29062605292a1408184a021a0a98050a8a285a082904182a0a285918484a082a04081a25151a884a1a081))).map Grid.toRows)
private def box17503_13_gram919_run0 : Option (Grid 11) := box17503_13_gram919_run0Rows.map Grid.ofRows
private theorem box17503_13_gram919_run0_eq : (box17503_13_gram915_right.bind (run row17503Orientation.signs 8 0x4098809490a29062605292a1408184a021a0a98050a8a285a082904182a0a285918484a082a04081a25151a884a1a081)) = box17503_13_gram919_run0 := by decide +kernel

private def box17503_13_gram919_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram919_run0.bind (run row17503Orientation.signs 8 0x4098809490a29062605292a1408184a021a0a98050a8a285a082904182a0a285))).map Grid.toRows)
private def box17503_13_gram919_run8 : Option (Grid 11) := box17503_13_gram919_run8Rows.map Grid.ofRows
private theorem box17503_13_gram919_run8_eq : (box17503_13_gram919_run0.bind (run row17503Orientation.signs 8 0x4098809490a29062605292a1408184a021a0a98050a8a285a082904182a0a285)) = box17503_13_gram919_run8 := by decide +kernel

private def box17503_13_gram919_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram919_run8.bind (run row17503Orientation.signs 8 0x4098809490a29062605292a1408184a0))).map Grid.toRows)
private def box17503_13_gram919_run16 : Option (Grid 11) := box17503_13_gram919_run16Rows.map Grid.ofRows
private theorem box17503_13_gram919_run16_eq : (box17503_13_gram919_run8.bind (run row17503Orientation.signs 8 0x4098809490a29062605292a1408184a0)) = box17503_13_gram919_run16 := by decide +kernel

private theorem box17503_13_gram919_run : box17503_13_gram915_right.bind (run row17503Orientation.signs 24 0x4098809490a29062605292a1408184a021a0a98050a8a285a082904182a0a285918484a082a04081a25151a884a1a081) = box17503_13_gram919_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x4098809490a29062605292a1408184a021a0a98050a8a285a082904182a0a285918484a082a04081a25151a884a1a081 box17503_13_gram919_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x4098809490a29062605292a1408184a021a0a98050a8a285a082904182a0a285 box17503_13_gram919_run8_eq (box17503_13_gram919_run16_eq))

def box17503_13_gram919 : Tree 11 := .close 24 0x4098809490a29062605292a1408184a021a0a98050a8a285a082904182a0a285918484a082a04081a25151a884a1a081
private theorem box17503_13_gram919_checked : box17503_13_gram919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram915_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram919_run (by decide +kernel)

def box17503_13_gram915 : Tree 11 := .split 3 0x9041408184a1 8 10 (-138346814106351) box17503_13_gram916 box17503_13_gram919
private theorem box17503_13_gram915_checked : box17503_13_gram915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram914_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram915_run box17503_13_gram915_left_eq box17503_13_gram915_right_eq box17503_13_gram916_checked box17503_13_gram919_checked

private def box17503_13_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram914_right.bind (run row17503Orientation.signs 3 0x904191a451a4))).map Grid.toRows)
private def box17503_13_gram920_run0 : Option (Grid 11) := box17503_13_gram920_run0Rows.map Grid.ofRows
private theorem box17503_13_gram920_run0_eq : (box17503_13_gram914_right.bind (run row17503Orientation.signs 3 0x904191a451a4)) = box17503_13_gram920_run0 := by decide +kernel

private theorem box17503_13_gram920_run : box17503_13_gram914_right.bind (run row17503Orientation.signs 3 0x904191a451a4) = box17503_13_gram920_run0 :=
  box17503_13_gram920_run0_eq

private def box17503_13_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram920_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram920_left : Option (Grid 11) := box17503_13_gram920_leftRows.map Grid.ofRows
private theorem box17503_13_gram920_left_eq : splitChild? row17503Orientation.signs box17503_13_gram920_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram920_left := by decide +kernel

private def box17503_13_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram920_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram920_right : Option (Grid 11) := box17503_13_gram920_rightRows.map Grid.ofRows
private theorem box17503_13_gram920_right_eq : splitChild? row17503Orientation.signs box17503_13_gram920_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram920_right := by decide +kernel

private def box17503_13_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram920_left.bind (run row17503Orientation.signs 8 0x518390a153a891a882a5a285a381a081a980))).map Grid.toRows)
private def box17503_13_gram921_run0 : Option (Grid 11) := box17503_13_gram921_run0Rows.map Grid.ofRows
private theorem box17503_13_gram921_run0_eq : (box17503_13_gram920_left.bind (run row17503Orientation.signs 8 0x518390a153a891a882a5a285a381a081a980)) = box17503_13_gram921_run0 := by decide +kernel

private def box17503_13_gram921_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram921_run0.bind (run row17503Orientation.signs 1 0x5183))).map Grid.toRows)
private def box17503_13_gram921_run8 : Option (Grid 11) := box17503_13_gram921_run8Rows.map Grid.ofRows
private theorem box17503_13_gram921_run8_eq : (box17503_13_gram921_run0.bind (run row17503Orientation.signs 1 0x5183)) = box17503_13_gram921_run8 := by decide +kernel

private theorem box17503_13_gram921_run : box17503_13_gram920_left.bind (run row17503Orientation.signs 9 0x518390a153a891a882a5a285a381a081a980) = box17503_13_gram921_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x518390a153a891a882a5a285a381a081a980 box17503_13_gram921_run0_eq (box17503_13_gram921_run8_eq)

private def box17503_13_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram921_run8 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram921_left : Option (Grid 11) := box17503_13_gram921_leftRows.map Grid.ofRows
private theorem box17503_13_gram921_left_eq : splitChild? row17503Orientation.signs box17503_13_gram921_run8 0 0 1 8 (116080718971593) false = box17503_13_gram921_left := by decide +kernel

private def box17503_13_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram921_run8 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram921_right : Option (Grid 11) := box17503_13_gram921_rightRows.map Grid.ofRows
private theorem box17503_13_gram921_right_eq : splitChild? row17503Orientation.signs box17503_13_gram921_run8 0 0 1 8 (116080718971593) true = box17503_13_gram921_right := by decide +kernel

private def box17503_13_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram921_left.bind (run row17503Orientation.signs 8 0x4098809490a2a08292a1408184a082a0a9802180a28582a0a081908140818031))).map Grid.toRows)
private def box17503_13_gram922_run0 : Option (Grid 11) := box17503_13_gram922_run0Rows.map Grid.ofRows
private theorem box17503_13_gram922_run0_eq : (box17503_13_gram921_left.bind (run row17503Orientation.signs 8 0x4098809490a2a08292a1408184a082a0a9802180a28582a0a081908140818031)) = box17503_13_gram922_run0 := by decide +kernel

private def box17503_13_gram922_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram922_run0.bind (run row17503Orientation.signs 8 0x4098809490a2a08292a1408184a082a0))).map Grid.toRows)
private def box17503_13_gram922_run8 : Option (Grid 11) := box17503_13_gram922_run8Rows.map Grid.ofRows
private theorem box17503_13_gram922_run8_eq : (box17503_13_gram922_run0.bind (run row17503Orientation.signs 8 0x4098809490a2a08292a1408184a082a0)) = box17503_13_gram922_run8 := by decide +kernel

private theorem box17503_13_gram922_run : box17503_13_gram921_left.bind (run row17503Orientation.signs 16 0x4098809490a2a08292a1408184a082a0a9802180a28582a0a081908140818031) = box17503_13_gram922_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x4098809490a2a08292a1408184a082a0a9802180a28582a0a081908140818031 box17503_13_gram922_run0_eq (box17503_13_gram922_run8_eq)

def box17503_13_gram922 : Tree 11 := .close 16 0x4098809490a2a08292a1408184a082a0a9802180a28582a0a081908140818031
private theorem box17503_13_gram922_checked : box17503_13_gram922.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram921_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram922_run (by decide +kernel)

private def box17503_13_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram921_right.bind (run row17503Orientation.signs 8 0x74a2746272a142a172616490648021804276a285619491a290a2869292a172a182a06480218061207296a2859052605274a192a174814081a25182a042a0a98095802180215091a851a850a884a1a08190818031))).map Grid.toRows)
private def box17503_13_gram923_run0 : Option (Grid 11) := box17503_13_gram923_run0Rows.map Grid.ofRows
private theorem box17503_13_gram923_run0_eq : (box17503_13_gram921_right.bind (run row17503Orientation.signs 8 0x74a2746272a142a172616490648021804276a285619491a290a2869292a172a182a06480218061207296a2859052605274a192a174814081a25182a042a0a98095802180215091a851a850a884a1a08190818031)) = box17503_13_gram923_run0 := by decide +kernel

private def box17503_13_gram923_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram923_run0.bind (run row17503Orientation.signs 8 0x74a2746272a142a172616490648021804276a285619491a290a2869292a172a182a06480218061207296a2859052605274a192a174814081a25182a042a0a98095802180))).map Grid.toRows)
private def box17503_13_gram923_run8 : Option (Grid 11) := box17503_13_gram923_run8Rows.map Grid.ofRows
private theorem box17503_13_gram923_run8_eq : (box17503_13_gram923_run0.bind (run row17503Orientation.signs 8 0x74a2746272a142a172616490648021804276a285619491a290a2869292a172a182a06480218061207296a2859052605274a192a174814081a25182a042a0a98095802180)) = box17503_13_gram923_run8 := by decide +kernel

private def box17503_13_gram923_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram923_run8.bind (run row17503Orientation.signs 8 0x74a2746272a142a172616490648021804276a285619491a290a2869292a172a182a06480218061207296a2859052605274a192a1))).map Grid.toRows)
private def box17503_13_gram923_run16 : Option (Grid 11) := box17503_13_gram923_run16Rows.map Grid.ofRows
private theorem box17503_13_gram923_run16_eq : (box17503_13_gram923_run8.bind (run row17503Orientation.signs 8 0x74a2746272a142a172616490648021804276a285619491a290a2869292a172a182a06480218061207296a2859052605274a192a1)) = box17503_13_gram923_run16 := by decide +kernel

private def box17503_13_gram923_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram923_run16.bind (run row17503Orientation.signs 8 0x74a2746272a142a172616490648021804276a285619491a290a2869292a172a182a06480))).map Grid.toRows)
private def box17503_13_gram923_run24 : Option (Grid 11) := box17503_13_gram923_run24Rows.map Grid.ofRows
private theorem box17503_13_gram923_run24_eq : (box17503_13_gram923_run16.bind (run row17503Orientation.signs 8 0x74a2746272a142a172616490648021804276a285619491a290a2869292a172a182a06480)) = box17503_13_gram923_run24 := by decide +kernel

private def box17503_13_gram923_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram923_run24.bind (run row17503Orientation.signs 8 0x74a2746272a142a172616490648021804276a285))).map Grid.toRows)
private def box17503_13_gram923_run32 : Option (Grid 11) := box17503_13_gram923_run32Rows.map Grid.ofRows
private theorem box17503_13_gram923_run32_eq : (box17503_13_gram923_run24.bind (run row17503Orientation.signs 8 0x74a2746272a142a172616490648021804276a285)) = box17503_13_gram923_run32 := by decide +kernel

private def box17503_13_gram923_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram923_run32.bind (run row17503Orientation.signs 2 0x74a27462))).map Grid.toRows)
private def box17503_13_gram923_run40 : Option (Grid 11) := box17503_13_gram923_run40Rows.map Grid.ofRows
private theorem box17503_13_gram923_run40_eq : (box17503_13_gram923_run32.bind (run row17503Orientation.signs 2 0x74a27462)) = box17503_13_gram923_run40 := by decide +kernel

private theorem box17503_13_gram923_run : box17503_13_gram921_right.bind (run row17503Orientation.signs 42 0x74a2746272a142a172616490648021804276a285619491a290a2869292a172a182a06480218061207296a2859052605274a192a174814081a25182a042a0a98095802180215091a851a850a884a1a08190818031) = box17503_13_gram923_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x74a2746272a142a172616490648021804276a285619491a290a2869292a172a182a06480218061207296a2859052605274a192a174814081a25182a042a0a98095802180215091a851a850a884a1a08190818031 box17503_13_gram923_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x74a2746272a142a172616490648021804276a285619491a290a2869292a172a182a06480218061207296a2859052605274a192a174814081a25182a042a0a98095802180 box17503_13_gram923_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x74a2746272a142a172616490648021804276a285619491a290a2869292a172a182a06480218061207296a2859052605274a192a1 box17503_13_gram923_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x74a2746272a142a172616490648021804276a285619491a290a2869292a172a182a06480 box17503_13_gram923_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x74a2746272a142a172616490648021804276a285 box17503_13_gram923_run32_eq (box17503_13_gram923_run40_eq)))))

def box17503_13_gram923 : Tree 11 := .close 42 0x74a2746272a142a172616490648021804276a285619491a290a2869292a172a182a06480218061207296a2859052605274a192a174814081a25182a042a0a98095802180215091a851a850a884a1a08190818031
private theorem box17503_13_gram923_checked : box17503_13_gram923.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram921_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram923_run (by decide +kernel)

def box17503_13_gram921 : Tree 11 := .split 9 0x518390a153a891a882a5a285a381a081a980 1 8 (116080718971593) box17503_13_gram922 box17503_13_gram923
private theorem box17503_13_gram921_checked : box17503_13_gram921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram920_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram921_run box17503_13_gram921_left_eq box17503_13_gram921_right_eq box17503_13_gram922_checked box17503_13_gram923_checked

private def box17503_13_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram920_right.bind (run row17503Orientation.signs 8 0xa98090414081a25191a851a884a1a081))).map Grid.toRows)
private def box17503_13_gram924_run0 : Option (Grid 11) := box17503_13_gram924_run0Rows.map Grid.ofRows
private theorem box17503_13_gram924_run0_eq : (box17503_13_gram920_right.bind (run row17503Orientation.signs 8 0xa98090414081a25191a851a884a1a081)) = box17503_13_gram924_run0 := by decide +kernel

private theorem box17503_13_gram924_run : box17503_13_gram920_right.bind (run row17503Orientation.signs 8 0xa98090414081a25191a851a884a1a081) = box17503_13_gram924_run0 :=
  box17503_13_gram924_run0_eq

private def box17503_13_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram924_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram924_left : Option (Grid 11) := box17503_13_gram924_leftRows.map Grid.ofRows
private theorem box17503_13_gram924_left_eq : splitChild? row17503Orientation.signs box17503_13_gram924_run0 0 0 1 8 (116080718971593) false = box17503_13_gram924_left := by decide +kernel

private def box17503_13_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram924_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram924_right : Option (Grid 11) := box17503_13_gram924_rightRows.map Grid.ofRows
private theorem box17503_13_gram924_right_eq : splitChild? row17503Orientation.signs box17503_13_gram924_run0 0 0 1 8 (116080718971593) true = box17503_13_gram924_right := by decide +kernel

private def box17503_13_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram924_left.bind (run row17503Orientation.signs 8 0x9052953292a19381a921958021808210321021a9a28591849084408184a082a0a9802180215053a851a850a8908484a190a1a381a08140818031))).map Grid.toRows)
private def box17503_13_gram925_run0 : Option (Grid 11) := box17503_13_gram925_run0Rows.map Grid.ofRows
private theorem box17503_13_gram925_run0_eq : (box17503_13_gram924_left.bind (run row17503Orientation.signs 8 0x9052953292a19381a921958021808210321021a9a28591849084408184a082a0a9802180215053a851a850a8908484a190a1a381a08140818031)) = box17503_13_gram925_run0 := by decide +kernel

private def box17503_13_gram925_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram925_run0.bind (run row17503Orientation.signs 8 0x9052953292a19381a921958021808210321021a9a28591849084408184a082a0a9802180215053a851a8))).map Grid.toRows)
private def box17503_13_gram925_run8 : Option (Grid 11) := box17503_13_gram925_run8Rows.map Grid.ofRows
private theorem box17503_13_gram925_run8_eq : (box17503_13_gram925_run0.bind (run row17503Orientation.signs 8 0x9052953292a19381a921958021808210321021a9a28591849084408184a082a0a9802180215053a851a8)) = box17503_13_gram925_run8 := by decide +kernel

private def box17503_13_gram925_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram925_run8.bind (run row17503Orientation.signs 8 0x9052953292a19381a921958021808210321021a9a28591849084))).map Grid.toRows)
private def box17503_13_gram925_run16 : Option (Grid 11) := box17503_13_gram925_run16Rows.map Grid.ofRows
private theorem box17503_13_gram925_run16_eq : (box17503_13_gram925_run8.bind (run row17503Orientation.signs 8 0x9052953292a19381a921958021808210321021a9a28591849084)) = box17503_13_gram925_run16 := by decide +kernel

private def box17503_13_gram925_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram925_run16.bind (run row17503Orientation.signs 5 0x9052953292a19381a921))).map Grid.toRows)
private def box17503_13_gram925_run24 : Option (Grid 11) := box17503_13_gram925_run24Rows.map Grid.ofRows
private theorem box17503_13_gram925_run24_eq : (box17503_13_gram925_run16.bind (run row17503Orientation.signs 5 0x9052953292a19381a921)) = box17503_13_gram925_run24 := by decide +kernel

private theorem box17503_13_gram925_run : box17503_13_gram924_left.bind (run row17503Orientation.signs 29 0x9052953292a19381a921958021808210321021a9a28591849084408184a082a0a9802180215053a851a850a8908484a190a1a381a08140818031) = box17503_13_gram925_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9052953292a19381a921958021808210321021a9a28591849084408184a082a0a9802180215053a851a850a8908484a190a1a381a08140818031 box17503_13_gram925_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9052953292a19381a921958021808210321021a9a28591849084408184a082a0a9802180215053a851a8 box17503_13_gram925_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9052953292a19381a921958021808210321021a9a28591849084 box17503_13_gram925_run16_eq (box17503_13_gram925_run24_eq)))

def box17503_13_gram925 : Tree 11 := .close 29 0x9052953292a19381a921958021808210321021a9a28591849084408184a082a0a9802180215053a851a850a8908484a190a1a381a08140818031
private theorem box17503_13_gram925_checked : box17503_13_gram925.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram924_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram925_run (by decide +kernel)

private def box17503_13_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram924_right.bind (run row17503Orientation.signs 8 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a28582a0a980958050a8908484a190a1a08140818031))).map Grid.toRows)
private def box17503_13_gram926_run0 : Option (Grid 11) := box17503_13_gram926_run0Rows.map Grid.ofRows
private theorem box17503_13_gram926_run0_eq : (box17503_13_gram924_right.bind (run row17503Orientation.signs 8 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a28582a0a980958050a8908484a190a1a08140818031)) = box17503_13_gram926_run0 := by decide +kernel

private def box17503_13_gram926_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram926_run0.bind (run row17503Orientation.signs 8 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a28582a0a980))).map Grid.toRows)
private def box17503_13_gram926_run8 : Option (Grid 11) := box17503_13_gram926_run8Rows.map Grid.ofRows
private theorem box17503_13_gram926_run8_eq : (box17503_13_gram926_run0.bind (run row17503Orientation.signs 8 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a28582a0a980)) = box17503_13_gram926_run8 := by decide +kernel

private def box17503_13_gram926_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram926_run8.bind (run row17503Orientation.signs 8 0x90a2a941a0419041a98091404098a28591a2))).map Grid.toRows)
private def box17503_13_gram926_run16 : Option (Grid 11) := box17503_13_gram926_run16Rows.map Grid.ofRows
private theorem box17503_13_gram926_run16_eq : (box17503_13_gram926_run8.bind (run row17503Orientation.signs 8 0x90a2a941a0419041a98091404098a28591a2)) = box17503_13_gram926_run16 := by decide +kernel

private def box17503_13_gram926_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram926_run16.bind (run row17503Orientation.signs 1 0x90a2))).map Grid.toRows)
private def box17503_13_gram926_run24 : Option (Grid 11) := box17503_13_gram926_run24Rows.map Grid.ofRows
private theorem box17503_13_gram926_run24_eq : (box17503_13_gram926_run16.bind (run row17503Orientation.signs 1 0x90a2)) = box17503_13_gram926_run24 := by decide +kernel

private theorem box17503_13_gram926_run : box17503_13_gram924_right.bind (run row17503Orientation.signs 25 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a28582a0a980958050a8908484a190a1a08140818031) = box17503_13_gram926_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a28582a0a980958050a8908484a190a1a08140818031 box17503_13_gram926_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a28582a0a980 box17503_13_gram926_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x90a2a941a0419041a98091404098a28591a2 box17503_13_gram926_run16_eq (box17503_13_gram926_run24_eq)))

def box17503_13_gram926 : Tree 11 := .close 25 0x90a2a941a0419041a98091404098a28591a290a2905292a182a021a0a28582a0a980958050a8908484a190a1a08140818031
private theorem box17503_13_gram926_checked : box17503_13_gram926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram924_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram926_run (by decide +kernel)

def box17503_13_gram924 : Tree 11 := .split 8 0xa98090414081a25191a851a884a1a081 1 8 (116080718971593) box17503_13_gram925 box17503_13_gram926
private theorem box17503_13_gram924_checked : box17503_13_gram924.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram920_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram924_run box17503_13_gram924_left_eq box17503_13_gram924_right_eq box17503_13_gram925_checked box17503_13_gram926_checked

def box17503_13_gram920 : Tree 11 := .split 3 0x904191a451a4 8 10 (-138346814106351) box17503_13_gram921 box17503_13_gram924
private theorem box17503_13_gram920_checked : box17503_13_gram920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram914_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram920_run box17503_13_gram920_left_eq box17503_13_gram920_right_eq box17503_13_gram921_checked box17503_13_gram924_checked

def box17503_13_gram914 : Tree 11 := .split 3 0xa04140818031 1 10 (113591201807175) box17503_13_gram915 box17503_13_gram920
private theorem box17503_13_gram914_checked : box17503_13_gram914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram913_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram914_run box17503_13_gram914_left_eq box17503_13_gram914_right_eq box17503_13_gram915_checked box17503_13_gram920_checked

private def box17503_13_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram913_right.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_13_gram927_run0 : Option (Grid 11) := box17503_13_gram927_run0Rows.map Grid.ofRows
private theorem box17503_13_gram927_run0_eq : (box17503_13_gram913_right.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_13_gram927_run0 := by decide +kernel

private theorem box17503_13_gram927_run : box17503_13_gram913_right.bind (run row17503Orientation.signs 2 0x93818031) = box17503_13_gram927_run0 :=
  box17503_13_gram927_run0_eq

private def box17503_13_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram927_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram927_left : Option (Grid 11) := box17503_13_gram927_leftRows.map Grid.ofRows
private theorem box17503_13_gram927_left_eq : splitChild? row17503Orientation.signs box17503_13_gram927_run0 0 0 1 10 (113591201807175) false = box17503_13_gram927_left := by decide +kernel

private def box17503_13_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram927_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram927_right : Option (Grid 11) := box17503_13_gram927_rightRows.map Grid.ofRows
private theorem box17503_13_gram927_right_eq : splitChild? row17503Orientation.signs box17503_13_gram927_run0 0 0 1 10 (113591201807175) true = box17503_13_gram927_right := by decide +kernel

private theorem box17503_13_gram928_run : box17503_13_gram927_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram927_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram927_left

private def box17503_13_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram927_left 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram928_left : Option (Grid 11) := box17503_13_gram928_leftRows.map Grid.ofRows
private theorem box17503_13_gram928_left_eq : splitChild? row17503Orientation.signs box17503_13_gram927_left 0 0 8 10 (-138346814106351) false = box17503_13_gram928_left := by decide +kernel

private def box17503_13_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram927_left 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram928_right : Option (Grid 11) := box17503_13_gram928_rightRows.map Grid.ofRows
private theorem box17503_13_gram928_right_eq : splitChild? row17503Orientation.signs box17503_13_gram927_left 0 0 8 10 (-138346814106351) true = box17503_13_gram928_right := by decide +kernel

private def box17503_13_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram928_left.bind (run row17503Orientation.signs 8 0x90a1a04140314381a941903191a882a5a285718387a184a1a081))).map Grid.toRows)
private def box17503_13_gram929_run0 : Option (Grid 11) := box17503_13_gram929_run0Rows.map Grid.ofRows
private theorem box17503_13_gram929_run0_eq : (box17503_13_gram928_left.bind (run row17503Orientation.signs 8 0x90a1a04140314381a941903191a882a5a285718387a184a1a081)) = box17503_13_gram929_run0 := by decide +kernel

private def box17503_13_gram929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram929_run0.bind (run row17503Orientation.signs 5 0x90a1a04140314381a941))).map Grid.toRows)
private def box17503_13_gram929_run8 : Option (Grid 11) := box17503_13_gram929_run8Rows.map Grid.ofRows
private theorem box17503_13_gram929_run8_eq : (box17503_13_gram929_run0.bind (run row17503Orientation.signs 5 0x90a1a04140314381a941)) = box17503_13_gram929_run8 := by decide +kernel

private theorem box17503_13_gram929_run : box17503_13_gram928_left.bind (run row17503Orientation.signs 13 0x90a1a04140314381a941903191a882a5a285718387a184a1a081) = box17503_13_gram929_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x90a1a04140314381a941903191a882a5a285718387a184a1a081 box17503_13_gram929_run0_eq (box17503_13_gram929_run8_eq)

private def box17503_13_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram929_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram929_left : Option (Grid 11) := box17503_13_gram929_leftRows.map Grid.ofRows
private theorem box17503_13_gram929_left_eq : splitChild? row17503Orientation.signs box17503_13_gram929_run8 0 0 1 8 (140125040652363) false = box17503_13_gram929_left := by decide +kernel

private def box17503_13_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram929_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram929_right : Option (Grid 11) := box17503_13_gram929_rightRows.map Grid.ofRows
private theorem box17503_13_gram929_right_eq : splitChild? row17503Orientation.signs box17503_13_gram929_run8 0 0 1 8 (140125040652363) true = box17503_13_gram929_right := by decide +kernel

private def box17503_13_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram929_left.bind (run row17503Orientation.signs 8 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690849091802180824063a772969276427690a2a692869292a172a1218032107296a285905292a142a182a064802180a285605282a042a021a0a980958050a874a17481a0814081a03184a1a38190818031))).map Grid.toRows)
private def box17503_13_gram930_run0 : Option (Grid 11) := box17503_13_gram930_run0Rows.map Grid.ofRows
private theorem box17503_13_gram930_run0_eq : (box17503_13_gram929_left.bind (run row17503Orientation.signs 8 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690849091802180824063a772969276427690a2a692869292a172a1218032107296a285905292a142a182a064802180a285605282a042a021a0a980958050a874a17481a0814081a03184a1a38190818031)) = box17503_13_gram930_run0 := by decide +kernel

private def box17503_13_gram930_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram930_run0.bind (run row17503Orientation.signs 8 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690849091802180824063a772969276427690a2a692869292a172a1218032107296a285905292a142a182a064802180a285605282a042a021a0a980958050a874a1))).map Grid.toRows)
private def box17503_13_gram930_run8 : Option (Grid 11) := box17503_13_gram930_run8Rows.map Grid.ofRows
private theorem box17503_13_gram930_run8_eq : (box17503_13_gram930_run0.bind (run row17503Orientation.signs 8 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690849091802180824063a772969276427690a2a692869292a172a1218032107296a285905292a142a182a064802180a285605282a042a021a0a980958050a874a1)) = box17503_13_gram930_run8 := by decide +kernel

private def box17503_13_gram930_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram930_run8.bind (run row17503Orientation.signs 8 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690849091802180824063a772969276427690a2a692869292a172a1218032107296a285905292a142a182a064802180a285))).map Grid.toRows)
private def box17503_13_gram930_run16 : Option (Grid 11) := box17503_13_gram930_run16Rows.map Grid.ofRows
private theorem box17503_13_gram930_run16_eq : (box17503_13_gram930_run8.bind (run row17503Orientation.signs 8 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690849091802180824063a772969276427690a2a692869292a172a1218032107296a285905292a142a182a064802180a285)) = box17503_13_gram930_run16 := by decide +kernel

private def box17503_13_gram930_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram930_run16.bind (run row17503Orientation.signs 8 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690849091802180824063a772969276427690a2a692869292a172a1218032107296))).map Grid.toRows)
private def box17503_13_gram930_run24 : Option (Grid 11) := box17503_13_gram930_run24Rows.map Grid.ofRows
private theorem box17503_13_gram930_run24_eq : (box17503_13_gram930_run16.bind (run row17503Orientation.signs 8 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690849091802180824063a772969276427690a2a692869292a172a1218032107296)) = box17503_13_gram930_run24 := by decide +kernel

private def box17503_13_gram930_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram930_run24.bind (run row17503Orientation.signs 8 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690849091802180824063a7729692764276))).map Grid.toRows)
private def box17503_13_gram930_run32 : Option (Grid 11) := box17503_13_gram930_run32Rows.map Grid.ofRows
private theorem box17503_13_gram930_run32_eq : (box17503_13_gram930_run24.bind (run row17503Orientation.signs 8 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690849091802180824063a7729692764276)) = box17503_13_gram930_run32 := by decide +kernel

private def box17503_13_gram930_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram930_run32.bind (run row17503Orientation.signs 8 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690))).map Grid.toRows)
private def box17503_13_gram930_run40 : Option (Grid 11) := box17503_13_gram930_run40Rows.map Grid.ofRows
private theorem box17503_13_gram930_run40_eq : (box17503_13_gram930_run32.bind (run row17503Orientation.signs 8 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690)) = box17503_13_gram930_run40 := by decide +kernel

private def box17503_13_gram930_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram930_run40.bind (run row17503Orientation.signs 8 0x207660847093706390a264926082976286426342a042))).map Grid.toRows)
private def box17503_13_gram930_run48 : Option (Grid 11) := box17503_13_gram930_run48Rows.map Grid.ofRows
private theorem box17503_13_gram930_run48_eq : (box17503_13_gram930_run40.bind (run row17503Orientation.signs 8 0x207660847093706390a264926082976286426342a042)) = box17503_13_gram930_run48 := by decide +kernel

private def box17503_13_gram930_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram930_run48.bind (run row17503Orientation.signs 3 0x207660847093))).map Grid.toRows)
private def box17503_13_gram930_run56 : Option (Grid 11) := box17503_13_gram930_run56Rows.map Grid.ofRows
private theorem box17503_13_gram930_run56_eq : (box17503_13_gram930_run48.bind (run row17503Orientation.signs 3 0x207660847093)) = box17503_13_gram930_run56 := by decide +kernel

private theorem box17503_13_gram930_run : box17503_13_gram929_left.bind (run row17503Orientation.signs 59 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690849091802180824063a772969276427690a2a692869292a172a1218032107296a285905292a142a182a064802180a285605282a042a021a0a980958050a874a17481a0814081a03184a1a38190818031) = box17503_13_gram930_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690849091802180824063a772969276427690a2a692869292a172a1218032107296a285905292a142a182a064802180a285605282a042a021a0a980958050a874a17481a0814081a03184a1a38190818031 box17503_13_gram930_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690849091802180824063a772969276427690a2a692869292a172a1218032107296a285905292a142a182a064802180a285605282a042a021a0a980958050a874a1 box17503_13_gram930_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690849091802180824063a772969276427690a2a692869292a172a1218032107296a285905292a142a182a064802180a285 box17503_13_gram930_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690849091802180824063a772969276427690a2a692869292a172a1218032107296 box17503_13_gram930_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690849091802180824063a7729692764276 box17503_13_gram930_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690 box17503_13_gram930_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x207660847093706390a264926082976286426342a042 box17503_13_gram930_run48_eq (box17503_13_gram930_run56_eq)))))))

def box17503_13_gram930 : Tree 11 := .close 59 0x207660847093706390a264926082976286426342a042643292a172a142a19381438132818690849091802180824063a772969276427690a2a692869292a172a1218032107296a285905292a142a182a064802180a285605282a042a021a0a980958050a874a17481a0814081a03184a1a38190818031
private theorem box17503_13_gram930_checked : box17503_13_gram930.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram929_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram930_run (by decide +kernel)

private def box17503_13_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram929_right.bind (run row17503Orientation.signs 5 0x4081748387a184a18031))).map Grid.toRows)
private def box17503_13_gram931_run0 : Option (Grid 11) := box17503_13_gram931_run0Rows.map Grid.ofRows
private theorem box17503_13_gram931_run0_eq : (box17503_13_gram929_right.bind (run row17503Orientation.signs 5 0x4081748387a184a18031)) = box17503_13_gram931_run0 := by decide +kernel

private theorem box17503_13_gram931_run : box17503_13_gram929_right.bind (run row17503Orientation.signs 5 0x4081748387a184a18031) = box17503_13_gram931_run0 :=
  box17503_13_gram931_run0_eq

private def box17503_13_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram931_run0 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram931_left : Option (Grid 11) := box17503_13_gram931_leftRows.map Grid.ofRows
private theorem box17503_13_gram931_left_eq : splitChild? row17503Orientation.signs box17503_13_gram931_run0 0 0 1 10 (107402298732381) false = box17503_13_gram931_left := by decide +kernel

private def box17503_13_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram931_run0 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram931_right : Option (Grid 11) := box17503_13_gram931_rightRows.map Grid.ofRows
private theorem box17503_13_gram931_right_eq : splitChild? row17503Orientation.signs box17503_13_gram931_run0 0 0 1 10 (107402298732381) true = box17503_13_gram931_right := by decide +kernel

private def box17503_13_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram931_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a1a25182a021a051a8a285718382a0512050a887a3a381a081a941a041))).map Grid.toRows)
private def box17503_13_gram932_run0 : Option (Grid 11) := box17503_13_gram932_run0Rows.map Grid.ofRows
private theorem box17503_13_gram932_run0_eq : (box17503_13_gram931_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a1a25182a021a051a8a285718382a0512050a887a3a381a081a941a041)) = box17503_13_gram932_run0 := by decide +kernel

private def box17503_13_gram932_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram932_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a1a25182a021a051a8a2857183))).map Grid.toRows)
private def box17503_13_gram932_run8 : Option (Grid 11) := box17503_13_gram932_run8Rows.map Grid.ofRows
private theorem box17503_13_gram932_run8_eq : (box17503_13_gram932_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a1a25182a021a051a8a2857183)) = box17503_13_gram932_run8 := by decide +kernel

private def box17503_13_gram932_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram932_run8.bind (run row17503Orientation.signs 5 0x21a772969276a28597a1))).map Grid.toRows)
private def box17503_13_gram932_run16 : Option (Grid 11) := box17503_13_gram932_run16Rows.map Grid.ofRows
private theorem box17503_13_gram932_run16_eq : (box17503_13_gram932_run8.bind (run row17503Orientation.signs 5 0x21a772969276a28597a1)) = box17503_13_gram932_run16 := by decide +kernel

private theorem box17503_13_gram932_run : box17503_13_gram931_left.bind (run row17503Orientation.signs 21 0x21a772969276a28597a192a172a1a25182a021a051a8a285718382a0512050a887a3a381a081a941a041) = box17503_13_gram932_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a772969276a28597a192a172a1a25182a021a051a8a285718382a0512050a887a3a381a081a941a041 box17503_13_gram932_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a772969276a28597a192a172a1a25182a021a051a8a2857183 box17503_13_gram932_run8_eq (box17503_13_gram932_run16_eq))

def box17503_13_gram932 : Tree 11 := .close 21 0x21a772969276a28597a192a172a1a25182a021a051a8a285718382a0512050a887a3a381a081a941a041
private theorem box17503_13_gram932_checked : box17503_13_gram932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram931_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram932_run (by decide +kernel)

private def box17503_13_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram931_right.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271a251725121a072966194504375a154a192a1a25121a051a8519864a7954397a174a154a170a1938143819081a941a03153a891a861a851a891a4718387a184a1a381a081))).map Grid.toRows)
private def box17503_13_gram933_run0 : Option (Grid 11) := box17503_13_gram933_run0Rows.map Grid.ofRows
private theorem box17503_13_gram933_run0_eq : (box17503_13_gram931_right.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271a251725121a072966194504375a154a192a1a25121a051a8519864a7954397a174a154a170a1938143819081a941a03153a891a861a851a891a4718387a184a1a381a081)) = box17503_13_gram933_run0 := by decide +kernel

private def box17503_13_gram933_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram933_run0.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271a251725121a072966194504375a154a192a1a25121a051a8519864a7954397a174a154a170a1938143819081a941a03153a891a8))).map Grid.toRows)
private def box17503_13_gram933_run8 : Option (Grid 11) := box17503_13_gram933_run8Rows.map Grid.ofRows
private theorem box17503_13_gram933_run8_eq : (box17503_13_gram933_run0.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271a251725121a072966194504375a154a192a1a25121a051a8519864a7954397a174a154a170a1938143819081a941a03153a891a8)) = box17503_13_gram933_run8 := by decide +kernel

private def box17503_13_gram933_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram933_run8.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271a251725121a072966194504375a154a192a1a25121a051a8519864a7954397a174a154a1))).map Grid.toRows)
private def box17503_13_gram933_run16 : Option (Grid 11) := box17503_13_gram933_run16Rows.map Grid.ofRows
private theorem box17503_13_gram933_run16_eq : (box17503_13_gram933_run8.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271a251725121a072966194504375a154a192a1a25121a051a8519864a7954397a174a154a1)) = box17503_13_gram933_run16 := by decide +kernel

private def box17503_13_gram933_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram933_run16.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271a251725121a072966194504375a154a192a1a251))).map Grid.toRows)
private def box17503_13_gram933_run24 : Option (Grid 11) := box17503_13_gram933_run24Rows.map Grid.ofRows
private theorem box17503_13_gram933_run24_eq : (box17503_13_gram933_run16.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271a251725121a072966194504375a154a192a1a251)) = box17503_13_gram933_run24 := by decide +kernel

private def box17503_13_gram933_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram933_run24.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271a2517251))).map Grid.toRows)
private def box17503_13_gram933_run32 : Option (Grid 11) := box17503_13_gram933_run32Rows.map Grid.ofRows
private theorem box17503_13_gram933_run32_eq : (box17503_13_gram933_run24.bind (run row17503Orientation.signs 8 0x20989276907682a5605292a16571a271a2517251)) = box17503_13_gram933_run32 := by decide +kernel

private def box17503_13_gram933_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram933_run32.bind (run row17503Orientation.signs 2 0x20989276))).map Grid.toRows)
private def box17503_13_gram933_run40 : Option (Grid 11) := box17503_13_gram933_run40Rows.map Grid.ofRows
private theorem box17503_13_gram933_run40_eq : (box17503_13_gram933_run32.bind (run row17503Orientation.signs 2 0x20989276)) = box17503_13_gram933_run40 := by decide +kernel

private theorem box17503_13_gram933_run : box17503_13_gram931_right.bind (run row17503Orientation.signs 42 0x20989276907682a5605292a16571a271a251725121a072966194504375a154a192a1a25121a051a8519864a7954397a174a154a170a1938143819081a941a03153a891a861a851a891a4718387a184a1a381a081) = box17503_13_gram933_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x20989276907682a5605292a16571a271a251725121a072966194504375a154a192a1a25121a051a8519864a7954397a174a154a170a1938143819081a941a03153a891a861a851a891a4718387a184a1a381a081 box17503_13_gram933_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x20989276907682a5605292a16571a271a251725121a072966194504375a154a192a1a25121a051a8519864a7954397a174a154a170a1938143819081a941a03153a891a8 box17503_13_gram933_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x20989276907682a5605292a16571a271a251725121a072966194504375a154a192a1a25121a051a8519864a7954397a174a154a1 box17503_13_gram933_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x20989276907682a5605292a16571a271a251725121a072966194504375a154a192a1a251 box17503_13_gram933_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x20989276907682a5605292a16571a271a2517251 box17503_13_gram933_run32_eq (box17503_13_gram933_run40_eq)))))

def box17503_13_gram933 : Tree 11 := .close 42 0x20989276907682a5605292a16571a271a251725121a072966194504375a154a192a1a25121a051a8519864a7954397a174a154a170a1938143819081a941a03153a891a861a851a891a4718387a184a1a381a081
private theorem box17503_13_gram933_checked : box17503_13_gram933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram931_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram933_run (by decide +kernel)

def box17503_13_gram931 : Tree 11 := .split 5 0x4081748387a184a18031 1 10 (107402298732381) box17503_13_gram932 box17503_13_gram933
private theorem box17503_13_gram931_checked : box17503_13_gram931.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram929_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram931_run box17503_13_gram931_left_eq box17503_13_gram931_right_eq box17503_13_gram932_checked box17503_13_gram933_checked

def box17503_13_gram929 : Tree 11 := .split 13 0x90a1a04140314381a941903191a882a5a285718387a184a1a081 1 8 (140125040652363) box17503_13_gram930 box17503_13_gram931
private theorem box17503_13_gram929_checked : box17503_13_gram929.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram928_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram929_run box17503_13_gram929_left_eq box17503_13_gram929_right_eq box17503_13_gram930_checked box17503_13_gram931_checked

private def box17503_13_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram928_right.bind (run row17503Orientation.signs 5 0x90839381a03191a8a381))).map Grid.toRows)
private def box17503_13_gram934_run0 : Option (Grid 11) := box17503_13_gram934_run0Rows.map Grid.ofRows
private theorem box17503_13_gram934_run0_eq : (box17503_13_gram928_right.bind (run row17503Orientation.signs 5 0x90839381a03191a8a381)) = box17503_13_gram934_run0 := by decide +kernel

private theorem box17503_13_gram934_run : box17503_13_gram928_right.bind (run row17503Orientation.signs 5 0x90839381a03191a8a381) = box17503_13_gram934_run0 :=
  box17503_13_gram934_run0_eq

private def box17503_13_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram934_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram934_left : Option (Grid 11) := box17503_13_gram934_leftRows.map Grid.ofRows
private theorem box17503_13_gram934_left_eq : splitChild? row17503Orientation.signs box17503_13_gram934_run0 0 0 1 8 (140125040652363) false = box17503_13_gram934_left := by decide +kernel

private def box17503_13_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram934_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram934_right : Option (Grid 11) := box17503_13_gram934_rightRows.map Grid.ofRows
private theorem box17503_13_gram934_right_eq : splitChild? row17503Orientation.signs box17503_13_gram934_run0 0 0 1 8 (140125040652363) true = box17503_13_gram934_right := by decide +kernel

private def box17503_13_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram934_left.bind (run row17503Orientation.signs 8 0x2176619491a272a121a064806120a285869292a182a021a0a285605282a0a98050a89184908484a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_13_gram935_run0 : Option (Grid 11) := box17503_13_gram935_run0Rows.map Grid.ofRows
private theorem box17503_13_gram935_run0_eq : (box17503_13_gram934_left.bind (run row17503Orientation.signs 8 0x2176619491a272a121a064806120a285869292a182a021a0a285605282a0a98050a89184908484a190a140a1a981a0818031)) = box17503_13_gram935_run0 := by decide +kernel

private def box17503_13_gram935_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram935_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a121a064806120a285869292a182a021a0a285605282a0a98050a8))).map Grid.toRows)
private def box17503_13_gram935_run8 : Option (Grid 11) := box17503_13_gram935_run8Rows.map Grid.ofRows
private theorem box17503_13_gram935_run8_eq : (box17503_13_gram935_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a121a064806120a285869292a182a021a0a285605282a0a98050a8)) = box17503_13_gram935_run8 := by decide +kernel

private def box17503_13_gram935_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram935_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a121a064806120a2858692))).map Grid.toRows)
private def box17503_13_gram935_run16 : Option (Grid 11) := box17503_13_gram935_run16Rows.map Grid.ofRows
private theorem box17503_13_gram935_run16_eq : (box17503_13_gram935_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a121a064806120a2858692)) = box17503_13_gram935_run16 := by decide +kernel

private def box17503_13_gram935_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram935_run16.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_13_gram935_run24 : Option (Grid 11) := box17503_13_gram935_run24Rows.map Grid.ofRows
private theorem box17503_13_gram935_run24_eq : (box17503_13_gram935_run16.bind (run row17503Orientation.signs 1 0x2176)) = box17503_13_gram935_run24 := by decide +kernel

private theorem box17503_13_gram935_run : box17503_13_gram934_left.bind (run row17503Orientation.signs 25 0x2176619491a272a121a064806120a285869292a182a021a0a285605282a0a98050a89184908484a190a140a1a981a0818031) = box17503_13_gram935_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x2176619491a272a121a064806120a285869292a182a021a0a285605282a0a98050a89184908484a190a140a1a981a0818031 box17503_13_gram935_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x2176619491a272a121a064806120a285869292a182a021a0a285605282a0a98050a8 box17503_13_gram935_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x2176619491a272a121a064806120a2858692 box17503_13_gram935_run16_eq (box17503_13_gram935_run24_eq)))

def box17503_13_gram935 : Tree 11 := .close 25 0x2176619491a272a121a064806120a285869292a182a021a0a285605282a0a98050a89184908484a190a140a1a981a0818031
private theorem box17503_13_gram935_checked : box17503_13_gram935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram934_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram935_run (by decide +kernel)

private def box17503_13_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram934_right.bind (run row17503Orientation.signs 8 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a2858240649772964276976292a1a9416497729691a2976292a1a941729691a2976292a172a142a121a0a28574a182a042a0a980a2857183748143819081408182a091a887a387a184a190a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_13_gram936_run0 : Option (Grid 11) := box17503_13_gram936_run0Rows.map Grid.ofRows
private theorem box17503_13_gram936_run0_eq : (box17503_13_gram934_right.bind (run row17503Orientation.signs 8 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a2858240649772964276976292a1a9416497729691a2976292a1a941729691a2976292a172a142a121a0a28574a182a042a0a980a2857183748143819081408182a091a887a387a184a190a140a1a981a381a0818031)) = box17503_13_gram936_run0 := by decide +kernel

private def box17503_13_gram936_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram936_run0.bind (run row17503Orientation.signs 8 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a2858240649772964276976292a1a9416497729691a2976292a1a941729691a2976292a172a142a121a0a28574a182a042a0a980a2857183748143819081408182a091a887a3))).map Grid.toRows)
private def box17503_13_gram936_run8 : Option (Grid 11) := box17503_13_gram936_run8Rows.map Grid.ofRows
private theorem box17503_13_gram936_run8_eq : (box17503_13_gram936_run0.bind (run row17503Orientation.signs 8 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a2858240649772964276976292a1a9416497729691a2976292a1a941729691a2976292a172a142a121a0a28574a182a042a0a980a2857183748143819081408182a091a887a3)) = box17503_13_gram936_run8 := by decide +kernel

private def box17503_13_gram936_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram936_run8.bind (run row17503Orientation.signs 8 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a2858240649772964276976292a1a9416497729691a2976292a1a941729691a2976292a172a142a121a0a28574a182a042a0a980a285))).map Grid.toRows)
private def box17503_13_gram936_run16 : Option (Grid 11) := box17503_13_gram936_run16Rows.map Grid.ofRows
private theorem box17503_13_gram936_run16_eq : (box17503_13_gram936_run8.bind (run row17503Orientation.signs 8 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a2858240649772964276976292a1a9416497729691a2976292a1a941729691a2976292a172a142a121a0a28574a182a042a0a980a285)) = box17503_13_gram936_run16 := by decide +kernel

private def box17503_13_gram936_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram936_run16.bind (run row17503Orientation.signs 8 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a2858240649772964276976292a1a9416497729691a2976292a1a941729691a2976292a172a1))).map Grid.toRows)
private def box17503_13_gram936_run24 : Option (Grid 11) := box17503_13_gram936_run24Rows.map Grid.ofRows
private theorem box17503_13_gram936_run24_eq : (box17503_13_gram936_run16.bind (run row17503Orientation.signs 8 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a2858240649772964276976292a1a9416497729691a2976292a1a941729691a2976292a172a1)) = box17503_13_gram936_run24 := by decide +kernel

private def box17503_13_gram936_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram936_run24.bind (run row17503Orientation.signs 8 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a2858240649772964276976292a1a9416497729691a2))).map Grid.toRows)
private def box17503_13_gram936_run32 : Option (Grid 11) := box17503_13_gram936_run32Rows.map Grid.ofRows
private theorem box17503_13_gram936_run32_eq : (box17503_13_gram936_run24.bind (run row17503Orientation.signs 8 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a2858240649772964276976292a1a9416497729691a2)) = box17503_13_gram936_run32 := by decide +kernel

private def box17503_13_gram936_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram936_run32.bind (run row17503Orientation.signs 8 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a28582406497))).map Grid.toRows)
private def box17503_13_gram936_run40 : Option (Grid 11) := box17503_13_gram936_run40Rows.map Grid.ofRows
private theorem box17503_13_gram936_run40_eq : (box17503_13_gram936_run32.bind (run row17503Orientation.signs 8 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a28582406497)) = box17503_13_gram936_run40 := by decide +kernel

private def box17503_13_gram936_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram936_run40.bind (run row17503Orientation.signs 8 0x21766194643272a142a16120321063a7a28521a491a2))).map Grid.toRows)
private def box17503_13_gram936_run48 : Option (Grid 11) := box17503_13_gram936_run48Rows.map Grid.ofRows
private theorem box17503_13_gram936_run48_eq : (box17503_13_gram936_run40.bind (run row17503Orientation.signs 8 0x21766194643272a142a16120321063a7a28521a491a2)) = box17503_13_gram936_run48 := by decide +kernel

private def box17503_13_gram936_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram936_run48.bind (run row17503Orientation.signs 3 0x217661946432))).map Grid.toRows)
private def box17503_13_gram936_run56 : Option (Grid 11) := box17503_13_gram936_run56Rows.map Grid.ofRows
private theorem box17503_13_gram936_run56_eq : (box17503_13_gram936_run48.bind (run row17503Orientation.signs 3 0x217661946432)) = box17503_13_gram936_run56 := by decide +kernel

private theorem box17503_13_gram936_run : box17503_13_gram934_right.bind (run row17503Orientation.signs 59 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a2858240649772964276976292a1a9416497729691a2976292a1a941729691a2976292a172a142a121a0a28574a182a042a0a980a2857183748143819081408182a091a887a387a184a190a140a1a981a381a0818031) = box17503_13_gram936_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a2858240649772964276976292a1a9416497729691a2976292a1a941729691a2976292a172a142a121a0a28574a182a042a0a980a2857183748143819081408182a091a887a387a184a190a140a1a981a381a0818031 box17503_13_gram936_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a2858240649772964276976292a1a9416497729691a2976292a1a941729691a2976292a172a142a121a0a28574a182a042a0a980a2857183748143819081408182a091a887a3 box17503_13_gram936_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a2858240649772964276976292a1a9416497729691a2976292a1a941729691a2976292a172a142a121a0a28574a182a042a0a980a285 box17503_13_gram936_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a2858240649772964276976292a1a9416497729691a2976292a1a941729691a2976292a172a1 box17503_13_gram936_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a2858240649772964276976292a1a9416497729691a2 box17503_13_gram936_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a28582406497 box17503_13_gram936_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x21766194643272a142a16120321063a7a28521a491a2 box17503_13_gram936_run48_eq (box17503_13_gram936_run56_eq)))))))

def box17503_13_gram936 : Tree 11 := .close 59 0x21766194643272a142a16120321063a7a28521a491a2a69292a121a082404276a2858240649772964276976292a1a9416497729691a2976292a1a941729691a2976292a172a142a121a0a28574a182a042a0a980a2857183748143819081408182a091a887a387a184a190a140a1a981a381a0818031
private theorem box17503_13_gram936_checked : box17503_13_gram936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram934_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram936_run (by decide +kernel)

def box17503_13_gram934 : Tree 11 := .split 5 0x90839381a03191a8a381 1 8 (140125040652363) box17503_13_gram935 box17503_13_gram936
private theorem box17503_13_gram934_checked : box17503_13_gram934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram928_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram934_run box17503_13_gram934_left_eq box17503_13_gram934_right_eq box17503_13_gram935_checked box17503_13_gram936_checked

def box17503_13_gram928 : Tree 11 := .split 0 0x0 8 10 (-138346814106351) box17503_13_gram929 box17503_13_gram934
private theorem box17503_13_gram928_checked : box17503_13_gram928.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram927_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram928_run box17503_13_gram928_left_eq box17503_13_gram928_right_eq box17503_13_gram929_checked box17503_13_gram934_checked

private def box17503_13_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram927_right.bind (run row17503Orientation.signs 7 0x903191a891a451a4718387a1a081))).map Grid.toRows)
private def box17503_13_gram937_run0 : Option (Grid 11) := box17503_13_gram937_run0Rows.map Grid.ofRows
private theorem box17503_13_gram937_run0_eq : (box17503_13_gram927_right.bind (run row17503Orientation.signs 7 0x903191a891a451a4718387a1a081)) = box17503_13_gram937_run0 := by decide +kernel

private theorem box17503_13_gram937_run : box17503_13_gram927_right.bind (run row17503Orientation.signs 7 0x903191a891a451a4718387a1a081) = box17503_13_gram937_run0 :=
  box17503_13_gram937_run0_eq

private def box17503_13_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram937_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram937_left : Option (Grid 11) := box17503_13_gram937_leftRows.map Grid.ofRows
private theorem box17503_13_gram937_left_eq : splitChild? row17503Orientation.signs box17503_13_gram937_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram937_left := by decide +kernel

private def box17503_13_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram937_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram937_right : Option (Grid 11) := box17503_13_gram937_rightRows.map Grid.ofRows
private theorem box17503_13_gram937_right_eq : splitChild? row17503Orientation.signs box17503_13_gram937_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram937_right := by decide +kernel

private def box17503_13_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram937_left.bind (run row17503Orientation.signs 8 0x54a1a94195a853a891a882a5a285718387a184a1a381))).map Grid.toRows)
private def box17503_13_gram938_run0 : Option (Grid 11) := box17503_13_gram938_run0Rows.map Grid.ofRows
private theorem box17503_13_gram938_run0_eq : (box17503_13_gram937_left.bind (run row17503Orientation.signs 8 0x54a1a94195a853a891a882a5a285718387a184a1a381)) = box17503_13_gram938_run0 := by decide +kernel

private def box17503_13_gram938_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram938_run0.bind (run row17503Orientation.signs 3 0x54a1a94195a8))).map Grid.toRows)
private def box17503_13_gram938_run8 : Option (Grid 11) := box17503_13_gram938_run8Rows.map Grid.ofRows
private theorem box17503_13_gram938_run8_eq : (box17503_13_gram938_run0.bind (run row17503Orientation.signs 3 0x54a1a94195a8)) = box17503_13_gram938_run8 := by decide +kernel

private theorem box17503_13_gram938_run : box17503_13_gram937_left.bind (run row17503Orientation.signs 11 0x54a1a94195a853a891a882a5a285718387a184a1a381) = box17503_13_gram938_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x54a1a94195a853a891a882a5a285718387a184a1a381 box17503_13_gram938_run0_eq (box17503_13_gram938_run8_eq)

private def box17503_13_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram938_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram938_left : Option (Grid 11) := box17503_13_gram938_leftRows.map Grid.ofRows
private theorem box17503_13_gram938_left_eq : splitChild? row17503Orientation.signs box17503_13_gram938_run8 0 0 1 8 (140125040652363) false = box17503_13_gram938_left := by decide +kernel

private def box17503_13_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram938_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram938_right : Option (Grid 11) := box17503_13_gram938_rightRows.map Grid.ofRows
private theorem box17503_13_gram938_right_eq : splitChild? row17503Orientation.signs box17503_13_gram938_run8 0 0 1 8 (140125040652363) true = box17503_13_gram938_right := by decide +kernel

private def box17503_13_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram938_left.bind (run row17503Orientation.signs 8 0x51a85198954354a15198954354a15198954354a1438153a851a8519895a384a1a38193818031))).map Grid.toRows)
private def box17503_13_gram939_run0 : Option (Grid 11) := box17503_13_gram939_run0Rows.map Grid.ofRows
private theorem box17503_13_gram939_run0_eq : (box17503_13_gram938_left.bind (run row17503Orientation.signs 8 0x51a85198954354a15198954354a15198954354a1438153a851a8519895a384a1a38193818031)) = box17503_13_gram939_run0 := by decide +kernel

private def box17503_13_gram939_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram939_run0.bind (run row17503Orientation.signs 8 0x51a85198954354a15198954354a15198954354a14381))).map Grid.toRows)
private def box17503_13_gram939_run8 : Option (Grid 11) := box17503_13_gram939_run8Rows.map Grid.ofRows
private theorem box17503_13_gram939_run8_eq : (box17503_13_gram939_run0.bind (run row17503Orientation.signs 8 0x51a85198954354a15198954354a15198954354a14381)) = box17503_13_gram939_run8 := by decide +kernel

private def box17503_13_gram939_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram939_run8.bind (run row17503Orientation.signs 3 0x51a851989543))).map Grid.toRows)
private def box17503_13_gram939_run16 : Option (Grid 11) := box17503_13_gram939_run16Rows.map Grid.ofRows
private theorem box17503_13_gram939_run16_eq : (box17503_13_gram939_run8.bind (run row17503Orientation.signs 3 0x51a851989543)) = box17503_13_gram939_run16 := by decide +kernel

private theorem box17503_13_gram939_run : box17503_13_gram938_left.bind (run row17503Orientation.signs 19 0x51a85198954354a15198954354a15198954354a1438153a851a8519895a384a1a38193818031) = box17503_13_gram939_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x51a85198954354a15198954354a15198954354a1438153a851a8519895a384a1a38193818031 box17503_13_gram939_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x51a85198954354a15198954354a15198954354a14381 box17503_13_gram939_run8_eq (box17503_13_gram939_run16_eq))

private def box17503_13_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram939_run16 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram939_left : Option (Grid 11) := box17503_13_gram939_leftRows.map Grid.ofRows
private theorem box17503_13_gram939_left_eq : splitChild? row17503Orientation.signs box17503_13_gram939_run16 0 0 1 10 (119780104881968) false = box17503_13_gram939_left := by decide +kernel

private def box17503_13_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram939_run16 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram939_right : Option (Grid 11) := box17503_13_gram939_rightRows.map Grid.ofRows
private theorem box17503_13_gram939_right_eq : splitChild? row17503Orientation.signs box17503_13_gram939_run16 0 0 1 10 (119780104881968) true = box17503_13_gram939_right := by decide +kernel

private def box17503_13_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram939_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a285725182a021a097a175a1a081a941a031))).map Grid.toRows)
private def box17503_13_gram940_run0 : Option (Grid 11) := box17503_13_gram940_run0Rows.map Grid.ofRows
private theorem box17503_13_gram940_run0_eq : (box17503_13_gram939_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a285725182a021a097a175a1a081a941a031)) = box17503_13_gram940_run0 := by decide +kernel

private def box17503_13_gram940_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram940_run0.bind (run row17503Orientation.signs 5 0x321032a921a99276a285))).map Grid.toRows)
private def box17503_13_gram940_run8 : Option (Grid 11) := box17503_13_gram940_run8Rows.map Grid.ofRows
private theorem box17503_13_gram940_run8_eq : (box17503_13_gram940_run0.bind (run row17503Orientation.signs 5 0x321032a921a99276a285)) = box17503_13_gram940_run8 := by decide +kernel

private theorem box17503_13_gram940_run : box17503_13_gram939_left.bind (run row17503Orientation.signs 13 0x321032a921a99276a285725182a021a097a175a1a081a941a031) = box17503_13_gram940_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x321032a921a99276a285725182a021a097a175a1a081a941a031 box17503_13_gram940_run0_eq (box17503_13_gram940_run8_eq)

def box17503_13_gram940 : Tree 11 := .close 13 0x321032a921a99276a285725182a021a097a175a1a081a941a031
private theorem box17503_13_gram940_checked : box17503_13_gram940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram939_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram940_run (by decide +kernel)

private def box17503_13_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram939_right.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a94296927697a192a142a140a193814381a25172514251a94121a064a991a851a891a4718387a175a184a154a1a081a941a031))).map Grid.toRows)
private def box17503_13_gram941_run0 : Option (Grid 11) := box17503_13_gram941_run0Rows.map Grid.ofRows
private theorem box17503_13_gram941_run0_eq : (box17503_13_gram939_right.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a94296927697a192a142a140a193814381a25172514251a94121a064a991a851a891a4718387a175a184a154a1a081a941a031)) = box17503_13_gram941_run0 := by decide +kernel

private def box17503_13_gram941_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram941_run0.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a94296927697a192a142a140a193814381a25172514251a94121a064a991a851a891a4))).map Grid.toRows)
private def box17503_13_gram941_run8 : Option (Grid 11) := box17503_13_gram941_run8Rows.map Grid.ofRows
private theorem box17503_13_gram941_run8_eq : (box17503_13_gram941_run0.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a94296927697a192a142a140a193814381a25172514251a94121a064a991a851a891a4)) = box17503_13_gram941_run8 := by decide +kernel

private def box17503_13_gram941_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram941_run8.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a94296927697a192a142a140a193814381a251))).map Grid.toRows)
private def box17503_13_gram941_run16 : Option (Grid 11) := box17503_13_gram941_run16Rows.map Grid.ofRows
private theorem box17503_13_gram941_run16_eq : (box17503_13_gram941_run8.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a94296927697a192a142a140a193814381a251)) = box17503_13_gram941_run16 := by decide +kernel

private def box17503_13_gram941_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram941_run16.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a94296))).map Grid.toRows)
private def box17503_13_gram941_run24 : Option (Grid 11) := box17503_13_gram941_run24Rows.map Grid.ofRows
private theorem box17503_13_gram941_run24_eq : (box17503_13_gram941_run16.bind (run row17503Orientation.signs 8 0x21a77296a285924382434280321021a94296)) = box17503_13_gram941_run24 := by decide +kernel

private def box17503_13_gram941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram941_run24.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_13_gram941_run32 : Option (Grid 11) := box17503_13_gram941_run32Rows.map Grid.ofRows
private theorem box17503_13_gram941_run32_eq : (box17503_13_gram941_run24.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_13_gram941_run32 := by decide +kernel

private theorem box17503_13_gram941_run : box17503_13_gram939_right.bind (run row17503Orientation.signs 33 0x21a77296a285924382434280321021a94296927697a192a142a140a193814381a25172514251a94121a064a991a851a891a4718387a175a184a154a1a081a941a031) = box17503_13_gram941_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x21a77296a285924382434280321021a94296927697a192a142a140a193814381a25172514251a94121a064a991a851a891a4718387a175a184a154a1a081a941a031 box17503_13_gram941_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x21a77296a285924382434280321021a94296927697a192a142a140a193814381a25172514251a94121a064a991a851a891a4 box17503_13_gram941_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296a285924382434280321021a94296927697a192a142a140a193814381a251 box17503_13_gram941_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a285924382434280321021a94296 box17503_13_gram941_run24_eq (box17503_13_gram941_run32_eq))))

def box17503_13_gram941 : Tree 11 := .close 33 0x21a77296a285924382434280321021a94296927697a192a142a140a193814381a25172514251a94121a064a991a851a891a4718387a175a184a154a1a081a941a031
private theorem box17503_13_gram941_checked : box17503_13_gram941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram939_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram941_run (by decide +kernel)

def box17503_13_gram939 : Tree 11 := .split 19 0x51a85198954354a15198954354a15198954354a1438153a851a8519895a384a1a38193818031 1 10 (119780104881968) box17503_13_gram940 box17503_13_gram941
private theorem box17503_13_gram939_checked : box17503_13_gram939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram938_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram939_run box17503_13_gram939_left_eq box17503_13_gram939_right_eq box17503_13_gram940_checked box17503_13_gram941_checked

private def box17503_13_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram938_right.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a19381a941703191a851a850a8a0987183504387a1a3814381a081908140818031))).map Grid.toRows)
private def box17503_13_gram942_run0 : Option (Grid 11) := box17503_13_gram942_run0Rows.map Grid.ofRows
private theorem box17503_13_gram942_run0_eq : (box17503_13_gram938_right.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a19381a941703191a851a850a8a0987183504387a1a3814381a081908140818031)) = box17503_13_gram942_run0 := by decide +kernel

private def box17503_13_gram942_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram942_run0.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a19381a941703191a851a850a8a0987183))).map Grid.toRows)
private def box17503_13_gram942_run8 : Option (Grid 11) := box17503_13_gram942_run8Rows.map Grid.ofRows
private theorem box17503_13_gram942_run8_eq : (box17503_13_gram942_run0.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a19381a941703191a851a850a8a0987183)) = box17503_13_gram942_run8 := by decide +kernel

private def box17503_13_gram942_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram942_run8.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a1))).map Grid.toRows)
private def box17503_13_gram942_run16 : Option (Grid 11) := box17503_13_gram942_run16Rows.map Grid.ofRows
private theorem box17503_13_gram942_run16_eq : (box17503_13_gram942_run8.bind (run row17503Orientation.signs 8 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a1)) = box17503_13_gram942_run16 := by decide +kernel

private def box17503_13_gram942_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram942_run16.bind (run row17503Orientation.signs 7 0x10a7a096709690766052a6716571))).map Grid.toRows)
private def box17503_13_gram942_run24 : Option (Grid 11) := box17503_13_gram942_run24Rows.map Grid.ofRows
private theorem box17503_13_gram942_run24_eq : (box17503_13_gram942_run16.bind (run row17503Orientation.signs 7 0x10a7a096709690766052a6716571)) = box17503_13_gram942_run24 := by decide +kernel

private theorem box17503_13_gram942_run : box17503_13_gram938_right.bind (run row17503Orientation.signs 31 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a19381a941703191a851a850a8a0987183504387a1a3814381a081908140818031) = box17503_13_gram942_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a19381a941703191a851a850a8a0987183504387a1a3814381a081908140818031 box17503_13_gram942_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a19381a941703191a851a850a8a0987183 box17503_13_gram942_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a1 box17503_13_gram942_run16_eq (box17503_13_gram942_run24_eq)))

def box17503_13_gram942 : Tree 11 := .close 31 0x10a7a096709690766052a6716571619475a164a961a95198a69795a397a19381a941703191a851a850a8a0987183504387a1a3814381a081908140818031
private theorem box17503_13_gram942_checked : box17503_13_gram942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram938_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram942_run (by decide +kernel)

def box17503_13_gram938 : Tree 11 := .split 11 0x54a1a94195a853a891a882a5a285718387a184a1a381 1 8 (140125040652363) box17503_13_gram939 box17503_13_gram942
private theorem box17503_13_gram938_checked : box17503_13_gram938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram937_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram938_run box17503_13_gram938_left_eq box17503_13_gram938_right_eq box17503_13_gram939_checked box17503_13_gram942_checked

private def box17503_13_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram937_right.bind (run row17503Orientation.signs 2 0x90a1a941))).map Grid.toRows)
private def box17503_13_gram943_run0 : Option (Grid 11) := box17503_13_gram943_run0Rows.map Grid.ofRows
private theorem box17503_13_gram943_run0_eq : (box17503_13_gram937_right.bind (run row17503Orientation.signs 2 0x90a1a941)) = box17503_13_gram943_run0 := by decide +kernel

private theorem box17503_13_gram943_run : box17503_13_gram937_right.bind (run row17503Orientation.signs 2 0x90a1a941) = box17503_13_gram943_run0 :=
  box17503_13_gram943_run0_eq

private def box17503_13_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram943_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram943_left : Option (Grid 11) := box17503_13_gram943_leftRows.map Grid.ofRows
private theorem box17503_13_gram943_left_eq : splitChild? row17503Orientation.signs box17503_13_gram943_run0 0 0 1 8 (140125040652363) false = box17503_13_gram943_left := by decide +kernel

private def box17503_13_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram943_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram943_right : Option (Grid 11) := box17503_13_gram943_rightRows.map Grid.ofRows
private theorem box17503_13_gram943_right_eq : splitChild? row17503Orientation.signs box17503_13_gram943_run0 0 0 1 8 (140125040652363) true = box17503_13_gram943_right := by decide +kernel

private def box17503_13_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram943_left.bind (run row17503Orientation.signs 8 0x217661946152918064a790a2a692659292a172a121a09180a285905292a182a021a0a28582a074a17481a081a251a980958051a850a8a08384a1a381a08190818031))).map Grid.toRows)
private def box17503_13_gram944_run0 : Option (Grid 11) := box17503_13_gram944_run0Rows.map Grid.ofRows
private theorem box17503_13_gram944_run0_eq : (box17503_13_gram943_left.bind (run row17503Orientation.signs 8 0x217661946152918064a790a2a692659292a172a121a09180a285905292a182a021a0a28582a074a17481a081a251a980958051a850a8a08384a1a381a08190818031)) = box17503_13_gram944_run0 := by decide +kernel

private def box17503_13_gram944_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram944_run0.bind (run row17503Orientation.signs 8 0x217661946152918064a790a2a692659292a172a121a09180a285905292a182a021a0a28582a074a17481a081a251a9809580))).map Grid.toRows)
private def box17503_13_gram944_run8 : Option (Grid 11) := box17503_13_gram944_run8Rows.map Grid.ofRows
private theorem box17503_13_gram944_run8_eq : (box17503_13_gram944_run0.bind (run row17503Orientation.signs 8 0x217661946152918064a790a2a692659292a172a121a09180a285905292a182a021a0a28582a074a17481a081a251a9809580)) = box17503_13_gram944_run8 := by decide +kernel

private def box17503_13_gram944_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram944_run8.bind (run row17503Orientation.signs 8 0x217661946152918064a790a2a692659292a172a121a09180a285905292a182a021a0))).map Grid.toRows)
private def box17503_13_gram944_run16 : Option (Grid 11) := box17503_13_gram944_run16Rows.map Grid.ofRows
private theorem box17503_13_gram944_run16_eq : (box17503_13_gram944_run8.bind (run row17503Orientation.signs 8 0x217661946152918064a790a2a692659292a172a121a09180a285905292a182a021a0)) = box17503_13_gram944_run16 := by decide +kernel

private def box17503_13_gram944_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram944_run16.bind (run row17503Orientation.signs 8 0x217661946152918064a790a2a692659292a1))).map Grid.toRows)
private def box17503_13_gram944_run24 : Option (Grid 11) := box17503_13_gram944_run24Rows.map Grid.ofRows
private theorem box17503_13_gram944_run24_eq : (box17503_13_gram944_run16.bind (run row17503Orientation.signs 8 0x217661946152918064a790a2a692659292a1)) = box17503_13_gram944_run24 := by decide +kernel

private def box17503_13_gram944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram944_run24.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_13_gram944_run32 : Option (Grid 11) := box17503_13_gram944_run32Rows.map Grid.ofRows
private theorem box17503_13_gram944_run32_eq : (box17503_13_gram944_run24.bind (run row17503Orientation.signs 1 0x2176)) = box17503_13_gram944_run32 := by decide +kernel

private theorem box17503_13_gram944_run : box17503_13_gram943_left.bind (run row17503Orientation.signs 33 0x217661946152918064a790a2a692659292a172a121a09180a285905292a182a021a0a28582a074a17481a081a251a980958051a850a8a08384a1a381a08190818031) = box17503_13_gram944_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x217661946152918064a790a2a692659292a172a121a09180a285905292a182a021a0a28582a074a17481a081a251a980958051a850a8a08384a1a381a08190818031 box17503_13_gram944_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x217661946152918064a790a2a692659292a172a121a09180a285905292a182a021a0a28582a074a17481a081a251a9809580 box17503_13_gram944_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x217661946152918064a790a2a692659292a172a121a09180a285905292a182a021a0 box17503_13_gram944_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x217661946152918064a790a2a692659292a1 box17503_13_gram944_run24_eq (box17503_13_gram944_run32_eq))))

def box17503_13_gram944 : Tree 11 := .close 33 0x217661946152918064a790a2a692659292a172a121a09180a285905292a182a021a0a28582a074a17481a081a251a980958051a850a8a08384a1a381a08190818031
private theorem box17503_13_gram944_checked : box17503_13_gram944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram943_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram944_run (by decide +kernel)

private def box17503_13_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram943_right.bind (run row17503Orientation.signs 8 0x51a85198954354a15198954354a19381438153a891a851a8718387a184a1a3818031))).map Grid.toRows)
private def box17503_13_gram945_run0 : Option (Grid 11) := box17503_13_gram945_run0Rows.map Grid.ofRows
private theorem box17503_13_gram945_run0_eq : (box17503_13_gram943_right.bind (run row17503Orientation.signs 8 0x51a85198954354a15198954354a19381438153a891a851a8718387a184a1a3818031)) = box17503_13_gram945_run0 := by decide +kernel

private def box17503_13_gram945_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram945_run0.bind (run row17503Orientation.signs 8 0x51a85198954354a15198954354a193814381))).map Grid.toRows)
private def box17503_13_gram945_run8 : Option (Grid 11) := box17503_13_gram945_run8Rows.map Grid.ofRows
private theorem box17503_13_gram945_run8_eq : (box17503_13_gram945_run0.bind (run row17503Orientation.signs 8 0x51a85198954354a15198954354a193814381)) = box17503_13_gram945_run8 := by decide +kernel

private def box17503_13_gram945_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram945_run8.bind (run row17503Orientation.signs 1 0x51a8))).map Grid.toRows)
private def box17503_13_gram945_run16 : Option (Grid 11) := box17503_13_gram945_run16Rows.map Grid.ofRows
private theorem box17503_13_gram945_run16_eq : (box17503_13_gram945_run8.bind (run row17503Orientation.signs 1 0x51a8)) = box17503_13_gram945_run16 := by decide +kernel

private theorem box17503_13_gram945_run : box17503_13_gram943_right.bind (run row17503Orientation.signs 17 0x51a85198954354a15198954354a19381438153a891a851a8718387a184a1a3818031) = box17503_13_gram945_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x51a85198954354a15198954354a19381438153a891a851a8718387a184a1a3818031 box17503_13_gram945_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x51a85198954354a15198954354a193814381 box17503_13_gram945_run8_eq (box17503_13_gram945_run16_eq))

private def box17503_13_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram945_run16 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram945_left : Option (Grid 11) := box17503_13_gram945_leftRows.map Grid.ofRows
private theorem box17503_13_gram945_left_eq : splitChild? row17503Orientation.signs box17503_13_gram945_run16 0 0 1 10 (119780104881968) false = box17503_13_gram945_left := by decide +kernel

private def box17503_13_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram945_run16 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram945_right : Option (Grid 11) := box17503_13_gram945_rightRows.map Grid.ofRows
private theorem box17503_13_gram945_right_eq : splitChild? row17503Orientation.signs box17503_13_gram945_run16 0 0 1 10 (119780104881968) true = box17503_13_gram945_right := by decide +kernel

private def box17503_13_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram945_left.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a99276a285725182a021a051a850a897a175a1a081a251a941a031))).map Grid.toRows)
private def box17503_13_gram946_run0 : Option (Grid 11) := box17503_13_gram946_run0Rows.map Grid.ofRows
private theorem box17503_13_gram946_run0_eq : (box17503_13_gram945_left.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a99276a285725182a021a051a850a897a175a1a081a251a941a031)) = box17503_13_gram946_run0 := by decide +kernel

private def box17503_13_gram946_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram946_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a99276a285725182a021a0))).map Grid.toRows)
private def box17503_13_gram946_run8 : Option (Grid 11) := box17503_13_gram946_run8Rows.map Grid.ofRows
private theorem box17503_13_gram946_run8_eq : (box17503_13_gram946_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a99276a285725182a021a0)) = box17503_13_gram946_run8 := by decide +kernel

private def box17503_13_gram946_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram946_run8.bind (run row17503Orientation.signs 4 0xa52121305120a210))).map Grid.toRows)
private def box17503_13_gram946_run16 : Option (Grid 11) := box17503_13_gram946_run16Rows.map Grid.ofRows
private theorem box17503_13_gram946_run16_eq : (box17503_13_gram946_run8.bind (run row17503Orientation.signs 4 0xa52121305120a210)) = box17503_13_gram946_run16 := by decide +kernel

private theorem box17503_13_gram946_run : box17503_13_gram945_left.bind (run row17503Orientation.signs 20 0xa52121305120a210321032a921a99276a285725182a021a051a850a897a175a1a081a251a941a031) = box17503_13_gram946_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa52121305120a210321032a921a99276a285725182a021a051a850a897a175a1a081a251a941a031 box17503_13_gram946_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa52121305120a210321032a921a99276a285725182a021a0 box17503_13_gram946_run8_eq (box17503_13_gram946_run16_eq))

def box17503_13_gram946 : Tree 11 := .close 20 0xa52121305120a210321032a921a99276a285725182a021a051a850a897a175a1a081a251a941a031
private theorem box17503_13_gram946_checked : box17503_13_gram946.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram945_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram946_run (by decide +kernel)

private def box17503_13_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram945_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a251725121a05198954397a175a154a19381a081a251a941a03121a091a851a891a4718387a1a381a081a031))).map Grid.toRows)
private def box17503_13_gram947_run0 : Option (Grid 11) := box17503_13_gram947_run0Rows.map Grid.ofRows
private theorem box17503_13_gram947_run0_eq : (box17503_13_gram945_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a251725121a05198954397a175a154a19381a081a251a941a03121a091a851a891a4718387a1a381a081a031)) = box17503_13_gram947_run0 := by decide +kernel

private def box17503_13_gram947_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram947_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a251725121a05198954397a175a154a19381a081a251a941a03121a0))).map Grid.toRows)
private def box17503_13_gram947_run8 : Option (Grid 11) := box17503_13_gram947_run8Rows.map Grid.ofRows
private theorem box17503_13_gram947_run8_eq : (box17503_13_gram947_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a251725121a05198954397a175a154a19381a081a251a941a03121a0)) = box17503_13_gram947_run8 := by decide +kernel

private def box17503_13_gram947_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram947_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a251725121a05198954397a1))).map Grid.toRows)
private def box17503_13_gram947_run16 : Option (Grid 11) := box17503_13_gram947_run16Rows.map Grid.ofRows
private theorem box17503_13_gram947_run16_eq : (box17503_13_gram947_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a251725121a05198954397a1)) = box17503_13_gram947_run16 := by decide +kernel

private def box17503_13_gram947_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram947_run16.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_13_gram947_run24 : Option (Grid 11) := box17503_13_gram947_run24Rows.map Grid.ofRows
private theorem box17503_13_gram947_run24_eq : (box17503_13_gram947_run16.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_13_gram947_run24 := by decide +kernel

private theorem box17503_13_gram947_run : box17503_13_gram945_right.bind (run row17503Orientation.signs 26 0x321032a921a99276a251725121a05198954397a175a154a19381a081a251a941a03121a091a851a891a4718387a1a381a081a031) = box17503_13_gram947_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a921a99276a251725121a05198954397a175a154a19381a081a251a941a03121a091a851a891a4718387a1a381a081a031 box17503_13_gram947_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a99276a251725121a05198954397a175a154a19381a081a251a941a03121a0 box17503_13_gram947_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a99276a251725121a05198954397a1 box17503_13_gram947_run16_eq (box17503_13_gram947_run24_eq)))

def box17503_13_gram947 : Tree 11 := .close 26 0x321032a921a99276a251725121a05198954397a175a154a19381a081a251a941a03121a091a851a891a4718387a1a381a081a031
private theorem box17503_13_gram947_checked : box17503_13_gram947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram945_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram947_run (by decide +kernel)

def box17503_13_gram945 : Tree 11 := .split 17 0x51a85198954354a15198954354a19381438153a891a851a8718387a184a1a3818031 1 10 (119780104881968) box17503_13_gram946 box17503_13_gram947
private theorem box17503_13_gram945_checked : box17503_13_gram945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram943_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram945_run box17503_13_gram945_left_eq box17503_13_gram945_right_eq box17503_13_gram946_checked box17503_13_gram947_checked

def box17503_13_gram943 : Tree 11 := .split 2 0x90a1a941 1 8 (140125040652363) box17503_13_gram944 box17503_13_gram945
private theorem box17503_13_gram943_checked : box17503_13_gram943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram937_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram943_run box17503_13_gram943_left_eq box17503_13_gram943_right_eq box17503_13_gram944_checked box17503_13_gram945_checked

def box17503_13_gram937 : Tree 11 := .split 7 0x903191a891a451a4718387a1a081 8 10 (-138346814106351) box17503_13_gram938 box17503_13_gram943
private theorem box17503_13_gram937_checked : box17503_13_gram937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram927_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram937_run box17503_13_gram937_left_eq box17503_13_gram937_right_eq box17503_13_gram938_checked box17503_13_gram943_checked

def box17503_13_gram927 : Tree 11 := .split 2 0x93818031 1 10 (113591201807175) box17503_13_gram928 box17503_13_gram937
private theorem box17503_13_gram927_checked : box17503_13_gram927.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram913_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram927_run box17503_13_gram927_left_eq box17503_13_gram927_right_eq box17503_13_gram928_checked box17503_13_gram937_checked

def box17503_13_gram913 : Tree 11 := .split 3 0x82a5a28584a1 1 8 (128102879811978) box17503_13_gram914 box17503_13_gram927
theorem box17503_13_gram913_checked : box17503_13_gram913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram912_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram913_run box17503_13_gram913_left_eq box17503_13_gram913_right_eq box17503_13_gram914_checked box17503_13_gram927_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
