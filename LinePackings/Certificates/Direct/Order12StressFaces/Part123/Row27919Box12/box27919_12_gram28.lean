module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds

/-! # Gram checks for row 27919 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram20_right.bind (run row27919Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27919_12_gram28_run0 : Option (Grid 12) := box27919_12_gram28_run0Rows.map Grid.ofRows
private theorem box27919_12_gram28_run0_eq : (box27919_12_gram20_right.bind (run row27919Orientation.signs 2 0x43755471)) = box27919_12_gram28_run0 := by decide +kernel

private theorem box27919_12_gram28_run : box27919_12_gram20_right.bind (run row27919Orientation.signs 2 0x43755471) = box27919_12_gram28_run0 :=
  box27919_12_gram28_run0_eq

private def box27919_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram28_run0 0 0 3 7 (37890892914700) false).map Grid.toRows)
private def box27919_12_gram28_left : Option (Grid 12) := box27919_12_gram28_leftRows.map Grid.ofRows
private theorem box27919_12_gram28_left_eq : splitChild? row27919Orientation.signs box27919_12_gram28_run0 0 0 3 7 (37890892914700) false = box27919_12_gram28_left := by decide +kernel

private def box27919_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram28_run0 0 0 3 7 (37890892914700) true).map Grid.toRows)
private def box27919_12_gram28_right : Option (Grid 12) := box27919_12_gram28_rightRows.map Grid.ofRows
private theorem box27919_12_gram28_right_eq : splitChild? row27919Orientation.signs box27919_12_gram28_run0 0 0 3 7 (37890892914700) true = box27919_12_gram28_right := by decide +kernel

private theorem box27919_12_gram29_run : box27919_12_gram28_left.bind (run row27919Orientation.signs 0 0x0) = box27919_12_gram28_left :=
  run_from_zero row27919Orientation.signs 0 box27919_12_gram28_left

private def box27919_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram28_left 0 0 1 7 (-81929460027095) false).map Grid.toRows)
private def box27919_12_gram29_left : Option (Grid 12) := box27919_12_gram29_leftRows.map Grid.ofRows
private theorem box27919_12_gram29_left_eq : splitChild? row27919Orientation.signs box27919_12_gram28_left 0 0 1 7 (-81929460027095) false = box27919_12_gram29_left := by decide +kernel

private def box27919_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram28_left 0 0 1 7 (-81929460027095) true).map Grid.toRows)
private def box27919_12_gram29_right : Option (Grid 12) := box27919_12_gram29_rightRows.map Grid.ofRows
private theorem box27919_12_gram29_right_eq : splitChild? row27919Orientation.signs box27919_12_gram28_left 0 0 1 7 (-81929460027095) true = box27919_12_gram29_right := by decide +kernel

private def box27919_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram29_left.bind (run row27919Orientation.signs 24 0x63b963879673763263b9b3529681b3756184987352739173975376536152b78184715341327063878173547143717031))).map Grid.toRows)
private def box27919_12_gram30_run0 : Option (Grid 12) := box27919_12_gram30_run0Rows.map Grid.ofRows
private theorem box27919_12_gram30_run0_eq : (box27919_12_gram29_left.bind (run row27919Orientation.signs 24 0x63b963879673763263b9b3529681b3756184987352739173975376536152b78184715341327063878173547143717031)) = box27919_12_gram30_run0 := by decide +kernel

private theorem box27919_12_gram30_run : box27919_12_gram29_left.bind (run row27919Orientation.signs 24 0x63b963879673763263b9b3529681b3756184987352739173975376536152b78184715341327063878173547143717031) = box27919_12_gram30_run0 :=
  box27919_12_gram30_run0_eq

private def box27919_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram30_run0 0 0 3 7 (32239527199579) false).map Grid.toRows)
private def box27919_12_gram30_left : Option (Grid 12) := box27919_12_gram30_leftRows.map Grid.ofRows
private theorem box27919_12_gram30_left_eq : splitChild? row27919Orientation.signs box27919_12_gram30_run0 0 0 3 7 (32239527199579) false = box27919_12_gram30_left := by decide +kernel

private def box27919_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram30_run0 0 0 3 7 (32239527199579) true).map Grid.toRows)
private def box27919_12_gram30_right : Option (Grid 12) := box27919_12_gram30_rightRows.map Grid.ofRows
private theorem box27919_12_gram30_right_eq : splitChild? row27919Orientation.signs box27919_12_gram30_run0 0 0 3 7 (32239527199579) true = box27919_12_gram30_right := by decide +kernel

private def box27919_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram30_left.bind (run row27919Orientation.signs 32 0xb873b753b3923271213032b9b28792a6a276b375967392537632b78163b96387a796b375967352739753b352b152b7327632b7815341327063b96387b375b7839673827352738173217397537632437170313270))).map Grid.toRows)
private def box27919_12_gram31_run0 : Option (Grid 12) := box27919_12_gram31_run0Rows.map Grid.ofRows
private theorem box27919_12_gram31_run0_eq : (box27919_12_gram30_left.bind (run row27919Orientation.signs 32 0xb873b753b3923271213032b9b28792a6a276b375967392537632b78163b96387a796b375967352739753b352b152b7327632b7815341327063b96387b375b7839673827352738173217397537632437170313270)) = box27919_12_gram31_run0 := by decide +kernel

private def box27919_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram31_run0.bind (run row27919Orientation.signs 10 0xb873b753b3923271213032b9b28792a6a276b375))).map Grid.toRows)
private def box27919_12_gram31_run32 : Option (Grid 12) := box27919_12_gram31_run32Rows.map Grid.ofRows
private theorem box27919_12_gram31_run32_eq : (box27919_12_gram31_run0.bind (run row27919Orientation.signs 10 0xb873b753b3923271213032b9b28792a6a276b375)) = box27919_12_gram31_run32 := by decide +kernel

private theorem box27919_12_gram31_run : box27919_12_gram30_left.bind (run row27919Orientation.signs 42 0xb873b753b3923271213032b9b28792a6a276b375967392537632b78163b96387a796b375967352739753b352b152b7327632b7815341327063b96387b375b7839673827352738173217397537632437170313270) = box27919_12_gram31_run32 :=
  run_from_eq row27919Orientation.signs 32 10 0xb873b753b3923271213032b9b28792a6a276b375967392537632b78163b96387a796b375967352739753b352b152b7327632b7815341327063b96387b375b7839673827352738173217397537632437170313270 box27919_12_gram31_run0_eq (box27919_12_gram31_run32_eq)

def box27919_12_gram31 : Tree 12 := .close 42 0xb873b753b3923271213032b9b28792a6a276b375967392537632b78163b96387a796b375967352739753b352b152b7327632b7815341327063b96387b375b7839673827352738173217397537632437170313270
private theorem box27919_12_gram31_checked : box27919_12_gram31.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram31_run (by decide +kernel)

private def box27919_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram30_right.bind (run row27919Orientation.signs 14 0x638792b6a2767632b781327063b9b287967382738173617376327031))).map Grid.toRows)
private def box27919_12_gram32_run0 : Option (Grid 12) := box27919_12_gram32_run0Rows.map Grid.ofRows
private theorem box27919_12_gram32_run0_eq : (box27919_12_gram30_right.bind (run row27919Orientation.signs 14 0x638792b6a2767632b781327063b9b287967382738173617376327031)) = box27919_12_gram32_run0 := by decide +kernel

private theorem box27919_12_gram32_run : box27919_12_gram30_right.bind (run row27919Orientation.signs 14 0x638792b6a2767632b781327063b9b287967382738173617376327031) = box27919_12_gram32_run0 :=
  box27919_12_gram32_run0_eq

private def box27919_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram32_run0 0 0 1 7 (-87463589881359) false).map Grid.toRows)
private def box27919_12_gram32_left : Option (Grid 12) := box27919_12_gram32_leftRows.map Grid.ofRows
private theorem box27919_12_gram32_left_eq : splitChild? row27919Orientation.signs box27919_12_gram32_run0 0 0 1 7 (-87463589881359) false = box27919_12_gram32_left := by decide +kernel

private def box27919_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram32_run0 0 0 1 7 (-87463589881359) true).map Grid.toRows)
private def box27919_12_gram32_right : Option (Grid 12) := box27919_12_gram32_rightRows.map Grid.ofRows
private theorem box27919_12_gram32_right_eq : splitChild? row27919Orientation.signs box27919_12_gram32_run0 0 0 1 7 (-87463589881359) true = box27919_12_gram32_right := by decide +kernel

private def box27919_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram32_left.bind (run row27919Orientation.signs 28 0x32a5a395a574a764a793a59352739753a543a3627632a29164815341327063b9b375a19491732173975394539253b7815471537143717031))).map Grid.toRows)
private def box27919_12_gram33_run0 : Option (Grid 12) := box27919_12_gram33_run0Rows.map Grid.ofRows
private theorem box27919_12_gram33_run0_eq : (box27919_12_gram32_left.bind (run row27919Orientation.signs 28 0x32a5a395a574a764a793a59352739753a543a3627632a29164815341327063b9b375a19491732173975394539253b7815471537143717031)) = box27919_12_gram33_run0 := by decide +kernel

private theorem box27919_12_gram33_run : box27919_12_gram32_left.bind (run row27919Orientation.signs 28 0x32a5a395a574a764a793a59352739753a543a3627632a29164815341327063b9b375a19491732173975394539253b7815471537143717031) = box27919_12_gram33_run0 :=
  box27919_12_gram33_run0_eq

def box27919_12_gram33 : Tree 12 := .close 28 0x32a5a395a574a764a793a59352739753a543a3627632a29164815341327063b9b375a19491732173975394539253b7815471537143717031
private theorem box27919_12_gram33_checked : box27919_12_gram33.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram33_run (by decide +kernel)

private def box27919_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram32_right.bind (run row27919Orientation.signs 32 0x732032b9b28792a6a295b375a574a27496738273975392537632a791b78153414231327063b9b375a19452739173817321739753945394715471537143717031))).map Grid.toRows)
private def box27919_12_gram34_run0 : Option (Grid 12) := box27919_12_gram34_run0Rows.map Grid.ofRows
private theorem box27919_12_gram34_run0_eq : (box27919_12_gram32_right.bind (run row27919Orientation.signs 32 0x732032b9b28792a6a295b375a574a27496738273975392537632a791b78153414231327063b9b375a19452739173817321739753945394715471537143717031)) = box27919_12_gram34_run0 := by decide +kernel

private theorem box27919_12_gram34_run : box27919_12_gram32_right.bind (run row27919Orientation.signs 32 0x732032b9b28792a6a295b375a574a27496738273975392537632a791b78153414231327063b9b375a19452739173817321739753945394715471537143717031) = box27919_12_gram34_run0 :=
  box27919_12_gram34_run0_eq

def box27919_12_gram34 : Tree 12 := .close 32 0x732032b9b28792a6a295b375a574a27496738273975392537632a791b78153414231327063b9b375a19452739173817321739753945394715471537143717031
private theorem box27919_12_gram34_checked : box27919_12_gram34.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram34_run (by decide +kernel)

def box27919_12_gram32 : Tree 12 := .split 14 0x638792b6a2767632b781327063b9b287967382738173617376327031 1 7 (-87463589881359) box27919_12_gram33 box27919_12_gram34
private theorem box27919_12_gram32_checked : box27919_12_gram32.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram32_run box27919_12_gram32_left_eq box27919_12_gram32_right_eq box27919_12_gram33_checked box27919_12_gram34_checked

def box27919_12_gram30 : Tree 12 := .split 24 0x63b963879673763263b9b3529681b3756184987352739173975376536152b78184715341327063878173547143717031 3 7 (32239527199579) box27919_12_gram31 box27919_12_gram32
private theorem box27919_12_gram30_checked : box27919_12_gram30.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram30_run box27919_12_gram30_left_eq box27919_12_gram30_right_eq box27919_12_gram31_checked box27919_12_gram32_checked

private def box27919_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram29_right.bind (run row27919Orientation.signs 22 0x63b99673763263b96387b3529681768161b8b375618452739173b78153413270817397535471537143717031))).map Grid.toRows)
private def box27919_12_gram35_run0 : Option (Grid 12) := box27919_12_gram35_run0Rows.map Grid.ofRows
private theorem box27919_12_gram35_run0_eq : (box27919_12_gram29_right.bind (run row27919Orientation.signs 22 0x63b99673763263b96387b3529681768161b8b375618452739173b78153413270817397535471537143717031)) = box27919_12_gram35_run0 := by decide +kernel

private theorem box27919_12_gram35_run : box27919_12_gram29_right.bind (run row27919Orientation.signs 22 0x63b99673763263b96387b3529681768161b8b375618452739173b78153413270817397535471537143717031) = box27919_12_gram35_run0 :=
  box27919_12_gram35_run0_eq

private def box27919_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram35_run0 0 0 3 7 (32239527199579) false).map Grid.toRows)
private def box27919_12_gram35_left : Option (Grid 12) := box27919_12_gram35_leftRows.map Grid.ofRows
private theorem box27919_12_gram35_left_eq : splitChild? row27919Orientation.signs box27919_12_gram35_run0 0 0 3 7 (32239527199579) false = box27919_12_gram35_left := by decide +kernel

private def box27919_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram35_run0 0 0 3 7 (32239527199579) true).map Grid.toRows)
private def box27919_12_gram35_right : Option (Grid 12) := box27919_12_gram35_rightRows.map Grid.ofRows
private theorem box27919_12_gram35_right_eq : splitChild? row27919Orientation.signs box27919_12_gram35_run0 0 0 3 7 (32239527199579) true = box27919_12_gram35_right := by decide +kernel

private def box27919_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram35_left.bind (run row27919Orientation.signs 32 0x32b992a6a295b375a574a764b7839673b39297327632648163b96387b28792a6a796a276b375b78396738273617397539253b352b73276325341327063b96387b375b783967352737632437170313270))).map Grid.toRows)
private def box27919_12_gram36_run0 : Option (Grid 12) := box27919_12_gram36_run0Rows.map Grid.ofRows
private theorem box27919_12_gram36_run0_eq : (box27919_12_gram35_left.bind (run row27919Orientation.signs 32 0x32b992a6a295b375a574a764b7839673b39297327632648163b96387b28792a6a796a276b375b78396738273617397539253b352b73276325341327063b96387b375b783967352737632437170313270)) = box27919_12_gram36_run0 := by decide +kernel

private def box27919_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram36_run0.bind (run row27919Orientation.signs 8 0x32b992a6a295b375a574a764b7839673))).map Grid.toRows)
private def box27919_12_gram36_run32 : Option (Grid 12) := box27919_12_gram36_run32Rows.map Grid.ofRows
private theorem box27919_12_gram36_run32_eq : (box27919_12_gram36_run0.bind (run row27919Orientation.signs 8 0x32b992a6a295b375a574a764b7839673)) = box27919_12_gram36_run32 := by decide +kernel

private theorem box27919_12_gram36_run : box27919_12_gram35_left.bind (run row27919Orientation.signs 40 0x32b992a6a295b375a574a764b7839673b39297327632648163b96387b28792a6a796a276b375b78396738273617397539253b352b73276325341327063b96387b375b783967352737632437170313270) = box27919_12_gram36_run32 :=
  run_from_eq row27919Orientation.signs 32 8 0x32b992a6a295b375a574a764b7839673b39297327632648163b96387b28792a6a796a276b375b78396738273617397539253b352b73276325341327063b96387b375b783967352737632437170313270 box27919_12_gram36_run0_eq (box27919_12_gram36_run32_eq)

def box27919_12_gram36 : Tree 12 := .close 40 0x32b992a6a295b375a574a764b7839673b39297327632648163b96387b28792a6a796a276b375b78396738273617397539253b352b73276325341327063b96387b375b783967352737632437170313270
private theorem box27919_12_gram36_checked : box27919_12_gram36.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram36_run (by decide +kernel)

private def box27919_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram35_right.bind (run row27919Orientation.signs 32 0xb783b753b39292a6a295a574a274a7939673a352763263976387b28792a6a276b375a57496737632a791b781a1949450527391735073975392539053b1525341423140313270639782738173217350739753763243717031))).map Grid.toRows)
private def box27919_12_gram37_run0 : Option (Grid 12) := box27919_12_gram37_run0Rows.map Grid.ofRows
private theorem box27919_12_gram37_run0_eq : (box27919_12_gram35_right.bind (run row27919Orientation.signs 32 0xb783b753b39292a6a295a574a274a7939673a352763263976387b28792a6a276b375a57496737632a791b781a1949450527391735073975392539053b1525341423140313270639782738173217350739753763243717031)) = box27919_12_gram37_run0 := by decide +kernel

private def box27919_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram37_run0.bind (run row27919Orientation.signs 12 0xb783b753b39292a6a295a574a274a7939673a35276326397))).map Grid.toRows)
private def box27919_12_gram37_run32 : Option (Grid 12) := box27919_12_gram37_run32Rows.map Grid.ofRows
private theorem box27919_12_gram37_run32_eq : (box27919_12_gram37_run0.bind (run row27919Orientation.signs 12 0xb783b753b39292a6a295a574a274a7939673a35276326397)) = box27919_12_gram37_run32 := by decide +kernel

private theorem box27919_12_gram37_run : box27919_12_gram35_right.bind (run row27919Orientation.signs 44 0xb783b753b39292a6a295a574a274a7939673a352763263976387b28792a6a276b375a57496737632a791b781a1949450527391735073975392539053b1525341423140313270639782738173217350739753763243717031) = box27919_12_gram37_run32 :=
  run_from_eq row27919Orientation.signs 32 12 0xb783b753b39292a6a295a574a274a7939673a352763263976387b28792a6a276b375a57496737632a791b781a1949450527391735073975392539053b1525341423140313270639782738173217350739753763243717031 box27919_12_gram37_run0_eq (box27919_12_gram37_run32_eq)

def box27919_12_gram37 : Tree 12 := .close 44 0xb783b753b39292a6a295a574a274a7939673a352763263976387b28792a6a276b375a57496737632a791b781a1949450527391735073975392539053b1525341423140313270639782738173217350739753763243717031
private theorem box27919_12_gram37_checked : box27919_12_gram37.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram37_run (by decide +kernel)

def box27919_12_gram35 : Tree 12 := .split 22 0x63b99673763263b96387b3529681768161b8b375618452739173b78153413270817397535471537143717031 3 7 (32239527199579) box27919_12_gram36 box27919_12_gram37
private theorem box27919_12_gram35_checked : box27919_12_gram35.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram35_run box27919_12_gram35_left_eq box27919_12_gram35_right_eq box27919_12_gram36_checked box27919_12_gram37_checked

def box27919_12_gram29 : Tree 12 := .split 0 0x0 1 7 (-81929460027095) box27919_12_gram30 box27919_12_gram35
private theorem box27919_12_gram29_checked : box27919_12_gram29.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram29_run box27919_12_gram29_left_eq box27919_12_gram29_right_eq box27919_12_gram30_checked box27919_12_gram35_checked

private theorem box27919_12_gram38_run : box27919_12_gram28_right.bind (run row27919Orientation.signs 0 0x0) = box27919_12_gram28_right :=
  run_from_zero row27919Orientation.signs 0 box27919_12_gram28_right

private def box27919_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram28_right 0 0 1 7 (-81929460027095) false).map Grid.toRows)
private def box27919_12_gram38_left : Option (Grid 12) := box27919_12_gram38_leftRows.map Grid.ofRows
private theorem box27919_12_gram38_left_eq : splitChild? row27919Orientation.signs box27919_12_gram28_right 0 0 1 7 (-81929460027095) false = box27919_12_gram38_left := by decide +kernel

private def box27919_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram28_right 0 0 1 7 (-81929460027095) true).map Grid.toRows)
private def box27919_12_gram38_right : Option (Grid 12) := box27919_12_gram38_rightRows.map Grid.ofRows
private theorem box27919_12_gram38_right_eq : splitChild? row27919Orientation.signs box27919_12_gram28_right 0 0 1 7 (-81929460027095) true = box27919_12_gram38_right := by decide +kernel

private def box27919_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram38_left.bind (run row27919Orientation.signs 5 0x85718541817354717031))).map Grid.toRows)
private def box27919_12_gram39_run0 : Option (Grid 12) := box27919_12_gram39_run0Rows.map Grid.ofRows
private theorem box27919_12_gram39_run0_eq : (box27919_12_gram38_left.bind (run row27919Orientation.signs 5 0x85718541817354717031)) = box27919_12_gram39_run0 := by decide +kernel

private theorem box27919_12_gram39_run : box27919_12_gram38_left.bind (run row27919Orientation.signs 5 0x85718541817354717031) = box27919_12_gram39_run0 :=
  box27919_12_gram39_run0_eq

private def box27919_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram39_run0 0 0 3 7 (43542258629821) false).map Grid.toRows)
private def box27919_12_gram39_left : Option (Grid 12) := box27919_12_gram39_leftRows.map Grid.ofRows
private theorem box27919_12_gram39_left_eq : splitChild? row27919Orientation.signs box27919_12_gram39_run0 0 0 3 7 (43542258629821) false = box27919_12_gram39_left := by decide +kernel

private def box27919_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram39_run0 0 0 3 7 (43542258629821) true).map Grid.toRows)
private def box27919_12_gram39_right : Option (Grid 12) := box27919_12_gram39_rightRows.map Grid.ofRows
private theorem box27919_12_gram39_right_eq : splitChild? row27919Orientation.signs box27919_12_gram39_run0 0 0 3 7 (43542258629821) true = box27919_12_gram39_right := by decide +kernel

private def box27919_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram39_left.bind (run row27919Orientation.signs 32 0x639760b276326397b0849673763263b96387b47596817681b387b785b28561849873857382735273917398539753b3526152847153414231403132705273817321738073437170313270))).map Grid.toRows)
private def box27919_12_gram40_run0 : Option (Grid 12) := box27919_12_gram40_run0Rows.map Grid.ofRows
private theorem box27919_12_gram40_run0_eq : (box27919_12_gram39_left.bind (run row27919Orientation.signs 32 0x639760b276326397b0849673763263b96387b47596817681b387b785b28561849873857382735273917398539753b3526152847153414231403132705273817321738073437170313270)) = box27919_12_gram40_run0 := by decide +kernel

private def box27919_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram40_run0.bind (run row27919Orientation.signs 5 0x639760b276326397b084))).map Grid.toRows)
private def box27919_12_gram40_run32 : Option (Grid 12) := box27919_12_gram40_run32Rows.map Grid.ofRows
private theorem box27919_12_gram40_run32_eq : (box27919_12_gram40_run0.bind (run row27919Orientation.signs 5 0x639760b276326397b084)) = box27919_12_gram40_run32 := by decide +kernel

private theorem box27919_12_gram40_run : box27919_12_gram39_left.bind (run row27919Orientation.signs 37 0x639760b276326397b0849673763263b96387b47596817681b387b785b28561849873857382735273917398539753b3526152847153414231403132705273817321738073437170313270) = box27919_12_gram40_run32 :=
  run_from_eq row27919Orientation.signs 32 5 0x639760b276326397b0849673763263b96387b47596817681b387b785b28561849873857382735273917398539753b3526152847153414231403132705273817321738073437170313270 box27919_12_gram40_run0_eq (box27919_12_gram40_run32_eq)

private def box27919_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram40_run32 0 0 1 7 (-87463589881359) false).map Grid.toRows)
private def box27919_12_gram40_left : Option (Grid 12) := box27919_12_gram40_leftRows.map Grid.ofRows
private theorem box27919_12_gram40_left_eq : splitChild? row27919Orientation.signs box27919_12_gram40_run32 0 0 1 7 (-87463589881359) false = box27919_12_gram40_left := by decide +kernel

private def box27919_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram40_run32 0 0 1 7 (-87463589881359) true).map Grid.toRows)
private def box27919_12_gram40_right : Option (Grid 12) := box27919_12_gram40_rightRows.map Grid.ofRows
private theorem box27919_12_gram40_right_eq : splitChild? row27919Orientation.signs box27919_12_gram40_run32 0 0 1 7 (-87463589881359) true = box27919_12_gram40_right := by decide +kernel

private def box27919_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram40_left.bind (run row27919Orientation.signs 23 0xa592a532a321213092a532a5a395a295a574a274a1749253a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_12_gram41_run0 : Option (Grid 12) := box27919_12_gram41_run0Rows.map Grid.ofRows
private theorem box27919_12_gram41_run0_eq : (box27919_12_gram40_left.bind (run row27919Orientation.signs 23 0xa592a532a321213092a532a5a395a295a574a274a1749253a79153413270a1949173975394535471537143717031)) = box27919_12_gram41_run0 := by decide +kernel

private theorem box27919_12_gram41_run : box27919_12_gram40_left.bind (run row27919Orientation.signs 23 0xa592a532a321213092a532a5a395a295a574a274a1749253a79153413270a1949173975394535471537143717031) = box27919_12_gram41_run0 :=
  box27919_12_gram41_run0_eq

def box27919_12_gram41 : Tree 12 := .close 23 0xa592a532a321213092a532a5a395a295a574a274a1749253a79153413270a1949173975394535471537143717031
private theorem box27919_12_gram41_checked : box27919_12_gram41.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram41_run (by decide +kernel)

private def box27919_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram40_right.bind (run row27919Orientation.signs 32 0xb783b753b392b2503297b38792a6a295b785b084a574a274a7649673857352735073975392537632a79164818471534150414031637042703270639792b6b475a1945273917381736173807360739753945376325471537143717031))).map Grid.toRows)
private def box27919_12_gram42_run0 : Option (Grid 12) := box27919_12_gram42_run0Rows.map Grid.ofRows
private theorem box27919_12_gram42_run0_eq : (box27919_12_gram40_right.bind (run row27919Orientation.signs 32 0xb783b753b392b2503297b38792a6a295b785b084a574a274a7649673857352735073975392537632a79164818471534150414031637042703270639792b6b475a1945273917381736173807360739753945376325471537143717031)) = box27919_12_gram42_run0 := by decide +kernel

private def box27919_12_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram42_run0.bind (run row27919Orientation.signs 14 0xb783b753b392b2503297b38792a6a295b785b084a574a274a7649673))).map Grid.toRows)
private def box27919_12_gram42_run32 : Option (Grid 12) := box27919_12_gram42_run32Rows.map Grid.ofRows
private theorem box27919_12_gram42_run32_eq : (box27919_12_gram42_run0.bind (run row27919Orientation.signs 14 0xb783b753b392b2503297b38792a6a295b785b084a574a274a7649673)) = box27919_12_gram42_run32 := by decide +kernel

private theorem box27919_12_gram42_run : box27919_12_gram40_right.bind (run row27919Orientation.signs 46 0xb783b753b392b2503297b38792a6a295b785b084a574a274a7649673857352735073975392537632a79164818471534150414031637042703270639792b6b475a1945273917381736173807360739753945376325471537143717031) = box27919_12_gram42_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0xb783b753b392b2503297b38792a6a295b785b084a574a274a7649673857352735073975392537632a79164818471534150414031637042703270639792b6b475a1945273917381736173807360739753945376325471537143717031 box27919_12_gram42_run0_eq (box27919_12_gram42_run32_eq)

def box27919_12_gram42 : Tree 12 := .close 46 0xb783b753b392b2503297b38792a6a295b785b084a574a274a7649673857352735073975392537632a79164818471534150414031637042703270639792b6b475a1945273917381736173807360739753945376325471537143717031
private theorem box27919_12_gram42_checked : box27919_12_gram42.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram42_run (by decide +kernel)

def box27919_12_gram40 : Tree 12 := .split 37 0x639760b276326397b0849673763263b96387b47596817681b387b785b28561849873857382735273917398539753b3526152847153414231403132705273817321738073437170313270 1 7 (-87463589881359) box27919_12_gram41 box27919_12_gram42
private theorem box27919_12_gram40_checked : box27919_12_gram40.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram40_run box27919_12_gram40_left_eq box27919_12_gram40_right_eq box27919_12_gram41_checked box27919_12_gram42_checked

private def box27919_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram39_right.bind (run row27919Orientation.signs 31 0x63b9967360b26387b0847632768163b9b475b3759681b387b785b28563846184987385738273917398539753615284715341403132708173807343717031))).map Grid.toRows)
private def box27919_12_gram43_run0 : Option (Grid 12) := box27919_12_gram43_run0Rows.map Grid.ofRows
private theorem box27919_12_gram43_run0_eq : (box27919_12_gram39_right.bind (run row27919Orientation.signs 31 0x63b9967360b26387b0847632768163b9b475b3759681b387b785b28563846184987385738273917398539753615284715341403132708173807343717031)) = box27919_12_gram43_run0 := by decide +kernel

private theorem box27919_12_gram43_run : box27919_12_gram39_right.bind (run row27919Orientation.signs 31 0x63b9967360b26387b0847632768163b9b475b3759681b387b785b28563846184987385738273917398539753615284715341403132708173807343717031) = box27919_12_gram43_run0 :=
  box27919_12_gram43_run0_eq

private def box27919_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram43_run0 0 0 1 7 (-87463589881359) false).map Grid.toRows)
private def box27919_12_gram43_left : Option (Grid 12) := box27919_12_gram43_leftRows.map Grid.ofRows
private theorem box27919_12_gram43_left_eq : splitChild? row27919Orientation.signs box27919_12_gram43_run0 0 0 1 7 (-87463589881359) false = box27919_12_gram43_left := by decide +kernel

private def box27919_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram43_run0 0 0 1 7 (-87463589881359) true).map Grid.toRows)
private def box27919_12_gram43_right : Option (Grid 12) := box27919_12_gram43_rightRows.map Grid.ofRows
private theorem box27919_12_gram43_right_eq : splitChild? row27919Orientation.signs box27919_12_gram43_run0 0 0 1 7 (-87463589881359) true = box27919_12_gram43_right := by decide +kernel

private def box27919_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram43_left.bind (run row27919Orientation.signs 32 0x52a3a5935273a253a54395b2a592a352b29092a632a5a395b285b084a574a2749083987385738273527397539253a79184715341423140319670327060b9b475a194b0849083527391738173217380739853975394537632b7815471537143717031))).map Grid.toRows)
private def box27919_12_gram44_run0 : Option (Grid 12) := box27919_12_gram44_run0Rows.map Grid.ofRows
private theorem box27919_12_gram44_run0_eq : (box27919_12_gram43_left.bind (run row27919Orientation.signs 32 0x52a3a5935273a253a54395b2a592a352b29092a632a5a395b285b084a574a2749083987385738273527397539253a79184715341423140319670327060b9b475a194b0849083527391738173217380739853975394537632b7815471537143717031)) = box27919_12_gram44_run0 := by decide +kernel

private def box27919_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram44_run0.bind (run row27919Orientation.signs 17 0x52a3a5935273a253a54395b2a592a352b29092a632a5a395b285b084a574a2749083))).map Grid.toRows)
private def box27919_12_gram44_run32 : Option (Grid 12) := box27919_12_gram44_run32Rows.map Grid.ofRows
private theorem box27919_12_gram44_run32_eq : (box27919_12_gram44_run0.bind (run row27919Orientation.signs 17 0x52a3a5935273a253a54395b2a592a352b29092a632a5a395b285b084a574a2749083)) = box27919_12_gram44_run32 := by decide +kernel

private theorem box27919_12_gram44_run : box27919_12_gram43_left.bind (run row27919Orientation.signs 49 0x52a3a5935273a253a54395b2a592a352b29092a632a5a395b285b084a574a2749083987385738273527397539253a79184715341423140319670327060b9b475a194b0849083527391738173217380739853975394537632b7815471537143717031) = box27919_12_gram44_run32 :=
  run_from_eq row27919Orientation.signs 32 17 0x52a3a5935273a253a54395b2a592a352b29092a632a5a395b285b084a574a2749083987385738273527397539253a79184715341423140319670327060b9b475a194b0849083527391738173217380739853975394537632b7815471537143717031 box27919_12_gram44_run0_eq (box27919_12_gram44_run32_eq)

def box27919_12_gram44 : Tree 12 := .close 49 0x52a3a5935273a253a54395b2a592a352b29092a632a5a395b285b084a574a2749083987385738273527397539253a79184715341423140319670327060b9b475a194b0849083527391738173217380739853975394537632b7815471537143717031
private theorem box27919_12_gram44_checked : box27919_12_gram44.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram44_run (by decide +kernel)

private def box27919_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram43_right.bind (run row27919Orientation.signs 32 0x32a5a395a574a274a764a754a793a593a3527632a291648142316370639792a6a276a574a1749673527361732173975392537632a791534132706397a1945273917381739753945376325471537143717031))).map Grid.toRows)
private def box27919_12_gram45_run0 : Option (Grid 12) := box27919_12_gram45_run0Rows.map Grid.ofRows
private theorem box27919_12_gram45_run0_eq : (box27919_12_gram43_right.bind (run row27919Orientation.signs 32 0x32a5a395a574a274a764a754a793a593a3527632a291648142316370639792a6a276a574a1749673527361732173975392537632a791534132706397a1945273917381739753945376325471537143717031)) = box27919_12_gram45_run0 := by decide +kernel

private def box27919_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram45_run0.bind (run row27919Orientation.signs 9 0x32a5a395a574a274a764a754a793a593a352))).map Grid.toRows)
private def box27919_12_gram45_run32 : Option (Grid 12) := box27919_12_gram45_run32Rows.map Grid.ofRows
private theorem box27919_12_gram45_run32_eq : (box27919_12_gram45_run0.bind (run row27919Orientation.signs 9 0x32a5a395a574a274a764a754a793a593a352)) = box27919_12_gram45_run32 := by decide +kernel

private theorem box27919_12_gram45_run : box27919_12_gram43_right.bind (run row27919Orientation.signs 41 0x32a5a395a574a274a764a754a793a593a3527632a291648142316370639792a6a276a574a1749673527361732173975392537632a791534132706397a1945273917381739753945376325471537143717031) = box27919_12_gram45_run32 :=
  run_from_eq row27919Orientation.signs 32 9 0x32a5a395a574a274a764a754a793a593a3527632a291648142316370639792a6a276a574a1749673527361732173975392537632a791534132706397a1945273917381739753945376325471537143717031 box27919_12_gram45_run0_eq (box27919_12_gram45_run32_eq)

def box27919_12_gram45 : Tree 12 := .close 41 0x32a5a395a574a274a764a754a793a593a3527632a291648142316370639792a6a276a574a1749673527361732173975392537632a791534132706397a1945273917381739753945376325471537143717031
private theorem box27919_12_gram45_checked : box27919_12_gram45.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram45_run (by decide +kernel)

def box27919_12_gram43 : Tree 12 := .split 31 0x63b9967360b26387b0847632768163b9b475b3759681b387b785b28563846184987385738273917398539753615284715341403132708173807343717031 1 7 (-87463589881359) box27919_12_gram44 box27919_12_gram45
private theorem box27919_12_gram43_checked : box27919_12_gram43.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram43_run box27919_12_gram43_left_eq box27919_12_gram43_right_eq box27919_12_gram44_checked box27919_12_gram45_checked

def box27919_12_gram39 : Tree 12 := .split 5 0x85718541817354717031 3 7 (43542258629821) box27919_12_gram40 box27919_12_gram43
private theorem box27919_12_gram39_checked : box27919_12_gram39.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram39_run box27919_12_gram39_left_eq box27919_12_gram39_right_eq box27919_12_gram40_checked box27919_12_gram43_checked

private def box27919_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram38_right.bind (run row27919Orientation.signs 3 0x857185418173))).map Grid.toRows)
private def box27919_12_gram46_run0 : Option (Grid 12) := box27919_12_gram46_run0Rows.map Grid.ofRows
private theorem box27919_12_gram46_run0_eq : (box27919_12_gram38_right.bind (run row27919Orientation.signs 3 0x857185418173)) = box27919_12_gram46_run0 := by decide +kernel

private theorem box27919_12_gram46_run : box27919_12_gram38_right.bind (run row27919Orientation.signs 3 0x857185418173) = box27919_12_gram46_run0 :=
  box27919_12_gram46_run0_eq

private def box27919_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram46_run0 0 0 3 7 (43542258629821) false).map Grid.toRows)
private def box27919_12_gram46_left : Option (Grid 12) := box27919_12_gram46_leftRows.map Grid.ofRows
private theorem box27919_12_gram46_left_eq : splitChild? row27919Orientation.signs box27919_12_gram46_run0 0 0 3 7 (43542258629821) false = box27919_12_gram46_left := by decide +kernel

private def box27919_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram46_run0 0 0 3 7 (43542258629821) true).map Grid.toRows)
private def box27919_12_gram46_right : Option (Grid 12) := box27919_12_gram46_rightRows.map Grid.ofRows
private theorem box27919_12_gram46_right_eq : splitChild? row27919Orientation.signs box27919_12_gram46_run0 0 0 3 7 (43542258629821) true = box27919_12_gram46_right := by decide +kernel

private def box27919_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram46_left.bind (run row27919Orientation.signs 32 0x63977632639760b276326397b08476326397b287b47596737632b781945063b9b3876387b15296817681b78561849873857382739173217350739753b352615284715341403132708173807343717031))).map Grid.toRows)
private def box27919_12_gram47_run0 : Option (Grid 12) := box27919_12_gram47_run0Rows.map Grid.ofRows
private theorem box27919_12_gram47_run0_eq : (box27919_12_gram46_left.bind (run row27919Orientation.signs 32 0x63977632639760b276326397b08476326397b287b47596737632b781945063b9b3876387b15296817681b78561849873857382739173217350739753b352615284715341403132708173807343717031)) = box27919_12_gram47_run0 := by decide +kernel

private def box27919_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram47_run0.bind (run row27919Orientation.signs 8 0x63977632639760b276326397b0847632))).map Grid.toRows)
private def box27919_12_gram47_run32 : Option (Grid 12) := box27919_12_gram47_run32Rows.map Grid.ofRows
private theorem box27919_12_gram47_run32_eq : (box27919_12_gram47_run0.bind (run row27919Orientation.signs 8 0x63977632639760b276326397b0847632)) = box27919_12_gram47_run32 := by decide +kernel

private theorem box27919_12_gram47_run : box27919_12_gram46_left.bind (run row27919Orientation.signs 40 0x63977632639760b276326397b08476326397b287b47596737632b781945063b9b3876387b15296817681b78561849873857382739173217350739753b352615284715341403132708173807343717031) = box27919_12_gram47_run32 :=
  run_from_eq row27919Orientation.signs 32 8 0x63977632639760b276326397b08476326397b287b47596737632b781945063b9b3876387b15296817681b78561849873857382739173217350739753b352615284715341403132708173807343717031 box27919_12_gram47_run0_eq (box27919_12_gram47_run32_eq)

private def box27919_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram47_run32 0 0 1 7 (-76395330172831) false).map Grid.toRows)
private def box27919_12_gram47_left : Option (Grid 12) := box27919_12_gram47_leftRows.map Grid.ofRows
private theorem box27919_12_gram47_left_eq : splitChild? row27919Orientation.signs box27919_12_gram47_run32 0 0 1 7 (-76395330172831) false = box27919_12_gram47_left := by decide +kernel

private def box27919_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram47_run32 0 0 1 7 (-76395330172831) true).map Grid.toRows)
private def box27919_12_gram47_right : Option (Grid 12) := box27919_12_gram47_rightRows.map Grid.ofRows
private theorem box27919_12_gram47_right_eq : splitChild? row27919Orientation.signs box27919_12_gram47_run32 0 0 1 7 (-76395330172831) true = box27919_12_gram47_right := by decide +kernel

private def box27919_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram47_left.bind (run row27919Orientation.signs 32 0x32a5a395a295a574a764a79395739253a35297327632a2916481639792a6a276a574a174a7649673527391736173217397537632a7916481534163703270639791738173617397539253a14376325471537143717031))).map Grid.toRows)
private def box27919_12_gram48_run0 : Option (Grid 12) := box27919_12_gram48_run0Rows.map Grid.ofRows
private theorem box27919_12_gram48_run0_eq : (box27919_12_gram47_left.bind (run row27919Orientation.signs 32 0x32a5a395a295a574a764a79395739253a35297327632a2916481639792a6a276a574a174a7649673527391736173217397537632a7916481534163703270639791738173617397539253a14376325471537143717031)) = box27919_12_gram48_run0 := by decide +kernel

private def box27919_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram48_run0.bind (run row27919Orientation.signs 11 0x32a5a395a295a574a764a79395739253a35297327632))).map Grid.toRows)
private def box27919_12_gram48_run32 : Option (Grid 12) := box27919_12_gram48_run32Rows.map Grid.ofRows
private theorem box27919_12_gram48_run32_eq : (box27919_12_gram48_run0.bind (run row27919Orientation.signs 11 0x32a5a395a295a574a764a79395739253a35297327632)) = box27919_12_gram48_run32 := by decide +kernel

private theorem box27919_12_gram48_run : box27919_12_gram47_left.bind (run row27919Orientation.signs 43 0x32a5a395a295a574a764a79395739253a35297327632a2916481639792a6a276a574a174a7649673527391736173217397537632a7916481534163703270639791738173617397539253a14376325471537143717031) = box27919_12_gram48_run32 :=
  run_from_eq row27919Orientation.signs 32 11 0x32a5a395a295a574a764a79395739253a35297327632a2916481639792a6a276a574a174a7649673527391736173217397537632a7916481534163703270639791738173617397539253a14376325471537143717031 box27919_12_gram48_run0_eq (box27919_12_gram48_run32_eq)

def box27919_12_gram48 : Tree 12 := .close 43 0x32a5a395a295a574a764a79395739253a35297327632a2916481639792a6a276a574a174a7649673527391736173217397537632a7916481534163703270639791738173617397539253a14376325471537143717031
private theorem box27919_12_gram48_checked : box27919_12_gram48.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram48_run (by decide +kernel)

private def box27919_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram47_right.bind (run row27919Orientation.signs 32 0xb873b753b392b790b2509720b38792a6a295b785a265b084a574a76496738573657350739753925390537632a7916481847153415041403163703270639792a6a276b475a19496735273917381736173807360739753945376325471537143717031))).map Grid.toRows)
private def box27919_12_gram49_run0 : Option (Grid 12) := box27919_12_gram49_run0Rows.map Grid.ofRows
private theorem box27919_12_gram49_run0_eq : (box27919_12_gram47_right.bind (run row27919Orientation.signs 32 0xb873b753b392b790b2509720b38792a6a295b785a265b084a574a76496738573657350739753925390537632a7916481847153415041403163703270639792a6a276b475a19496735273917381736173807360739753945376325471537143717031)) = box27919_12_gram49_run0 := by decide +kernel

private def box27919_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram49_run0.bind (run row27919Orientation.signs 17 0xb873b753b392b790b2509720b38792a6a295b785a265b084a574a764967385736573))).map Grid.toRows)
private def box27919_12_gram49_run32 : Option (Grid 12) := box27919_12_gram49_run32Rows.map Grid.ofRows
private theorem box27919_12_gram49_run32_eq : (box27919_12_gram49_run0.bind (run row27919Orientation.signs 17 0xb873b753b392b790b2509720b38792a6a295b785a265b084a574a764967385736573)) = box27919_12_gram49_run32 := by decide +kernel

private theorem box27919_12_gram49_run : box27919_12_gram47_right.bind (run row27919Orientation.signs 49 0xb873b753b392b790b2509720b38792a6a295b785a265b084a574a76496738573657350739753925390537632a7916481847153415041403163703270639792a6a276b475a19496735273917381736173807360739753945376325471537143717031) = box27919_12_gram49_run32 :=
  run_from_eq row27919Orientation.signs 32 17 0xb873b753b392b790b2509720b38792a6a295b785a265b084a574a76496738573657350739753925390537632a7916481847153415041403163703270639792a6a276b475a19496735273917381736173807360739753945376325471537143717031 box27919_12_gram49_run0_eq (box27919_12_gram49_run32_eq)

def box27919_12_gram49 : Tree 12 := .close 49 0xb873b753b392b790b2509720b38792a6a295b785a265b084a574a76496738573657350739753925390537632a7916481847153415041403163703270639792a6a276b475a19496735273917381736173807360739753945376325471537143717031
private theorem box27919_12_gram49_checked : box27919_12_gram49.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram49_run (by decide +kernel)

def box27919_12_gram47 : Tree 12 := .split 40 0x63977632639760b276326397b08476326397b287b47596737632b781945063b9b3876387b15296817681b78561849873857382739173217350739753b352615284715341403132708173807343717031 1 7 (-76395330172831) box27919_12_gram48 box27919_12_gram49
private theorem box27919_12_gram47_checked : box27919_12_gram47.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram47_run box27919_12_gram47_left_eq box27919_12_gram47_right_eq box27919_12_gram48_checked box27919_12_gram49_checked

private def box27919_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram46_right.bind (run row27919Orientation.signs 32 0x6397763263977632639760b276326397b08496736387b475763263b9b35296817681b387b785b285618498738573827352739173985397536372615284715341403132708173807343717031))).map Grid.toRows)
private def box27919_12_gram50_run0 : Option (Grid 12) := box27919_12_gram50_run0Rows.map Grid.ofRows
private theorem box27919_12_gram50_run0_eq : (box27919_12_gram46_right.bind (run row27919Orientation.signs 32 0x6397763263977632639760b276326397b08496736387b475763263b9b35296817681b387b785b285618498738573827352739173985397536372615284715341403132708173807343717031)) = box27919_12_gram50_run0 := by decide +kernel

private def box27919_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram50_run0.bind (run row27919Orientation.signs 6 0x6397763263977632639760b2))).map Grid.toRows)
private def box27919_12_gram50_run32 : Option (Grid 12) := box27919_12_gram50_run32Rows.map Grid.ofRows
private theorem box27919_12_gram50_run32_eq : (box27919_12_gram50_run0.bind (run row27919Orientation.signs 6 0x6397763263977632639760b2)) = box27919_12_gram50_run32 := by decide +kernel

private theorem box27919_12_gram50_run : box27919_12_gram46_right.bind (run row27919Orientation.signs 38 0x6397763263977632639760b276326397b08496736387b475763263b9b35296817681b387b785b285618498738573827352739173985397536372615284715341403132708173807343717031) = box27919_12_gram50_run32 :=
  run_from_eq row27919Orientation.signs 32 6 0x6397763263977632639760b276326397b08496736387b475763263b9b35296817681b387b785b285618498738573827352739173985397536372615284715341403132708173807343717031 box27919_12_gram50_run0_eq (box27919_12_gram50_run32_eq)

private def box27919_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram50_run32 0 0 1 7 (-76395330172831) false).map Grid.toRows)
private def box27919_12_gram50_left : Option (Grid 12) := box27919_12_gram50_leftRows.map Grid.ofRows
private theorem box27919_12_gram50_left_eq : splitChild? row27919Orientation.signs box27919_12_gram50_run32 0 0 1 7 (-76395330172831) false = box27919_12_gram50_left := by decide +kernel

private def box27919_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram50_run32 0 0 1 7 (-76395330172831) true).map Grid.toRows)
private def box27919_12_gram50_right : Option (Grid 12) := box27919_12_gram50_rightRows.map Grid.ofRows
private theorem box27919_12_gram50_right_eq : splitChild? row27919Orientation.signs box27919_12_gram50_run32 0 0 1 7 (-76395330172831) true = box27919_12_gram50_right := by decide +kernel

private def box27919_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram50_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a295a574a174a764a79391739253a592a35297327632a2916481639792a6a276a574a174a76496735273917361732173975392537632a79164815341637032706397a19452739173617360739753945376325471537143717031))).map Grid.toRows)
private def box27919_12_gram51_run0 : Option (Grid 12) := box27919_12_gram51_run0Rows.map Grid.ofRows
private theorem box27919_12_gram51_run0_eq : (box27919_12_gram50_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a295a574a174a764a79391739253a592a35297327632a2916481639792a6a276a574a174a76496735273917361732173975392537632a79164815341637032706397a19452739173617360739753945376325471537143717031)) = box27919_12_gram51_run0 := by decide +kernel

private def box27919_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram51_run0.bind (run row27919Orientation.signs 18 0x321021a992a532a5a395a295a574a174a764a79391739253a592a35297327632a2916481))).map Grid.toRows)
private def box27919_12_gram51_run32 : Option (Grid 12) := box27919_12_gram51_run32Rows.map Grid.ofRows
private theorem box27919_12_gram51_run32_eq : (box27919_12_gram51_run0.bind (run row27919Orientation.signs 18 0x321021a992a532a5a395a295a574a174a764a79391739253a592a35297327632a2916481)) = box27919_12_gram51_run32 := by decide +kernel

private theorem box27919_12_gram51_run : box27919_12_gram50_left.bind (run row27919Orientation.signs 50 0x321021a992a532a5a395a295a574a174a764a79391739253a592a35297327632a2916481639792a6a276a574a174a76496735273917361732173975392537632a79164815341637032706397a19452739173617360739753945376325471537143717031) = box27919_12_gram51_run32 :=
  run_from_eq row27919Orientation.signs 32 18 0x321021a992a532a5a395a295a574a174a764a79391739253a592a35297327632a2916481639792a6a276a574a174a76496735273917361732173975392537632a79164815341637032706397a19452739173617360739753945376325471537143717031 box27919_12_gram51_run0_eq (box27919_12_gram51_run32_eq)

def box27919_12_gram51 : Tree 12 := .close 50 0x321021a992a532a5a395a295a574a174a764a79391739253a592a35297327632a2916481639792a6a276a574a174a76496735273917361732173975392537632a79164815341637032706397a19452739173617360739753945376325471537143717031
private theorem box27919_12_gram51_checked : box27919_12_gram51.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram51_run (by decide +kernel)

private def box27919_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram50_right.bind (run row27919Orientation.signs 32 0x32a5a395a574a764a793a592a35297327632a2916471639792a6a276a194a574967352739173617321739753945392537632a791534163703270a19494535471537143717031))).map Grid.toRows)
private def box27919_12_gram52_run0 : Option (Grid 12) := box27919_12_gram52_run0Rows.map Grid.ofRows
private theorem box27919_12_gram52_run0_eq : (box27919_12_gram50_right.bind (run row27919Orientation.signs 32 0x32a5a395a574a764a793a592a35297327632a2916471639792a6a276a194a574967352739173617321739753945392537632a791534163703270a19494535471537143717031)) = box27919_12_gram52_run0 := by decide +kernel

private def box27919_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram52_run0.bind (run row27919Orientation.signs 3 0x32a5a395a574))).map Grid.toRows)
private def box27919_12_gram52_run32 : Option (Grid 12) := box27919_12_gram52_run32Rows.map Grid.ofRows
private theorem box27919_12_gram52_run32_eq : (box27919_12_gram52_run0.bind (run row27919Orientation.signs 3 0x32a5a395a574)) = box27919_12_gram52_run32 := by decide +kernel

private theorem box27919_12_gram52_run : box27919_12_gram50_right.bind (run row27919Orientation.signs 35 0x32a5a395a574a764a793a592a35297327632a2916471639792a6a276a194a574967352739173617321739753945392537632a791534163703270a19494535471537143717031) = box27919_12_gram52_run32 :=
  run_from_eq row27919Orientation.signs 32 3 0x32a5a395a574a764a793a592a35297327632a2916471639792a6a276a194a574967352739173617321739753945392537632a791534163703270a19494535471537143717031 box27919_12_gram52_run0_eq (box27919_12_gram52_run32_eq)

def box27919_12_gram52 : Tree 12 := .close 35 0x32a5a395a574a764a793a592a35297327632a2916471639792a6a276a194a574967352739173617321739753945392537632a791534163703270a19494535471537143717031
private theorem box27919_12_gram52_checked : box27919_12_gram52.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram52_run (by decide +kernel)

def box27919_12_gram50 : Tree 12 := .split 38 0x6397763263977632639760b276326397b08496736387b475763263b9b35296817681b387b785b285618498738573827352739173985397536372615284715341403132708173807343717031 1 7 (-76395330172831) box27919_12_gram51 box27919_12_gram52
private theorem box27919_12_gram50_checked : box27919_12_gram50.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram50_run box27919_12_gram50_left_eq box27919_12_gram50_right_eq box27919_12_gram51_checked box27919_12_gram52_checked

def box27919_12_gram46 : Tree 12 := .split 3 0x857185418173 3 7 (43542258629821) box27919_12_gram47 box27919_12_gram50
private theorem box27919_12_gram46_checked : box27919_12_gram46.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram46_run box27919_12_gram46_left_eq box27919_12_gram46_right_eq box27919_12_gram47_checked box27919_12_gram50_checked

def box27919_12_gram38 : Tree 12 := .split 0 0x0 1 7 (-81929460027095) box27919_12_gram39 box27919_12_gram46
private theorem box27919_12_gram38_checked : box27919_12_gram38.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram38_run box27919_12_gram38_left_eq box27919_12_gram38_right_eq box27919_12_gram39_checked box27919_12_gram46_checked

def box27919_12_gram28 : Tree 12 := .split 2 0x43755471 3 7 (37890892914700) box27919_12_gram29 box27919_12_gram38
theorem box27919_12_gram28_checked : box27919_12_gram28.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram28_run box27919_12_gram28_left_eq box27919_12_gram28_right_eq box27919_12_gram29_checked box27919_12_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
