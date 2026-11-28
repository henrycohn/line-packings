module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds

/-! # Gram checks for row 27919 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27919_13_gram33_run : box27919_13_gram32_left.bind (run row27919Orientation.signs 0 0x0) = box27919_13_gram32_left :=
  run_from_zero row27919Orientation.signs 0 box27919_13_gram32_left

private def box27919_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram32_left 0 0 1 7 (-82387224324217) false).map Grid.toRows)
private def box27919_13_gram33_left : Option (Grid 12) := box27919_13_gram33_leftRows.map Grid.ofRows
private theorem box27919_13_gram33_left_eq : splitChild? row27919Orientation.signs box27919_13_gram32_left 0 0 1 7 (-82387224324217) false = box27919_13_gram33_left := by decide +kernel

private def box27919_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram32_left 0 0 1 7 (-82387224324217) true).map Grid.toRows)
private def box27919_13_gram33_right : Option (Grid 12) := box27919_13_gram33_rightRows.map Grid.ofRows
private theorem box27919_13_gram33_right_eq : splitChild? row27919Orientation.signs box27919_13_gram32_left 0 0 1 7 (-82387224324217) true = box27919_13_gram33_right := by decide +kernel

private def box27919_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram33_left.bind (run row27919Orientation.signs 21 0x63b9967363b96387b35296817681b375618498735273917397536152b781534132708173547143717031))).map Grid.toRows)
private def box27919_13_gram34_run0 : Option (Grid 12) := box27919_13_gram34_run0Rows.map Grid.ofRows
private theorem box27919_13_gram34_run0_eq : (box27919_13_gram33_left.bind (run row27919Orientation.signs 21 0x63b9967363b96387b35296817681b375618498735273917397536152b781534132708173547143717031)) = box27919_13_gram34_run0 := by decide +kernel

private theorem box27919_13_gram34_run : box27919_13_gram33_left.bind (run row27919Orientation.signs 21 0x63b9967363b96387b35296817681b375618498735273917397536152b781534132708173547143717031) = box27919_13_gram34_run0 :=
  box27919_13_gram34_run0_eq

private def box27919_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram34_run0 0 0 3 7 (33283642208252) false).map Grid.toRows)
private def box27919_13_gram34_left : Option (Grid 12) := box27919_13_gram34_leftRows.map Grid.ofRows
private theorem box27919_13_gram34_left_eq : splitChild? row27919Orientation.signs box27919_13_gram34_run0 0 0 3 7 (33283642208252) false = box27919_13_gram34_left := by decide +kernel

private def box27919_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram34_run0 0 0 3 7 (33283642208252) true).map Grid.toRows)
private def box27919_13_gram34_right : Option (Grid 12) := box27919_13_gram34_rightRows.map Grid.ofRows
private theorem box27919_13_gram34_right_eq : splitChild? row27919Orientation.signs box27919_13_gram34_run0 0 0 3 7 (33283642208252) true = box27919_13_gram34_right := by decide +kernel

private def box27919_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram34_left.bind (run row27919Orientation.signs 32 0x90a49073a0629732a29194b0213032b992a6a276b475a17496736073925360b2b052b732763263b96387a796b375b08496737632b7814031327063b96387b287b475b375b783967384738273527391738173907380739753b7327632437170313270))).map Grid.toRows)
private def box27919_13_gram35_run0 : Option (Grid 12) := box27919_13_gram35_run0Rows.map Grid.ofRows
private theorem box27919_13_gram35_run0_eq : (box27919_13_gram34_left.bind (run row27919Orientation.signs 32 0x90a49073a0629732a29194b0213032b992a6a276b475a17496736073925360b2b052b732763263b96387a796b375b08496737632b7814031327063b96387b287b475b375b783967384738273527391738173907380739753b7327632437170313270)) = box27919_13_gram35_run0 := by decide +kernel

private def box27919_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram35_run0.bind (run row27919Orientation.signs 17 0x90a49073a0629732a29194b0213032b992a6a276b475a17496736073925360b2b052))).map Grid.toRows)
private def box27919_13_gram35_run32 : Option (Grid 12) := box27919_13_gram35_run32Rows.map Grid.ofRows
private theorem box27919_13_gram35_run32_eq : (box27919_13_gram35_run0.bind (run row27919Orientation.signs 17 0x90a49073a0629732a29194b0213032b992a6a276b475a17496736073925360b2b052)) = box27919_13_gram35_run32 := by decide +kernel

private theorem box27919_13_gram35_run : box27919_13_gram34_left.bind (run row27919Orientation.signs 49 0x90a49073a0629732a29194b0213032b992a6a276b475a17496736073925360b2b052b732763263b96387a796b375b08496737632b7814031327063b96387b287b475b375b783967384738273527391738173907380739753b7327632437170313270) = box27919_13_gram35_run32 :=
  run_from_eq row27919Orientation.signs 32 17 0x90a49073a0629732a29194b0213032b992a6a276b475a17496736073925360b2b052b732763263b96387a796b375b08496737632b7814031327063b96387b287b475b375b783967384738273527391738173907380739753b7327632437170313270 box27919_13_gram35_run0_eq (box27919_13_gram35_run32_eq)

def box27919_13_gram35 : Tree 12 := .close 49 0x90a49073a0629732a29194b0213032b992a6a276b475a17496736073925360b2b052b732763263b96387a796b375b08496737632b7814031327063b96387b287b475b375b783967384738273527391738173907380739753b7327632437170313270
private theorem box27919_13_gram35_checked : box27919_13_gram35.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram35_run (by decide +kernel)

private def box27919_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram34_right.bind (run row27919Orientation.signs 27 0xa27660b2763263b9b084967392b6b475b287b785b37585737632b7818571847153414231403132708573827381732173807343717031))).map Grid.toRows)
private def box27919_13_gram36_run0 : Option (Grid 12) := box27919_13_gram36_run0Rows.map Grid.ofRows
private theorem box27919_13_gram36_run0_eq : (box27919_13_gram34_right.bind (run row27919Orientation.signs 27 0xa27660b2763263b9b084967392b6b475b287b785b37585737632b7818571847153414231403132708573827381732173807343717031)) = box27919_13_gram36_run0 := by decide +kernel

private theorem box27919_13_gram36_run : box27919_13_gram34_right.bind (run row27919Orientation.signs 27 0xa27660b2763263b9b084967392b6b475b287b785b37585737632b7818571847153414231403132708573827381732173807343717031) = box27919_13_gram36_run0 :=
  box27919_13_gram36_run0_eq

private def box27919_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram36_run0 0 0 1 7 (-87857717546406) false).map Grid.toRows)
private def box27919_13_gram36_left : Option (Grid 12) := box27919_13_gram36_leftRows.map Grid.ofRows
private theorem box27919_13_gram36_left_eq : splitChild? row27919Orientation.signs box27919_13_gram36_run0 0 0 1 7 (-87857717546406) false = box27919_13_gram36_left := by decide +kernel

private def box27919_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram36_run0 0 0 1 7 (-87857717546406) true).map Grid.toRows)
private def box27919_13_gram36_right : Option (Grid 12) := box27919_13_gram36_rightRows.map Grid.ofRows
private theorem box27919_13_gram36_right_eq : splitChild? row27919Orientation.signs box27919_13_gram36_run0 0 0 1 7 (-87857717546406) true = box27919_13_gram36_right := by decide +kernel

private def box27919_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram36_left.bind (run row27919Orientation.signs 32 0x32b9b28792a5b375a574a274a764a793a593527397539253a543a3627632a291b781648153416370327063b9b375a194917381736173217360739753945392535471537143717031))).map Grid.toRows)
private def box27919_13_gram37_run0 : Option (Grid 12) := box27919_13_gram37_run0Rows.map Grid.ofRows
private theorem box27919_13_gram37_run0_eq : (box27919_13_gram36_left.bind (run row27919Orientation.signs 32 0x32b9b28792a5b375a574a274a764a793a593527397539253a543a3627632a291b781648153416370327063b9b375a194917381736173217360739753945392535471537143717031)) = box27919_13_gram37_run0 := by decide +kernel

private def box27919_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram37_run0.bind (run row27919Orientation.signs 4 0x32b9b28792a5b375))).map Grid.toRows)
private def box27919_13_gram37_run32 : Option (Grid 12) := box27919_13_gram37_run32Rows.map Grid.ofRows
private theorem box27919_13_gram37_run32_eq : (box27919_13_gram37_run0.bind (run row27919Orientation.signs 4 0x32b9b28792a5b375)) = box27919_13_gram37_run32 := by decide +kernel

private theorem box27919_13_gram37_run : box27919_13_gram36_left.bind (run row27919Orientation.signs 36 0x32b9b28792a5b375a574a274a764a793a593527397539253a543a3627632a291b781648153416370327063b9b375a194917381736173217360739753945392535471537143717031) = box27919_13_gram37_run32 :=
  run_from_eq row27919Orientation.signs 32 4 0x32b9b28792a5b375a574a274a764a793a593527397539253a543a3627632a291b781648153416370327063b9b375a194917381736173217360739753945392535471537143717031 box27919_13_gram37_run0_eq (box27919_13_gram37_run32_eq)

def box27919_13_gram37 : Tree 12 := .close 36 0x32b9b28792a5b375a574a274a764a793a593527397539253a543a3627632a291b781648153416370327063b9b375a194917381736173217360739753945392535471537143717031
private theorem box27919_13_gram37_checked : box27919_13_gram37.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram37_run (by decide +kernel)

private def box27919_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram36_right.bind (run row27919Orientation.signs 32 0x7032327170312130732032b9b28792a6a295b375a574a274a76496738273975392537632a791b7816481534163704270327063b9b375a194527391738173617360739753945394715471537143717031))).map Grid.toRows)
private def box27919_13_gram38_run0 : Option (Grid 12) := box27919_13_gram38_run0Rows.map Grid.ofRows
private theorem box27919_13_gram38_run0_eq : (box27919_13_gram36_right.bind (run row27919Orientation.signs 32 0x7032327170312130732032b9b28792a6a295b375a574a274a76496738273975392537632a791b7816481534163704270327063b9b375a194527391738173617360739753945394715471537143717031)) = box27919_13_gram38_run0 := by decide +kernel

private def box27919_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram38_run0.bind (run row27919Orientation.signs 8 0x7032327170312130732032b9b28792a6))).map Grid.toRows)
private def box27919_13_gram38_run32 : Option (Grid 12) := box27919_13_gram38_run32Rows.map Grid.ofRows
private theorem box27919_13_gram38_run32_eq : (box27919_13_gram38_run0.bind (run row27919Orientation.signs 8 0x7032327170312130732032b9b28792a6)) = box27919_13_gram38_run32 := by decide +kernel

private theorem box27919_13_gram38_run : box27919_13_gram36_right.bind (run row27919Orientation.signs 40 0x7032327170312130732032b9b28792a6a295b375a574a274a76496738273975392537632a791b7816481534163704270327063b9b375a194527391738173617360739753945394715471537143717031) = box27919_13_gram38_run32 :=
  run_from_eq row27919Orientation.signs 32 8 0x7032327170312130732032b9b28792a6a295b375a574a274a76496738273975392537632a791b7816481534163704270327063b9b375a194527391738173617360739753945394715471537143717031 box27919_13_gram38_run0_eq (box27919_13_gram38_run32_eq)

def box27919_13_gram38 : Tree 12 := .close 40 0x7032327170312130732032b9b28792a6a295b375a574a274a76496738273975392537632a791b7816481534163704270327063b9b375a194527391738173617360739753945394715471537143717031
private theorem box27919_13_gram38_checked : box27919_13_gram38.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram38_run (by decide +kernel)

def box27919_13_gram36 : Tree 12 := .split 27 0xa27660b2763263b9b084967392b6b475b287b785b37585737632b7818571847153414231403132708573827381732173807343717031 1 7 (-87857717546406) box27919_13_gram37 box27919_13_gram38
private theorem box27919_13_gram36_checked : box27919_13_gram36.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram36_run box27919_13_gram36_left_eq box27919_13_gram36_right_eq box27919_13_gram37_checked box27919_13_gram38_checked

def box27919_13_gram34 : Tree 12 := .split 21 0x63b9967363b96387b35296817681b375618498735273917397536152b781534132708173547143717031 3 7 (33283642208252) box27919_13_gram35 box27919_13_gram36
private theorem box27919_13_gram34_checked : box27919_13_gram34.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram34_run box27919_13_gram34_left_eq box27919_13_gram34_right_eq box27919_13_gram35_checked box27919_13_gram36_checked

private def box27919_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram33_right.bind (run row27919Orientation.signs 23 0x63b96387b3529681768161b8b287b37561849873827352739173b781847153413270817397535471537143717031))).map Grid.toRows)
private def box27919_13_gram39_run0 : Option (Grid 12) := box27919_13_gram39_run0Rows.map Grid.ofRows
private theorem box27919_13_gram39_run0_eq : (box27919_13_gram33_right.bind (run row27919Orientation.signs 23 0x63b96387b3529681768161b8b287b37561849873827352739173b781847153413270817397535471537143717031)) = box27919_13_gram39_run0 := by decide +kernel

private theorem box27919_13_gram39_run : box27919_13_gram33_right.bind (run row27919Orientation.signs 23 0x63b96387b3529681768161b8b287b37561849873827352739173b781847153413270817397535471537143717031) = box27919_13_gram39_run0 :=
  box27919_13_gram39_run0_eq

private def box27919_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram39_run0 0 0 3 7 (33283642208252) false).map Grid.toRows)
private def box27919_13_gram39_left : Option (Grid 12) := box27919_13_gram39_leftRows.map Grid.ofRows
private theorem box27919_13_gram39_left_eq : splitChild? row27919Orientation.signs box27919_13_gram39_run0 0 0 3 7 (33283642208252) false = box27919_13_gram39_left := by decide +kernel

private def box27919_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram39_run0 0 0 3 7 (33283642208252) true).map Grid.toRows)
private def box27919_13_gram39_right : Option (Grid 12) := box27919_13_gram39_rightRows.map Grid.ofRows
private theorem box27919_13_gram39_right_eq : splitChild? row27919Orientation.signs box27919_13_gram39_run0 0 0 3 7 (33283642208252) true = box27919_13_gram39_right := by decide +kernel

private def box27919_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram39_left.bind (run row27919Orientation.signs 32 0x312032b9b28792a6a295a574a764967392537632648163b992a6a796a276b375b78396735273617321739753b35276325341327063b96387b375b78396738273527381739753b7327632437170313270))).map Grid.toRows)
private def box27919_13_gram40_run0 : Option (Grid 12) := box27919_13_gram40_run0Rows.map Grid.ofRows
private theorem box27919_13_gram40_run0_eq : (box27919_13_gram39_left.bind (run row27919Orientation.signs 32 0x312032b9b28792a6a295a574a764967392537632648163b992a6a796a276b375b78396735273617321739753b35276325341327063b96387b375b78396738273527381739753b7327632437170313270)) = box27919_13_gram40_run0 := by decide +kernel

private def box27919_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram40_run0.bind (run row27919Orientation.signs 8 0x312032b9b28792a6a295a574a7649673))).map Grid.toRows)
private def box27919_13_gram40_run32 : Option (Grid 12) := box27919_13_gram40_run32Rows.map Grid.ofRows
private theorem box27919_13_gram40_run32_eq : (box27919_13_gram40_run0.bind (run row27919Orientation.signs 8 0x312032b9b28792a6a295a574a7649673)) = box27919_13_gram40_run32 := by decide +kernel

private theorem box27919_13_gram40_run : box27919_13_gram39_left.bind (run row27919Orientation.signs 40 0x312032b9b28792a6a295a574a764967392537632648163b992a6a796a276b375b78396735273617321739753b35276325341327063b96387b375b78396738273527381739753b7327632437170313270) = box27919_13_gram40_run32 :=
  run_from_eq row27919Orientation.signs 32 8 0x312032b9b28792a6a295a574a764967392537632648163b992a6a796a276b375b78396735273617321739753b35276325341327063b96387b375b78396738273527381739753b7327632437170313270 box27919_13_gram40_run0_eq (box27919_13_gram40_run32_eq)

def box27919_13_gram40 : Tree 12 := .close 40 0x312032b9b28792a6a295a574a764967392537632648163b992a6a796a276b375b78396735273617321739753b35276325341327063b96387b375b78396738273527381739753b7327632437170313270
private theorem box27919_13_gram40_checked : box27919_13_gram40.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram40_run (by decide +kernel)

private def box27919_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram39_right.bind (run row27919Orientation.signs 32 0xb397b387b783b753b392973292a6a295a574a764a7939673a3526481a590a54092a6a276a07661736073a562a062763263b96387a796a276b3759673657360739253905360b27632b78163b96387b287b375b08496738273527350739753b352b1527632b78153414031327063b96387b475967384735273817321738073b7327632437170313270))).map Grid.toRows)
private def box27919_13_gram41_run0 : Option (Grid 12) := box27919_13_gram41_run0Rows.map Grid.ofRows
private theorem box27919_13_gram41_run0_eq : (box27919_13_gram39_right.bind (run row27919Orientation.signs 32 0xb397b387b783b753b392973292a6a295a574a764a7939673a3526481a590a54092a6a276a07661736073a562a062763263b96387a796a276b3759673657360739253905360b27632b78163b96387b287b375b08496738273527350739753b352b1527632b78153414031327063b96387b475967384735273817321738073b7327632437170313270)) = box27919_13_gram41_run0 := by decide +kernel

private def box27919_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram41_run0.bind (run row27919Orientation.signs 32 0xb397b387b783b753b392973292a6a295a574a764a7939673a3526481a590a54092a6a276a07661736073a562a062763263b96387a796a276b3759673657360739253905360b27632))).map Grid.toRows)
private def box27919_13_gram41_run32 : Option (Grid 12) := box27919_13_gram41_run32Rows.map Grid.ofRows
private theorem box27919_13_gram41_run32_eq : (box27919_13_gram41_run0.bind (run row27919Orientation.signs 32 0xb397b387b783b753b392973292a6a295a574a764a7939673a3526481a590a54092a6a276a07661736073a562a062763263b96387a796a276b3759673657360739253905360b27632)) = box27919_13_gram41_run32 := by decide +kernel

private def box27919_13_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram41_run32.bind (run row27919Orientation.signs 4 0xb397b387b783b753))).map Grid.toRows)
private def box27919_13_gram41_run64 : Option (Grid 12) := box27919_13_gram41_run64Rows.map Grid.ofRows
private theorem box27919_13_gram41_run64_eq : (box27919_13_gram41_run32.bind (run row27919Orientation.signs 4 0xb397b387b783b753)) = box27919_13_gram41_run64 := by decide +kernel

private theorem box27919_13_gram41_run : box27919_13_gram39_right.bind (run row27919Orientation.signs 68 0xb397b387b783b753b392973292a6a295a574a764a7939673a3526481a590a54092a6a276a07661736073a562a062763263b96387a796a276b3759673657360739253905360b27632b78163b96387b287b375b08496738273527350739753b352b1527632b78153414031327063b96387b475967384735273817321738073b7327632437170313270) = box27919_13_gram41_run64 :=
  run_from_eq row27919Orientation.signs 32 36 0xb397b387b783b753b392973292a6a295a574a764a7939673a3526481a590a54092a6a276a07661736073a562a062763263b96387a796a276b3759673657360739253905360b27632b78163b96387b287b375b08496738273527350739753b352b1527632b78153414031327063b96387b475967384735273817321738073b7327632437170313270 box27919_13_gram41_run0_eq (run_from_eq row27919Orientation.signs 32 4 0xb397b387b783b753b392973292a6a295a574a764a7939673a3526481a590a54092a6a276a07661736073a562a062763263b96387a796a276b3759673657360739253905360b27632 box27919_13_gram41_run32_eq (box27919_13_gram41_run64_eq))

def box27919_13_gram41 : Tree 12 := .close 68 0xb397b387b783b753b392973292a6a295a574a764a7939673a3526481a590a54092a6a276a07661736073a562a062763263b96387a796a276b3759673657360739253905360b27632b78163b96387b287b375b08496738273527350739753b352b1527632b78153414031327063b96387b475967384735273817321738073b7327632437170313270
private theorem box27919_13_gram41_checked : box27919_13_gram41.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram41_run (by decide +kernel)

def box27919_13_gram39 : Tree 12 := .split 23 0x63b96387b3529681768161b8b287b37561849873827352739173b781847153413270817397535471537143717031 3 7 (33283642208252) box27919_13_gram40 box27919_13_gram41
private theorem box27919_13_gram39_checked : box27919_13_gram39.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram39_run box27919_13_gram39_left_eq box27919_13_gram39_right_eq box27919_13_gram40_checked box27919_13_gram41_checked

def box27919_13_gram33 : Tree 12 := .split 0 0x0 1 7 (-82387224324217) box27919_13_gram34 box27919_13_gram39
theorem box27919_13_gram33_checked : box27919_13_gram33.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram33_run box27919_13_gram33_left_eq box27919_13_gram33_right_eq box27919_13_gram34_checked box27919_13_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
