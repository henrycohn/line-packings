module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.Bounds

/-! # Gram checks for row 27919 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram28_left.bind (run row27919Orientation.signs 1 0x6152))).map Grid.toRows)
private def box27919_14_gram29_run0 : Option (Grid 12) := box27919_14_gram29_run0Rows.map Grid.ofRows
private theorem box27919_14_gram29_run0_eq : (box27919_14_gram28_left.bind (run row27919Orientation.signs 1 0x6152)) = box27919_14_gram29_run0 := by decide +kernel

private theorem box27919_14_gram29_run : box27919_14_gram28_left.bind (run row27919Orientation.signs 1 0x6152) = box27919_14_gram29_run0 :=
  box27919_14_gram29_run0_eq

private def box27919_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram29_run0 0 0 1 7 (-82548382691981) false).map Grid.toRows)
private def box27919_14_gram29_left : Option (Grid 12) := box27919_14_gram29_leftRows.map Grid.ofRows
private theorem box27919_14_gram29_left_eq : splitChild? row27919Orientation.signs box27919_14_gram29_run0 0 0 1 7 (-82548382691981) false = box27919_14_gram29_left := by decide +kernel

private def box27919_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram29_run0 0 0 1 7 (-82548382691981) true).map Grid.toRows)
private def box27919_14_gram29_right : Option (Grid 12) := box27919_14_gram29_rightRows.map Grid.ofRows
private theorem box27919_14_gram29_right_eq : splitChild? row27919Orientation.signs box27919_14_gram29_run0 0 0 1 7 (-82548382691981) true = box27919_14_gram29_right := by decide +kernel

private def box27919_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram29_left.bind (run row27919Orientation.signs 23 0x63b99673b35263b96387b3755273b352b78196817681534132706184987384739173817397535471537143717031))).map Grid.toRows)
private def box27919_14_gram30_run0 : Option (Grid 12) := box27919_14_gram30_run0Rows.map Grid.ofRows
private theorem box27919_14_gram30_run0_eq : (box27919_14_gram29_left.bind (run row27919Orientation.signs 23 0x63b99673b35263b96387b3755273b352b78196817681534132706184987384739173817397535471537143717031)) = box27919_14_gram30_run0 := by decide +kernel

private theorem box27919_14_gram30_run : box27919_14_gram29_left.bind (run row27919Orientation.signs 23 0x63b99673b35263b96387b3755273b352b78196817681534132706184987384739173817397535471537143717031) = box27919_14_gram30_run0 :=
  box27919_14_gram30_run0_eq

private def box27919_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram30_run0 0 0 3 7 (34329176847428) false).map Grid.toRows)
private def box27919_14_gram30_left : Option (Grid 12) := box27919_14_gram30_leftRows.map Grid.ofRows
private theorem box27919_14_gram30_left_eq : splitChild? row27919Orientation.signs box27919_14_gram30_run0 0 0 3 7 (34329176847428) false = box27919_14_gram30_left := by decide +kernel

private def box27919_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram30_run0 0 0 3 7 (34329176847428) true).map Grid.toRows)
private def box27919_14_gram30_right : Option (Grid 12) := box27919_14_gram30_rightRows.map Grid.ofRows
private theorem box27919_14_gram30_right_eq : splitChild? row27919Orientation.signs box27919_14_gram30_run0 0 0 3 7 (34329176847428) true = box27919_14_gram30_right := by decide +kernel

private def box27919_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram30_left.bind (run row27919Orientation.signs 32 0x32b9b28792a6a295b375a574a793b7839673b392a362973232b992a6a27676839673763263b96387a796b3759673b3527632b781327063b96387b287b375b783967382735273817397539253b732763270313270))).map Grid.toRows)
private def box27919_14_gram31_run0 : Option (Grid 12) := box27919_14_gram31_run0Rows.map Grid.ofRows
private theorem box27919_14_gram31_run0_eq : (box27919_14_gram30_left.bind (run row27919Orientation.signs 32 0x32b9b28792a6a295b375a574a793b7839673b392a362973232b992a6a27676839673763263b96387a796b3759673b3527632b781327063b96387b287b375b783967382735273817397539253b732763270313270)) = box27919_14_gram31_run0 := by decide +kernel

private def box27919_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram31_run0.bind (run row27919Orientation.signs 10 0x32b9b28792a6a295b375a574a793b7839673b392))).map Grid.toRows)
private def box27919_14_gram31_run32 : Option (Grid 12) := box27919_14_gram31_run32Rows.map Grid.ofRows
private theorem box27919_14_gram31_run32_eq : (box27919_14_gram31_run0.bind (run row27919Orientation.signs 10 0x32b9b28792a6a295b375a574a793b7839673b392)) = box27919_14_gram31_run32 := by decide +kernel

private theorem box27919_14_gram31_run : box27919_14_gram30_left.bind (run row27919Orientation.signs 42 0x32b9b28792a6a295b375a574a793b7839673b392a362973232b992a6a27676839673763263b96387a796b3759673b3527632b781327063b96387b287b375b783967382735273817397539253b732763270313270) = box27919_14_gram31_run32 :=
  run_from_eq row27919Orientation.signs 32 10 0x32b9b28792a6a295b375a574a793b7839673b392a362973232b992a6a27676839673763263b96387a796b3759673b3527632b781327063b96387b287b375b783967382735273817397539253b732763270313270 box27919_14_gram31_run0_eq (box27919_14_gram31_run32_eq)

def box27919_14_gram31 : Tree 12 := .close 42 0x32b9b28792a6a295b375a574a793b7839673b392a362973232b992a6a27676839673763263b96387a796b3759673b3527632b781327063b96387b287b375b783967382735273817397539253b732763270313270
private theorem box27919_14_gram31_checked : box27919_14_gram31.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box27919_14_gram31_run (by decide +kernel)

private def box27919_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram30_right.bind (run row27919Orientation.signs 25 0x60b2763263b9b0849673b475b785b3758573b7818571847153414031327063b9b28796738573827381738073975343717031))).map Grid.toRows)
private def box27919_14_gram32_run0 : Option (Grid 12) := box27919_14_gram32_run0Rows.map Grid.ofRows
private theorem box27919_14_gram32_run0_eq : (box27919_14_gram30_right.bind (run row27919Orientation.signs 25 0x60b2763263b9b0849673b475b785b3758573b7818571847153414031327063b9b28796738573827381738073975343717031)) = box27919_14_gram32_run0 := by decide +kernel

private theorem box27919_14_gram32_run : box27919_14_gram30_right.bind (run row27919Orientation.signs 25 0x60b2763263b9b0849673b475b785b3758573b7818571847153414031327063b9b28796738573827381738073975343717031) = box27919_14_gram32_run0 :=
  box27919_14_gram32_run0_eq

private def box27919_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram32_run0 0 0 1 7 (-87925384735308) false).map Grid.toRows)
private def box27919_14_gram32_left : Option (Grid 12) := box27919_14_gram32_leftRows.map Grid.ofRows
private theorem box27919_14_gram32_left_eq : splitChild? row27919Orientation.signs box27919_14_gram32_run0 0 0 1 7 (-87925384735308) false = box27919_14_gram32_left := by decide +kernel

private def box27919_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram32_run0 0 0 1 7 (-87925384735308) true).map Grid.toRows)
private def box27919_14_gram32_right : Option (Grid 12) := box27919_14_gram32_rightRows.map Grid.ofRows
private theorem box27919_14_gram32_right_eq : splitChild? row27919Orientation.signs box27919_14_gram32_run0 0 0 1 7 (-87925384735308) true = box27919_14_gram32_right := by decide +kernel

private def box27919_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram32_left.bind (run row27919Orientation.signs 32 0x732032b9b28792a6a295b375a574a27496738273975392537632a791b781534142316370327063b9b375a19496735273917381732173607397539453b7815471537143717031))).map Grid.toRows)
private def box27919_14_gram33_run0 : Option (Grid 12) := box27919_14_gram33_run0Rows.map Grid.ofRows
private theorem box27919_14_gram33_run0_eq : (box27919_14_gram32_left.bind (run row27919Orientation.signs 32 0x732032b9b28792a6a295b375a574a27496738273975392537632a791b781534142316370327063b9b375a19496735273917381732173607397539453b7815471537143717031)) = box27919_14_gram33_run0 := by decide +kernel

private def box27919_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram33_run0.bind (run row27919Orientation.signs 3 0x732032b9b287))).map Grid.toRows)
private def box27919_14_gram33_run32 : Option (Grid 12) := box27919_14_gram33_run32Rows.map Grid.ofRows
private theorem box27919_14_gram33_run32_eq : (box27919_14_gram33_run0.bind (run row27919Orientation.signs 3 0x732032b9b287)) = box27919_14_gram33_run32 := by decide +kernel

private theorem box27919_14_gram33_run : box27919_14_gram32_left.bind (run row27919Orientation.signs 35 0x732032b9b28792a6a295b375a574a27496738273975392537632a791b781534142316370327063b9b375a19496735273917381732173607397539453b7815471537143717031) = box27919_14_gram33_run32 :=
  run_from_eq row27919Orientation.signs 32 3 0x732032b9b28792a6a295b375a574a27496738273975392537632a791b781534142316370327063b9b375a19496735273917381732173607397539453b7815471537143717031 box27919_14_gram33_run0_eq (box27919_14_gram33_run32_eq)

def box27919_14_gram33 : Tree 12 := .close 35 0x732032b9b28792a6a295b375a574a27496738273975392537632a791b781534142316370327063b9b375a19496735273917381732173607397539453b7815471537143717031
private theorem box27919_14_gram33_checked : box27919_14_gram33.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box27919_14_gram33_run (by decide +kernel)

private def box27919_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram32_right.bind (run row27919Orientation.signs 32 0x90a49073a0629732a29194b092a6a276b084a1749673917321739073607397539453925360b2b0527632a79184715341504140316370327063b9b475b375a194b08491738173807360739753945384715471537143717031))).map Grid.toRows)
private def box27919_14_gram34_run0 : Option (Grid 12) := box27919_14_gram34_run0Rows.map Grid.ofRows
private theorem box27919_14_gram34_run0_eq : (box27919_14_gram32_right.bind (run row27919Orientation.signs 32 0x90a49073a0629732a29194b092a6a276b084a1749673917321739073607397539453925360b2b0527632a79184715341504140316370327063b9b475b375a194b08491738173807360739753945384715471537143717031)) = box27919_14_gram34_run0 := by decide +kernel

private def box27919_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram34_run0.bind (run row27919Orientation.signs 12 0x90a49073a0629732a29194b092a6a276b084a17496739173))).map Grid.toRows)
private def box27919_14_gram34_run32 : Option (Grid 12) := box27919_14_gram34_run32Rows.map Grid.ofRows
private theorem box27919_14_gram34_run32_eq : (box27919_14_gram34_run0.bind (run row27919Orientation.signs 12 0x90a49073a0629732a29194b092a6a276b084a17496739173)) = box27919_14_gram34_run32 := by decide +kernel

private theorem box27919_14_gram34_run : box27919_14_gram32_right.bind (run row27919Orientation.signs 44 0x90a49073a0629732a29194b092a6a276b084a1749673917321739073607397539453925360b2b0527632a79184715341504140316370327063b9b475b375a194b08491738173807360739753945384715471537143717031) = box27919_14_gram34_run32 :=
  run_from_eq row27919Orientation.signs 32 12 0x90a49073a0629732a29194b092a6a276b084a1749673917321739073607397539453925360b2b0527632a79184715341504140316370327063b9b475b375a194b08491738173807360739753945384715471537143717031 box27919_14_gram34_run0_eq (box27919_14_gram34_run32_eq)

def box27919_14_gram34 : Tree 12 := .close 44 0x90a49073a0629732a29194b092a6a276b084a1749673917321739073607397539453925360b2b0527632a79184715341504140316370327063b9b475b375a194b08491738173807360739753945384715471537143717031
private theorem box27919_14_gram34_checked : box27919_14_gram34.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box27919_14_gram34_run (by decide +kernel)

def box27919_14_gram32 : Tree 12 := .split 25 0x60b2763263b9b0849673b475b785b3758573b7818571847153414031327063b9b28796738573827381738073975343717031 1 7 (-87925384735308) box27919_14_gram33 box27919_14_gram34
private theorem box27919_14_gram32_checked : box27919_14_gram32.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram32_run box27919_14_gram32_left_eq box27919_14_gram32_right_eq box27919_14_gram33_checked box27919_14_gram34_checked

def box27919_14_gram30 : Tree 12 := .split 23 0x63b99673b35263b96387b3755273b352b78196817681534132706184987384739173817397535471537143717031 3 7 (34329176847428) box27919_14_gram31 box27919_14_gram32
private theorem box27919_14_gram30_checked : box27919_14_gram30.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram30_run box27919_14_gram30_left_eq box27919_14_gram30_right_eq box27919_14_gram31_checked box27919_14_gram32_checked

private def box27919_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram29_right.bind (run row27919Orientation.signs 32 0x63b96387b287b37596737632b78163b963879673b352b152763263b96387b3758273527321739753b352b7819681768153413270618484739173817397535471537143717031))).map Grid.toRows)
private def box27919_14_gram35_run0 : Option (Grid 12) := box27919_14_gram35_run0Rows.map Grid.ofRows
private theorem box27919_14_gram35_run0_eq : (box27919_14_gram29_right.bind (run row27919Orientation.signs 32 0x63b96387b287b37596737632b78163b963879673b352b152763263b96387b3758273527321739753b352b7819681768153413270618484739173817397535471537143717031)) = box27919_14_gram35_run0 := by decide +kernel

private def box27919_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram35_run0.bind (run row27919Orientation.signs 3 0x63b96387b287))).map Grid.toRows)
private def box27919_14_gram35_run32 : Option (Grid 12) := box27919_14_gram35_run32Rows.map Grid.ofRows
private theorem box27919_14_gram35_run32_eq : (box27919_14_gram35_run0.bind (run row27919Orientation.signs 3 0x63b96387b287)) = box27919_14_gram35_run32 := by decide +kernel

private theorem box27919_14_gram35_run : box27919_14_gram29_right.bind (run row27919Orientation.signs 35 0x63b96387b287b37596737632b78163b963879673b352b152763263b96387b3758273527321739753b352b7819681768153413270618484739173817397535471537143717031) = box27919_14_gram35_run32 :=
  run_from_eq row27919Orientation.signs 32 3 0x63b96387b287b37596737632b78163b963879673b352b152763263b96387b3758273527321739753b352b7819681768153413270618484739173817397535471537143717031 box27919_14_gram35_run0_eq (box27919_14_gram35_run32_eq)

private def box27919_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram35_run32 0 0 3 7 (34329176847428) false).map Grid.toRows)
private def box27919_14_gram35_left : Option (Grid 12) := box27919_14_gram35_leftRows.map Grid.ofRows
private theorem box27919_14_gram35_left_eq : splitChild? row27919Orientation.signs box27919_14_gram35_run32 0 0 3 7 (34329176847428) false = box27919_14_gram35_left := by decide +kernel

private def box27919_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram35_run32 0 0 3 7 (34329176847428) true).map Grid.toRows)
private def box27919_14_gram35_right : Option (Grid 12) := box27919_14_gram35_rightRows.map Grid.ofRows
private theorem box27919_14_gram35_right_eq : splitChild? row27919Orientation.signs box27919_14_gram35_run32 0 0 3 7 (34329176847428) true = box27919_14_gram35_right := by decide +kernel

private def box27919_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram35_left.bind (run row27919Orientation.signs 32 0x732032b992a6a295a574a7647632648163b992a6a796a276b375b78396735273617397539253b35276325341327063b96387b375b7839673527381739753b7327632437170313270))).map Grid.toRows)
private def box27919_14_gram36_run0 : Option (Grid 12) := box27919_14_gram36_run0Rows.map Grid.ofRows
private theorem box27919_14_gram36_run0_eq : (box27919_14_gram35_left.bind (run row27919Orientation.signs 32 0x732032b992a6a295a574a7647632648163b992a6a796a276b375b78396735273617397539253b35276325341327063b96387b375b7839673527381739753b7327632437170313270)) = box27919_14_gram36_run0 := by decide +kernel

private def box27919_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram36_run0.bind (run row27919Orientation.signs 4 0x732032b992a6a295))).map Grid.toRows)
private def box27919_14_gram36_run32 : Option (Grid 12) := box27919_14_gram36_run32Rows.map Grid.ofRows
private theorem box27919_14_gram36_run32_eq : (box27919_14_gram36_run0.bind (run row27919Orientation.signs 4 0x732032b992a6a295)) = box27919_14_gram36_run32 := by decide +kernel

private theorem box27919_14_gram36_run : box27919_14_gram35_left.bind (run row27919Orientation.signs 36 0x732032b992a6a295a574a7647632648163b992a6a796a276b375b78396735273617397539253b35276325341327063b96387b375b7839673527381739753b7327632437170313270) = box27919_14_gram36_run32 :=
  run_from_eq row27919Orientation.signs 32 4 0x732032b992a6a295a574a7647632648163b992a6a796a276b375b78396735273617397539253b35276325341327063b96387b375b7839673527381739753b7327632437170313270 box27919_14_gram36_run0_eq (box27919_14_gram36_run32_eq)

def box27919_14_gram36 : Tree 12 := .close 36 0x732032b992a6a295a574a7647632648163b992a6a796a276b375b78396735273617397539253b35276325341327063b96387b375b7839673527381739753b7327632437170313270
private theorem box27919_14_gram36_checked : box27919_14_gram36.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box27919_14_gram36_run (by decide +kernel)

private def box27919_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram35_right.bind (run row27919Orientation.signs 32 0xb873b753b392b2a13271ba90213032b9b28792a6a095b375b175a574a274a174a793b78396739073b392a062a352973292a6a276a574a764a7939673a35276326481a590a54063b96387b287a276a076b375a562a0627632b78163b9a796a276b37596736573617360739253905360b2b352b152b0527632b7814231503163b96387b287b375b08482735273217350739753b352b1527632b781534140313270b47584735273817321738073b732437170313270))).map Grid.toRows)
private def box27919_14_gram37_run0 : Option (Grid 12) := box27919_14_gram37_run0Rows.map Grid.ofRows
private theorem box27919_14_gram37_run0_eq : (box27919_14_gram35_right.bind (run row27919Orientation.signs 32 0xb873b753b392b2a13271ba90213032b9b28792a6a095b375b175a574a274a174a793b78396739073b392a062a352973292a6a276a574a764a7939673a35276326481a590a54063b96387b287a276a076b375a562a0627632b78163b9a796a276b37596736573617360739253905360b2b352b152b0527632b7814231503163b96387b287b375b08482735273217350739753b352b1527632b781534140313270b47584735273817321738073b732437170313270)) = box27919_14_gram37_run0 := by decide +kernel

private def box27919_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram37_run0.bind (run row27919Orientation.signs 32 0xb873b753b392b2a13271ba90213032b9b28792a6a095b375b175a574a274a174a793b78396739073b392a062a352973292a6a276a574a764a7939673a35276326481a590a54063b96387b287a276a076b375a562a0627632b78163b9a796a276b37596736573617360739253905360b2b352b152))).map Grid.toRows)
private def box27919_14_gram37_run32 : Option (Grid 12) := box27919_14_gram37_run32Rows.map Grid.ofRows
private theorem box27919_14_gram37_run32_eq : (box27919_14_gram37_run0.bind (run row27919Orientation.signs 32 0xb873b753b392b2a13271ba90213032b9b28792a6a095b375b175a574a274a174a793b78396739073b392a062a352973292a6a276a574a764a7939673a35276326481a590a54063b96387b287a276a076b375a562a0627632b78163b9a796a276b37596736573617360739253905360b2b352b152)) = box27919_14_gram37_run32 := by decide +kernel

private def box27919_14_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram37_run32.bind (run row27919Orientation.signs 26 0xb873b753b392b2a13271ba90213032b9b28792a6a095b375b175a574a274a174a793b78396739073b392a062a352973292a6a276))).map Grid.toRows)
private def box27919_14_gram37_run64 : Option (Grid 12) := box27919_14_gram37_run64Rows.map Grid.ofRows
private theorem box27919_14_gram37_run64_eq : (box27919_14_gram37_run32.bind (run row27919Orientation.signs 26 0xb873b753b392b2a13271ba90213032b9b28792a6a095b375b175a574a274a174a793b78396739073b392a062a352973292a6a276)) = box27919_14_gram37_run64 := by decide +kernel

private theorem box27919_14_gram37_run : box27919_14_gram35_right.bind (run row27919Orientation.signs 90 0xb873b753b392b2a13271ba90213032b9b28792a6a095b375b175a574a274a174a793b78396739073b392a062a352973292a6a276a574a764a7939673a35276326481a590a54063b96387b287a276a076b375a562a0627632b78163b9a796a276b37596736573617360739253905360b2b352b152b0527632b7814231503163b96387b287b375b08482735273217350739753b352b1527632b781534140313270b47584735273817321738073b732437170313270) = box27919_14_gram37_run64 :=
  run_from_eq row27919Orientation.signs 32 58 0xb873b753b392b2a13271ba90213032b9b28792a6a095b375b175a574a274a174a793b78396739073b392a062a352973292a6a276a574a764a7939673a35276326481a590a54063b96387b287a276a076b375a562a0627632b78163b9a796a276b37596736573617360739253905360b2b352b152b0527632b7814231503163b96387b287b375b08482735273217350739753b352b1527632b781534140313270b47584735273817321738073b732437170313270 box27919_14_gram37_run0_eq (run_from_eq row27919Orientation.signs 32 26 0xb873b753b392b2a13271ba90213032b9b28792a6a095b375b175a574a274a174a793b78396739073b392a062a352973292a6a276a574a764a7939673a35276326481a590a54063b96387b287a276a076b375a562a0627632b78163b9a796a276b37596736573617360739253905360b2b352b152 box27919_14_gram37_run32_eq (box27919_14_gram37_run64_eq))

def box27919_14_gram37 : Tree 12 := .close 90 0xb873b753b392b2a13271ba90213032b9b28792a6a095b375b175a574a274a174a793b78396739073b392a062a352973292a6a276a574a764a7939673a35276326481a590a54063b96387b287a276a076b375a562a0627632b78163b9a796a276b37596736573617360739253905360b2b352b152b0527632b7814231503163b96387b287b375b08482735273217350739753b352b1527632b781534140313270b47584735273817321738073b732437170313270
private theorem box27919_14_gram37_checked : box27919_14_gram37.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box27919_14_gram37_run (by decide +kernel)

def box27919_14_gram35 : Tree 12 := .split 35 0x63b96387b287b37596737632b78163b963879673b352b152763263b96387b3758273527321739753b352b7819681768153413270618484739173817397535471537143717031 3 7 (34329176847428) box27919_14_gram36 box27919_14_gram37
private theorem box27919_14_gram35_checked : box27919_14_gram35.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram35_run box27919_14_gram35_left_eq box27919_14_gram35_right_eq box27919_14_gram36_checked box27919_14_gram37_checked

def box27919_14_gram29 : Tree 12 := .split 1 0x6152 1 7 (-82548382691981) box27919_14_gram30 box27919_14_gram35
theorem box27919_14_gram29_checked : box27919_14_gram29.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram29_run box27919_14_gram29_left_eq box27919_14_gram29_right_eq box27919_14_gram30_checked box27919_14_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
