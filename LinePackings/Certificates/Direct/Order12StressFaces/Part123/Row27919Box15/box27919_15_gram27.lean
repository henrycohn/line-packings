module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.Bounds

/-! # Gram checks for row 27919 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram26_left.bind (run row27919Orientation.signs 2 0x97536152))).map Grid.toRows)
private def box27919_15_gram27_run0 : Option (Grid 12) := box27919_15_gram27_run0Rows.map Grid.ofRows
private theorem box27919_15_gram27_run0_eq : (box27919_15_gram26_left.bind (run row27919Orientation.signs 2 0x97536152)) = box27919_15_gram27_run0 := by decide +kernel

private theorem box27919_15_gram27_run : box27919_15_gram26_left.bind (run row27919Orientation.signs 2 0x97536152) = box27919_15_gram27_run0 :=
  box27919_15_gram27_run0_eq

private def box27919_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram27_run0 0 0 1 7 (-82698042254575) false).map Grid.toRows)
private def box27919_15_gram27_left : Option (Grid 12) := box27919_15_gram27_leftRows.map Grid.ofRows
private theorem box27919_15_gram27_left_eq : splitChild? row27919Orientation.signs box27919_15_gram27_run0 0 0 1 7 (-82698042254575) false = box27919_15_gram27_left := by decide +kernel

private def box27919_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram27_run0 0 0 1 7 (-82698042254575) true).map Grid.toRows)
private def box27919_15_gram27_right : Option (Grid 12) := box27919_15_gram27_rightRows.map Grid.ofRows
private theorem box27919_15_gram27_right_eq : splitChild? row27919Orientation.signs box27919_15_gram27_run0 0 0 1 7 (-82698042254575) true = box27919_15_gram27_right := by decide +kernel

private def box27919_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram27_left.bind (run row27919Orientation.signs 22 0x63b99673b35263b96387b3755273b352b7819681768153413270618498739173817397535471537143717031))).map Grid.toRows)
private def box27919_15_gram28_run0 : Option (Grid 12) := box27919_15_gram28_run0Rows.map Grid.ofRows
private theorem box27919_15_gram28_run0_eq : (box27919_15_gram27_left.bind (run row27919Orientation.signs 22 0x63b99673b35263b96387b3755273b352b7819681768153413270618498739173817397535471537143717031)) = box27919_15_gram28_run0 := by decide +kernel

private theorem box27919_15_gram28_run : box27919_15_gram27_left.bind (run row27919Orientation.signs 22 0x63b99673b35263b96387b3755273b352b7819681768153413270618498739173817397535471537143717031) = box27919_15_gram28_run0 :=
  box27919_15_gram28_run0_eq

private def box27919_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram28_run0 0 0 3 7 (35376122577543) false).map Grid.toRows)
private def box27919_15_gram28_left : Option (Grid 12) := box27919_15_gram28_leftRows.map Grid.ofRows
private theorem box27919_15_gram28_left_eq : splitChild? row27919Orientation.signs box27919_15_gram28_run0 0 0 3 7 (35376122577543) false = box27919_15_gram28_left := by decide +kernel

private def box27919_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram28_run0 0 0 3 7 (35376122577543) true).map Grid.toRows)
private def box27919_15_gram28_right : Option (Grid 12) := box27919_15_gram28_rightRows.map Grid.ofRows
private theorem box27919_15_gram28_right_eq : splitChild? row27919Orientation.signs box27919_15_gram28_run0 0 0 3 7 (35376122577543) true = box27919_15_gram28_right := by decide +kernel

private def box27919_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram28_left.bind (run row27919Orientation.signs 32 0x32b9328792a682b5a295b375a574a793b78396735273b392a36232b992a6a27676839673925363b96387b287a796b375768396738273b3527632b781327063b96387b375b783768396738573527381739753b732763270313270))).map Grid.toRows)
private def box27919_15_gram29_run0 : Option (Grid 12) := box27919_15_gram29_run0Rows.map Grid.ofRows
private theorem box27919_15_gram29_run0_eq : (box27919_15_gram28_left.bind (run row27919Orientation.signs 32 0x32b9328792a682b5a295b375a574a793b78396735273b392a36232b992a6a27676839673925363b96387b287a796b375768396738273b3527632b781327063b96387b375b783768396738573527381739753b732763270313270)) = box27919_15_gram29_run0 := by decide +kernel

private def box27919_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram29_run0.bind (run row27919Orientation.signs 13 0x32b9328792a682b5a295b375a574a793b78396735273b392a362))).map Grid.toRows)
private def box27919_15_gram29_run32 : Option (Grid 12) := box27919_15_gram29_run32Rows.map Grid.ofRows
private theorem box27919_15_gram29_run32_eq : (box27919_15_gram29_run0.bind (run row27919Orientation.signs 13 0x32b9328792a682b5a295b375a574a793b78396735273b392a362)) = box27919_15_gram29_run32 := by decide +kernel

private theorem box27919_15_gram29_run : box27919_15_gram28_left.bind (run row27919Orientation.signs 45 0x32b9328792a682b5a295b375a574a793b78396735273b392a36232b992a6a27676839673925363b96387b287a796b375768396738273b3527632b781327063b96387b375b783768396738573527381739753b732763270313270) = box27919_15_gram29_run32 :=
  run_from_eq row27919Orientation.signs 32 13 0x32b9328792a682b5a295b375a574a793b78396735273b392a36232b992a6a27676839673925363b96387b287a796b375768396738273b3527632b781327063b96387b375b783768396738573527381739753b732763270313270 box27919_15_gram29_run0_eq (box27919_15_gram29_run32_eq)

def box27919_15_gram29 : Tree 12 := .close 45 0x32b9328792a682b5a295b375a574a793b78396735273b392a36232b992a6a27676839673925363b96387b287a796b375768396738273b3527632b781327063b96387b375b783768396738573527381739753b732763270313270
private theorem box27919_15_gram29_checked : box27919_15_gram29.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box27919_15_gram29_run (by decide +kernel)

private def box27919_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram28_right.bind (run row27919Orientation.signs 17 0x6387b475b352b7327632b7814031327063b9b2879673827352738173763243717031))).map Grid.toRows)
private def box27919_15_gram30_run0 : Option (Grid 12) := box27919_15_gram30_run0Rows.map Grid.ofRows
private theorem box27919_15_gram30_run0_eq : (box27919_15_gram28_right.bind (run row27919Orientation.signs 17 0x6387b475b352b7327632b7814031327063b9b2879673827352738173763243717031)) = box27919_15_gram30_run0 := by decide +kernel

private theorem box27919_15_gram30_run : box27919_15_gram28_right.bind (run row27919Orientation.signs 17 0x6387b475b352b7327632b7814031327063b9b2879673827352738173763243717031) = box27919_15_gram30_run0 :=
  box27919_15_gram30_run0_eq

private def box27919_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram30_run0 0 0 1 7 (-87980209284672) false).map Grid.toRows)
private def box27919_15_gram30_left : Option (Grid 12) := box27919_15_gram30_leftRows.map Grid.ofRows
private theorem box27919_15_gram30_left_eq : splitChild? row27919Orientation.signs box27919_15_gram30_run0 0 0 1 7 (-87980209284672) false = box27919_15_gram30_left := by decide +kernel

private def box27919_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram30_run0 0 0 1 7 (-87980209284672) true).map Grid.toRows)
private def box27919_15_gram30_right : Option (Grid 12) := box27919_15_gram30_rightRows.map Grid.ofRows
private theorem box27919_15_gram30_right_eq : splitChild? row27919Orientation.signs box27919_15_gram30_run0 0 0 1 7 (-87980209284672) true = box27919_15_gram30_right := by decide +kernel

private def box27919_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram30_left.bind (run row27919Orientation.signs 32 0x90a4a062a29194b092a6a276b475b084a17421739073607397539453925360b2b0527632a791b751534150414031327063b9b287b475b375b175a194b084847352739173807397539453b7815471537143717031))).map Grid.toRows)
private def box27919_15_gram31_run0 : Option (Grid 12) := box27919_15_gram31_run0Rows.map Grid.ofRows
private theorem box27919_15_gram31_run0_eq : (box27919_15_gram30_left.bind (run row27919Orientation.signs 32 0x90a4a062a29194b092a6a276b475b084a17421739073607397539453925360b2b0527632a791b751534150414031327063b9b287b475b375b175a194b084847352739173807397539453b7815471537143717031)) = box27919_15_gram31_run0 := by decide +kernel

private def box27919_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram31_run0.bind (run row27919Orientation.signs 10 0x90a4a062a29194b092a6a276b475b084a1742173))).map Grid.toRows)
private def box27919_15_gram31_run32 : Option (Grid 12) := box27919_15_gram31_run32Rows.map Grid.ofRows
private theorem box27919_15_gram31_run32_eq : (box27919_15_gram31_run0.bind (run row27919Orientation.signs 10 0x90a4a062a29194b092a6a276b475b084a1742173)) = box27919_15_gram31_run32 := by decide +kernel

private theorem box27919_15_gram31_run : box27919_15_gram30_left.bind (run row27919Orientation.signs 42 0x90a4a062a29194b092a6a276b475b084a17421739073607397539453925360b2b0527632a791b751534150414031327063b9b287b475b375b175a194b084847352739173807397539453b7815471537143717031) = box27919_15_gram31_run32 :=
  run_from_eq row27919Orientation.signs 32 10 0x90a4a062a29194b092a6a276b475b084a17421739073607397539453925360b2b0527632a791b751534150414031327063b9b287b475b375b175a194b084847352739173807397539453b7815471537143717031 box27919_15_gram31_run0_eq (box27919_15_gram31_run32_eq)

def box27919_15_gram31 : Tree 12 := .close 42 0x90a4a062a29194b092a6a276b475b084a17421739073607397539453925360b2b0527632a791b751534150414031327063b9b287b475b375b175a194b084847352739173807397539453b7815471537143717031
private theorem box27919_15_gram31_checked : box27919_15_gram31.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box27919_15_gram31_run (by decide +kernel)

private def box27919_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram30_right.bind (run row27919Orientation.signs 32 0x732032b992a6a295b375a574a793b78396739253b392a36297327632b290637063b9b28792a6a276b375b084967382735273907360739753925360b2b352b0527632a791b781534150414031327063b9b475b375a194b08484735273917381738073975394535471537143717031))).map Grid.toRows)
private def box27919_15_gram32_run0 : Option (Grid 12) := box27919_15_gram32_run0Rows.map Grid.ofRows
private theorem box27919_15_gram32_run0_eq : (box27919_15_gram30_right.bind (run row27919Orientation.signs 32 0x732032b992a6a295b375a574a793b78396739253b392a36297327632b290637063b9b28792a6a276b375b084967382735273907360739753925360b2b352b0527632a791b781534150414031327063b9b475b375a194b08484735273917381738073975394535471537143717031)) = box27919_15_gram32_run0 := by decide +kernel

private def box27919_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram32_run0.bind (run row27919Orientation.signs 23 0x732032b992a6a295b375a574a793b78396739253b392a36297327632b290637063b9b28792a6a276b375b0849673))).map Grid.toRows)
private def box27919_15_gram32_run32 : Option (Grid 12) := box27919_15_gram32_run32Rows.map Grid.ofRows
private theorem box27919_15_gram32_run32_eq : (box27919_15_gram32_run0.bind (run row27919Orientation.signs 23 0x732032b992a6a295b375a574a793b78396739253b392a36297327632b290637063b9b28792a6a276b375b0849673)) = box27919_15_gram32_run32 := by decide +kernel

private theorem box27919_15_gram32_run : box27919_15_gram30_right.bind (run row27919Orientation.signs 55 0x732032b992a6a295b375a574a793b78396739253b392a36297327632b290637063b9b28792a6a276b375b084967382735273907360739753925360b2b352b0527632a791b781534150414031327063b9b475b375a194b08484735273917381738073975394535471537143717031) = box27919_15_gram32_run32 :=
  run_from_eq row27919Orientation.signs 32 23 0x732032b992a6a295b375a574a793b78396739253b392a36297327632b290637063b9b28792a6a276b375b084967382735273907360739753925360b2b352b0527632a791b781534150414031327063b9b475b375a194b08484735273917381738073975394535471537143717031 box27919_15_gram32_run0_eq (box27919_15_gram32_run32_eq)

def box27919_15_gram32 : Tree 12 := .close 55 0x732032b992a6a295b375a574a793b78396739253b392a36297327632b290637063b9b28792a6a276b375b084967382735273907360739753925360b2b352b0527632a791b781534150414031327063b9b475b375a194b08484735273917381738073975394535471537143717031
private theorem box27919_15_gram32_checked : box27919_15_gram32.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box27919_15_gram32_run (by decide +kernel)

def box27919_15_gram30 : Tree 12 := .split 17 0x6387b475b352b7327632b7814031327063b9b2879673827352738173763243717031 1 7 (-87980209284672) box27919_15_gram31 box27919_15_gram32
private theorem box27919_15_gram30_checked : box27919_15_gram30.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram30_run box27919_15_gram30_left_eq box27919_15_gram30_right_eq box27919_15_gram31_checked box27919_15_gram32_checked

def box27919_15_gram28 : Tree 12 := .split 22 0x63b99673b35263b96387b3755273b352b7819681768153413270618498739173817397535471537143717031 3 7 (35376122577543) box27919_15_gram29 box27919_15_gram30
private theorem box27919_15_gram28_checked : box27919_15_gram28.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram28_run box27919_15_gram28_left_eq box27919_15_gram28_right_eq box27919_15_gram29_checked box27919_15_gram30_checked

private def box27919_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram27_right.bind (run row27919Orientation.signs 22 0x63b99673b35263b96387b287b375827352739753b352b7819681768153413270618491738173547143717031))).map Grid.toRows)
private def box27919_15_gram33_run0 : Option (Grid 12) := box27919_15_gram33_run0Rows.map Grid.ofRows
private theorem box27919_15_gram33_run0_eq : (box27919_15_gram27_right.bind (run row27919Orientation.signs 22 0x63b99673b35263b96387b287b375827352739753b352b7819681768153413270618491738173547143717031)) = box27919_15_gram33_run0 := by decide +kernel

private theorem box27919_15_gram33_run : box27919_15_gram27_right.bind (run row27919Orientation.signs 22 0x63b99673b35263b96387b287b375827352739753b352b7819681768153413270618491738173547143717031) = box27919_15_gram33_run0 :=
  box27919_15_gram33_run0_eq

private def box27919_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram33_run0 0 0 3 7 (35376122577543) false).map Grid.toRows)
private def box27919_15_gram33_left : Option (Grid 12) := box27919_15_gram33_leftRows.map Grid.ofRows
private theorem box27919_15_gram33_left_eq : splitChild? row27919Orientation.signs box27919_15_gram33_run0 0 0 3 7 (35376122577543) false = box27919_15_gram33_left := by decide +kernel

private def box27919_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram33_run0 0 0 3 7 (35376122577543) true).map Grid.toRows)
private def box27919_15_gram33_right : Option (Grid 12) := box27919_15_gram33_rightRows.map Grid.ofRows
private theorem box27919_15_gram33_right_eq : splitChild? row27919Orientation.signs box27919_15_gram33_run0 0 0 3 7 (35376122577543) true = box27919_15_gram33_right := by decide +kernel

private def box27919_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram33_left.bind (run row27919Orientation.signs 32 0xb873b753b3923271213032b9b28792a6a276b375b7839673763263b96387a796b375b78396739753b35276325341327063b96387b375b7839673827352739253b7327632437170313270))).map Grid.toRows)
private def box27919_15_gram34_run0 : Option (Grid 12) := box27919_15_gram34_run0Rows.map Grid.ofRows
private theorem box27919_15_gram34_run0_eq : (box27919_15_gram33_left.bind (run row27919Orientation.signs 32 0xb873b753b3923271213032b9b28792a6a276b375b7839673763263b96387a796b375b78396739753b35276325341327063b96387b375b7839673827352739253b7327632437170313270)) = box27919_15_gram34_run0 := by decide +kernel

private def box27919_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram34_run0.bind (run row27919Orientation.signs 5 0xb873b753b39232712130))).map Grid.toRows)
private def box27919_15_gram34_run32 : Option (Grid 12) := box27919_15_gram34_run32Rows.map Grid.ofRows
private theorem box27919_15_gram34_run32_eq : (box27919_15_gram34_run0.bind (run row27919Orientation.signs 5 0xb873b753b39232712130)) = box27919_15_gram34_run32 := by decide +kernel

private theorem box27919_15_gram34_run : box27919_15_gram33_left.bind (run row27919Orientation.signs 37 0xb873b753b3923271213032b9b28792a6a276b375b7839673763263b96387a796b375b78396739753b35276325341327063b96387b375b7839673827352739253b7327632437170313270) = box27919_15_gram34_run32 :=
  run_from_eq row27919Orientation.signs 32 5 0xb873b753b3923271213032b9b28792a6a276b375b7839673763263b96387a796b375b78396739753b35276325341327063b96387b375b7839673827352739253b7327632437170313270 box27919_15_gram34_run0_eq (box27919_15_gram34_run32_eq)

def box27919_15_gram34 : Tree 12 := .close 37 0xb873b753b3923271213032b9b28792a6a276b375b7839673763263b96387a796b375b78396739753b35276325341327063b96387b375b7839673827352739253b7327632437170313270
private theorem box27919_15_gram34_checked : box27919_15_gram34.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box27919_15_gram34_run (by decide +kernel)

private def box27919_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram33_right.bind (run row27919Orientation.signs 32 0x312032b921b9b28792a6b375b175b78396739173b392973292a6a295a574a7939673a352638792a6a276a574a7939673a352a590a540a0766073a562a0627632a79163b9a276b375a19465736073925360b27632b78194b0945063b96387b287b475b375b084967352739173507397539053b352b152b052b7327632b7815341504140313270b4758473827352738173217380735073b732437170313270))).map Grid.toRows)
private def box27919_15_gram35_run0 : Option (Grid 12) := box27919_15_gram35_run0Rows.map Grid.ofRows
private theorem box27919_15_gram35_run0_eq : (box27919_15_gram33_right.bind (run row27919Orientation.signs 32 0x312032b921b9b28792a6b375b175b78396739173b392973292a6a295a574a7939673a352638792a6a276a574a7939673a352a590a540a0766073a562a0627632a79163b9a276b375a19465736073925360b27632b78194b0945063b96387b287b475b375b084967352739173507397539053b352b152b052b7327632b7815341504140313270b4758473827352738173217380735073b732437170313270)) = box27919_15_gram35_run0 := by decide +kernel

private def box27919_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram35_run0.bind (run row27919Orientation.signs 32 0x312032b921b9b28792a6b375b175b78396739173b392973292a6a295a574a7939673a352638792a6a276a574a7939673a352a590a540a0766073a562a0627632a79163b9a276b375a19465736073925360b27632b78194b0945063b96387))).map Grid.toRows)
private def box27919_15_gram35_run32 : Option (Grid 12) := box27919_15_gram35_run32Rows.map Grid.ofRows
private theorem box27919_15_gram35_run32_eq : (box27919_15_gram35_run0.bind (run row27919Orientation.signs 32 0x312032b921b9b28792a6b375b175b78396739173b392973292a6a295a574a7939673a352638792a6a276a574a7939673a352a590a540a0766073a562a0627632a79163b9a276b375a19465736073925360b27632b78194b0945063b96387)) = box27919_15_gram35_run32 := by decide +kernel

private def box27919_15_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram35_run32.bind (run row27919Orientation.signs 15 0x312032b921b9b28792a6b375b175b78396739173b392973292a6a295a574))).map Grid.toRows)
private def box27919_15_gram35_run64 : Option (Grid 12) := box27919_15_gram35_run64Rows.map Grid.ofRows
private theorem box27919_15_gram35_run64_eq : (box27919_15_gram35_run32.bind (run row27919Orientation.signs 15 0x312032b921b9b28792a6b375b175b78396739173b392973292a6a295a574)) = box27919_15_gram35_run64 := by decide +kernel

private theorem box27919_15_gram35_run : box27919_15_gram33_right.bind (run row27919Orientation.signs 79 0x312032b921b9b28792a6b375b175b78396739173b392973292a6a295a574a7939673a352638792a6a276a574a7939673a352a590a540a0766073a562a0627632a79163b9a276b375a19465736073925360b27632b78194b0945063b96387b287b475b375b084967352739173507397539053b352b152b052b7327632b7815341504140313270b4758473827352738173217380735073b732437170313270) = box27919_15_gram35_run64 :=
  run_from_eq row27919Orientation.signs 32 47 0x312032b921b9b28792a6b375b175b78396739173b392973292a6a295a574a7939673a352638792a6a276a574a7939673a352a590a540a0766073a562a0627632a79163b9a276b375a19465736073925360b27632b78194b0945063b96387b287b475b375b084967352739173507397539053b352b152b052b7327632b7815341504140313270b4758473827352738173217380735073b732437170313270 box27919_15_gram35_run0_eq (run_from_eq row27919Orientation.signs 32 15 0x312032b921b9b28792a6b375b175b78396739173b392973292a6a295a574a7939673a352638792a6a276a574a7939673a352a590a540a0766073a562a0627632a79163b9a276b375a19465736073925360b27632b78194b0945063b96387 box27919_15_gram35_run32_eq (box27919_15_gram35_run64_eq))

def box27919_15_gram35 : Tree 12 := .close 79 0x312032b921b9b28792a6b375b175b78396739173b392973292a6a295a574a7939673a352638792a6a276a574a7939673a352a590a540a0766073a562a0627632a79163b9a276b375a19465736073925360b27632b78194b0945063b96387b287b475b375b084967352739173507397539053b352b152b052b7327632b7815341504140313270b4758473827352738173217380735073b732437170313270
private theorem box27919_15_gram35_checked : box27919_15_gram35.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box27919_15_gram35_run (by decide +kernel)

def box27919_15_gram33 : Tree 12 := .split 22 0x63b99673b35263b96387b287b375827352739753b352b7819681768153413270618491738173547143717031 3 7 (35376122577543) box27919_15_gram34 box27919_15_gram35
private theorem box27919_15_gram33_checked : box27919_15_gram33.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram33_run box27919_15_gram33_left_eq box27919_15_gram33_right_eq box27919_15_gram34_checked box27919_15_gram35_checked

def box27919_15_gram27 : Tree 12 := .split 2 0x97536152 1 7 (-82698042254575) box27919_15_gram28 box27919_15_gram33
theorem box27919_15_gram27_checked : box27919_15_gram27.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram27_run box27919_15_gram27_left_eq box27919_15_gram27_right_eq box27919_15_gram28_checked box27919_15_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
