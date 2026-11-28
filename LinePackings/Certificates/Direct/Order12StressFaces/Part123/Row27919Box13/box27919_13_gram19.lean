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
private def box27919_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram18_left.bind (run row27919Orientation.signs 5 0x437585b2b78154718271))).map Grid.toRows)
private def box27919_13_gram19_run0 : Option (Grid 12) := box27919_13_gram19_run0Rows.map Grid.ofRows
private theorem box27919_13_gram19_run0_eq : (box27919_13_gram18_left.bind (run row27919Orientation.signs 5 0x437585b2b78154718271)) = box27919_13_gram19_run0 := by decide +kernel

private theorem box27919_13_gram19_run : box27919_13_gram18_left.bind (run row27919Orientation.signs 5 0x437585b2b78154718271) = box27919_13_gram19_run0 :=
  box27919_13_gram19_run0_eq

private def box27919_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram19_run0 0 0 3 7 (38884992314176) false).map Grid.toRows)
private def box27919_13_gram19_left : Option (Grid 12) := box27919_13_gram19_leftRows.map Grid.ofRows
private theorem box27919_13_gram19_left_eq : splitChild? row27919Orientation.signs box27919_13_gram19_run0 0 0 3 7 (38884992314176) false = box27919_13_gram19_left := by decide +kernel

private def box27919_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram19_run0 0 0 3 7 (38884992314176) true).map Grid.toRows)
private def box27919_13_gram19_right : Option (Grid 12) := box27919_13_gram19_rightRows.map Grid.ofRows
private theorem box27919_13_gram19_right_eq : splitChild? row27919Orientation.signs box27919_13_gram19_run0 0 0 3 7 (38884992314176) true = box27919_13_gram19_right := by decide +kernel

private def box27919_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram19_left.bind (run row27919Orientation.signs 5 0x61523270947597537031))).map Grid.toRows)
private def box27919_13_gram20_run0 : Option (Grid 12) := box27919_13_gram20_run0Rows.map Grid.ofRows
private theorem box27919_13_gram20_run0_eq : (box27919_13_gram19_left.bind (run row27919Orientation.signs 5 0x61523270947597537031)) = box27919_13_gram20_run0 := by decide +kernel

private theorem box27919_13_gram20_run : box27919_13_gram19_left.bind (run row27919Orientation.signs 5 0x61523270947597537031) = box27919_13_gram20_run0 :=
  box27919_13_gram20_run0_eq

private def box27919_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram20_run0 0 0 1 7 (-104269197212973) false).map Grid.toRows)
private def box27919_13_gram20_left : Option (Grid 12) := box27919_13_gram20_leftRows.map Grid.ofRows
private theorem box27919_13_gram20_left_eq : splitChild? row27919Orientation.signs box27919_13_gram20_run0 0 0 1 7 (-104269197212973) false = box27919_13_gram20_left := by decide +kernel

private def box27919_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram20_run0 0 0 1 7 (-104269197212973) true).map Grid.toRows)
private def box27919_13_gram20_right : Option (Grid 12) := box27919_13_gram20_rightRows.map Grid.ofRows
private theorem box27919_13_gram20_right_eq : splitChild? row27919Orientation.signs box27919_13_gram20_run0 0 0 1 7 (-104269197212973) true = box27919_13_gram20_right := by decide +kernel

private def box27919_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram20_left.bind (run row27919Orientation.signs 32 0x9730972092a590a4a5749073a763a5639753945365b2a062a395a295a5746073925360b2a7915341403163b943b8638792b6b475b375b084a1747683967384735273b3527632a791b7515341403163b943b8b287b475b375b175a1945273917397539653945365b2b352b7818271b7515341327063b996b76387b287b375b1755273817380739753b352b7817681547153714371827132717031))).map Grid.toRows)
private def box27919_13_gram21_run0 : Option (Grid 12) := box27919_13_gram21_run0Rows.map Grid.ofRows
private theorem box27919_13_gram21_run0_eq : (box27919_13_gram20_left.bind (run row27919Orientation.signs 32 0x9730972092a590a4a5749073a763a5639753945365b2a062a395a295a5746073925360b2a7915341403163b943b8638792b6b475b375b084a1747683967384735273b3527632a791b7515341403163b943b8b287b475b375b175a1945273917397539653945365b2b352b7818271b7515341327063b996b76387b287b375b1755273817380739753b352b7817681547153714371827132717031)) = box27919_13_gram21_run0 := by decide +kernel

private def box27919_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram21_run0.bind (run row27919Orientation.signs 32 0x9730972092a590a4a5749073a763a5639753945365b2a062a395a295a5746073925360b2a7915341403163b943b8638792b6b475b375b084a1747683967384735273b3527632a791b7515341403163b943b8b287b475b375b175))).map Grid.toRows)
private def box27919_13_gram21_run32 : Option (Grid 12) := box27919_13_gram21_run32Rows.map Grid.ofRows
private theorem box27919_13_gram21_run32_eq : (box27919_13_gram21_run0.bind (run row27919Orientation.signs 32 0x9730972092a590a4a5749073a763a5639753945365b2a062a395a295a5746073925360b2a7915341403163b943b8638792b6b475b375b084a1747683967384735273b3527632a791b7515341403163b943b8b287b475b375b175)) = box27919_13_gram21_run32 := by decide +kernel

private def box27919_13_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram21_run32.bind (run row27919Orientation.signs 13 0x9730972092a590a4a5749073a763a5639753945365b2a062a395))).map Grid.toRows)
private def box27919_13_gram21_run64 : Option (Grid 12) := box27919_13_gram21_run64Rows.map Grid.ofRows
private theorem box27919_13_gram21_run64_eq : (box27919_13_gram21_run32.bind (run row27919Orientation.signs 13 0x9730972092a590a4a5749073a763a5639753945365b2a062a395)) = box27919_13_gram21_run64 := by decide +kernel

private theorem box27919_13_gram21_run : box27919_13_gram20_left.bind (run row27919Orientation.signs 77 0x9730972092a590a4a5749073a763a5639753945365b2a062a395a295a5746073925360b2a7915341403163b943b8638792b6b475b375b084a1747683967384735273b3527632a791b7515341403163b943b8b287b475b375b175a1945273917397539653945365b2b352b7818271b7515341327063b996b76387b287b375b1755273817380739753b352b7817681547153714371827132717031) = box27919_13_gram21_run64 :=
  run_from_eq row27919Orientation.signs 32 45 0x9730972092a590a4a5749073a763a5639753945365b2a062a395a295a5746073925360b2a7915341403163b943b8638792b6b475b375b084a1747683967384735273b3527632a791b7515341403163b943b8b287b475b375b175a1945273917397539653945365b2b352b7818271b7515341327063b996b76387b287b375b1755273817380739753b352b7817681547153714371827132717031 box27919_13_gram21_run0_eq (run_from_eq row27919Orientation.signs 32 13 0x9730972092a590a4a5749073a763a5639753945365b2a062a395a295a5746073925360b2a7915341403163b943b8638792b6b475b375b084a1747683967384735273b3527632a791b7515341403163b943b8b287b475b375b175 box27919_13_gram21_run32_eq (box27919_13_gram21_run64_eq))

def box27919_13_gram21 : Tree 12 := .close 77 0x9730972092a590a4a5749073a763a5639753945365b2a062a395a295a5746073925360b2a7915341403163b943b8638792b6b475b375b084a1747683967384735273b3527632a791b7515341403163b943b8b287b475b375b175a1945273917397539653945365b2b352b7818271b7515341327063b996b76387b287b375b1755273817380739753b352b7817681547153714371827132717031
private theorem box27919_13_gram21_checked : box27919_13_gram21.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram21_run (by decide +kernel)

private def box27919_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram20_right.bind (run row27919Orientation.signs 20 0xb475b352b75163b996b76387b375b17552739753b352b78176815341403132708173547143717031))).map Grid.toRows)
private def box27919_13_gram22_run0 : Option (Grid 12) := box27919_13_gram22_run0Rows.map Grid.ofRows
private theorem box27919_13_gram22_run0_eq : (box27919_13_gram20_right.bind (run row27919Orientation.signs 20 0xb475b352b75163b996b76387b375b17552739753b352b78176815341403132708173547143717031)) = box27919_13_gram22_run0 := by decide +kernel

private theorem box27919_13_gram22_run : box27919_13_gram20_right.bind (run row27919Orientation.signs 20 0xb475b352b75163b996b76387b375b17552739753b352b78176815341403132708173547143717031) = box27919_13_gram22_run0 :=
  box27919_13_gram22_run0_eq

private def box27919_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram22_run0 0 0 3 7 (33283642208252) false).map Grid.toRows)
private def box27919_13_gram22_left : Option (Grid 12) := box27919_13_gram22_leftRows.map Grid.ofRows
private theorem box27919_13_gram22_left_eq : splitChild? row27919Orientation.signs box27919_13_gram22_run0 0 0 3 7 (33283642208252) false = box27919_13_gram22_left := by decide +kernel

private def box27919_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram22_run0 0 0 3 7 (33283642208252) true).map Grid.toRows)
private def box27919_13_gram22_right : Option (Grid 12) := box27919_13_gram22_rightRows.map Grid.ofRows
private theorem box27919_13_gram22_right_eq : splitChild? row27919Orientation.signs box27919_13_gram22_run0 0 0 3 7 (33283642208252) true = box27919_13_gram22_right := by decide +kernel

private def box27919_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram22_left.bind (run row27919Orientation.signs 32 0x732032b9b28792a6a295b375a574a27496737632a791b78142703270425063b9638792b6b285b375a194b783967385739173817350739753945392537632437170313270))).map Grid.toRows)
private def box27919_13_gram23_run0 : Option (Grid 12) := box27919_13_gram23_run0Rows.map Grid.ofRows
private theorem box27919_13_gram23_run0_eq : (box27919_13_gram22_left.bind (run row27919Orientation.signs 32 0x732032b9b28792a6a295b375a574a27496737632a791b78142703270425063b9638792b6b285b375a194b783967385739173817350739753945392537632437170313270)) = box27919_13_gram23_run0 := by decide +kernel

private def box27919_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram23_run0.bind (run row27919Orientation.signs 2 0x732032b9))).map Grid.toRows)
private def box27919_13_gram23_run32 : Option (Grid 12) := box27919_13_gram23_run32Rows.map Grid.ofRows
private theorem box27919_13_gram23_run32_eq : (box27919_13_gram23_run0.bind (run row27919Orientation.signs 2 0x732032b9)) = box27919_13_gram23_run32 := by decide +kernel

private theorem box27919_13_gram23_run : box27919_13_gram22_left.bind (run row27919Orientation.signs 34 0x732032b9b28792a6a295b375a574a27496737632a791b78142703270425063b9638792b6b285b375a194b783967385739173817350739753945392537632437170313270) = box27919_13_gram23_run32 :=
  run_from_eq row27919Orientation.signs 32 2 0x732032b9b28792a6a295b375a574a27496737632a791b78142703270425063b9638792b6b285b375a194b783967385739173817350739753945392537632437170313270 box27919_13_gram23_run0_eq (box27919_13_gram23_run32_eq)

def box27919_13_gram23 : Tree 12 := .close 34 0x732032b9b28792a6a295b375a574a27496737632a791b78142703270425063b9638792b6b285b375a194b783967385739173817350739753945392537632437170313270
private theorem box27919_13_gram23_checked : box27919_13_gram23.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram23_run (by decide +kernel)

private def box27919_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram22_right.bind (run row27919Orientation.signs 32 0x945395b2b2a194a0ba90213032b992a6a295a095a574a17496739253a0627632a791a29163b96387b28792a6a276b375b175a174967382735273917321739073607350739753925360b2b0527632a791b7815341327063b96387b287a194b084967384738273527391738173807397539453763243717031))).map Grid.toRows)
private def box27919_13_gram24_run0 : Option (Grid 12) := box27919_13_gram24_run0Rows.map Grid.ofRows
private theorem box27919_13_gram24_run0_eq : (box27919_13_gram22_right.bind (run row27919Orientation.signs 32 0x945395b2b2a194a0ba90213032b992a6a295a095a574a17496739253a0627632a791a29163b96387b28792a6a276b375b175a174967382735273917321739073607350739753925360b2b0527632a791b7815341327063b96387b287a194b084967384738273527391738173807397539453763243717031)) = box27919_13_gram24_run0 := by decide +kernel

private def box27919_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram24_run0.bind (run row27919Orientation.signs 28 0x945395b2b2a194a0ba90213032b992a6a295a095a574a17496739253a0627632a791a29163b96387b28792a6a276b375b175a17496738273))).map Grid.toRows)
private def box27919_13_gram24_run32 : Option (Grid 12) := box27919_13_gram24_run32Rows.map Grid.ofRows
private theorem box27919_13_gram24_run32_eq : (box27919_13_gram24_run0.bind (run row27919Orientation.signs 28 0x945395b2b2a194a0ba90213032b992a6a295a095a574a17496739253a0627632a791a29163b96387b28792a6a276b375b175a17496738273)) = box27919_13_gram24_run32 := by decide +kernel

private theorem box27919_13_gram24_run : box27919_13_gram22_right.bind (run row27919Orientation.signs 60 0x945395b2b2a194a0ba90213032b992a6a295a095a574a17496739253a0627632a791a29163b96387b28792a6a276b375b175a174967382735273917321739073607350739753925360b2b0527632a791b7815341327063b96387b287a194b084967384738273527391738173807397539453763243717031) = box27919_13_gram24_run32 :=
  run_from_eq row27919Orientation.signs 32 28 0x945395b2b2a194a0ba90213032b992a6a295a095a574a17496739253a0627632a791a29163b96387b28792a6a276b375b175a174967382735273917321739073607350739753925360b2b0527632a791b7815341327063b96387b287a194b084967384738273527391738173807397539453763243717031 box27919_13_gram24_run0_eq (box27919_13_gram24_run32_eq)

def box27919_13_gram24 : Tree 12 := .close 60 0x945395b2b2a194a0ba90213032b992a6a295a095a574a17496739253a0627632a791a29163b96387b28792a6a276b375b175a174967382735273917321739073607350739753925360b2b0527632a791b7815341327063b96387b287a194b084967384738273527391738173807397539453763243717031
private theorem box27919_13_gram24_checked : box27919_13_gram24.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram24_run (by decide +kernel)

def box27919_13_gram22 : Tree 12 := .split 20 0xb475b352b75163b996b76387b375b17552739753b352b78176815341403132708173547143717031 3 7 (33283642208252) box27919_13_gram23 box27919_13_gram24
private theorem box27919_13_gram22_checked : box27919_13_gram22.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram22_run box27919_13_gram22_left_eq box27919_13_gram22_right_eq box27919_13_gram23_checked box27919_13_gram24_checked

def box27919_13_gram20 : Tree 12 := .split 5 0x61523270947597537031 1 7 (-104269197212973) box27919_13_gram21 box27919_13_gram22
private theorem box27919_13_gram20_checked : box27919_13_gram20.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram20_run box27919_13_gram20_left_eq box27919_13_gram20_right_eq box27919_13_gram21_checked box27919_13_gram22_checked

private theorem box27919_13_gram25_run : box27919_13_gram19_right.bind (run row27919Orientation.signs 0 0x0) = box27919_13_gram19_right :=
  run_from_zero row27919Orientation.signs 0 box27919_13_gram19_right

private def box27919_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram19_right 0 0 1 7 (-104269197212973) false).map Grid.toRows)
private def box27919_13_gram25_left : Option (Grid 12) := box27919_13_gram25_leftRows.map Grid.ofRows
private theorem box27919_13_gram25_left_eq : splitChild? row27919Orientation.signs box27919_13_gram19_right 0 0 1 7 (-104269197212973) false = box27919_13_gram25_left := by decide +kernel

private def box27919_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram19_right 0 0 1 7 (-104269197212973) true).map Grid.toRows)
private def box27919_13_gram25_right : Option (Grid 12) := box27919_13_gram25_rightRows.map Grid.ofRows
private theorem box27919_13_gram25_right_eq : splitChild? row27919Orientation.signs box27919_13_gram19_right 0 0 1 7 (-104269197212973) true = box27919_13_gram25_right := by decide +kernel

private def box27919_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram25_left.bind (run row27919Orientation.signs 32 0x63b963879653763263b963879653763263b963879653763263b9a095a574a1749653a791a04163b96387a174a79176818471a1748173965365b2b3526152a7915021213063b996b76387528792b682b5b475b3758175a19485735273917397539453b751534140313270b287b17585b2b78154714371827132717031))).map Grid.toRows)
private def box27919_13_gram26_run0 : Option (Grid 12) := box27919_13_gram26_run0Rows.map Grid.ofRows
private theorem box27919_13_gram26_run0_eq : (box27919_13_gram25_left.bind (run row27919Orientation.signs 32 0x63b963879653763263b963879653763263b963879653763263b9a095a574a1749653a791a04163b96387a174a79176818471a1748173965365b2b3526152a7915021213063b996b76387528792b682b5b475b3758175a19485735273917397539453b751534140313270b287b17585b2b78154714371827132717031)) = box27919_13_gram26_run0 := by decide +kernel

private def box27919_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram26_run0.bind (run row27919Orientation.signs 30 0x63b963879653763263b963879653763263b963879653763263b9a095a574a1749653a791a04163b96387a174a79176818471a1748173965365b2b352))).map Grid.toRows)
private def box27919_13_gram26_run32 : Option (Grid 12) := box27919_13_gram26_run32Rows.map Grid.ofRows
private theorem box27919_13_gram26_run32_eq : (box27919_13_gram26_run0.bind (run row27919Orientation.signs 30 0x63b963879653763263b963879653763263b963879653763263b9a095a574a1749653a791a04163b96387a174a79176818471a1748173965365b2b352)) = box27919_13_gram26_run32 := by decide +kernel

private theorem box27919_13_gram26_run : box27919_13_gram25_left.bind (run row27919Orientation.signs 62 0x63b963879653763263b963879653763263b963879653763263b9a095a574a1749653a791a04163b96387a174a79176818471a1748173965365b2b3526152a7915021213063b996b76387528792b682b5b475b3758175a19485735273917397539453b751534140313270b287b17585b2b78154714371827132717031) = box27919_13_gram26_run32 :=
  run_from_eq row27919Orientation.signs 32 30 0x63b963879653763263b963879653763263b963879653763263b9a095a574a1749653a791a04163b96387a174a79176818471a1748173965365b2b3526152a7915021213063b996b76387528792b682b5b475b3758175a19485735273917397539453b751534140313270b287b17585b2b78154714371827132717031 box27919_13_gram26_run0_eq (box27919_13_gram26_run32_eq)

private def box27919_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram26_run32 0 0 3 7 (44486342420100) false).map Grid.toRows)
private def box27919_13_gram26_left : Option (Grid 12) := box27919_13_gram26_leftRows.map Grid.ofRows
private theorem box27919_13_gram26_left_eq : splitChild? row27919Orientation.signs box27919_13_gram26_run32 0 0 3 7 (44486342420100) false = box27919_13_gram26_left := by decide +kernel

private def box27919_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram26_run32 0 0 3 7 (44486342420100) true).map Grid.toRows)
private def box27919_13_gram26_right : Option (Grid 12) := box27919_13_gram26_rightRows.map Grid.ofRows
private theorem box27919_13_gram26_right_eq : splitChild? row27919Orientation.signs box27919_13_gram26_run32 0 0 3 7 (44486342420100) true = box27919_13_gram26_right := by decide +kernel

private def box27919_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram26_left.bind (run row27919Orientation.signs 32 0xba90ba40b0a940a9a095b47590a4b084a574a793908398739853a062a352ba21a590a7402130a395a295a095b785b475a574a17490839873857360735073985397539453925360b2a0627632a791a291b4818471534140313270213063b96387b2875287b785b375b084a27476839673857391738173807360739753925376324371423170313270))).map Grid.toRows)
private def box27919_13_gram27_run0 : Option (Grid 12) := box27919_13_gram27_run0Rows.map Grid.ofRows
private theorem box27919_13_gram27_run0_eq : (box27919_13_gram26_left.bind (run row27919Orientation.signs 32 0xba90ba40b0a940a9a095b47590a4b084a574a793908398739853a062a352ba21a590a7402130a395a295a095b785b475a574a17490839873857360735073985397539453925360b2a0627632a791a291b4818471534140313270213063b96387b2875287b785b375b084a27476839673857391738173807360739753925376324371423170313270)) = box27919_13_gram27_run0 := by decide +kernel

private def box27919_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram27_run0.bind (run row27919Orientation.signs 32 0xba90ba40b0a940a9a095b47590a4b084a574a793908398739853a062a352ba21a590a7402130a395a295a095b785b475a574a17490839873857360735073985397539453925360b2))).map Grid.toRows)
private def box27919_13_gram27_run32 : Option (Grid 12) := box27919_13_gram27_run32Rows.map Grid.ofRows
private theorem box27919_13_gram27_run32_eq : (box27919_13_gram27_run0.bind (run row27919Orientation.signs 32 0xba90ba40b0a940a9a095b47590a4b084a574a793908398739853a062a352ba21a590a7402130a395a295a095b785b475a574a17490839873857360735073985397539453925360b2)) = box27919_13_gram27_run32 := by decide +kernel

private def box27919_13_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram27_run32.bind (run row27919Orientation.signs 4 0xba90ba40b0a940a9))).map Grid.toRows)
private def box27919_13_gram27_run64 : Option (Grid 12) := box27919_13_gram27_run64Rows.map Grid.ofRows
private theorem box27919_13_gram27_run64_eq : (box27919_13_gram27_run32.bind (run row27919Orientation.signs 4 0xba90ba40b0a940a9)) = box27919_13_gram27_run64 := by decide +kernel

private theorem box27919_13_gram27_run : box27919_13_gram26_left.bind (run row27919Orientation.signs 68 0xba90ba40b0a940a9a095b47590a4b084a574a793908398739853a062a352ba21a590a7402130a395a295a095b785b475a574a17490839873857360735073985397539453925360b2a0627632a791a291b4818471534140313270213063b96387b2875287b785b375b084a27476839673857391738173807360739753925376324371423170313270) = box27919_13_gram27_run64 :=
  run_from_eq row27919Orientation.signs 32 36 0xba90ba40b0a940a9a095b47590a4b084a574a793908398739853a062a352ba21a590a7402130a395a295a095b785b475a574a17490839873857360735073985397539453925360b2a0627632a791a291b4818471534140313270213063b96387b2875287b785b375b084a27476839673857391738173807360739753925376324371423170313270 box27919_13_gram27_run0_eq (run_from_eq row27919Orientation.signs 32 4 0xba90ba40b0a940a9a095b47590a4b084a574a793908398739853a062a352ba21a590a7402130a395a295a095b785b475a574a17490839873857360735073985397539453925360b2 box27919_13_gram27_run32_eq (box27919_13_gram27_run64_eq))

def box27919_13_gram27 : Tree 12 := .close 68 0xba90ba40b0a940a9a095b47590a4b084a574a793908398739853a062a352ba21a590a7402130a395a295a095b785b475a574a17490839873857360735073985397539453925360b2a0627632a791a291b4818471534140313270213063b96387b2875287b785b375b084a27476839673857391738173807360739753925376324371423170313270
private theorem box27919_13_gram27_checked : box27919_13_gram27.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram27_run (by decide +kernel)

private def box27919_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram26_right.bind (run row27919Orientation.signs 32 0xb1a2ba62b152a2b1b2a1ba21ba90b290213032b9b2a692a5a295b084a574a174ba93a793a593a062a352a590ba40a740528792a6a395a295b475b375b084a57490839873967385736073507398539753925360b2a062b0527632a791a391a091847153414031327063b9b287528792a6a295b785b084a27496738573917381739073807360735073975392534253b35276324371327170313270))).map Grid.toRows)
private def box27919_13_gram28_run0 : Option (Grid 12) := box27919_13_gram28_run0Rows.map Grid.ofRows
private theorem box27919_13_gram28_run0_eq : (box27919_13_gram26_right.bind (run row27919Orientation.signs 32 0xb1a2ba62b152a2b1b2a1ba21ba90b290213032b9b2a692a5a295b084a574a174ba93a793a593a062a352a590ba40a740528792a6a395a295b475b375b084a57490839873967385736073507398539753925360b2a062b0527632a791a391a091847153414031327063b9b287528792a6a295b785b084a27496738573917381739073807360735073975392534253b35276324371327170313270)) = box27919_13_gram28_run0 := by decide +kernel

private def box27919_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram28_run0.bind (run row27919Orientation.signs 32 0xb1a2ba62b152a2b1b2a1ba21ba90b290213032b9b2a692a5a295b084a574a174ba93a793a593a062a352a590ba40a740528792a6a395a295b475b375b084a57490839873967385736073507398539753925360b2a062b0527632))).map Grid.toRows)
private def box27919_13_gram28_run32 : Option (Grid 12) := box27919_13_gram28_run32Rows.map Grid.ofRows
private theorem box27919_13_gram28_run32_eq : (box27919_13_gram28_run0.bind (run row27919Orientation.signs 32 0xb1a2ba62b152a2b1b2a1ba21ba90b290213032b9b2a692a5a295b084a574a174ba93a793a593a062a352a590ba40a740528792a6a395a295b475b375b084a57490839873967385736073507398539753925360b2a062b0527632)) = box27919_13_gram28_run32 := by decide +kernel

private def box27919_13_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram28_run32.bind (run row27919Orientation.signs 13 0xb1a2ba62b152a2b1b2a1ba21ba90b290213032b9b2a692a5a295))).map Grid.toRows)
private def box27919_13_gram28_run64 : Option (Grid 12) := box27919_13_gram28_run64Rows.map Grid.ofRows
private theorem box27919_13_gram28_run64_eq : (box27919_13_gram28_run32.bind (run row27919Orientation.signs 13 0xb1a2ba62b152a2b1b2a1ba21ba90b290213032b9b2a692a5a295)) = box27919_13_gram28_run64 := by decide +kernel

private theorem box27919_13_gram28_run : box27919_13_gram26_right.bind (run row27919Orientation.signs 77 0xb1a2ba62b152a2b1b2a1ba21ba90b290213032b9b2a692a5a295b084a574a174ba93a793a593a062a352a590ba40a740528792a6a395a295b475b375b084a57490839873967385736073507398539753925360b2a062b0527632a791a391a091847153414031327063b9b287528792a6a295b785b084a27496738573917381739073807360735073975392534253b35276324371327170313270) = box27919_13_gram28_run64 :=
  run_from_eq row27919Orientation.signs 32 45 0xb1a2ba62b152a2b1b2a1ba21ba90b290213032b9b2a692a5a295b084a574a174ba93a793a593a062a352a590ba40a740528792a6a395a295b475b375b084a57490839873967385736073507398539753925360b2a062b0527632a791a391a091847153414031327063b9b287528792a6a295b785b084a27496738573917381739073807360735073975392534253b35276324371327170313270 box27919_13_gram28_run0_eq (run_from_eq row27919Orientation.signs 32 13 0xb1a2ba62b152a2b1b2a1ba21ba90b290213032b9b2a692a5a295b084a574a174ba93a793a593a062a352a590ba40a740528792a6a395a295b475b375b084a57490839873967385736073507398539753925360b2a062b0527632 box27919_13_gram28_run32_eq (box27919_13_gram28_run64_eq))

def box27919_13_gram28 : Tree 12 := .close 77 0xb1a2ba62b152a2b1b2a1ba21ba90b290213032b9b2a692a5a295b084a574a174ba93a793a593a062a352a590ba40a740528792a6a395a295b475b375b084a57490839873967385736073507398539753925360b2a062b0527632a791a391a091847153414031327063b9b287528792a6a295b785b084a27496738573917381739073807360735073975392534253b35276324371327170313270
private theorem box27919_13_gram28_checked : box27919_13_gram28.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram28_run (by decide +kernel)

def box27919_13_gram26 : Tree 12 := .split 62 0x63b963879653763263b963879653763263b963879653763263b9a095a574a1749653a791a04163b96387a174a79176818471a1748173965365b2b3526152a7915021213063b996b76387528792b682b5b475b3758175a19485735273917397539453b751534140313270b287b17585b2b78154714371827132717031 3 7 (44486342420100) box27919_13_gram27 box27919_13_gram28
private theorem box27919_13_gram26_checked : box27919_13_gram26.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram26_run box27919_13_gram26_left_eq box27919_13_gram26_right_eq box27919_13_gram27_checked box27919_13_gram28_checked

private def box27919_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram25_right.bind (run row27919Orientation.signs 21 0x63b996b763877681b475b35261525287b785b37585732173975385715341403132708173547143717031))).map Grid.toRows)
private def box27919_13_gram29_run0 : Option (Grid 12) := box27919_13_gram29_run0Rows.map Grid.ofRows
private theorem box27919_13_gram29_run0_eq : (box27919_13_gram25_right.bind (run row27919Orientation.signs 21 0x63b996b763877681b475b35261525287b785b37585732173975385715341403132708173547143717031)) = box27919_13_gram29_run0 := by decide +kernel

private theorem box27919_13_gram29_run : box27919_13_gram25_right.bind (run row27919Orientation.signs 21 0x63b996b763877681b475b35261525287b785b37585732173975385715341403132708173547143717031) = box27919_13_gram29_run0 :=
  box27919_13_gram29_run0_eq

private def box27919_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram29_run0 0 0 3 7 (44486342420100) false).map Grid.toRows)
private def box27919_13_gram29_left : Option (Grid 12) := box27919_13_gram29_leftRows.map Grid.ofRows
private theorem box27919_13_gram29_left_eq : splitChild? row27919Orientation.signs box27919_13_gram29_run0 0 0 3 7 (44486342420100) false = box27919_13_gram29_left := by decide +kernel

private def box27919_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram29_run0 0 0 3 7 (44486342420100) true).map Grid.toRows)
private def box27919_13_gram29_right : Option (Grid 12) := box27919_13_gram29_rightRows.map Grid.ofRows
private theorem box27919_13_gram29_right_eq : splitChild? row27919Orientation.signs box27919_13_gram29_run0 0 0 3 7 (44486342420100) true = box27919_13_gram29_right := by decide +kernel

private def box27919_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram29_left.bind (run row27919Orientation.signs 32 0x321032a521a5a395a574a174a793a593a352a590a740a540a395a295a095a574a062a791a291a04160b9b084a274a174908398739673527321739853925360b2b0527632a79140314270327063b996b7b387638792b6b785b2858475a194b0848573527391738073507397539453437142317031))).map Grid.toRows)
private def box27919_13_gram30_run0 : Option (Grid 12) := box27919_13_gram30_run0Rows.map Grid.ofRows
private theorem box27919_13_gram30_run0_eq : (box27919_13_gram29_left.bind (run row27919Orientation.signs 32 0x321032a521a5a395a574a174a793a593a352a590a740a540a395a295a095a574a062a791a291a04160b9b084a274a174908398739673527321739853925360b2b0527632a79140314270327063b996b7b387638792b6b785b2858475a194b0848573527391738073507397539453437142317031)) = box27919_13_gram30_run0 := by decide +kernel

private def box27919_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram30_run0.bind (run row27919Orientation.signs 26 0x321032a521a5a395a574a174a793a593a352a590a740a540a395a295a095a574a062a791a291a04160b9b084a274a17490839873))).map Grid.toRows)
private def box27919_13_gram30_run32 : Option (Grid 12) := box27919_13_gram30_run32Rows.map Grid.ofRows
private theorem box27919_13_gram30_run32_eq : (box27919_13_gram30_run0.bind (run row27919Orientation.signs 26 0x321032a521a5a395a574a174a793a593a352a590a740a540a395a295a095a574a062a791a291a04160b9b084a274a17490839873)) = box27919_13_gram30_run32 := by decide +kernel

private theorem box27919_13_gram30_run : box27919_13_gram29_left.bind (run row27919Orientation.signs 58 0x321032a521a5a395a574a174a793a593a352a590a740a540a395a295a095a574a062a791a291a04160b9b084a274a174908398739673527321739853925360b2b0527632a79140314270327063b996b7b387638792b6b785b2858475a194b0848573527391738073507397539453437142317031) = box27919_13_gram30_run32 :=
  run_from_eq row27919Orientation.signs 32 26 0x321032a521a5a395a574a174a793a593a352a590a740a540a395a295a095a574a062a791a291a04160b9b084a274a174908398739673527321739853925360b2b0527632a79140314270327063b996b7b387638792b6b785b2858475a194b0848573527391738073507397539453437142317031 box27919_13_gram30_run0_eq (box27919_13_gram30_run32_eq)

def box27919_13_gram30 : Tree 12 := .close 58 0x321032a521a5a395a574a174a793a593a352a590a740a540a395a295a095a574a062a791a291a04160b9b084a274a174908398739673527321739853925360b2b0527632a79140314270327063b996b7b387638792b6b785b2858475a194b0848573527391738073507397539453437142317031
private theorem box27919_13_gram30_checked : box27919_13_gram30.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram30_run (by decide +kernel)

private def box27919_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram29_right.bind (run row27919Orientation.signs 32 0x321032a521a5a395a295a574a174a793a593a352a590a740a540a395a295a095a574a593a062a352a79160b992a6a295b084a574a274a1749673925360b2b0527632a791a041427063b9528792b6b285b475b375b084a17490839873967385738273917321735073985397537632a7917681847153414031327063b9b3875287b785a1949673857391738173807397539453b3524371327142317031))).map Grid.toRows)
private def box27919_13_gram31_run0 : Option (Grid 12) := box27919_13_gram31_run0Rows.map Grid.ofRows
private theorem box27919_13_gram31_run0_eq : (box27919_13_gram29_right.bind (run row27919Orientation.signs 32 0x321032a521a5a395a295a574a174a793a593a352a590a740a540a395a295a095a574a593a062a352a79160b992a6a295b084a574a274a1749673925360b2b0527632a791a041427063b9528792b6b285b475b375b084a17490839873967385738273917321735073985397537632a7917681847153414031327063b9b3875287b785a1949673857391738173807397539453b3524371327142317031)) = box27919_13_gram31_run0 := by decide +kernel

private def box27919_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram31_run0.bind (run row27919Orientation.signs 32 0x321032a521a5a395a295a574a174a793a593a352a590a740a540a395a295a095a574a593a062a352a79160b992a6a295b084a574a274a1749673925360b2b0527632a791a041427063b9528792b6b285b475b375b084a17490839873))).map Grid.toRows)
private def box27919_13_gram31_run32 : Option (Grid 12) := box27919_13_gram31_run32Rows.map Grid.ofRows
private theorem box27919_13_gram31_run32_eq : (box27919_13_gram31_run0.bind (run row27919Orientation.signs 32 0x321032a521a5a395a295a574a174a793a593a352a590a740a540a395a295a095a574a593a062a352a79160b992a6a295b084a574a274a1749673925360b2b0527632a791a041427063b9528792b6b285b475b375b084a17490839873)) = box27919_13_gram31_run32 := by decide +kernel

private def box27919_13_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram31_run32.bind (run row27919Orientation.signs 14 0x321032a521a5a395a295a574a174a793a593a352a590a740a540a395))).map Grid.toRows)
private def box27919_13_gram31_run64 : Option (Grid 12) := box27919_13_gram31_run64Rows.map Grid.ofRows
private theorem box27919_13_gram31_run64_eq : (box27919_13_gram31_run32.bind (run row27919Orientation.signs 14 0x321032a521a5a395a295a574a174a793a593a352a590a740a540a395)) = box27919_13_gram31_run64 := by decide +kernel

private theorem box27919_13_gram31_run : box27919_13_gram29_right.bind (run row27919Orientation.signs 78 0x321032a521a5a395a295a574a174a793a593a352a590a740a540a395a295a095a574a593a062a352a79160b992a6a295b084a574a274a1749673925360b2b0527632a791a041427063b9528792b6b285b475b375b084a17490839873967385738273917321735073985397537632a7917681847153414031327063b9b3875287b785a1949673857391738173807397539453b3524371327142317031) = box27919_13_gram31_run64 :=
  run_from_eq row27919Orientation.signs 32 46 0x321032a521a5a395a295a574a174a793a593a352a590a740a540a395a295a095a574a593a062a352a79160b992a6a295b084a574a274a1749673925360b2b0527632a791a041427063b9528792b6b285b475b375b084a17490839873967385738273917321735073985397537632a7917681847153414031327063b9b3875287b785a1949673857391738173807397539453b3524371327142317031 box27919_13_gram31_run0_eq (run_from_eq row27919Orientation.signs 32 14 0x321032a521a5a395a295a574a174a793a593a352a590a740a540a395a295a095a574a593a062a352a79160b992a6a295b084a574a274a1749673925360b2b0527632a791a041427063b9528792b6b285b475b375b084a17490839873 box27919_13_gram31_run32_eq (box27919_13_gram31_run64_eq))

def box27919_13_gram31 : Tree 12 := .close 78 0x321032a521a5a395a295a574a174a793a593a352a590a740a540a395a295a095a574a593a062a352a79160b992a6a295b084a574a274a1749673925360b2b0527632a791a041427063b9528792b6b285b475b375b084a17490839873967385738273917321735073985397537632a7917681847153414031327063b9b3875287b785a1949673857391738173807397539453b3524371327142317031
private theorem box27919_13_gram31_checked : box27919_13_gram31.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram31_run (by decide +kernel)

def box27919_13_gram29 : Tree 12 := .split 21 0x63b996b763877681b475b35261525287b785b37585732173975385715341403132708173547143717031 3 7 (44486342420100) box27919_13_gram30 box27919_13_gram31
private theorem box27919_13_gram29_checked : box27919_13_gram29.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram29_run box27919_13_gram29_left_eq box27919_13_gram29_right_eq box27919_13_gram30_checked box27919_13_gram31_checked

def box27919_13_gram25 : Tree 12 := .split 0 0x0 1 7 (-104269197212973) box27919_13_gram26 box27919_13_gram29
private theorem box27919_13_gram25_checked : box27919_13_gram25.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram25_run box27919_13_gram25_left_eq box27919_13_gram25_right_eq box27919_13_gram26_checked box27919_13_gram29_checked

def box27919_13_gram19 : Tree 12 := .split 5 0x437585b2b78154718271 3 7 (38884992314176) box27919_13_gram20 box27919_13_gram25
theorem box27919_13_gram19_checked : box27919_13_gram19.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram19_run box27919_13_gram19_left_eq box27919_13_gram19_right_eq box27919_13_gram20_checked box27919_13_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
