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
private def box27919_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram12_left.bind (run row27919Orientation.signs 7 0xb7514375b17585b2b78154718271))).map Grid.toRows)
private def box27919_14_gram13_run0 : Option (Grid 12) := box27919_14_gram13_run0Rows.map Grid.ofRows
private theorem box27919_14_gram13_run0_eq : (box27919_14_gram12_left.bind (run row27919Orientation.signs 7 0xb7514375b17585b2b78154718271)) = box27919_14_gram13_run0 := by decide +kernel

private theorem box27919_14_gram13_run : box27919_14_gram12_left.bind (run row27919Orientation.signs 7 0xb7514375b17585b2b78154718271) = box27919_14_gram13_run0 :=
  box27919_14_gram13_run0_eq

private def box27919_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram13_run0 0 0 3 7 (39879991436146) false).map Grid.toRows)
private def box27919_14_gram13_left : Option (Grid 12) := box27919_14_gram13_leftRows.map Grid.ofRows
private theorem box27919_14_gram13_left_eq : splitChild? row27919Orientation.signs box27919_14_gram13_run0 0 0 3 7 (39879991436146) false = box27919_14_gram13_left := by decide +kernel

private def box27919_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram13_run0 0 0 3 7 (39879991436146) true).map Grid.toRows)
private def box27919_14_gram13_right : Option (Grid 12) := box27919_14_gram13_rightRows.map Grid.ofRows
private theorem box27919_14_gram13_right_eq : splitChild? row27919Orientation.signs box27919_14_gram13_run0 0 0 3 7 (39879991436146) true = box27919_14_gram13_right := by decide +kernel

private def box27919_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram13_left.bind (run row27919Orientation.signs 24 0x768363b99673765363b9968565b2b3526387b28798738573827352739753765353413270b38763879475975343717031))).map Grid.toRows)
private def box27919_14_gram14_run0 : Option (Grid 12) := box27919_14_gram14_run0Rows.map Grid.ofRows
private theorem box27919_14_gram14_run0_eq : (box27919_14_gram13_left.bind (run row27919Orientation.signs 24 0x768363b99673765363b9968565b2b3526387b28798738573827352739753765353413270b38763879475975343717031)) = box27919_14_gram14_run0 := by decide +kernel

private theorem box27919_14_gram14_run : box27919_14_gram13_left.bind (run row27919Orientation.signs 24 0x768363b99673765363b9968565b2b3526387b28798738573827352739753765353413270b38763879475975343717031) = box27919_14_gram14_run0 :=
  box27919_14_gram14_run0_eq

private def box27919_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram14_run0 0 0 1 7 (-104056390865289) false).map Grid.toRows)
private def box27919_14_gram14_left : Option (Grid 12) := box27919_14_gram14_leftRows.map Grid.ofRows
private theorem box27919_14_gram14_left_eq : splitChild? row27919Orientation.signs box27919_14_gram14_run0 0 0 1 7 (-104056390865289) false = box27919_14_gram14_left := by decide +kernel

private def box27919_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram14_run0 0 0 1 7 (-104056390865289) true).map Grid.toRows)
private def box27919_14_gram14_right : Option (Grid 12) := box27919_14_gram14_rightRows.map Grid.ofRows
private theorem box27919_14_gram14_right_eq : splitChild? row27919Orientation.signs box27919_14_gram14_run0 0 0 1 7 (-104056390865289) true = box27919_14_gram14_right := by decide +kernel

private def box27919_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram14_left.bind (run row27919Orientation.signs 32 0x40a990a49073a062974194a0a295a095a5749073607360b2a062a791a291a041a276b084a17476836073507397539453925360b2a7915341403163b943b892b6b475b375a194b08476839673847352739173217397539453b352b751b45153414031327063b943b8b387b287528782b5b475b1759673807385b2b352b7815471437182713271b7517031))).map Grid.toRows)
private def box27919_14_gram15_run0 : Option (Grid 12) := box27919_14_gram15_run0Rows.map Grid.ofRows
private theorem box27919_14_gram15_run0_eq : (box27919_14_gram14_left.bind (run row27919Orientation.signs 32 0x40a990a49073a062974194a0a295a095a5749073607360b2a062a791a291a041a276b084a17476836073507397539453925360b2a7915341403163b943b892b6b475b375a194b08476839673847352739173217397539453b352b751b45153414031327063b943b8b387b287528782b5b475b1759673807385b2b352b7815471437182713271b7517031)) = box27919_14_gram15_run0 := by decide +kernel

private def box27919_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram15_run0.bind (run row27919Orientation.signs 32 0x40a990a49073a062974194a0a295a095a5749073607360b2a062a791a291a041a276b084a17476836073507397539453925360b2a7915341403163b943b892b6b475b375a194b0847683))).map Grid.toRows)
private def box27919_14_gram15_run32 : Option (Grid 12) := box27919_14_gram15_run32Rows.map Grid.ofRows
private theorem box27919_14_gram15_run32_eq : (box27919_14_gram15_run0.bind (run row27919Orientation.signs 32 0x40a990a49073a062974194a0a295a095a5749073607360b2a062a791a291a041a276b084a17476836073507397539453925360b2a7915341403163b943b892b6b475b375a194b0847683)) = box27919_14_gram15_run32 := by decide +kernel

private def box27919_14_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram15_run32.bind (run row27919Orientation.signs 5 0x40a990a49073a0629741))).map Grid.toRows)
private def box27919_14_gram15_run64 : Option (Grid 12) := box27919_14_gram15_run64Rows.map Grid.ofRows
private theorem box27919_14_gram15_run64_eq : (box27919_14_gram15_run32.bind (run row27919Orientation.signs 5 0x40a990a49073a0629741)) = box27919_14_gram15_run64 := by decide +kernel

private theorem box27919_14_gram15_run : box27919_14_gram14_left.bind (run row27919Orientation.signs 69 0x40a990a49073a062974194a0a295a095a5749073607360b2a062a791a291a041a276b084a17476836073507397539453925360b2a7915341403163b943b892b6b475b375a194b08476839673847352739173217397539453b352b751b45153414031327063b943b8b387b287528782b5b475b1759673807385b2b352b7815471437182713271b7517031) = box27919_14_gram15_run64 :=
  run_from_eq row27919Orientation.signs 32 37 0x40a990a49073a062974194a0a295a095a5749073607360b2a062a791a291a041a276b084a17476836073507397539453925360b2a7915341403163b943b892b6b475b375a194b08476839673847352739173217397539453b352b751b45153414031327063b943b8b387b287528782b5b475b1759673807385b2b352b7815471437182713271b7517031 box27919_14_gram15_run0_eq (run_from_eq row27919Orientation.signs 32 5 0x40a990a49073a062974194a0a295a095a5749073607360b2a062a791a291a041a276b084a17476836073507397539453925360b2a7915341403163b943b892b6b475b375a194b0847683 box27919_14_gram15_run32_eq (box27919_14_gram15_run64_eq))

def box27919_14_gram15 : Tree 12 := .close 69 0x40a990a49073a062974194a0a295a095a5749073607360b2a062a791a291a041a276b084a17476836073507397539453925360b2a7915341403163b943b892b6b475b375a194b08476839673847352739173217397539453b352b751b45153414031327063b943b8b387b287528782b5b475b1759673807385b2b352b7815471437182713271b7517031
private theorem box27919_14_gram15_checked : box27919_14_gram15.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box27919_14_gram15_run (by decide +kernel)

private def box27919_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram14_right.bind (run row27919Orientation.signs 9 0xb475b35252735341327054714371b7517031))).map Grid.toRows)
private def box27919_14_gram16_run0 : Option (Grid 12) := box27919_14_gram16_run0Rows.map Grid.ofRows
private theorem box27919_14_gram16_run0_eq : (box27919_14_gram14_right.bind (run row27919Orientation.signs 9 0xb475b35252735341327054714371b7517031)) = box27919_14_gram16_run0 := by decide +kernel

private theorem box27919_14_gram16_run : box27919_14_gram14_right.bind (run row27919Orientation.signs 9 0xb475b35252735341327054714371b7517031) = box27919_14_gram16_run0 :=
  box27919_14_gram16_run0_eq

private def box27919_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram16_run0 0 0 3 7 (34329176847428) false).map Grid.toRows)
private def box27919_14_gram16_left : Option (Grid 12) := box27919_14_gram16_leftRows.map Grid.ofRows
private theorem box27919_14_gram16_left_eq : splitChild? row27919Orientation.signs box27919_14_gram16_run0 0 0 3 7 (34329176847428) false = box27919_14_gram16_left := by decide +kernel

private def box27919_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram16_run0 0 0 3 7 (34329176847428) true).map Grid.toRows)
private def box27919_14_gram16_right : Option (Grid 12) := box27919_14_gram16_rightRows.map Grid.ofRows
private theorem box27919_14_gram16_right_eq : splitChild? row27919Orientation.signs box27919_14_gram16_run0 0 0 3 7 (34329176847428) true = box27919_14_gram16_right := by decide +kernel

private def box27919_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram16_left.bind (run row27919Orientation.signs 32 0x90a4a062a291403194b0213032b943b8b28792a6a276b475b375b084a174768396736073925360b2b0527632a791b781b751403163b96387b287328782b5b375b175a194b084b78376839673857384735273917381739073807350739753945343717031))).map Grid.toRows)
private def box27919_14_gram17_run0 : Option (Grid 12) := box27919_14_gram17_run0Rows.map Grid.ofRows
private theorem box27919_14_gram17_run0_eq : (box27919_14_gram16_left.bind (run row27919Orientation.signs 32 0x90a4a062a291403194b0213032b943b8b28792a6a276b475b375b084a174768396736073925360b2b0527632a791b781b751403163b96387b287328782b5b375b175a194b084b78376839673857384735273917381739073807350739753945343717031)) = box27919_14_gram17_run0 := by decide +kernel

private def box27919_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram17_run0.bind (run row27919Orientation.signs 18 0x90a4a062a291403194b0213032b943b8b28792a6a276b475b375b084a174768396736073))).map Grid.toRows)
private def box27919_14_gram17_run32 : Option (Grid 12) := box27919_14_gram17_run32Rows.map Grid.ofRows
private theorem box27919_14_gram17_run32_eq : (box27919_14_gram17_run0.bind (run row27919Orientation.signs 18 0x90a4a062a291403194b0213032b943b8b28792a6a276b475b375b084a174768396736073)) = box27919_14_gram17_run32 := by decide +kernel

private theorem box27919_14_gram17_run : box27919_14_gram16_left.bind (run row27919Orientation.signs 50 0x90a4a062a291403194b0213032b943b8b28792a6a276b475b375b084a174768396736073925360b2b0527632a791b781b751403163b96387b287328782b5b375b175a194b084b78376839673857384735273917381739073807350739753945343717031) = box27919_14_gram17_run32 :=
  run_from_eq row27919Orientation.signs 32 18 0x90a4a062a291403194b0213032b943b8b28792a6a276b475b375b084a174768396736073925360b2b0527632a791b781b751403163b96387b287328782b5b375b175a194b084b78376839673857384735273917381739073807350739753945343717031 box27919_14_gram17_run0_eq (box27919_14_gram17_run32_eq)

def box27919_14_gram17 : Tree 12 := .close 50 0x90a4a062a291403194b0213032b943b8b28792a6a276b475b375b084a174768396736073925360b2b0527632a791b781b751403163b96387b287328782b5b375b175a194b084b78376839673857384735273917381739073807350739753945343717031
private theorem box27919_14_gram17_checked : box27919_14_gram17.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box27919_14_gram17_run (by decide +kernel)

private def box27919_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram16_right.bind (run row27919Orientation.signs 32 0x913090a4a062a29194b0213032b992a6a295b084a574a1749673607360b2a79163b9638792b6a276b475b084a1749253b352b0527632a79163b9b287b785b475b375a1749673857352739173907350739753a791b781857184718271534140313270a1949173817380739753945343717031))).map Grid.toRows)
private def box27919_14_gram18_run0 : Option (Grid 12) := box27919_14_gram18_run0Rows.map Grid.ofRows
private theorem box27919_14_gram18_run0_eq : (box27919_14_gram16_right.bind (run row27919Orientation.signs 32 0x913090a4a062a29194b0213032b992a6a295b084a574a1749673607360b2a79163b9638792b6a276b475b084a1749253b352b0527632a79163b9b287b785b475b375a1749673857352739173907350739753a791b781857184718271534140313270a1949173817380739753945343717031)) = box27919_14_gram18_run0 := by decide +kernel

private def box27919_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram18_run0.bind (run row27919Orientation.signs 25 0x913090a4a062a29194b0213032b992a6a295b084a574a1749673607360b2a79163b9638792b6a276b475b084a1749253b352))).map Grid.toRows)
private def box27919_14_gram18_run32 : Option (Grid 12) := box27919_14_gram18_run32Rows.map Grid.ofRows
private theorem box27919_14_gram18_run32_eq : (box27919_14_gram18_run0.bind (run row27919Orientation.signs 25 0x913090a4a062a29194b0213032b992a6a295b084a574a1749673607360b2a79163b9638792b6a276b475b084a1749253b352)) = box27919_14_gram18_run32 := by decide +kernel

private theorem box27919_14_gram18_run : box27919_14_gram16_right.bind (run row27919Orientation.signs 57 0x913090a4a062a29194b0213032b992a6a295b084a574a1749673607360b2a79163b9638792b6a276b475b084a1749253b352b0527632a79163b9b287b785b475b375a1749673857352739173907350739753a791b781857184718271534140313270a1949173817380739753945343717031) = box27919_14_gram18_run32 :=
  run_from_eq row27919Orientation.signs 32 25 0x913090a4a062a29194b0213032b992a6a295b084a574a1749673607360b2a79163b9638792b6a276b475b084a1749253b352b0527632a79163b9b287b785b475b375a1749673857352739173907350739753a791b781857184718271534140313270a1949173817380739753945343717031 box27919_14_gram18_run0_eq (box27919_14_gram18_run32_eq)

def box27919_14_gram18 : Tree 12 := .close 57 0x913090a4a062a29194b0213032b992a6a295b084a574a1749673607360b2a79163b9638792b6a276b475b084a1749253b352b0527632a79163b9b287b785b475b375a1749673857352739173907350739753a791b781857184718271534140313270a1949173817380739753945343717031
private theorem box27919_14_gram18_checked : box27919_14_gram18.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box27919_14_gram18_run (by decide +kernel)

def box27919_14_gram16 : Tree 12 := .split 9 0xb475b35252735341327054714371b7517031 3 7 (34329176847428) box27919_14_gram17 box27919_14_gram18
private theorem box27919_14_gram16_checked : box27919_14_gram16.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram16_run box27919_14_gram16_left_eq box27919_14_gram16_right_eq box27919_14_gram17_checked box27919_14_gram18_checked

def box27919_14_gram14 : Tree 12 := .split 24 0x768363b99673765363b9968565b2b3526387b28798738573827352739753765353413270b38763879475975343717031 1 7 (-104056390865289) box27919_14_gram15 box27919_14_gram16
private theorem box27919_14_gram14_checked : box27919_14_gram14.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram14_run box27919_14_gram14_left_eq box27919_14_gram14_right_eq box27919_14_gram15_checked box27919_14_gram16_checked

private def box27919_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram13_right.bind (run row27919Orientation.signs 1 0x6152))).map Grid.toRows)
private def box27919_14_gram19_run0 : Option (Grid 12) := box27919_14_gram19_run0Rows.map Grid.ofRows
private theorem box27919_14_gram19_run0_eq : (box27919_14_gram13_right.bind (run row27919Orientation.signs 1 0x6152)) = box27919_14_gram19_run0 := by decide +kernel

private theorem box27919_14_gram19_run : box27919_14_gram13_right.bind (run row27919Orientation.signs 1 0x6152) = box27919_14_gram19_run0 :=
  box27919_14_gram19_run0_eq

private def box27919_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram19_run0 0 0 1 7 (-104056390865289) false).map Grid.toRows)
private def box27919_14_gram19_left : Option (Grid 12) := box27919_14_gram19_leftRows.map Grid.ofRows
private theorem box27919_14_gram19_left_eq : splitChild? row27919Orientation.signs box27919_14_gram19_run0 0 0 1 7 (-104056390865289) false = box27919_14_gram19_left := by decide +kernel

private def box27919_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram19_run0 0 0 1 7 (-104056390865289) true).map Grid.toRows)
private def box27919_14_gram19_right : Option (Grid 12) := box27919_14_gram19_rightRows.map Grid.ofRows
private theorem box27919_14_gram19_right_eq : splitChild? row27919Orientation.signs box27919_14_gram19_run0 0 0 1 7 (-104056390865289) true = box27919_14_gram19_right := by decide +kernel

private def box27919_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram19_left.bind (run row27919Orientation.signs 32 0x63b963877683967363b963877683967363b9967363b96387965365b2b352768163b96387528782b5b4758475b375817585739753b7515341403196b7b2875287b1758573975385b2b352b781768154715371437182713271b751))).map Grid.toRows)
private def box27919_14_gram20_run0 : Option (Grid 12) := box27919_14_gram20_run0Rows.map Grid.ofRows
private theorem box27919_14_gram20_run0_eq : (box27919_14_gram19_left.bind (run row27919Orientation.signs 32 0x63b963877683967363b963877683967363b9967363b96387965365b2b352768163b96387528782b5b4758475b375817585739753b7515341403196b7b2875287b1758573975385b2b352b781768154715371437182713271b751)) = box27919_14_gram20_run0 := by decide +kernel

private def box27919_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram20_run0.bind (run row27919Orientation.signs 13 0x63b963877683967363b963877683967363b9967363b963879653))).map Grid.toRows)
private def box27919_14_gram20_run32 : Option (Grid 12) := box27919_14_gram20_run32Rows.map Grid.ofRows
private theorem box27919_14_gram20_run32_eq : (box27919_14_gram20_run0.bind (run row27919Orientation.signs 13 0x63b963877683967363b963877683967363b9967363b963879653)) = box27919_14_gram20_run32 := by decide +kernel

private theorem box27919_14_gram20_run : box27919_14_gram19_left.bind (run row27919Orientation.signs 45 0x63b963877683967363b963877683967363b9967363b96387965365b2b352768163b96387528782b5b4758475b375817585739753b7515341403196b7b2875287b1758573975385b2b352b781768154715371437182713271b751) = box27919_14_gram20_run32 :=
  run_from_eq row27919Orientation.signs 32 13 0x63b963877683967363b963877683967363b9967363b96387965365b2b352768163b96387528782b5b4758475b375817585739753b7515341403196b7b2875287b1758573975385b2b352b781768154715371437182713271b751 box27919_14_gram20_run0_eq (box27919_14_gram20_run32_eq)

private def box27919_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram20_run32 0 0 3 7 (45430806024864) false).map Grid.toRows)
private def box27919_14_gram20_left : Option (Grid 12) := box27919_14_gram20_leftRows.map Grid.ofRows
private theorem box27919_14_gram20_left_eq : splitChild? row27919Orientation.signs box27919_14_gram20_run32 0 0 3 7 (45430806024864) false = box27919_14_gram20_left := by decide +kernel

private def box27919_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram20_run32 0 0 3 7 (45430806024864) true).map Grid.toRows)
private def box27919_14_gram20_right : Option (Grid 12) := box27919_14_gram20_rightRows.map Grid.ofRows
private theorem box27919_14_gram20_right_eq : splitChild? row27919Orientation.signs box27919_14_gram20_run32 0 0 3 7 (45430806024864) true = box27919_14_gram20_right := by decide +kernel

private def box27919_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram20_left.bind (run row27919Orientation.signs 32 0xb7939741b34194b0b4a094a0ba90b08490839853b092a062a291a091a041213060b992a6a295b785b475b084a574a274a1749083987396738573917398539753925360b2b0527632a79184715341423140313270213063b963875287328782b5b785b375a194b08476839673857391738173807350739753945343717031))).map Grid.toRows)
private def box27919_14_gram21_run0 : Option (Grid 12) := box27919_14_gram21_run0Rows.map Grid.ofRows
private theorem box27919_14_gram21_run0_eq : (box27919_14_gram20_left.bind (run row27919Orientation.signs 32 0xb7939741b34194b0b4a094a0ba90b08490839853b092a062a291a091a041213060b992a6a295b785b475b084a574a274a1749083987396738573917398539753925360b2b0527632a79184715341423140313270213063b963875287328782b5b785b375a194b08476839673857391738173807350739753945343717031)) = box27919_14_gram21_run0 := by decide +kernel

private def box27919_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram21_run0.bind (run row27919Orientation.signs 31 0xb7939741b34194b0b4a094a0ba90b08490839853b092a062a291a091a041213060b992a6a295b785b475b084a574a274a174908398739673857391739853))).map Grid.toRows)
private def box27919_14_gram21_run32 : Option (Grid 12) := box27919_14_gram21_run32Rows.map Grid.ofRows
private theorem box27919_14_gram21_run32_eq : (box27919_14_gram21_run0.bind (run row27919Orientation.signs 31 0xb7939741b34194b0b4a094a0ba90b08490839853b092a062a291a091a041213060b992a6a295b785b475b084a574a274a174908398739673857391739853)) = box27919_14_gram21_run32 := by decide +kernel

private theorem box27919_14_gram21_run : box27919_14_gram20_left.bind (run row27919Orientation.signs 63 0xb7939741b34194b0b4a094a0ba90b08490839853b092a062a291a091a041213060b992a6a295b785b475b084a574a274a1749083987396738573917398539753925360b2b0527632a79184715341423140313270213063b963875287328782b5b785b375a194b08476839673857391738173807350739753945343717031) = box27919_14_gram21_run32 :=
  run_from_eq row27919Orientation.signs 32 31 0xb7939741b34194b0b4a094a0ba90b08490839853b092a062a291a091a041213060b992a6a295b785b475b084a574a274a1749083987396738573917398539753925360b2b0527632a79184715341423140313270213063b963875287328782b5b785b375a194b08476839673857391738173807350739753945343717031 box27919_14_gram21_run0_eq (box27919_14_gram21_run32_eq)

def box27919_14_gram21 : Tree 12 := .close 63 0xb7939741b34194b0b4a094a0ba90b08490839853b092a062a291a091a041213060b992a6a295b785b475b084a574a274a1749083987396738573917398539753925360b2b0527632a79184715341423140313270213063b963875287328782b5b785b375a194b08476839673857391738173807350739753945343717031
private theorem box27919_14_gram21_checked : box27919_14_gram21.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box27919_14_gram21_run (by decide +kernel)

private def box27919_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram20_right.bind (run row27919Orientation.signs 32 0x40b940a990b4b0a4b4939073a062a2b1974194a0ba90ba40b084a174607360b2a062a291a091a79063b992a6a295a095b475b084a574a17496736073925360b2a062b0527632a791a291a0415021213063b96387b2875287b785b475b375b084a1749083987396738573917360735073985397539453925360b2b3527632a791b481847153414031327063b95287b785a194b0849673857391738173807397539453b352437132717031))).map Grid.toRows)
private def box27919_14_gram22_run0 : Option (Grid 12) := box27919_14_gram22_run0Rows.map Grid.ofRows
private theorem box27919_14_gram22_run0_eq : (box27919_14_gram20_right.bind (run row27919Orientation.signs 32 0x40b940a990b4b0a4b4939073a062a2b1974194a0ba90ba40b084a174607360b2a062a291a091a79063b992a6a295a095b475b084a574a17496736073925360b2a062b0527632a791a291a0415021213063b96387b2875287b785b475b375b084a1749083987396738573917360735073985397539453925360b2b3527632a791b481847153414031327063b95287b785a194b0849673857391738173807397539453b352437132717031)) = box27919_14_gram22_run0 := by decide +kernel

private def box27919_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram22_run0.bind (run row27919Orientation.signs 32 0x40b940a990b4b0a4b4939073a062a2b1974194a0ba90ba40b084a174607360b2a062a291a091a79063b992a6a295a095b475b084a574a17496736073925360b2a062b0527632a791a291a0415021213063b96387b2875287b785b475b375b084a1749083987396738573))).map Grid.toRows)
private def box27919_14_gram22_run32 : Option (Grid 12) := box27919_14_gram22_run32Rows.map Grid.ofRows
private theorem box27919_14_gram22_run32_eq : (box27919_14_gram22_run0.bind (run row27919Orientation.signs 32 0x40b940a990b4b0a4b4939073a062a2b1974194a0ba90ba40b084a174607360b2a062a291a091a79063b992a6a295a095b475b084a574a17496736073925360b2a062b0527632a791a291a0415021213063b96387b2875287b785b475b375b084a1749083987396738573)) = box27919_14_gram22_run32 := by decide +kernel

private def box27919_14_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram22_run32.bind (run row27919Orientation.signs 21 0x40b940a990b4b0a4b4939073a062a2b1974194a0ba90ba40b084a174607360b2a062a291a091a79063b9))).map Grid.toRows)
private def box27919_14_gram22_run64 : Option (Grid 12) := box27919_14_gram22_run64Rows.map Grid.ofRows
private theorem box27919_14_gram22_run64_eq : (box27919_14_gram22_run32.bind (run row27919Orientation.signs 21 0x40b940a990b4b0a4b4939073a062a2b1974194a0ba90ba40b084a174607360b2a062a291a091a79063b9)) = box27919_14_gram22_run64 := by decide +kernel

private theorem box27919_14_gram22_run : box27919_14_gram20_right.bind (run row27919Orientation.signs 85 0x40b940a990b4b0a4b4939073a062a2b1974194a0ba90ba40b084a174607360b2a062a291a091a79063b992a6a295a095b475b084a574a17496736073925360b2a062b0527632a791a291a0415021213063b96387b2875287b785b475b375b084a1749083987396738573917360735073985397539453925360b2b3527632a791b481847153414031327063b95287b785a194b0849673857391738173807397539453b352437132717031) = box27919_14_gram22_run64 :=
  run_from_eq row27919Orientation.signs 32 53 0x40b940a990b4b0a4b4939073a062a2b1974194a0ba90ba40b084a174607360b2a062a291a091a79063b992a6a295a095b475b084a574a17496736073925360b2a062b0527632a791a291a0415021213063b96387b2875287b785b475b375b084a1749083987396738573917360735073985397539453925360b2b3527632a791b481847153414031327063b95287b785a194b0849673857391738173807397539453b352437132717031 box27919_14_gram22_run0_eq (run_from_eq row27919Orientation.signs 32 21 0x40b940a990b4b0a4b4939073a062a2b1974194a0ba90ba40b084a174607360b2a062a291a091a79063b992a6a295a095b475b084a574a17496736073925360b2a062b0527632a791a291a0415021213063b96387b2875287b785b475b375b084a1749083987396738573 box27919_14_gram22_run32_eq (box27919_14_gram22_run64_eq))

def box27919_14_gram22 : Tree 12 := .close 85 0x40b940a990b4b0a4b4939073a062a2b1974194a0ba90ba40b084a174607360b2a062a291a091a79063b992a6a295a095b475b084a574a17496736073925360b2a062b0527632a791a291a0415021213063b96387b2875287b785b475b375b084a1749083987396738573917360735073985397539453925360b2b3527632a791b481847153414031327063b95287b785a194b0849673857391738173807397539453b352437132717031
private theorem box27919_14_gram22_checked : box27919_14_gram22.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box27919_14_gram22_run (by decide +kernel)

def box27919_14_gram20 : Tree 12 := .split 45 0x63b963877683967363b963877683967363b9967363b96387965365b2b352768163b96387528782b5b4758475b375817585739753b7515341403196b7b2875287b1758573975385b2b352b781768154715371437182713271b751 3 7 (45430806024864) box27919_14_gram21 box27919_14_gram22
private theorem box27919_14_gram20_checked : box27919_14_gram20.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram20_run box27919_14_gram20_left_eq box27919_14_gram20_right_eq box27919_14_gram21_checked box27919_14_gram22_checked

private def box27919_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram19_right.bind (run row27919Orientation.signs 13 0x768196b7b3526152527397537681857153413270547143717031))).map Grid.toRows)
private def box27919_14_gram23_run0 : Option (Grid 12) := box27919_14_gram23_run0Rows.map Grid.ofRows
private theorem box27919_14_gram23_run0_eq : (box27919_14_gram19_right.bind (run row27919Orientation.signs 13 0x768196b7b3526152527397537681857153413270547143717031)) = box27919_14_gram23_run0 := by decide +kernel

private theorem box27919_14_gram23_run : box27919_14_gram19_right.bind (run row27919Orientation.signs 13 0x768196b7b3526152527397537681857153413270547143717031) = box27919_14_gram23_run0 :=
  box27919_14_gram23_run0_eq

private def box27919_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram23_run0 0 0 3 7 (45430806024864) false).map Grid.toRows)
private def box27919_14_gram23_left : Option (Grid 12) := box27919_14_gram23_leftRows.map Grid.ofRows
private theorem box27919_14_gram23_left_eq : splitChild? row27919Orientation.signs box27919_14_gram23_run0 0 0 3 7 (45430806024864) false = box27919_14_gram23_left := by decide +kernel

private def box27919_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram23_run0 0 0 3 7 (45430806024864) true).map Grid.toRows)
private def box27919_14_gram23_right : Option (Grid 12) := box27919_14_gram23_rightRows.map Grid.ofRows
private theorem box27919_14_gram23_right_eq : splitChild? row27919Orientation.signs box27919_14_gram23_run0 0 0 3 7 (45430806024864) true = box27919_14_gram23_right := by decide +kernel

private def box27919_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram23_left.bind (run row27919Orientation.signs 32 0x917494a0a062a291a04192a6a295a574a274a1749673607360b2a791b084a1747632a79163b9b475a1749083967398539253b3527632a791427063b992b6b785b285b375a19498739673857352739173217397539453534142314031327063b96387b3752173807343717031))).map Grid.toRows)
private def box27919_14_gram24_run0 : Option (Grid 12) := box27919_14_gram24_run0Rows.map Grid.ofRows
private theorem box27919_14_gram24_run0_eq : (box27919_14_gram23_left.bind (run row27919Orientation.signs 32 0x917494a0a062a291a04192a6a295a574a274a1749673607360b2a791b084a1747632a79163b9b475a1749083967398539253b3527632a791427063b992b6b785b285b375a19498739673857352739173217397539453534142314031327063b96387b3752173807343717031)) = box27919_14_gram24_run0 := by decide +kernel

private def box27919_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram24_run0.bind (run row27919Orientation.signs 22 0x917494a0a062a291a04192a6a295a574a274a1749673607360b2a791b084a1747632a79163b9b475a1749083))).map Grid.toRows)
private def box27919_14_gram24_run32 : Option (Grid 12) := box27919_14_gram24_run32Rows.map Grid.ofRows
private theorem box27919_14_gram24_run32_eq : (box27919_14_gram24_run0.bind (run row27919Orientation.signs 22 0x917494a0a062a291a04192a6a295a574a274a1749673607360b2a791b084a1747632a79163b9b475a1749083)) = box27919_14_gram24_run32 := by decide +kernel

private theorem box27919_14_gram24_run : box27919_14_gram23_left.bind (run row27919Orientation.signs 54 0x917494a0a062a291a04192a6a295a574a274a1749673607360b2a791b084a1747632a79163b9b475a1749083967398539253b3527632a791427063b992b6b785b285b375a19498739673857352739173217397539453534142314031327063b96387b3752173807343717031) = box27919_14_gram24_run32 :=
  run_from_eq row27919Orientation.signs 32 22 0x917494a0a062a291a04192a6a295a574a274a1749673607360b2a791b084a1747632a79163b9b475a1749083967398539253b3527632a791427063b992b6b785b285b375a19498739673857352739173217397539453534142314031327063b96387b3752173807343717031 box27919_14_gram24_run0_eq (box27919_14_gram24_run32_eq)

def box27919_14_gram24 : Tree 12 := .close 54 0x917494a0a062a291a04192a6a295a574a274a1749673607360b2a791b084a1747632a79163b9b475a1749083967398539253b3527632a791427063b992b6b785b285b375a19498739673857352739173217397539453534142314031327063b96387b3752173807343717031
private theorem box27919_14_gram24_checked : box27919_14_gram24.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box27919_14_gram24_run (by decide +kernel)

private def box27919_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram23_right.bind (run row27919Orientation.signs 32 0x9670607360b2763263b9b285b475b0849673b052763263b9b3875287b785b4759083987396738573827350739853975353414031327063b9b3876387b7858573817321738073b352437132717031))).map Grid.toRows)
private def box27919_14_gram25_run0 : Option (Grid 12) := box27919_14_gram25_run0Rows.map Grid.ofRows
private theorem box27919_14_gram25_run0_eq : (box27919_14_gram23_right.bind (run row27919Orientation.signs 32 0x9670607360b2763263b9b285b475b0849673b052763263b9b3875287b785b4759083987396738573827350739853975353414031327063b9b3876387b7858573817321738073b352437132717031)) = box27919_14_gram25_run0 := by decide +kernel

private def box27919_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram25_run0.bind (run row27919Orientation.signs 7 0x9670607360b2763263b9b285b475))).map Grid.toRows)
private def box27919_14_gram25_run32 : Option (Grid 12) := box27919_14_gram25_run32Rows.map Grid.ofRows
private theorem box27919_14_gram25_run32_eq : (box27919_14_gram25_run0.bind (run row27919Orientation.signs 7 0x9670607360b2763263b9b285b475)) = box27919_14_gram25_run32 := by decide +kernel

private theorem box27919_14_gram25_run : box27919_14_gram23_right.bind (run row27919Orientation.signs 39 0x9670607360b2763263b9b285b475b0849673b052763263b9b3875287b785b4759083987396738573827350739853975353414031327063b9b3876387b7858573817321738073b352437132717031) = box27919_14_gram25_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0x9670607360b2763263b9b285b475b0849673b052763263b9b3875287b785b4759083987396738573827350739853975353414031327063b9b3876387b7858573817321738073b352437132717031 box27919_14_gram25_run0_eq (box27919_14_gram25_run32_eq)

private def box27919_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram25_run32 0 0 1 7 (-98679388821962) false).map Grid.toRows)
private def box27919_14_gram25_left : Option (Grid 12) := box27919_14_gram25_leftRows.map Grid.ofRows
private theorem box27919_14_gram25_left_eq : splitChild? row27919Orientation.signs box27919_14_gram25_run32 0 0 1 7 (-98679388821962) false = box27919_14_gram25_left := by decide +kernel

private def box27919_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram25_run32 0 0 1 7 (-98679388821962) true).map Grid.toRows)
private def box27919_14_gram25_right : Option (Grid 12) := box27919_14_gram25_rightRows.map Grid.ofRows
private theorem box27919_14_gram25_right_eq : splitChild? row27919Orientation.signs box27919_14_gram25_run32 0 0 1 7 (-98679388821962) true = box27919_14_gram25_right := by decide +kernel

private def box27919_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram25_left.bind (run row27919Orientation.signs 32 0x40a990a4a062a29160b992a6a295b084a574a174908398739173217397539453a2539253a54360b2a791b4818471a541534140319670327060b9b2875287a194b0849083917381738073945384715471437182717031))).map Grid.toRows)
private def box27919_14_gram26_run0 : Option (Grid 12) := box27919_14_gram26_run0Rows.map Grid.ofRows
private theorem box27919_14_gram26_run0_eq : (box27919_14_gram25_left.bind (run row27919Orientation.signs 32 0x40a990a4a062a29160b992a6a295b084a574a174908398739173217397539453a2539253a54360b2a791b4818471a541534140319670327060b9b2875287a194b0849083917381738073945384715471437182717031)) = box27919_14_gram26_run0 := by decide +kernel

private def box27919_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram26_run0.bind (run row27919Orientation.signs 11 0x40a990a4a062a29160b992a6a295b084a574a1749083))).map Grid.toRows)
private def box27919_14_gram26_run32 : Option (Grid 12) := box27919_14_gram26_run32Rows.map Grid.ofRows
private theorem box27919_14_gram26_run32_eq : (box27919_14_gram26_run0.bind (run row27919Orientation.signs 11 0x40a990a4a062a29160b992a6a295b084a574a1749083)) = box27919_14_gram26_run32 := by decide +kernel

private theorem box27919_14_gram26_run : box27919_14_gram25_left.bind (run row27919Orientation.signs 43 0x40a990a4a062a29160b992a6a295b084a574a174908398739173217397539453a2539253a54360b2a791b4818471a541534140319670327060b9b2875287a194b0849083917381738073945384715471437182717031) = box27919_14_gram26_run32 :=
  run_from_eq row27919Orientation.signs 32 11 0x40a990a4a062a29160b992a6a295b084a574a174908398739173217397539453a2539253a54360b2a791b4818471a541534140319670327060b9b2875287a194b0849083917381738073945384715471437182717031 box27919_14_gram26_run0_eq (box27919_14_gram26_run32_eq)

def box27919_14_gram26 : Tree 12 := .close 43 0x40a990a4a062a29160b992a6a295b084a574a174908398739173217397539453a2539253a54360b2a791b4818471a541534140319670327060b9b2875287a194b0849083917381738073945384715471437182717031
private theorem box27919_14_gram26_checked : box27919_14_gram26.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box27919_14_gram26_run (by decide +kernel)

private def box27919_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram25_right.bind (run row27919Orientation.signs 32 0x40a990a4a062a29160b992a6a295b084a574a274a174908398739173217397539453925360b2a79184715341423140319670327060b9b475a194b084908391738173807394538471547143717031))).map Grid.toRows)
private def box27919_14_gram27_run0 : Option (Grid 12) := box27919_14_gram27_run0Rows.map Grid.ofRows
private theorem box27919_14_gram27_run0_eq : (box27919_14_gram25_right.bind (run row27919Orientation.signs 32 0x40a990a4a062a29160b992a6a295b084a574a274a174908398739173217397539453925360b2a79184715341423140319670327060b9b475a194b084908391738173807394538471547143717031)) = box27919_14_gram27_run0 := by decide +kernel

private def box27919_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram27_run0.bind (run row27919Orientation.signs 7 0x40a990a4a062a29160b992a6a295))).map Grid.toRows)
private def box27919_14_gram27_run32 : Option (Grid 12) := box27919_14_gram27_run32Rows.map Grid.ofRows
private theorem box27919_14_gram27_run32_eq : (box27919_14_gram27_run0.bind (run row27919Orientation.signs 7 0x40a990a4a062a29160b992a6a295)) = box27919_14_gram27_run32 := by decide +kernel

private theorem box27919_14_gram27_run : box27919_14_gram25_right.bind (run row27919Orientation.signs 39 0x40a990a4a062a29160b992a6a295b084a574a274a174908398739173217397539453925360b2a79184715341423140319670327060b9b475a194b084908391738173807394538471547143717031) = box27919_14_gram27_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0x40a990a4a062a29160b992a6a295b084a574a274a174908398739173217397539453925360b2a79184715341423140319670327060b9b475a194b084908391738173807394538471547143717031 box27919_14_gram27_run0_eq (box27919_14_gram27_run32_eq)

def box27919_14_gram27 : Tree 12 := .close 39 0x40a990a4a062a29160b992a6a295b084a574a274a174908398739173217397539453925360b2a79184715341423140319670327060b9b475a194b084908391738173807394538471547143717031
private theorem box27919_14_gram27_checked : box27919_14_gram27.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box27919_14_gram27_run (by decide +kernel)

def box27919_14_gram25 : Tree 12 := .split 39 0x9670607360b2763263b9b285b475b0849673b052763263b9b3875287b785b4759083987396738573827350739853975353414031327063b9b3876387b7858573817321738073b352437132717031 1 7 (-98679388821962) box27919_14_gram26 box27919_14_gram27
private theorem box27919_14_gram25_checked : box27919_14_gram25.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram25_run box27919_14_gram25_left_eq box27919_14_gram25_right_eq box27919_14_gram26_checked box27919_14_gram27_checked

def box27919_14_gram23 : Tree 12 := .split 13 0x768196b7b3526152527397537681857153413270547143717031 3 7 (45430806024864) box27919_14_gram24 box27919_14_gram25
private theorem box27919_14_gram23_checked : box27919_14_gram23.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram23_run box27919_14_gram23_left_eq box27919_14_gram23_right_eq box27919_14_gram24_checked box27919_14_gram25_checked

def box27919_14_gram19 : Tree 12 := .split 1 0x6152 1 7 (-104056390865289) box27919_14_gram20 box27919_14_gram23
private theorem box27919_14_gram19_checked : box27919_14_gram19.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram19_run box27919_14_gram19_left_eq box27919_14_gram19_right_eq box27919_14_gram20_checked box27919_14_gram23_checked

def box27919_14_gram13 : Tree 12 := .split 7 0xb7514375b17585b2b78154718271 3 7 (39879991436146) box27919_14_gram14 box27919_14_gram19
theorem box27919_14_gram13_checked : box27919_14_gram13.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram13_run box27919_14_gram13_left_eq box27919_14_gram13_right_eq box27919_14_gram14_checked box27919_14_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
