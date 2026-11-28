module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box13.Bounds

/-! # Gram checks for row 27924 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram16_right.bind (run row27924Orientation.signs 3 0x76b99783b753))).map Grid.toRows)
private def box27924_13_gram46_run0 : Option (Grid 12) := box27924_13_gram46_run0Rows.map Grid.ofRows
private theorem box27924_13_gram46_run0_eq : (box27924_13_gram16_right.bind (run row27924Orientation.signs 3 0x76b99783b753)) = box27924_13_gram46_run0 := by decide +kernel

private theorem box27924_13_gram46_run : box27924_13_gram16_right.bind (run row27924Orientation.signs 3 0x76b99783b753) = box27924_13_gram46_run0 :=
  box27924_13_gram46_run0_eq

private def box27924_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram46_run0 0 0 1 7 (-91543320796241) false).map Grid.toRows)
private def box27924_13_gram46_left : Option (Grid 12) := box27924_13_gram46_leftRows.map Grid.ofRows
private theorem box27924_13_gram46_left_eq : splitChild? row27924Orientation.signs box27924_13_gram46_run0 0 0 1 7 (-91543320796241) false = box27924_13_gram46_left := by decide +kernel

private def box27924_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram46_run0 0 0 1 7 (-91543320796241) true).map Grid.toRows)
private def box27924_13_gram46_right : Option (Grid 12) := box27924_13_gram46_rightRows.map Grid.ofRows
private theorem box27924_13_gram46_right_eq : splitChild? row27924Orientation.signs box27924_13_gram46_run0 0 0 1 7 (-91543320796241) true = box27924_13_gram46_right := by decide +kernel

private def box27924_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram46_left.bind (run row27924Orientation.signs 12 0x502132102130321021303210928321303210917582713271))).map Grid.toRows)
private def box27924_13_gram47_run0 : Option (Grid 12) := box27924_13_gram47_run0Rows.map Grid.ofRows
private theorem box27924_13_gram47_run0_eq : (box27924_13_gram46_left.bind (run row27924Orientation.signs 12 0x502132102130321021303210928321303210917582713271)) = box27924_13_gram47_run0 := by decide +kernel

private theorem box27924_13_gram47_run : box27924_13_gram46_left.bind (run row27924Orientation.signs 12 0x502132102130321021303210928321303210917582713271) = box27924_13_gram47_run0 :=
  box27924_13_gram47_run0_eq

private def box27924_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram47_run0 0 0 3 7 (83247016020646) false).map Grid.toRows)
private def box27924_13_gram47_left : Option (Grid 12) := box27924_13_gram47_leftRows.map Grid.ofRows
private theorem box27924_13_gram47_left_eq : splitChild? row27924Orientation.signs box27924_13_gram47_run0 0 0 3 7 (83247016020646) false = box27924_13_gram47_left := by decide +kernel

private def box27924_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram47_run0 0 0 3 7 (83247016020646) true).map Grid.toRows)
private def box27924_13_gram47_right : Option (Grid 12) := box27924_13_gram47_rightRows.map Grid.ofRows
private theorem box27924_13_gram47_right_eq : splitChild? row27924Orientation.signs box27924_13_gram47_run0 0 0 3 7 (83247016020646) true = box27924_13_gram47_right := by decide +kernel

private def box27924_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram47_left.bind (run row27924Orientation.signs 4 0x4350b89785979783))).map Grid.toRows)
private def box27924_13_gram48_run0 : Option (Grid 12) := box27924_13_gram48_run0Rows.map Grid.ofRows
private theorem box27924_13_gram48_run0_eq : (box27924_13_gram47_left.bind (run row27924Orientation.signs 4 0x4350b89785979783)) = box27924_13_gram48_run0 := by decide +kernel

private theorem box27924_13_gram48_run : box27924_13_gram47_left.bind (run row27924Orientation.signs 4 0x4350b89785979783) = box27924_13_gram48_run0 :=
  box27924_13_gram48_run0_eq

private def box27924_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram48_run0 0 0 1 7 (-102186825578560) false).map Grid.toRows)
private def box27924_13_gram48_left : Option (Grid 12) := box27924_13_gram48_leftRows.map Grid.ofRows
private theorem box27924_13_gram48_left_eq : splitChild? row27924Orientation.signs box27924_13_gram48_run0 0 0 1 7 (-102186825578560) false = box27924_13_gram48_left := by decide +kernel

private def box27924_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram48_run0 0 0 1 7 (-102186825578560) true).map Grid.toRows)
private def box27924_13_gram48_right : Option (Grid 12) := box27924_13_gram48_rightRows.map Grid.ofRows
private theorem box27924_13_gram48_right_eq : splitChild? row27924Orientation.signs box27924_13_gram48_run0 0 0 1 7 (-102186825578560) true = box27924_13_gram48_right := by decide +kernel

private def box27924_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram48_left.bind (run row27924Orientation.signs 32 0x21a992a5a265a584a17465b385739273a5626352a2815321a790213032105287a2b6a17465b385738273b253a06265327032a281a54185415321ba90a7902130632032105287a184a0848573b0738073b753a06263526052a28184715271854153414031435021305097a18481939573827391739073703254714371827132717031))).map Grid.toRows)
private def box27924_13_gram49_run0 : Option (Grid 12) := box27924_13_gram49_run0Rows.map Grid.ofRows
private theorem box27924_13_gram49_run0_eq : (box27924_13_gram48_left.bind (run row27924Orientation.signs 32 0x21a992a5a265a584a17465b385739273a5626352a2815321a790213032105287a2b6a17465b385738273b253a06265327032a281a54185415321ba90a7902130632032105287a184a0848573b0738073b753a06263526052a28184715271854153414031435021305097a18481939573827391739073703254714371827132717031)) = box27924_13_gram49_run0 := by decide +kernel

private def box27924_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram49_run0.bind (run row27924Orientation.signs 32 0x21a992a5a265a584a17465b385739273a5626352a2815321a790213032105287a2b6a17465b385738273b253a06265327032a281a54185415321ba90a79021306320))).map Grid.toRows)
private def box27924_13_gram49_run32 : Option (Grid 12) := box27924_13_gram49_run32Rows.map Grid.ofRows
private theorem box27924_13_gram49_run32_eq : (box27924_13_gram49_run0.bind (run row27924Orientation.signs 32 0x21a992a5a265a584a17465b385739273a5626352a2815321a790213032105287a2b6a17465b385738273b253a06265327032a281a54185415321ba90a79021306320)) = box27924_13_gram49_run32 := by decide +kernel

private def box27924_13_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram49_run32.bind (run row27924Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box27924_13_gram49_run64 : Option (Grid 12) := box27924_13_gram49_run64Rows.map Grid.ofRows
private theorem box27924_13_gram49_run64_eq : (box27924_13_gram49_run32.bind (run row27924Orientation.signs 1 0x21a9)) = box27924_13_gram49_run64 := by decide +kernel

private theorem box27924_13_gram49_run : box27924_13_gram48_left.bind (run row27924Orientation.signs 65 0x21a992a5a265a584a17465b385739273a5626352a2815321a790213032105287a2b6a17465b385738273b253a06265327032a281a54185415321ba90a7902130632032105287a184a0848573b0738073b753a06263526052a28184715271854153414031435021305097a18481939573827391739073703254714371827132717031) = box27924_13_gram49_run64 :=
  run_from_eq row27924Orientation.signs 32 33 0x21a992a5a265a584a17465b385739273a5626352a2815321a790213032105287a2b6a17465b385738273b253a06265327032a281a54185415321ba90a7902130632032105287a184a0848573b0738073b753a06263526052a28184715271854153414031435021305097a18481939573827391739073703254714371827132717031 box27924_13_gram49_run0_eq (run_from_eq row27924Orientation.signs 32 1 0x21a992a5a265a584a17465b385739273a5626352a2815321a790213032105287a2b6a17465b385738273b253a06265327032a281a54185415321ba90a79021306320 box27924_13_gram49_run32_eq (box27924_13_gram49_run64_eq))

def box27924_13_gram49 : Tree 12 := .close 65 0x21a992a5a265a584a17465b385739273a5626352a2815321a790213032105287a2b6a17465b385738273b253a06265327032a281a54185415321ba90a7902130632032105287a184a0848573b0738073b753a06263526052a28184715271854153414031435021305097a18481939573827391739073703254714371827132717031
private theorem box27924_13_gram49_checked : box27924_13_gram49.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box27924_13_gram49_run (by decide +kernel)

private def box27924_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram48_right.bind (run row27924Orientation.signs 5 0x84715341817354714371))).map Grid.toRows)
private def box27924_13_gram50_run0 : Option (Grid 12) := box27924_13_gram50_run0Rows.map Grid.ofRows
private theorem box27924_13_gram50_run0_eq : (box27924_13_gram48_right.bind (run row27924Orientation.signs 5 0x84715341817354714371)) = box27924_13_gram50_run0 := by decide +kernel

private theorem box27924_13_gram50_run : box27924_13_gram48_right.bind (run row27924Orientation.signs 5 0x84715341817354714371) = box27924_13_gram50_run0 :=
  box27924_13_gram50_run0_eq

private def box27924_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram50_run0 0 0 3 7 (73986228700926) false).map Grid.toRows)
private def box27924_13_gram50_left : Option (Grid 12) := box27924_13_gram50_leftRows.map Grid.ofRows
private theorem box27924_13_gram50_left_eq : splitChild? row27924Orientation.signs box27924_13_gram50_run0 0 0 3 7 (73986228700926) false = box27924_13_gram50_left := by decide +kernel

private def box27924_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram50_run0 0 0 3 7 (73986228700926) true).map Grid.toRows)
private def box27924_13_gram50_right : Option (Grid 12) := box27924_13_gram50_rightRows.map Grid.ofRows
private theorem box27924_13_gram50_right_eq : splitChild? row27924Orientation.signs box27924_13_gram50_run0 0 0 3 7 (73986228700926) true = box27924_13_gram50_right := by decide +kernel

private def box27924_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram50_left.bind (run row27924Orientation.signs 25 0x312021a9a2b6ba84a174b87392739173b253ba43a791a391847153415287b475a18497838573827391738173b75353714371))).map Grid.toRows)
private def box27924_13_gram51_run0 : Option (Grid 12) := box27924_13_gram51_run0Rows.map Grid.ofRows
private theorem box27924_13_gram51_run0_eq : (box27924_13_gram50_left.bind (run row27924Orientation.signs 25 0x312021a9a2b6ba84a174b87392739173b253ba43a791a391847153415287b475a18497838573827391738173b75353714371)) = box27924_13_gram51_run0 := by decide +kernel

private theorem box27924_13_gram51_run : box27924_13_gram50_left.bind (run row27924Orientation.signs 25 0x312021a9a2b6ba84a174b87392739173b253ba43a791a391847153415287b475a18497838573827391738173b75353714371) = box27924_13_gram51_run0 :=
  box27924_13_gram51_run0_eq

def box27924_13_gram51 : Tree 12 := .close 25 0x312021a9a2b6ba84a174b87392739173b253ba43a791a391847153415287b475a18497838573827391738173b75353714371
private theorem box27924_13_gram51_checked : box27924_13_gram51.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box27924_13_gram51_run (by decide +kernel)

private def box27924_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram50_right.bind (run row27924Orientation.signs 28 0x91a2a19292a1a2812130a2b6ba84a184b87392739173b753b253ba43a391847153415287b475a18497838573827391738173b75343713271))).map Grid.toRows)
private def box27924_13_gram52_run0 : Option (Grid 12) := box27924_13_gram52_run0Rows.map Grid.ofRows
private theorem box27924_13_gram52_run0_eq : (box27924_13_gram50_right.bind (run row27924Orientation.signs 28 0x91a2a19292a1a2812130a2b6ba84a184b87392739173b753b253ba43a391847153415287b475a18497838573827391738173b75343713271)) = box27924_13_gram52_run0 := by decide +kernel

private theorem box27924_13_gram52_run : box27924_13_gram50_right.bind (run row27924Orientation.signs 28 0x91a2a19292a1a2812130a2b6ba84a184b87392739173b753b253ba43a391847153415287b475a18497838573827391738173b75343713271) = box27924_13_gram52_run0 :=
  box27924_13_gram52_run0_eq

def box27924_13_gram52 : Tree 12 := .close 28 0x91a2a19292a1a2812130a2b6ba84a184b87392739173b753b253ba43a391847153415287b475a18497838573827391738173b75343713271
private theorem box27924_13_gram52_checked : box27924_13_gram52.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box27924_13_gram52_run (by decide +kernel)

def box27924_13_gram50 : Tree 12 := .split 5 0x84715341817354714371 3 7 (73986228700926) box27924_13_gram51 box27924_13_gram52
private theorem box27924_13_gram50_checked : box27924_13_gram50.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram48_right = true :=
  Tree.checkToFrom_split_eq box27924_13_gram50_run box27924_13_gram50_left_eq box27924_13_gram50_right_eq box27924_13_gram51_checked box27924_13_gram52_checked

def box27924_13_gram48 : Tree 12 := .split 4 0x4350b89785979783 1 7 (-102186825578560) box27924_13_gram49 box27924_13_gram50
private theorem box27924_13_gram48_checked : box27924_13_gram48.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box27924_13_gram48_run box27924_13_gram48_left_eq box27924_13_gram48_right_eq box27924_13_gram49_checked box27924_13_gram50_checked

private def box27924_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram47_right.bind (run row27924Orientation.signs 32 0x926596a465b364b39283967395738273b45364a263527632a281947154714371527142714251652173216321532194a09470917043502130321061a8b39750975287a18465b39783957385738273917361739073b753a062813271327032a281847154717031403186218521732163215321602150214350213063206120321061a8b3975097b475a184957382739073b75360526532813271327032527140318621532150214350213086203210509797839573827361732173907380736372605270325032437132717031))).map Grid.toRows)
private def box27924_13_gram53_run0 : Option (Grid 12) := box27924_13_gram53_run0Rows.map Grid.ofRows
private theorem box27924_13_gram53_run0_eq : (box27924_13_gram47_right.bind (run row27924Orientation.signs 32 0x926596a465b364b39283967395738273b45364a263527632a281947154714371527142714251652173216321532194a09470917043502130321061a8b39750975287a18465b39783957385738273917361739073b753a062813271327032a281847154717031403186218521732163215321602150214350213063206120321061a8b3975097b475a184957382739073b75360526532813271327032527140318621532150214350213086203210509797839573827361732173907380736372605270325032437132717031)) = box27924_13_gram53_run0 := by decide +kernel

private def box27924_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram53_run0.bind (run row27924Orientation.signs 32 0x926596a465b364b39283967395738273b45364a263527632a281947154714371527142714251652173216321532194a09470917043502130321061a8b39750975287a18465b39783957385738273917361739073b753a062813271327032a281847154717031403186218521732163215321602150214350213063206120321061a8b3975097b475a1849573))).map Grid.toRows)
private def box27924_13_gram53_run32 : Option (Grid 12) := box27924_13_gram53_run32Rows.map Grid.ofRows
private theorem box27924_13_gram53_run32_eq : (box27924_13_gram53_run0.bind (run row27924Orientation.signs 32 0x926596a465b364b39283967395738273b45364a263527632a281947154714371527142714251652173216321532194a09470917043502130321061a8b39750975287a18465b39783957385738273917361739073b753a062813271327032a281847154717031403186218521732163215321602150214350213063206120321061a8b3975097b475a1849573)) = box27924_13_gram53_run32 := by decide +kernel

private def box27924_13_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram53_run32.bind (run row27924Orientation.signs 32 0x926596a465b364b39283967395738273b45364a263527632a281947154714371527142714251652173216321532194a09470917043502130321061a8b39750975287a18465b3978395738573))).map Grid.toRows)
private def box27924_13_gram53_run64 : Option (Grid 12) := box27924_13_gram53_run64Rows.map Grid.ofRows
private theorem box27924_13_gram53_run64_eq : (box27924_13_gram53_run32.bind (run row27924Orientation.signs 32 0x926596a465b364b39283967395738273b45364a263527632a281947154714371527142714251652173216321532194a09470917043502130321061a8b39750975287a18465b3978395738573)) = box27924_13_gram53_run64 := by decide +kernel

private def box27924_13_gram53_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram53_run64.bind (run row27924Orientation.signs 6 0x926596a465b364b392839673))).map Grid.toRows)
private def box27924_13_gram53_run96 : Option (Grid 12) := box27924_13_gram53_run96Rows.map Grid.ofRows
private theorem box27924_13_gram53_run96_eq : (box27924_13_gram53_run64.bind (run row27924Orientation.signs 6 0x926596a465b364b392839673)) = box27924_13_gram53_run96 := by decide +kernel

private theorem box27924_13_gram53_run : box27924_13_gram47_right.bind (run row27924Orientation.signs 102 0x926596a465b364b39283967395738273b45364a263527632a281947154714371527142714251652173216321532194a09470917043502130321061a8b39750975287a18465b39783957385738273917361739073b753a062813271327032a281847154717031403186218521732163215321602150214350213063206120321061a8b3975097b475a184957382739073b75360526532813271327032527140318621532150214350213086203210509797839573827361732173907380736372605270325032437132717031) = box27924_13_gram53_run96 :=
  run_from_eq row27924Orientation.signs 32 70 0x926596a465b364b39283967395738273b45364a263527632a281947154714371527142714251652173216321532194a09470917043502130321061a8b39750975287a18465b39783957385738273917361739073b753a062813271327032a281847154717031403186218521732163215321602150214350213063206120321061a8b3975097b475a184957382739073b75360526532813271327032527140318621532150214350213086203210509797839573827361732173907380736372605270325032437132717031 box27924_13_gram53_run0_eq (run_from_eq row27924Orientation.signs 32 38 0x926596a465b364b39283967395738273b45364a263527632a281947154714371527142714251652173216321532194a09470917043502130321061a8b39750975287a18465b39783957385738273917361739073b753a062813271327032a281847154717031403186218521732163215321602150214350213063206120321061a8b3975097b475a1849573 box27924_13_gram53_run32_eq (run_from_eq row27924Orientation.signs 32 6 0x926596a465b364b39283967395738273b45364a263527632a281947154714371527142714251652173216321532194a09470917043502130321061a8b39750975287a18465b3978395738573 box27924_13_gram53_run64_eq (box27924_13_gram53_run96_eq)))

def box27924_13_gram53 : Tree 12 := .close 102 0x926596a465b364b39283967395738273b45364a263527632a281947154714371527142714251652173216321532194a09470917043502130321061a8b39750975287a18465b39783957385738273917361739073b753a062813271327032a281847154717031403186218521732163215321602150214350213063206120321061a8b3975097b475a184957382739073b75360526532813271327032527140318621532150214350213086203210509797839573827361732173907380736372605270325032437132717031
private theorem box27924_13_gram53_checked : box27924_13_gram53.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box27924_13_gram53_run (by decide +kernel)

def box27924_13_gram47 : Tree 12 := .split 12 0x502132102130321021303210928321303210917582713271 3 7 (83247016020646) box27924_13_gram48 box27924_13_gram53
private theorem box27924_13_gram47_checked : box27924_13_gram47.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box27924_13_gram47_run box27924_13_gram47_left_eq box27924_13_gram47_right_eq box27924_13_gram48_checked box27924_13_gram53_checked

private def box27924_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram46_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_13_gram54_run0 : Option (Grid 12) := box27924_13_gram54_run0Rows.map Grid.ofRows
private theorem box27924_13_gram54_run0_eq : (box27924_13_gram46_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_13_gram54_run0 := by decide +kernel

private theorem box27924_13_gram54_run : box27924_13_gram46_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_13_gram54_run0 :=
  box27924_13_gram54_run0_eq

private def box27924_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram54_run0 0 0 3 7 (83247016020646) false).map Grid.toRows)
private def box27924_13_gram54_left : Option (Grid 12) := box27924_13_gram54_leftRows.map Grid.ofRows
private theorem box27924_13_gram54_left_eq : splitChild? row27924Orientation.signs box27924_13_gram54_run0 0 0 3 7 (83247016020646) false = box27924_13_gram54_left := by decide +kernel

private def box27924_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram54_run0 0 0 3 7 (83247016020646) true).map Grid.toRows)
private def box27924_13_gram54_right : Option (Grid 12) := box27924_13_gram54_rightRows.map Grid.ofRows
private theorem box27924_13_gram54_right_eq : splitChild? row27924Orientation.signs box27924_13_gram54_run0 0 0 3 7 (83247016020646) true = box27924_13_gram54_right := by decide +kernel

private def box27924_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram54_left.bind (run row27924Orientation.signs 6 0xb89785979287437597835371))).map Grid.toRows)
private def box27924_13_gram55_run0 : Option (Grid 12) := box27924_13_gram55_run0Rows.map Grid.ofRows
private theorem box27924_13_gram55_run0_eq : (box27924_13_gram54_left.bind (run row27924Orientation.signs 6 0xb89785979287437597835371)) = box27924_13_gram55_run0 := by decide +kernel

private theorem box27924_13_gram55_run : box27924_13_gram54_left.bind (run row27924Orientation.signs 6 0xb89785979287437597835371) = box27924_13_gram55_run0 :=
  box27924_13_gram55_run0_eq

private def box27924_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram55_run0 0 0 1 7 (-80899816013922) false).map Grid.toRows)
private def box27924_13_gram55_left : Option (Grid 12) := box27924_13_gram55_leftRows.map Grid.ofRows
private theorem box27924_13_gram55_left_eq : splitChild? row27924Orientation.signs box27924_13_gram55_run0 0 0 1 7 (-80899816013922) false = box27924_13_gram55_left := by decide +kernel

private def box27924_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram55_run0 0 0 1 7 (-80899816013922) true).map Grid.toRows)
private def box27924_13_gram55_right : Option (Grid 12) := box27924_13_gram55_rightRows.map Grid.ofRows
private theorem box27924_13_gram55_right_eq : splitChild? row27924Orientation.signs box27924_13_gram55_run0 0 0 1 7 (-80899816013922) true = box27924_13_gram55_right := by decide +kernel

private def box27924_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram55_left.bind (run row27924Orientation.signs 15 0x3210213032102130a7848471a04140313270817354714371827132717031))).map Grid.toRows)
private def box27924_13_gram56_run0 : Option (Grid 12) := box27924_13_gram56_run0Rows.map Grid.ofRows
private theorem box27924_13_gram56_run0_eq : (box27924_13_gram55_left.bind (run row27924Orientation.signs 15 0x3210213032102130a7848471a04140313270817354714371827132717031)) = box27924_13_gram56_run0 := by decide +kernel

private theorem box27924_13_gram56_run : box27924_13_gram55_left.bind (run row27924Orientation.signs 15 0x3210213032102130a7848471a04140313270817354714371827132717031) = box27924_13_gram56_run0 :=
  box27924_13_gram56_run0_eq

private def box27924_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram56_run0 0 0 3 7 (73986228700926) false).map Grid.toRows)
private def box27924_13_gram56_left : Option (Grid 12) := box27924_13_gram56_leftRows.map Grid.ofRows
private theorem box27924_13_gram56_left_eq : splitChild? row27924Orientation.signs box27924_13_gram56_run0 0 0 3 7 (73986228700926) false = box27924_13_gram56_left := by decide +kernel

private def box27924_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram56_run0 0 0 3 7 (73986228700926) true).map Grid.toRows)
private def box27924_13_gram56_right : Option (Grid 12) := box27924_13_gram56_rightRows.map Grid.ofRows
private theorem box27924_13_gram56_right_eq : splitChild? row27924Orientation.signs box27924_13_gram56_run0 0 0 3 7 (73986228700926) true = box27924_13_gram56_right := by decide +kernel

private def box27924_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram56_left.bind (run row27924Orientation.signs 32 0x21a9a2b692a5a574a174b273ba53b753a352a791a391a781a28121905287a2b6ba84a574a174b87395738573b2739273827391739073a79184715341ba903270b097b475a184a0849783917381738073b753537143717031))).map Grid.toRows)
private def box27924_13_gram57_run0 : Option (Grid 12) := box27924_13_gram57_run0Rows.map Grid.ofRows
private theorem box27924_13_gram57_run0_eq : (box27924_13_gram56_left.bind (run row27924Orientation.signs 32 0x21a9a2b692a5a574a174b273ba53b753a352a791a391a781a28121905287a2b6ba84a574a174b87395738573b2739273827391739073a79184715341ba903270b097b475a184a0849783917381738073b753537143717031)) = box27924_13_gram57_run0 := by decide +kernel

private def box27924_13_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram57_run0.bind (run row27924Orientation.signs 12 0x21a9a2b692a5a574a174b273ba53b753a352a791a391a781))).map Grid.toRows)
private def box27924_13_gram57_run32 : Option (Grid 12) := box27924_13_gram57_run32Rows.map Grid.ofRows
private theorem box27924_13_gram57_run32_eq : (box27924_13_gram57_run0.bind (run row27924Orientation.signs 12 0x21a9a2b692a5a574a174b273ba53b753a352a791a391a781)) = box27924_13_gram57_run32 := by decide +kernel

private theorem box27924_13_gram57_run : box27924_13_gram56_left.bind (run row27924Orientation.signs 44 0x21a9a2b692a5a574a174b273ba53b753a352a791a391a781a28121905287a2b6ba84a574a174b87395738573b2739273827391739073a79184715341ba903270b097b475a184a0849783917381738073b753537143717031) = box27924_13_gram57_run32 :=
  run_from_eq row27924Orientation.signs 32 12 0x21a9a2b692a5a574a174b273ba53b753a352a791a391a781a28121905287a2b6ba84a574a174b87395738573b2739273827391739073a79184715341ba903270b097b475a184a0849783917381738073b753537143717031 box27924_13_gram57_run0_eq (box27924_13_gram57_run32_eq)

def box27924_13_gram57 : Tree 12 := .close 44 0x21a9a2b692a5a574a174b273ba53b753a352a791a391a781a28121905287a2b6ba84a574a174b87395738573b2739273827391739073a79184715341ba903270b097b475a184a0849783917381738073b753537143717031
private theorem box27924_13_gram57_checked : box27924_13_gram57.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box27924_13_gram57_run (by decide +kernel)

private def box27924_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram56_right.bind (run row27924Orientation.signs 32 0x312021a932b7a2b6b2a692a5a574a174b2739273ba53ba62a352a791a781a2813210b397a2b6b2a6a395a574a174b2738273ba53b753ba62a352a891a791a781a28121303210b397b2a6a395ba84a184a574a174b8739573b2739173b753a791a781a2818471ba9032702130b397b0975287b475a184a084978385738273917381738073b753537132717031))).map Grid.toRows)
private def box27924_13_gram58_run0 : Option (Grid 12) := box27924_13_gram58_run0Rows.map Grid.ofRows
private theorem box27924_13_gram58_run0_eq : (box27924_13_gram56_right.bind (run row27924Orientation.signs 32 0x312021a932b7a2b6b2a692a5a574a174b2739273ba53ba62a352a791a781a2813210b397a2b6b2a6a395a574a174b2738273ba53b753ba62a352a891a791a781a28121303210b397b2a6a395ba84a184a574a174b8739573b2739173b753a791a781a2818471ba9032702130b397b0975287b475a184a084978385738273917381738073b753537132717031)) = box27924_13_gram58_run0 := by decide +kernel

private def box27924_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram58_run0.bind (run row27924Orientation.signs 32 0x312021a932b7a2b6b2a692a5a574a174b2739273ba53ba62a352a791a781a2813210b397a2b6b2a6a395a574a174b2738273ba53b753ba62a352a891a791a781a28121303210b397b2a6a395))).map Grid.toRows)
private def box27924_13_gram58_run32 : Option (Grid 12) := box27924_13_gram58_run32Rows.map Grid.ofRows
private theorem box27924_13_gram58_run32_eq : (box27924_13_gram58_run0.bind (run row27924Orientation.signs 32 0x312021a932b7a2b6b2a692a5a574a174b2739273ba53ba62a352a791a781a2813210b397a2b6b2a6a395a574a174b2738273ba53b753ba62a352a891a791a781a28121303210b397b2a6a395)) = box27924_13_gram58_run32 := by decide +kernel

private def box27924_13_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram58_run32.bind (run row27924Orientation.signs 6 0x312021a932b7a2b6b2a692a5))).map Grid.toRows)
private def box27924_13_gram58_run64 : Option (Grid 12) := box27924_13_gram58_run64Rows.map Grid.ofRows
private theorem box27924_13_gram58_run64_eq : (box27924_13_gram58_run32.bind (run row27924Orientation.signs 6 0x312021a932b7a2b6b2a692a5)) = box27924_13_gram58_run64 := by decide +kernel

private theorem box27924_13_gram58_run : box27924_13_gram56_right.bind (run row27924Orientation.signs 70 0x312021a932b7a2b6b2a692a5a574a174b2739273ba53ba62a352a791a781a2813210b397a2b6b2a6a395a574a174b2738273ba53b753ba62a352a891a791a781a28121303210b397b2a6a395ba84a184a574a174b8739573b2739173b753a791a781a2818471ba9032702130b397b0975287b475a184a084978385738273917381738073b753537132717031) = box27924_13_gram58_run64 :=
  run_from_eq row27924Orientation.signs 32 38 0x312021a932b7a2b6b2a692a5a574a174b2739273ba53ba62a352a791a781a2813210b397a2b6b2a6a395a574a174b2738273ba53b753ba62a352a891a791a781a28121303210b397b2a6a395ba84a184a574a174b8739573b2739173b753a791a781a2818471ba9032702130b397b0975287b475a184a084978385738273917381738073b753537132717031 box27924_13_gram58_run0_eq (run_from_eq row27924Orientation.signs 32 6 0x312021a932b7a2b6b2a692a5a574a174b2739273ba53ba62a352a791a781a2813210b397a2b6b2a6a395a574a174b2738273ba53b753ba62a352a891a791a781a28121303210b397b2a6a395 box27924_13_gram58_run32_eq (box27924_13_gram58_run64_eq))

def box27924_13_gram58 : Tree 12 := .close 70 0x312021a932b7a2b6b2a692a5a574a174b2739273ba53ba62a352a791a781a2813210b397a2b6b2a6a395a574a174b2738273ba53b753ba62a352a891a791a781a28121303210b397b2a6a395ba84a184a574a174b8739573b2739173b753a791a781a2818471ba9032702130b397b0975287b475a184a084978385738273917381738073b753537132717031
private theorem box27924_13_gram58_checked : box27924_13_gram58.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box27924_13_gram58_run (by decide +kernel)

def box27924_13_gram56 : Tree 12 := .split 15 0x3210213032102130a7848471a04140313270817354714371827132717031 3 7 (73986228700926) box27924_13_gram57 box27924_13_gram58
private theorem box27924_13_gram56_checked : box27924_13_gram56.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box27924_13_gram56_run box27924_13_gram56_left_eq box27924_13_gram56_right_eq box27924_13_gram57_checked box27924_13_gram58_checked

private def box27924_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram55_right.bind (run row27924Orientation.signs 7 0xa784a18484718173547153717031))).map Grid.toRows)
private def box27924_13_gram59_run0 : Option (Grid 12) := box27924_13_gram59_run0Rows.map Grid.ofRows
private theorem box27924_13_gram59_run0_eq : (box27924_13_gram55_right.bind (run row27924Orientation.signs 7 0xa784a18484718173547153717031)) = box27924_13_gram59_run0 := by decide +kernel

private theorem box27924_13_gram59_run : box27924_13_gram55_right.bind (run row27924Orientation.signs 7 0xa784a18484718173547153717031) = box27924_13_gram59_run0 :=
  box27924_13_gram59_run0_eq

private def box27924_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram59_run0 0 0 3 7 (73986228700926) false).map Grid.toRows)
private def box27924_13_gram59_left : Option (Grid 12) := box27924_13_gram59_leftRows.map Grid.ofRows
private theorem box27924_13_gram59_left_eq : splitChild? row27924Orientation.signs box27924_13_gram59_run0 0 0 3 7 (73986228700926) false = box27924_13_gram59_left := by decide +kernel

private def box27924_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram59_run0 0 0 3 7 (73986228700926) true).map Grid.toRows)
private def box27924_13_gram59_right : Option (Grid 12) := box27924_13_gram59_rightRows.map Grid.ofRows
private theorem box27924_13_gram59_right_eq : splitChild? row27924Orientation.signs box27924_13_gram59_run0 0 0 3 7 (73986228700926) true = box27924_13_gram59_right := by decide +kernel

private def box27924_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram59_left.bind (run row27924Orientation.signs 32 0x21a9a2b692a5a574a174a793ba53a352a2b692b6b2a696a5a395a295ba84a784a5749573b273927352732173b753a791a28184719271534121803270b4759783b87382739173817321738073b753437170313270))).map Grid.toRows)
private def box27924_13_gram60_run0 : Option (Grid 12) := box27924_13_gram60_run0Rows.map Grid.ofRows
private theorem box27924_13_gram60_run0_eq : (box27924_13_gram59_left.bind (run row27924Orientation.signs 32 0x21a9a2b692a5a574a174a793ba53a352a2b692b6b2a696a5a395a295ba84a784a5749573b273927352732173b753a791a28184719271534121803270b4759783b87382739173817321738073b753437170313270)) = box27924_13_gram60_run0 := by decide +kernel

private def box27924_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram60_run0.bind (run row27924Orientation.signs 10 0x21a9a2b692a5a574a174a793ba53a352a2b692b6))).map Grid.toRows)
private def box27924_13_gram60_run32 : Option (Grid 12) := box27924_13_gram60_run32Rows.map Grid.ofRows
private theorem box27924_13_gram60_run32_eq : (box27924_13_gram60_run0.bind (run row27924Orientation.signs 10 0x21a9a2b692a5a574a174a793ba53a352a2b692b6)) = box27924_13_gram60_run32 := by decide +kernel

private theorem box27924_13_gram60_run : box27924_13_gram59_left.bind (run row27924Orientation.signs 42 0x21a9a2b692a5a574a174a793ba53a352a2b692b6b2a696a5a395a295ba84a784a5749573b273927352732173b753a791a28184719271534121803270b4759783b87382739173817321738073b753437170313270) = box27924_13_gram60_run32 :=
  run_from_eq row27924Orientation.signs 32 10 0x21a9a2b692a5a574a174a793ba53a352a2b692b6b2a696a5a395a295ba84a784a5749573b273927352732173b753a791a28184719271534121803270b4759783b87382739173817321738073b753437170313270 box27924_13_gram60_run0_eq (box27924_13_gram60_run32_eq)

def box27924_13_gram60 : Tree 12 := .close 42 0x21a9a2b692a5a574a174a793ba53a352a2b692b6b2a696a5a395a295ba84a784a5749573b273927352732173b753a791a28184719271534121803270b4759783b87382739173817321738073b753437170313270
private theorem box27924_13_gram60_checked : box27924_13_gram60.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box27924_13_gram60_run (by decide +kernel)

private def box27924_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram59_right.bind (run row27924Orientation.signs 32 0x52a9a2b6a574b273ba53b753a352a791a781a281b397a395a574a17495739273827352739173a79153413270a1849783917381732173b75353714371327170313270))).map Grid.toRows)
private def box27924_13_gram61_run0 : Option (Grid 12) := box27924_13_gram61_run0Rows.map Grid.ofRows
private theorem box27924_13_gram61_run0_eq : (box27924_13_gram59_right.bind (run row27924Orientation.signs 32 0x52a9a2b6a574b273ba53b753a352a791a781a281b397a395a574a17495739273827352739173a79153413270a1849783917381732173b75353714371327170313270)) = box27924_13_gram61_run0 := by decide +kernel

private def box27924_13_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram61_run0.bind (run row27924Orientation.signs 1 0x52a9))).map Grid.toRows)
private def box27924_13_gram61_run32 : Option (Grid 12) := box27924_13_gram61_run32Rows.map Grid.ofRows
private theorem box27924_13_gram61_run32_eq : (box27924_13_gram61_run0.bind (run row27924Orientation.signs 1 0x52a9)) = box27924_13_gram61_run32 := by decide +kernel

private theorem box27924_13_gram61_run : box27924_13_gram59_right.bind (run row27924Orientation.signs 33 0x52a9a2b6a574b273ba53b753a352a791a781a281b397a395a574a17495739273827352739173a79153413270a1849783917381732173b75353714371327170313270) = box27924_13_gram61_run32 :=
  run_from_eq row27924Orientation.signs 32 1 0x52a9a2b6a574b273ba53b753a352a791a781a281b397a395a574a17495739273827352739173a79153413270a1849783917381732173b75353714371327170313270 box27924_13_gram61_run0_eq (box27924_13_gram61_run32_eq)

def box27924_13_gram61 : Tree 12 := .close 33 0x52a9a2b6a574b273ba53b753a352a791a781a281b397a395a574a17495739273827352739173a79153413270a1849783917381732173b75353714371327170313270
private theorem box27924_13_gram61_checked : box27924_13_gram61.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box27924_13_gram61_run (by decide +kernel)

def box27924_13_gram59 : Tree 12 := .split 7 0xa784a18484718173547153717031 3 7 (73986228700926) box27924_13_gram60 box27924_13_gram61
private theorem box27924_13_gram59_checked : box27924_13_gram59.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box27924_13_gram59_run box27924_13_gram59_left_eq box27924_13_gram59_right_eq box27924_13_gram60_checked box27924_13_gram61_checked

def box27924_13_gram55 : Tree 12 := .split 6 0xb89785979287437597835371 1 7 (-80899816013922) box27924_13_gram56 box27924_13_gram59
private theorem box27924_13_gram55_checked : box27924_13_gram55.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box27924_13_gram55_run box27924_13_gram55_left_eq box27924_13_gram55_right_eq box27924_13_gram56_checked box27924_13_gram59_checked

private def box27924_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram54_right.bind (run row27924Orientation.signs 32 0x3210435021303210502121303210b397b75321303210b397b75321303210b397b75321303210b397b75321303210b397b7538597b3979287b79397832173b7533271))).map Grid.toRows)
private def box27924_13_gram62_run0 : Option (Grid 12) := box27924_13_gram62_run0Rows.map Grid.ofRows
private theorem box27924_13_gram62_run0_eq : (box27924_13_gram54_right.bind (run row27924Orientation.signs 32 0x3210435021303210502121303210b397b75321303210b397b75321303210b397b75321303210b397b75321303210b397b7538597b3979287b79397832173b7533271)) = box27924_13_gram62_run0 := by decide +kernel

private def box27924_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram62_run0.bind (run row27924Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27924_13_gram62_run32 : Option (Grid 12) := box27924_13_gram62_run32Rows.map Grid.ofRows
private theorem box27924_13_gram62_run32_eq : (box27924_13_gram62_run0.bind (run row27924Orientation.signs 1 0x3210)) = box27924_13_gram62_run32 := by decide +kernel

private theorem box27924_13_gram62_run : box27924_13_gram54_right.bind (run row27924Orientation.signs 33 0x3210435021303210502121303210b397b75321303210b397b75321303210b397b75321303210b397b75321303210b397b7538597b3979287b79397832173b7533271) = box27924_13_gram62_run32 :=
  run_from_eq row27924Orientation.signs 32 1 0x3210435021303210502121303210b397b75321303210b397b75321303210b397b75321303210b397b75321303210b397b7538597b3979287b79397832173b7533271 box27924_13_gram62_run0_eq (box27924_13_gram62_run32_eq)

private def box27924_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram62_run32 0 0 1 7 (-80899816013922) false).map Grid.toRows)
private def box27924_13_gram62_left : Option (Grid 12) := box27924_13_gram62_leftRows.map Grid.ofRows
private theorem box27924_13_gram62_left_eq : splitChild? row27924Orientation.signs box27924_13_gram62_run32 0 0 1 7 (-80899816013922) false = box27924_13_gram62_left := by decide +kernel

private def box27924_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram62_run32 0 0 1 7 (-80899816013922) true).map Grid.toRows)
private def box27924_13_gram62_right : Option (Grid 12) := box27924_13_gram62_rightRows.map Grid.ofRows
private theorem box27924_13_gram62_right_eq : splitChild? row27924Orientation.signs box27924_13_gram62_run32 0 0 1 7 (-80899816013922) true = box27924_13_gram62_right := by decide +kernel

private def box27924_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram62_left.bind (run row27924Orientation.signs 19 0x3210a0626052a281527142712130321082732130321084712130817342535471437182713271))).map Grid.toRows)
private def box27924_13_gram63_run0 : Option (Grid 12) := box27924_13_gram63_run0Rows.map Grid.ofRows
private theorem box27924_13_gram63_run0_eq : (box27924_13_gram62_left.bind (run row27924Orientation.signs 19 0x3210a0626052a281527142712130321082732130321084712130817342535471437182713271)) = box27924_13_gram63_run0 := by decide +kernel

private theorem box27924_13_gram63_run : box27924_13_gram62_left.bind (run row27924Orientation.signs 19 0x3210a0626052a281527142712130321082732130321084712130817342535471437182713271) = box27924_13_gram63_run0 :=
  box27924_13_gram63_run0_eq

private def box27924_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram63_run0 0 0 3 7 (92507803340366) false).map Grid.toRows)
private def box27924_13_gram63_left : Option (Grid 12) := box27924_13_gram63_leftRows.map Grid.ofRows
private theorem box27924_13_gram63_left_eq : splitChild? row27924Orientation.signs box27924_13_gram63_run0 0 0 3 7 (92507803340366) false = box27924_13_gram63_left := by decide +kernel

private def box27924_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram63_run0 0 0 3 7 (92507803340366) true).map Grid.toRows)
private def box27924_13_gram63_right : Option (Grid 12) := box27924_13_gram63_rightRows.map Grid.ofRows
private theorem box27924_13_gram63_right_eq : splitChild? row27924Orientation.signs box27924_13_gram63_run0 0 0 3 7 (92507803340366) true = box27924_13_gram63_right := by decide +kernel

private def box27924_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram63_left.bind (run row27924Orientation.signs 32 0x42a942a8a2b692a5a574a5b3ba43a372ba62a791a2819471a72194a0b397b2a6a395b4759475ba84a784a184a574a174957392739173b753ba62a0626052a791a781a28184714031ba90b897b397b0975097b475a184a0849783957382739173817390738073b753b253537143717031))).map Grid.toRows)
private def box27924_13_gram64_run0 : Option (Grid 12) := box27924_13_gram64_run0Rows.map Grid.ofRows
private theorem box27924_13_gram64_run0_eq : (box27924_13_gram63_left.bind (run row27924Orientation.signs 32 0x42a942a8a2b692a5a574a5b3ba43a372ba62a791a2819471a72194a0b397b2a6a395b4759475ba84a784a184a574a174957392739173b753ba62a0626052a791a781a28184714031ba90b897b397b0975097b475a184a0849783957382739173817390738073b753b253537143717031)) = box27924_13_gram64_run0 := by decide +kernel

private def box27924_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram64_run0.bind (run row27924Orientation.signs 24 0x42a942a8a2b692a5a574a5b3ba43a372ba62a791a2819471a72194a0b397b2a6a395b4759475ba84a784a184a574a174))).map Grid.toRows)
private def box27924_13_gram64_run32 : Option (Grid 12) := box27924_13_gram64_run32Rows.map Grid.ofRows
private theorem box27924_13_gram64_run32_eq : (box27924_13_gram64_run0.bind (run row27924Orientation.signs 24 0x42a942a8a2b692a5a574a5b3ba43a372ba62a791a2819471a72194a0b397b2a6a395b4759475ba84a784a184a574a174)) = box27924_13_gram64_run32 := by decide +kernel

private theorem box27924_13_gram64_run : box27924_13_gram63_left.bind (run row27924Orientation.signs 56 0x42a942a8a2b692a5a574a5b3ba43a372ba62a791a2819471a72194a0b397b2a6a395b4759475ba84a784a184a574a174957392739173b753ba62a0626052a791a781a28184714031ba90b897b397b0975097b475a184a0849783957382739173817390738073b753b253537143717031) = box27924_13_gram64_run32 :=
  run_from_eq row27924Orientation.signs 32 24 0x42a942a8a2b692a5a574a5b3ba43a372ba62a791a2819471a72194a0b397b2a6a395b4759475ba84a784a184a574a174957392739173b753ba62a0626052a791a781a28184714031ba90b897b397b0975097b475a184a0849783957382739173817390738073b753b253537143717031 box27924_13_gram64_run0_eq (box27924_13_gram64_run32_eq)

def box27924_13_gram64 : Tree 12 := .close 56 0x42a942a8a2b692a5a574a5b3ba43a372ba62a791a2819471a72194a0b397b2a6a395b4759475ba84a784a184a574a174957392739173b753ba62a0626052a791a781a28184714031ba90b897b397b0975097b475a184a0849783957382739173817390738073b753b253537143717031
private theorem box27924_13_gram64_checked : box27924_13_gram64.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box27924_13_gram64_run (by decide +kernel)

private def box27924_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram63_right.bind (run row27924Orientation.signs 25 0x21a8a2b6ba84a1848193b873b2739173b7538471ba902130b098b897b397b475a084b7939783827381738073b75332717031))).map Grid.toRows)
private def box27924_13_gram65_run0 : Option (Grid 12) := box27924_13_gram65_run0Rows.map Grid.ofRows
private theorem box27924_13_gram65_run0_eq : (box27924_13_gram63_right.bind (run row27924Orientation.signs 25 0x21a8a2b6ba84a1848193b873b2739173b7538471ba902130b098b897b397b475a084b7939783827381738073b75332717031)) = box27924_13_gram65_run0 := by decide +kernel

private theorem box27924_13_gram65_run : box27924_13_gram63_right.bind (run row27924Orientation.signs 25 0x21a8a2b6ba84a1848193b873b2739173b7538471ba902130b098b897b397b475a084b7939783827381738073b75332717031) = box27924_13_gram65_run0 :=
  box27924_13_gram65_run0_eq

def box27924_13_gram65 : Tree 12 := .close 25 0x21a8a2b6ba84a1848193b873b2739173b7538471ba902130b098b897b397b475a084b7939783827381738073b75332717031
private theorem box27924_13_gram65_checked : box27924_13_gram65.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box27924_13_gram65_run (by decide +kernel)

def box27924_13_gram63 : Tree 12 := .split 19 0x3210a0626052a281527142712130321082732130321084712130817342535471437182713271 3 7 (92507803340366) box27924_13_gram64 box27924_13_gram65
private theorem box27924_13_gram63_checked : box27924_13_gram63.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box27924_13_gram63_run box27924_13_gram63_left_eq box27924_13_gram63_right_eq box27924_13_gram64_checked box27924_13_gram65_checked

private def box27924_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram62_right.bind (run row27924Orientation.signs 10 0xa574a791a784a184847191738173425354714371))).map Grid.toRows)
private def box27924_13_gram66_run0 : Option (Grid 12) := box27924_13_gram66_run0Rows.map Grid.ofRows
private theorem box27924_13_gram66_run0_eq : (box27924_13_gram62_right.bind (run row27924Orientation.signs 10 0xa574a791a784a184847191738173425354714371)) = box27924_13_gram66_run0 := by decide +kernel

private theorem box27924_13_gram66_run : box27924_13_gram62_right.bind (run row27924Orientation.signs 10 0xa574a791a784a184847191738173425354714371) = box27924_13_gram66_run0 :=
  box27924_13_gram66_run0_eq

private def box27924_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram66_run0 0 0 3 7 (92507803340366) false).map Grid.toRows)
private def box27924_13_gram66_left : Option (Grid 12) := box27924_13_gram66_leftRows.map Grid.ofRows
private theorem box27924_13_gram66_left_eq : splitChild? row27924Orientation.signs box27924_13_gram66_run0 0 0 3 7 (92507803340366) false = box27924_13_gram66_left := by decide +kernel

private def box27924_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram66_run0 0 0 3 7 (92507803340366) true).map Grid.toRows)
private def box27924_13_gram66_right : Option (Grid 12) := box27924_13_gram66_rightRows.map Grid.ofRows
private theorem box27924_13_gram66_right_eq : splitChild? row27924Orientation.signs box27924_13_gram66_run0 0 0 3 7 (92507803340366) true = box27924_13_gram66_right := by decide +kernel

private def box27924_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram66_left.bind (run row27924Orientation.signs 32 0x4320321042a921a942a83297a2b692a5a5749273ba53b253a352a891a791a781a2818271427194a021303210b3975297329792a5a395a574a174b753a072a891a791a781a281947182712190b397529792a5a184a574a1749573927391739073b753a791a781a281847140315287a18497838573827391738173537143717031))).map Grid.toRows)
private def box27924_13_gram67_run0 : Option (Grid 12) := box27924_13_gram67_run0Rows.map Grid.ofRows
private theorem box27924_13_gram67_run0_eq : (box27924_13_gram66_left.bind (run row27924Orientation.signs 32 0x4320321042a921a942a83297a2b692a5a5749273ba53b253a352a891a791a781a2818271427194a021303210b3975297329792a5a395a574a174b753a072a891a791a781a281947182712190b397529792a5a184a574a1749573927391739073b753a791a781a281847140315287a18497838573827391738173537143717031)) = box27924_13_gram67_run0 := by decide +kernel

private def box27924_13_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram67_run0.bind (run row27924Orientation.signs 32 0x4320321042a921a942a83297a2b692a5a5749273ba53b253a352a891a791a781a2818271427194a021303210b3975297329792a5a395a574a174b753a072a891))).map Grid.toRows)
private def box27924_13_gram67_run32 : Option (Grid 12) := box27924_13_gram67_run32Rows.map Grid.ofRows
private theorem box27924_13_gram67_run32_eq : (box27924_13_gram67_run0.bind (run row27924Orientation.signs 32 0x4320321042a921a942a83297a2b692a5a5749273ba53b253a352a891a791a781a2818271427194a021303210b3975297329792a5a395a574a174b753a072a891)) = box27924_13_gram67_run32 := by decide +kernel

private theorem box27924_13_gram67_run : box27924_13_gram66_left.bind (run row27924Orientation.signs 64 0x4320321042a921a942a83297a2b692a5a5749273ba53b253a352a891a791a781a2818271427194a021303210b3975297329792a5a395a574a174b753a072a891a791a781a281947182712190b397529792a5a184a574a1749573927391739073b753a791a781a281847140315287a18497838573827391738173537143717031) = box27924_13_gram67_run32 :=
  run_from_eq row27924Orientation.signs 32 32 0x4320321042a921a942a83297a2b692a5a5749273ba53b253a352a891a791a781a2818271427194a021303210b3975297329792a5a395a574a174b753a072a891a791a781a281947182712190b397529792a5a184a574a1749573927391739073b753a791a781a281847140315287a18497838573827391738173537143717031 box27924_13_gram67_run0_eq (box27924_13_gram67_run32_eq)

def box27924_13_gram67 : Tree 12 := .close 64 0x4320321042a921a942a83297a2b692a5a5749273ba53b253a352a891a791a781a2818271427194a021303210b3975297329792a5a395a574a174b753a072a891a791a781a281947182712190b397529792a5a184a574a1749573927391739073b753a791a781a281847140315287a18497838573827391738173537143717031
private theorem box27924_13_gram67_checked : box27924_13_gram67.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram66_left = true :=
  Tree.checkToFrom_close_eq box27924_13_gram67_run (by decide +kernel)

private def box27924_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram66_right.bind (run row27924Orientation.signs 32 0xa59292a1a2818271a821a521214052a942a9a2b692a59475a184a574a17481939573b27392739173b753ba43a791a28184715271427140312130b397a395b475a184b79397839573827391738173b753537143713271))).map Grid.toRows)
private def box27924_13_gram68_run0 : Option (Grid 12) := box27924_13_gram68_run0Rows.map Grid.ofRows
private theorem box27924_13_gram68_run0_eq : (box27924_13_gram66_right.bind (run row27924Orientation.signs 32 0xa59292a1a2818271a821a521214052a942a9a2b692a59475a184a574a17481939573b27392739173b753ba43a791a28184715271427140312130b397a395b475a184b79397839573827391738173b753537143713271)) = box27924_13_gram68_run0 := by decide +kernel

private def box27924_13_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram68_run0.bind (run row27924Orientation.signs 11 0xa59292a1a2818271a821a521214052a942a9a2b692a5))).map Grid.toRows)
private def box27924_13_gram68_run32 : Option (Grid 12) := box27924_13_gram68_run32Rows.map Grid.ofRows
private theorem box27924_13_gram68_run32_eq : (box27924_13_gram68_run0.bind (run row27924Orientation.signs 11 0xa59292a1a2818271a821a521214052a942a9a2b692a5)) = box27924_13_gram68_run32 := by decide +kernel

private theorem box27924_13_gram68_run : box27924_13_gram66_right.bind (run row27924Orientation.signs 43 0xa59292a1a2818271a821a521214052a942a9a2b692a59475a184a574a17481939573b27392739173b753ba43a791a28184715271427140312130b397a395b475a184b79397839573827391738173b753537143713271) = box27924_13_gram68_run32 :=
  run_from_eq row27924Orientation.signs 32 11 0xa59292a1a2818271a821a521214052a942a9a2b692a59475a184a574a17481939573b27392739173b753ba43a791a28184715271427140312130b397a395b475a184b79397839573827391738173b753537143713271 box27924_13_gram68_run0_eq (box27924_13_gram68_run32_eq)

def box27924_13_gram68 : Tree 12 := .close 43 0xa59292a1a2818271a821a521214052a942a9a2b692a59475a184a574a17481939573b27392739173b753ba43a791a28184715271427140312130b397a395b475a184b79397839573827391738173b753537143713271
private theorem box27924_13_gram68_checked : box27924_13_gram68.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram66_right = true :=
  Tree.checkToFrom_close_eq box27924_13_gram68_run (by decide +kernel)

def box27924_13_gram66 : Tree 12 := .split 10 0xa574a791a784a184847191738173425354714371 3 7 (92507803340366) box27924_13_gram67 box27924_13_gram68
private theorem box27924_13_gram66_checked : box27924_13_gram66.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram62_right = true :=
  Tree.checkToFrom_split_eq box27924_13_gram66_run box27924_13_gram66_left_eq box27924_13_gram66_right_eq box27924_13_gram67_checked box27924_13_gram68_checked

def box27924_13_gram62 : Tree 12 := .split 33 0x3210435021303210502121303210b397b75321303210b397b75321303210b397b75321303210b397b75321303210b397b7538597b3979287b79397832173b7533271 1 7 (-80899816013922) box27924_13_gram63 box27924_13_gram66
private theorem box27924_13_gram62_checked : box27924_13_gram62.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box27924_13_gram62_run box27924_13_gram62_left_eq box27924_13_gram62_right_eq box27924_13_gram63_checked box27924_13_gram66_checked

def box27924_13_gram54 : Tree 12 := .split 1 0x5471 3 7 (83247016020646) box27924_13_gram55 box27924_13_gram62
private theorem box27924_13_gram54_checked : box27924_13_gram54.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box27924_13_gram54_run box27924_13_gram54_left_eq box27924_13_gram54_right_eq box27924_13_gram55_checked box27924_13_gram62_checked

def box27924_13_gram46 : Tree 12 := .split 3 0x76b99783b753 1 7 (-91543320796241) box27924_13_gram47 box27924_13_gram54
theorem box27924_13_gram46_checked : box27924_13_gram46.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box27924_13_gram46_run box27924_13_gram46_left_eq box27924_13_gram46_right_eq box27924_13_gram47_checked box27924_13_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
