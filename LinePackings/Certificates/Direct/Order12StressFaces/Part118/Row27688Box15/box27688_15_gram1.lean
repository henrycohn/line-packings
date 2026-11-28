module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.Bounds

/-! # Gram checks for row 27688 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram0_left.bind (run row27688Orientation.signs 8 0x32107031732121303210213082713271))).map Grid.toRows)
private def box27688_15_gram1_run0 : Option (Grid 12) := box27688_15_gram1_run0Rows.map Grid.ofRows
private theorem box27688_15_gram1_run0_eq : (box27688_15_gram0_left.bind (run row27688Orientation.signs 8 0x32107031732121303210213082713271)) = box27688_15_gram1_run0 := by decide +kernel

private theorem box27688_15_gram1_run : box27688_15_gram0_left.bind (run row27688Orientation.signs 8 0x32107031732121303210213082713271) = box27688_15_gram1_run0 :=
  box27688_15_gram1_run0_eq

private def box27688_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram1_run0 0 0 3 7 (61442239098195) false).map Grid.toRows)
private def box27688_15_gram1_left : Option (Grid 12) := box27688_15_gram1_leftRows.map Grid.ofRows
private theorem box27688_15_gram1_left_eq : splitChild? row27688Orientation.signs box27688_15_gram1_run0 0 0 3 7 (61442239098195) false = box27688_15_gram1_left := by decide +kernel

private def box27688_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram1_run0 0 0 3 7 (61442239098195) true).map Grid.toRows)
private def box27688_15_gram1_right : Option (Grid 12) := box27688_15_gram1_rightRows.map Grid.ofRows
private theorem box27688_15_gram1_right_eq : splitChild? row27688Orientation.signs box27688_15_gram1_run0 0 0 3 7 (61442239098195) true = box27688_15_gram1_right := by decide +kernel

private def box27688_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram1_left.bind (run row27688Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27688_15_gram2_run0 : Option (Grid 12) := box27688_15_gram2_run0Rows.map Grid.ofRows
private theorem box27688_15_gram2_run0_eq : (box27688_15_gram1_left.bind (run row27688Orientation.signs 1 0x9173)) = box27688_15_gram2_run0 := by decide +kernel

private theorem box27688_15_gram2_run : box27688_15_gram1_left.bind (run row27688Orientation.signs 1 0x9173) = box27688_15_gram2_run0 :=
  box27688_15_gram2_run0_eq

private def box27688_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram2_run0 0 0 1 7 (-143161062871740) false).map Grid.toRows)
private def box27688_15_gram2_left : Option (Grid 12) := box27688_15_gram2_leftRows.map Grid.ofRows
private theorem box27688_15_gram2_left_eq : splitChild? row27688Orientation.signs box27688_15_gram2_run0 0 0 1 7 (-143161062871740) false = box27688_15_gram2_left := by decide +kernel

private def box27688_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram2_run0 0 0 1 7 (-143161062871740) true).map Grid.toRows)
private def box27688_15_gram2_right : Option (Grid 12) := box27688_15_gram2_rightRows.map Grid.ofRows
private theorem box27688_15_gram2_right_eq : splitChild? row27688Orientation.signs box27688_15_gram2_run0 0 0 1 7 (-143161062871740) true = box27688_15_gram2_right := by decide +kernel

private def box27688_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram2_left.bind (run row27688Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27688_15_gram3_run0 : Option (Grid 12) := box27688_15_gram3_run0Rows.map Grid.ofRows
private theorem box27688_15_gram3_run0_eq : (box27688_15_gram2_left.bind (run row27688Orientation.signs 1 0x3271)) = box27688_15_gram3_run0 := by decide +kernel

private theorem box27688_15_gram3_run : box27688_15_gram2_left.bind (run row27688Orientation.signs 1 0x3271) = box27688_15_gram3_run0 :=
  box27688_15_gram3_run0_eq

def box27688_15_gram3 : Tree 12 := .close 1 0x3271
private theorem box27688_15_gram3_checked : box27688_15_gram3.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram3_run (by decide +kernel)

private def box27688_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram2_right.bind (run row27688Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27688_15_gram4_run0 : Option (Grid 12) := box27688_15_gram4_run0Rows.map Grid.ofRows
private theorem box27688_15_gram4_run0_eq : (box27688_15_gram2_right.bind (run row27688Orientation.signs 1 0x9741)) = box27688_15_gram4_run0 := by decide +kernel

private theorem box27688_15_gram4_run : box27688_15_gram2_right.bind (run row27688Orientation.signs 1 0x9741) = box27688_15_gram4_run0 :=
  box27688_15_gram4_run0_eq

private def box27688_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram4_run0 0 0 3 7 (45659305525898) false).map Grid.toRows)
private def box27688_15_gram4_left : Option (Grid 12) := box27688_15_gram4_leftRows.map Grid.ofRows
private theorem box27688_15_gram4_left_eq : splitChild? row27688Orientation.signs box27688_15_gram4_run0 0 0 3 7 (45659305525898) false = box27688_15_gram4_left := by decide +kernel

private def box27688_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram4_run0 0 0 3 7 (45659305525898) true).map Grid.toRows)
private def box27688_15_gram4_right : Option (Grid 12) := box27688_15_gram4_rightRows.map Grid.ofRows
private theorem box27688_15_gram4_right_eq : splitChild? row27688Orientation.signs box27688_15_gram4_run0 0 0 3 7 (45659305525898) true = box27688_15_gram4_right := by decide +kernel

private def box27688_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram4_left.bind (run row27688Orientation.signs 2 0x43707031))).map Grid.toRows)
private def box27688_15_gram5_run0 : Option (Grid 12) := box27688_15_gram5_run0Rows.map Grid.ofRows
private theorem box27688_15_gram5_run0_eq : (box27688_15_gram4_left.bind (run row27688Orientation.signs 2 0x43707031)) = box27688_15_gram5_run0 := by decide +kernel

private theorem box27688_15_gram5_run : box27688_15_gram4_left.bind (run row27688Orientation.signs 2 0x43707031) = box27688_15_gram5_run0 :=
  box27688_15_gram5_run0_eq

private def box27688_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram5_run0 0 0 1 7 (-129252602229156) false).map Grid.toRows)
private def box27688_15_gram5_left : Option (Grid 12) := box27688_15_gram5_leftRows.map Grid.ofRows
private theorem box27688_15_gram5_left_eq : splitChild? row27688Orientation.signs box27688_15_gram5_run0 0 0 1 7 (-129252602229156) false = box27688_15_gram5_left := by decide +kernel

private def box27688_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram5_run0 0 0 1 7 (-129252602229156) true).map Grid.toRows)
private def box27688_15_gram5_right : Option (Grid 12) := box27688_15_gram5_rightRows.map Grid.ofRows
private theorem box27688_15_gram5_right_eq : splitChild? row27688Orientation.signs box27688_15_gram5_run0 0 0 1 7 (-129252602229156) true = box27688_15_gram5_right := by decide +kernel

private def box27688_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram5_left.bind (run row27688Orientation.signs 32 0xa653a632a3b763b7b3a7a3b6b37676b3a673b763763263b7b397a387b365763273215321974021306320321063b7b3979073763270327031403173216321974021303210b5736173907375635263437276327032603242714231703140317321632153219740213063203210b39743714031602143709740213032102173437132717031))).map Grid.toRows)
private def box27688_15_gram6_run0 : Option (Grid 12) := box27688_15_gram6_run0Rows.map Grid.ofRows
private theorem box27688_15_gram6_run0_eq : (box27688_15_gram5_left.bind (run row27688Orientation.signs 32 0xa653a632a3b763b7b3a7a3b6b37676b3a673b763763263b7b397a387b365763273215321974021306320321063b7b3979073763270327031403173216321974021303210b5736173907375635263437276327032603242714231703140317321632153219740213063203210b39743714031602143709740213032102173437132717031)) = box27688_15_gram6_run0 := by decide +kernel

private def box27688_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram6_run0.bind (run row27688Orientation.signs 32 0xa653a632a3b763b7b3a7a3b6b37676b3a673b763763263b7b397a387b365763273215321974021306320321063b7b3979073763270327031403173216321974021303210))).map Grid.toRows)
private def box27688_15_gram6_run32 : Option (Grid 12) := box27688_15_gram6_run32Rows.map Grid.ofRows
private theorem box27688_15_gram6_run32_eq : (box27688_15_gram6_run0.bind (run row27688Orientation.signs 32 0xa653a632a3b763b7b3a7a3b6b37676b3a673b763763263b7b397a387b365763273215321974021306320321063b7b3979073763270327031403173216321974021303210)) = box27688_15_gram6_run32 := by decide +kernel

private def box27688_15_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram6_run32.bind (run row27688Orientation.signs 2 0xa653a632))).map Grid.toRows)
private def box27688_15_gram6_run64 : Option (Grid 12) := box27688_15_gram6_run64Rows.map Grid.ofRows
private theorem box27688_15_gram6_run64_eq : (box27688_15_gram6_run32.bind (run row27688Orientation.signs 2 0xa653a632)) = box27688_15_gram6_run64 := by decide +kernel

private theorem box27688_15_gram6_run : box27688_15_gram5_left.bind (run row27688Orientation.signs 66 0xa653a632a3b763b7b3a7a3b6b37676b3a673b763763263b7b397a387b365763273215321974021306320321063b7b3979073763270327031403173216321974021303210b5736173907375635263437276327032603242714231703140317321632153219740213063203210b39743714031602143709740213032102173437132717031) = box27688_15_gram6_run64 :=
  run_from_eq row27688Orientation.signs 32 34 0xa653a632a3b763b7b3a7a3b6b37676b3a673b763763263b7b397a387b365763273215321974021306320321063b7b3979073763270327031403173216321974021303210b5736173907375635263437276327032603242714231703140317321632153219740213063203210b39743714031602143709740213032102173437132717031 box27688_15_gram6_run0_eq (run_from_eq row27688Orientation.signs 32 2 0xa653a632a3b763b7b3a7a3b6b37676b3a673b763763263b7b397a387b365763273215321974021306320321063b7b3979073763270327031403173216321974021303210 box27688_15_gram6_run32_eq (box27688_15_gram6_run64_eq))

def box27688_15_gram6 : Tree 12 := .close 66 0xa653a632a3b763b7b3a7a3b6b37676b3a673b763763263b7b397a387b365763273215321974021306320321063b7b3979073763270327031403173216321974021303210b5736173907375635263437276327032603242714231703140317321632153219740213063203210b39743714031602143709740213032102173437132717031
private theorem box27688_15_gram6_checked : box27688_15_gram6.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram6_run (by decide +kernel)

private def box27688_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram5_right.bind (run row27688Orientation.signs 7 0xb397974040316320607243717031))).map Grid.toRows)
private def box27688_15_gram7_run0 : Option (Grid 12) := box27688_15_gram7_run0Rows.map Grid.ofRows
private theorem box27688_15_gram7_run0_eq : (box27688_15_gram5_right.bind (run row27688Orientation.signs 7 0xb397974040316320607243717031)) = box27688_15_gram7_run0 := by decide +kernel

private theorem box27688_15_gram7_run : box27688_15_gram5_right.bind (run row27688Orientation.signs 7 0xb397974040316320607243717031) = box27688_15_gram7_run0 :=
  box27688_15_gram7_run0_eq

private def box27688_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram7_run0 0 0 3 7 (37767838739750) false).map Grid.toRows)
private def box27688_15_gram7_left : Option (Grid 12) := box27688_15_gram7_leftRows.map Grid.ofRows
private theorem box27688_15_gram7_left_eq : splitChild? row27688Orientation.signs box27688_15_gram7_run0 0 0 3 7 (37767838739750) false = box27688_15_gram7_left := by decide +kernel

private def box27688_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram7_run0 0 0 3 7 (37767838739750) true).map Grid.toRows)
private def box27688_15_gram7_right : Option (Grid 12) := box27688_15_gram7_rightRows.map Grid.ofRows
private theorem box27688_15_gram7_right_eq : splitChild? row27688Orientation.signs box27688_15_gram7_run0 0 0 3 7 (37767838739750) true = box27688_15_gram7_right := by decide +kernel

private def box27688_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram7_left.bind (run row27688Orientation.signs 6 0xb3979740a387b19391737031))).map Grid.toRows)
private def box27688_15_gram8_run0 : Option (Grid 12) := box27688_15_gram8_run0Rows.map Grid.ofRows
private theorem box27688_15_gram8_run0_eq : (box27688_15_gram7_left.bind (run row27688Orientation.signs 6 0xb3979740a387b19391737031)) = box27688_15_gram8_run0 := by decide +kernel

private theorem box27688_15_gram8_run : box27688_15_gram7_left.bind (run row27688Orientation.signs 6 0xb3979740a387b19391737031) = box27688_15_gram8_run0 :=
  box27688_15_gram8_run0_eq

private def box27688_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram8_run0 0 0 1 7 (-122298371907864) false).map Grid.toRows)
private def box27688_15_gram8_left : Option (Grid 12) := box27688_15_gram8_leftRows.map Grid.ofRows
private theorem box27688_15_gram8_left_eq : splitChild? row27688Orientation.signs box27688_15_gram8_run0 0 0 1 7 (-122298371907864) false = box27688_15_gram8_left := by decide +kernel

private def box27688_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram8_run0 0 0 1 7 (-122298371907864) true).map Grid.toRows)
private def box27688_15_gram8_right : Option (Grid 12) := box27688_15_gram8_rightRows.map Grid.ofRows
private theorem box27688_15_gram8_right_eq : splitChild? row27688Orientation.signs box27688_15_gram8_run0 0 0 1 7 (-122298371907864) true = box27688_15_gram8_right := by decide +kernel

private def box27688_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram8_left.bind (run row27688Orientation.signs 32 0xb26161b021b0b2a0b130a0b960b996b7b397b1a5b7a396736173b073a07376b261b2b062a152b2a1b261b341a341a4b0b490a940b397a28752b6b1a561a5a6b376b3b7a3b273b1736173b073a073b062a152b2a152a1b571a471b371a3718271b261a05150212130632063b981a7b397a28752b6b276b1a561a5a6b376b3b7a39673b273b173617376b2a1526052b571b371827175216320321063b981a7b39752b6b276a6b5b1a5b7a375a3b573b273b17376b2a1526052b37153415041974021303210b39752b6b276b1a5b7a39673b573b273907376b2a1525471b371213063203210b39752b6b7a3b573b273974021303210b397b1739073607363219740213063203210b39775a39073b37140317521974021303210a287b1a5b573b173a1736173217390737563637143718271327175317031))).map Grid.toRows)
private def box27688_15_gram9_run0 : Option (Grid 12) := box27688_15_gram9_run0Rows.map Grid.ofRows
private theorem box27688_15_gram9_run0_eq : (box27688_15_gram8_left.bind (run row27688Orientation.signs 32 0xb26161b021b0b2a0b130a0b960b996b7b397b1a5b7a396736173b073a07376b261b2b062a152b2a1b261b341a341a4b0b490a940b397a28752b6b1a561a5a6b376b3b7a3b273b1736173b073a073b062a152b2a152a1b571a471b371a3718271b261a05150212130632063b981a7b397a28752b6b276b1a561a5a6b376b3b7a39673b273b173617376b2a1526052b571b371827175216320321063b981a7b39752b6b276a6b5b1a5b7a375a3b573b273b17376b2a1526052b37153415041974021303210b39752b6b276b1a5b7a39673b573b273907376b2a1525471b371213063203210b39752b6b7a3b573b273974021303210b397b1739073607363219740213063203210b39775a39073b37140317521974021303210a287b1a5b573b173a1736173217390737563637143718271327175317031)) = box27688_15_gram9_run0 := by decide +kernel

private def box27688_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram9_run0.bind (run row27688Orientation.signs 32 0xb26161b021b0b2a0b130a0b960b996b7b397b1a5b7a396736173b073a07376b261b2b062a152b2a1b261b341a341a4b0b490a940b397a28752b6b1a561a5a6b376b3b7a3b273b1736173b073a073b062a152b2a152a1b571a471b371a3718271b261a05150212130632063b981a7b397a28752b6b276b1a561a5a6b376b3b7a39673b273b173617376b2a1526052b571b371827175216320321063b981a7b39752b6b276a6b5b1a5b7a375a3b573b273b17376b2a1526052b37153415041974021303210b39752b6b276b1a5b7a39673b573b273907376b2a1525471b371213063203210b39752b6b7a3b573b273974021303210b397))).map Grid.toRows)
private def box27688_15_gram9_run32 : Option (Grid 12) := box27688_15_gram9_run32Rows.map Grid.ofRows
private theorem box27688_15_gram9_run32_eq : (box27688_15_gram9_run0.bind (run row27688Orientation.signs 32 0xb26161b021b0b2a0b130a0b960b996b7b397b1a5b7a396736173b073a07376b261b2b062a152b2a1b261b341a341a4b0b490a940b397a28752b6b1a561a5a6b376b3b7a3b273b1736173b073a073b062a152b2a152a1b571a471b371a3718271b261a05150212130632063b981a7b397a28752b6b276b1a561a5a6b376b3b7a39673b273b173617376b2a1526052b571b371827175216320321063b981a7b39752b6b276a6b5b1a5b7a375a3b573b273b17376b2a1526052b37153415041974021303210b39752b6b276b1a5b7a39673b573b273907376b2a1525471b371213063203210b39752b6b7a3b573b273974021303210b397)) = box27688_15_gram9_run32 := by decide +kernel

private def box27688_15_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram9_run32.bind (run row27688Orientation.signs 32 0xb26161b021b0b2a0b130a0b960b996b7b397b1a5b7a396736173b073a07376b261b2b062a152b2a1b261b341a341a4b0b490a940b397a28752b6b1a561a5a6b376b3b7a3b273b1736173b073a073b062a152b2a152a1b571a471b371a3718271b261a05150212130632063b981a7b397a28752b6b276b1a561a5a6b376b3b7a39673b273b173617376b2a1526052b571b371827175216320321063b981a7b39752b6b276a6b5b1a5b7a375a3b573b273b17376b2a152))).map Grid.toRows)
private def box27688_15_gram9_run64 : Option (Grid 12) := box27688_15_gram9_run64Rows.map Grid.ofRows
private theorem box27688_15_gram9_run64_eq : (box27688_15_gram9_run32.bind (run row27688Orientation.signs 32 0xb26161b021b0b2a0b130a0b960b996b7b397b1a5b7a396736173b073a07376b261b2b062a152b2a1b261b341a341a4b0b490a940b397a28752b6b1a561a5a6b376b3b7a3b273b1736173b073a073b062a152b2a152a1b571a471b371a3718271b261a05150212130632063b981a7b397a28752b6b276b1a561a5a6b376b3b7a39673b273b173617376b2a1526052b571b371827175216320321063b981a7b39752b6b276a6b5b1a5b7a375a3b573b273b17376b2a152)) = box27688_15_gram9_run64 := by decide +kernel

private def box27688_15_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram9_run64.bind (run row27688Orientation.signs 32 0xb26161b021b0b2a0b130a0b960b996b7b397b1a5b7a396736173b073a07376b261b2b062a152b2a1b261b341a341a4b0b490a940b397a28752b6b1a561a5a6b376b3b7a3b273b1736173b073a073b062a152b2a152a1b571a471b371a3718271b261a05150212130632063b981a7b397a28752b6b276))).map Grid.toRows)
private def box27688_15_gram9_run96 : Option (Grid 12) := box27688_15_gram9_run96Rows.map Grid.ofRows
private theorem box27688_15_gram9_run96_eq : (box27688_15_gram9_run64.bind (run row27688Orientation.signs 32 0xb26161b021b0b2a0b130a0b960b996b7b397b1a5b7a396736173b073a07376b261b2b062a152b2a1b261b341a341a4b0b490a940b397a28752b6b1a561a5a6b376b3b7a3b273b1736173b073a073b062a152b2a152a1b571a471b371a3718271b261a05150212130632063b981a7b397a28752b6b276)) = box27688_15_gram9_run96 := by decide +kernel

private def box27688_15_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram9_run96.bind (run row27688Orientation.signs 27 0xb26161b021b0b2a0b130a0b960b996b7b397b1a5b7a396736173b073a07376b261b2b062a152b2a1b261b341a341a4b0b490a940b397))).map Grid.toRows)
private def box27688_15_gram9_run128 : Option (Grid 12) := box27688_15_gram9_run128Rows.map Grid.ofRows
private theorem box27688_15_gram9_run128_eq : (box27688_15_gram9_run96.bind (run row27688Orientation.signs 27 0xb26161b021b0b2a0b130a0b960b996b7b397b1a5b7a396736173b073a07376b261b2b062a152b2a1b261b341a341a4b0b490a940b397)) = box27688_15_gram9_run128 := by decide +kernel

private theorem box27688_15_gram9_run : box27688_15_gram8_left.bind (run row27688Orientation.signs 155 0xb26161b021b0b2a0b130a0b960b996b7b397b1a5b7a396736173b073a07376b261b2b062a152b2a1b261b341a341a4b0b490a940b397a28752b6b1a561a5a6b376b3b7a3b273b1736173b073a073b062a152b2a152a1b571a471b371a3718271b261a05150212130632063b981a7b397a28752b6b276b1a561a5a6b376b3b7a39673b273b173617376b2a1526052b571b371827175216320321063b981a7b39752b6b276a6b5b1a5b7a375a3b573b273b17376b2a1526052b37153415041974021303210b39752b6b276b1a5b7a39673b573b273907376b2a1525471b371213063203210b39752b6b7a3b573b273974021303210b397b1739073607363219740213063203210b39775a39073b37140317521974021303210a287b1a5b573b173a1736173217390737563637143718271327175317031) = box27688_15_gram9_run128 :=
  run_from_eq row27688Orientation.signs 32 123 0xb26161b021b0b2a0b130a0b960b996b7b397b1a5b7a396736173b073a07376b261b2b062a152b2a1b261b341a341a4b0b490a940b397a28752b6b1a561a5a6b376b3b7a3b273b1736173b073a073b062a152b2a152a1b571a471b371a3718271b261a05150212130632063b981a7b397a28752b6b276b1a561a5a6b376b3b7a39673b273b173617376b2a1526052b571b371827175216320321063b981a7b39752b6b276a6b5b1a5b7a375a3b573b273b17376b2a1526052b37153415041974021303210b39752b6b276b1a5b7a39673b573b273907376b2a1525471b371213063203210b39752b6b7a3b573b273974021303210b397b1739073607363219740213063203210b39775a39073b37140317521974021303210a287b1a5b573b173a1736173217390737563637143718271327175317031 box27688_15_gram9_run0_eq (run_from_eq row27688Orientation.signs 32 91 0xb26161b021b0b2a0b130a0b960b996b7b397b1a5b7a396736173b073a07376b261b2b062a152b2a1b261b341a341a4b0b490a940b397a28752b6b1a561a5a6b376b3b7a3b273b1736173b073a073b062a152b2a152a1b571a471b371a3718271b261a05150212130632063b981a7b397a28752b6b276b1a561a5a6b376b3b7a39673b273b173617376b2a1526052b571b371827175216320321063b981a7b39752b6b276a6b5b1a5b7a375a3b573b273b17376b2a1526052b37153415041974021303210b39752b6b276b1a5b7a39673b573b273907376b2a1525471b371213063203210b39752b6b7a3b573b273974021303210b397 box27688_15_gram9_run32_eq (run_from_eq row27688Orientation.signs 32 59 0xb26161b021b0b2a0b130a0b960b996b7b397b1a5b7a396736173b073a07376b261b2b062a152b2a1b261b341a341a4b0b490a940b397a28752b6b1a561a5a6b376b3b7a3b273b1736173b073a073b062a152b2a152a1b571a471b371a3718271b261a05150212130632063b981a7b397a28752b6b276b1a561a5a6b376b3b7a39673b273b173617376b2a1526052b571b371827175216320321063b981a7b39752b6b276a6b5b1a5b7a375a3b573b273b17376b2a152 box27688_15_gram9_run64_eq (run_from_eq row27688Orientation.signs 32 27 0xb26161b021b0b2a0b130a0b960b996b7b397b1a5b7a396736173b073a07376b261b2b062a152b2a1b261b341a341a4b0b490a940b397a28752b6b1a561a5a6b376b3b7a3b273b1736173b073a073b062a152b2a152a1b571a471b371a3718271b261a05150212130632063b981a7b397a28752b6b276 box27688_15_gram9_run96_eq (box27688_15_gram9_run128_eq))))

def box27688_15_gram9 : Tree 12 := .close 155 0xb26161b021b0b2a0b130a0b960b996b7b397b1a5b7a396736173b073a07376b261b2b062a152b2a1b261b341a341a4b0b490a940b397a28752b6b1a561a5a6b376b3b7a3b273b1736173b073a073b062a152b2a152a1b571a471b371a3718271b261a05150212130632063b981a7b397a28752b6b276b1a561a5a6b376b3b7a39673b273b173617376b2a1526052b571b371827175216320321063b981a7b39752b6b276a6b5b1a5b7a375a3b573b273b17376b2a1526052b37153415041974021303210b39752b6b276b1a5b7a39673b573b273907376b2a1525471b371213063203210b39752b6b7a3b573b273974021303210b397b1739073607363219740213063203210b39775a39073b37140317521974021303210a287b1a5b573b173a1736173217390737563637143718271327175317031
private theorem box27688_15_gram9_checked : box27688_15_gram9.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram9_run (by decide +kernel)

private def box27688_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram8_right.bind (run row27688Orientation.signs 30 0x607376b2974063b9b3979673b17390736370974063b9b39775a3907375a1b3714031967032709740b1a5b573b173a173907360737563637143717031))).map Grid.toRows)
private def box27688_15_gram10_run0 : Option (Grid 12) := box27688_15_gram10_run0Rows.map Grid.ofRows
private theorem box27688_15_gram10_run0_eq : (box27688_15_gram8_right.bind (run row27688Orientation.signs 30 0x607376b2974063b9b3979673b17390736370974063b9b39775a3907375a1b3714031967032709740b1a5b573b173a173907360737563637143717031)) = box27688_15_gram10_run0 := by decide +kernel

private theorem box27688_15_gram10_run : box27688_15_gram8_right.bind (run row27688Orientation.signs 30 0x607376b2974063b9b3979673b17390736370974063b9b39775a3907375a1b3714031967032709740b1a5b573b173a173907360737563637143717031) = box27688_15_gram10_run0 :=
  box27688_15_gram10_run0_eq

private def box27688_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram10_run0 0 0 3 7 (33822105346676) false).map Grid.toRows)
private def box27688_15_gram10_left : Option (Grid 12) := box27688_15_gram10_leftRows.map Grid.ofRows
private theorem box27688_15_gram10_left_eq : splitChild? row27688Orientation.signs box27688_15_gram10_run0 0 0 3 7 (33822105346676) false = box27688_15_gram10_left := by decide +kernel

private def box27688_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram10_run0 0 0 3 7 (33822105346676) true).map Grid.toRows)
private def box27688_15_gram10_right : Option (Grid 12) := box27688_15_gram10_rightRows.map Grid.ofRows
private theorem box27688_15_gram10_right_eq : splitChild? row27688Orientation.signs box27688_15_gram10_run0 0 0 3 7 (33822105346676) true = box27688_15_gram10_right := by decide +kernel

private def box27688_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram10_left.bind (run row27688Orientation.signs 27 0x70b6b076b7a3b0737632b37163b7b397b1a5b7a3a17360737632b3713270974063b9b397a387b1a5b7a39673a1739073b37170316320))).map Grid.toRows)
private def box27688_15_gram11_run0 : Option (Grid 12) := box27688_15_gram11_run0Rows.map Grid.ofRows
private theorem box27688_15_gram11_run0_eq : (box27688_15_gram10_left.bind (run row27688Orientation.signs 27 0x70b6b076b7a3b0737632b37163b7b397b1a5b7a3a17360737632b3713270974063b9b397a387b1a5b7a39673a1739073b37170316320)) = box27688_15_gram11_run0 := by decide +kernel

private theorem box27688_15_gram11_run : box27688_15_gram10_left.bind (run row27688Orientation.signs 27 0x70b6b076b7a3b0737632b37163b7b397b1a5b7a3a17360737632b3713270974063b9b397a387b1a5b7a39673a1739073b37170316320) = box27688_15_gram11_run0 :=
  box27688_15_gram11_run0_eq

def box27688_15_gram11 : Tree 12 := .close 27 0x70b6b076b7a3b0737632b37163b7b397b1a5b7a3a17360737632b3713270974063b9b397a387b1a5b7a39673a1739073b37170316320
private theorem box27688_15_gram11_checked : box27688_15_gram11.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram11_run (by decide +kernel)

private def box27688_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram10_right.bind (run row27688Orientation.signs 30 0x50315021213053bab39752b6b375b265b7a3b5a375a3b2a352a3a273b3713270974053bab397a38752b6b1a5b7a3b273a173b5713271753170313270))).map Grid.toRows)
private def box27688_15_gram12_run0 : Option (Grid 12) := box27688_15_gram12_run0Rows.map Grid.ofRows
private theorem box27688_15_gram12_run0_eq : (box27688_15_gram10_right.bind (run row27688Orientation.signs 30 0x50315021213053bab39752b6b375b265b7a3b5a375a3b2a352a3a273b3713270974053bab397a38752b6b1a5b7a3b273a173b5713271753170313270)) = box27688_15_gram12_run0 := by decide +kernel

private theorem box27688_15_gram12_run : box27688_15_gram10_right.bind (run row27688Orientation.signs 30 0x50315021213053bab39752b6b375b265b7a3b5a375a3b2a352a3a273b3713270974053bab397a38752b6b1a5b7a3b273a173b5713271753170313270) = box27688_15_gram12_run0 :=
  box27688_15_gram12_run0_eq

def box27688_15_gram12 : Tree 12 := .close 30 0x50315021213053bab39752b6b375b265b7a3b5a375a3b2a352a3a273b3713270974053bab397a38752b6b1a5b7a3b273a173b5713271753170313270
private theorem box27688_15_gram12_checked : box27688_15_gram12.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram12_run (by decide +kernel)

def box27688_15_gram10 : Tree 12 := .split 30 0x607376b2974063b9b3979673b17390736370974063b9b39775a3907375a1b3714031967032709740b1a5b573b173a173907360737563637143717031 3 7 (33822105346676) box27688_15_gram11 box27688_15_gram12
private theorem box27688_15_gram10_checked : box27688_15_gram10.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram10_run box27688_15_gram10_left_eq box27688_15_gram10_right_eq box27688_15_gram11_checked box27688_15_gram12_checked

def box27688_15_gram8 : Tree 12 := .split 6 0xb3979740a387b19391737031 1 7 (-122298371907864) box27688_15_gram9 box27688_15_gram10
private theorem box27688_15_gram8_checked : box27688_15_gram8.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram8_run box27688_15_gram8_left_eq box27688_15_gram8_right_eq box27688_15_gram9_checked box27688_15_gram10_checked

private def box27688_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram7_right.bind (run row27688Orientation.signs 32 0x52b6b265b2a3b5733210b397a2875287b375a375b7a375a3b5738273537197402130321085a7b397b375a37575a3b573907340319740213053a7a3879073756363714371327175317031))).map Grid.toRows)
private def box27688_15_gram13_run0 : Option (Grid 12) := box27688_15_gram13_run0Rows.map Grid.ofRows
private theorem box27688_15_gram13_run0_eq : (box27688_15_gram7_right.bind (run row27688Orientation.signs 32 0x52b6b265b2a3b5733210b397a2875287b375a375b7a375a3b5738273537197402130321085a7b397b375a37575a3b573907340319740213053a7a3879073756363714371327175317031)) = box27688_15_gram13_run0 := by decide +kernel

private def box27688_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram13_run0.bind (run row27688Orientation.signs 5 0x52b6b265b2a3b5733210))).map Grid.toRows)
private def box27688_15_gram13_run32 : Option (Grid 12) := box27688_15_gram13_run32Rows.map Grid.ofRows
private theorem box27688_15_gram13_run32_eq : (box27688_15_gram13_run0.bind (run row27688Orientation.signs 5 0x52b6b265b2a3b5733210)) = box27688_15_gram13_run32 := by decide +kernel

private theorem box27688_15_gram13_run : box27688_15_gram7_right.bind (run row27688Orientation.signs 37 0x52b6b265b2a3b5733210b397a2875287b375a375b7a375a3b5738273537197402130321085a7b397b375a37575a3b573907340319740213053a7a3879073756363714371327175317031) = box27688_15_gram13_run32 :=
  run_from_eq row27688Orientation.signs 32 5 0x52b6b265b2a3b5733210b397a2875287b375a375b7a375a3b5738273537197402130321085a7b397b375a37575a3b573907340319740213053a7a3879073756363714371327175317031 box27688_15_gram13_run0_eq (box27688_15_gram13_run32_eq)

def box27688_15_gram13 : Tree 12 := .close 37 0x52b6b265b2a3b5733210b397a2875287b375a375b7a375a3b5738273537197402130321085a7b397b375a37575a3b573907340319740213053a7a3879073756363714371327175317031
private theorem box27688_15_gram13_checked : box27688_15_gram13.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram13_run (by decide +kernel)

def box27688_15_gram7 : Tree 12 := .split 7 0xb397974040316320607243717031 3 7 (37767838739750) box27688_15_gram8 box27688_15_gram13
private theorem box27688_15_gram7_checked : box27688_15_gram7.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram7_run box27688_15_gram7_left_eq box27688_15_gram7_right_eq box27688_15_gram8_checked box27688_15_gram13_checked

def box27688_15_gram5 : Tree 12 := .split 2 0x43707031 1 7 (-129252602229156) box27688_15_gram6 box27688_15_gram7
private theorem box27688_15_gram5_checked : box27688_15_gram5.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram5_run box27688_15_gram5_left_eq box27688_15_gram5_right_eq box27688_15_gram6_checked box27688_15_gram7_checked

private def box27688_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram4_right.bind (run row27688Orientation.signs 4 0x75a353a7a3877531))).map Grid.toRows)
private def box27688_15_gram14_run0 : Option (Grid 12) := box27688_15_gram14_run0Rows.map Grid.ofRows
private theorem box27688_15_gram14_run0_eq : (box27688_15_gram4_right.bind (run row27688Orientation.signs 4 0x75a353a7a3877531)) = box27688_15_gram14_run0 := by decide +kernel

private theorem box27688_15_gram14_run : box27688_15_gram4_right.bind (run row27688Orientation.signs 4 0x75a353a7a3877531) = box27688_15_gram14_run0 :=
  box27688_15_gram14_run0_eq

def box27688_15_gram14 : Tree 12 := .close 4 0x75a353a7a3877531
private theorem box27688_15_gram14_checked : box27688_15_gram14.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram14_run (by decide +kernel)

def box27688_15_gram4 : Tree 12 := .split 1 0x9741 3 7 (45659305525898) box27688_15_gram5 box27688_15_gram14
private theorem box27688_15_gram4_checked : box27688_15_gram4.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram4_run box27688_15_gram4_left_eq box27688_15_gram4_right_eq box27688_15_gram5_checked box27688_15_gram14_checked

def box27688_15_gram2 : Tree 12 := .split 1 0x9173 1 7 (-143161062871740) box27688_15_gram3 box27688_15_gram4
private theorem box27688_15_gram2_checked : box27688_15_gram2.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram2_run box27688_15_gram2_left_eq box27688_15_gram2_right_eq box27688_15_gram3_checked box27688_15_gram4_checked

private def box27688_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram1_right.bind (run row27688Orientation.signs 7 0x53a7a38775323271753173217130))).map Grid.toRows)
private def box27688_15_gram15_run0 : Option (Grid 12) := box27688_15_gram15_run0Rows.map Grid.ofRows
private theorem box27688_15_gram15_run0_eq : (box27688_15_gram1_right.bind (run row27688Orientation.signs 7 0x53a7a38775323271753173217130)) = box27688_15_gram15_run0 := by decide +kernel

private theorem box27688_15_gram15_run : box27688_15_gram1_right.bind (run row27688Orientation.signs 7 0x53a7a38775323271753173217130) = box27688_15_gram15_run0 :=
  box27688_15_gram15_run0_eq

def box27688_15_gram15 : Tree 12 := .close 7 0x53a7a38775323271753173217130
private theorem box27688_15_gram15_checked : box27688_15_gram15.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram15_run (by decide +kernel)

def box27688_15_gram1 : Tree 12 := .split 8 0x32107031732121303210213082713271 3 7 (61442239098195) box27688_15_gram2 box27688_15_gram15
theorem box27688_15_gram1_checked : box27688_15_gram1.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram1_run box27688_15_gram1_left_eq box27688_15_gram1_right_eq box27688_15_gram2_checked box27688_15_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
