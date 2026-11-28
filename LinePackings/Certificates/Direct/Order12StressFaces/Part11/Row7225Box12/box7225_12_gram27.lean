module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box12.Bounds

/-! # Gram checks for row 7225 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box7225_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram26_left.bind (run row7225Orientation.signs 2 0x75835163))).map Grid.toRows)
private def box7225_12_gram27_run0 : Option (Grid 12) := box7225_12_gram27_run0Rows.map Grid.ofRows
private theorem box7225_12_gram27_run0_eq : (box7225_12_gram26_left.bind (run row7225Orientation.signs 2 0x75835163)) = box7225_12_gram27_run0 := by decide +kernel

private theorem box7225_12_gram27_run : box7225_12_gram26_left.bind (run row7225Orientation.signs 2 0x75835163) = box7225_12_gram27_run0 :=
  box7225_12_gram27_run0_eq

private def box7225_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram27_run0 0 0 3 10 (-68424420833263) false).map Grid.toRows)
private def box7225_12_gram27_left : Option (Grid 12) := box7225_12_gram27_leftRows.map Grid.ofRows
private theorem box7225_12_gram27_left_eq : splitChild? row7225Orientation.signs box7225_12_gram27_run0 0 0 3 10 (-68424420833263) false = box7225_12_gram27_left := by decide +kernel

private def box7225_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram27_run0 0 0 3 10 (-68424420833263) true).map Grid.toRows)
private def box7225_12_gram27_right : Option (Grid 12) := box7225_12_gram27_rightRows.map Grid.ofRows
private theorem box7225_12_gram27_right_eq : splitChild? row7225Orientation.signs box7225_12_gram27_run0 0 0 3 10 (-68424420833263) true = box7225_12_gram27_right := by decide +kernel

private def box7225_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram27_left.bind (run row7225Orientation.signs 5 0x513053a7a38575a3a873))).map Grid.toRows)
private def box7225_12_gram28_run0 : Option (Grid 12) := box7225_12_gram28_run0Rows.map Grid.ofRows
private theorem box7225_12_gram28_run0_eq : (box7225_12_gram27_left.bind (run row7225Orientation.signs 5 0x513053a7a38575a3a873)) = box7225_12_gram28_run0 := by decide +kernel

private theorem box7225_12_gram28_run : box7225_12_gram27_left.bind (run row7225Orientation.signs 5 0x513053a7a38575a3a873) = box7225_12_gram28_run0 :=
  box7225_12_gram28_run0_eq

def box7225_12_gram28 : Tree 12 := .close 5 0x513053a7a38575a3a873
private theorem box7225_12_gram28_checked : box7225_12_gram28.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram28_run (by decide +kernel)

private theorem box7225_12_gram29_run : box7225_12_gram27_right.bind (run row7225Orientation.signs 0 0x0) = box7225_12_gram27_right :=
  run_from_zero row7225Orientation.signs 0 box7225_12_gram27_right

private def box7225_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram27_right 0 0 0 5 (136085276959312) false).map Grid.toRows)
private def box7225_12_gram29_left : Option (Grid 12) := box7225_12_gram29_leftRows.map Grid.ofRows
private theorem box7225_12_gram29_left_eq : splitChild? row7225Orientation.signs box7225_12_gram27_right 0 0 0 5 (136085276959312) false = box7225_12_gram29_left := by decide +kernel

private def box7225_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram27_right 0 0 0 5 (136085276959312) true).map Grid.toRows)
private def box7225_12_gram29_right : Option (Grid 12) := box7225_12_gram29_rightRows.map Grid.ofRows
private theorem box7225_12_gram29_right_eq : splitChild? row7225Orientation.signs box7225_12_gram27_right 0 0 0 5 (136085276959312) true = box7225_12_gram29_right := by decide +kernel

private theorem box7225_12_gram30_run : box7225_12_gram29_left.bind (run row7225Orientation.signs 0 0x0) = box7225_12_gram29_left :=
  run_from_zero row7225Orientation.signs 0 box7225_12_gram29_left

private def box7225_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram29_left 0 0 3 5 (-94839057151027) false).map Grid.toRows)
private def box7225_12_gram30_left : Option (Grid 12) := box7225_12_gram30_leftRows.map Grid.ofRows
private theorem box7225_12_gram30_left_eq : splitChild? row7225Orientation.signs box7225_12_gram29_left 0 0 3 5 (-94839057151027) false = box7225_12_gram30_left := by decide +kernel

private def box7225_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram29_left 0 0 3 5 (-94839057151027) true).map Grid.toRows)
private def box7225_12_gram30_right : Option (Grid 12) := box7225_12_gram30_rightRows.map Grid.ofRows
private theorem box7225_12_gram30_right_eq : splitChild? row7225Orientation.signs box7225_12_gram29_left 0 0 3 5 (-94839057151027) true = box7225_12_gram30_right := by decide +kernel

private def box7225_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram30_left.bind (run row7225Orientation.signs 32 0x605265b1b561b541b165b19454a3b4514351b541b450b1659165b06554a343213250423021306520421096b895b85062b571b07132614031b87032502130652054104310b086b165b062b571326142514051503140316521b1703260216061304310b8a7b187b586b286b08675837183518386735163a853875360534051))).map Grid.toRows)
private def box7225_12_gram31_run0 : Option (Grid 12) := box7225_12_gram31_run0Rows.map Grid.ofRows
private theorem box7225_12_gram31_run0_eq : (box7225_12_gram30_left.bind (run row7225Orientation.signs 32 0x605265b1b561b541b165b19454a3b4514351b541b450b1659165b06554a343213250423021306520421096b895b85062b571b07132614031b87032502130652054104310b086b165b062b571326142514051503140316521b1703260216061304310b8a7b187b586b286b08675837183518386735163a853875360534051)) = box7225_12_gram31_run0 := by decide +kernel

private def box7225_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram31_run0.bind (run row7225Orientation.signs 31 0x605265b1b561b541b165b19454a3b4514351b541b450b1659165b06554a343213250423021306520421096b895b85062b571b07132614031b87032502130))).map Grid.toRows)
private def box7225_12_gram31_run32 : Option (Grid 12) := box7225_12_gram31_run32Rows.map Grid.ofRows
private theorem box7225_12_gram31_run32_eq : (box7225_12_gram31_run0.bind (run row7225Orientation.signs 31 0x605265b1b561b541b165b19454a3b4514351b541b450b1659165b06554a343213250423021306520421096b895b85062b571b07132614031b87032502130)) = box7225_12_gram31_run32 := by decide +kernel

private theorem box7225_12_gram31_run : box7225_12_gram30_left.bind (run row7225Orientation.signs 63 0x605265b1b561b541b165b19454a3b4514351b541b450b1659165b06554a343213250423021306520421096b895b85062b571b07132614031b87032502130652054104310b086b165b062b571326142514051503140316521b1703260216061304310b8a7b187b586b286b08675837183518386735163a853875360534051) = box7225_12_gram31_run32 :=
  run_from_eq row7225Orientation.signs 32 31 0x605265b1b561b541b165b19454a3b4514351b541b450b1659165b06554a343213250423021306520421096b895b85062b571b07132614031b87032502130652054104310b086b165b062b571326142514051503140316521b1703260216061304310b8a7b187b586b286b08675837183518386735163a853875360534051 box7225_12_gram31_run0_eq (box7225_12_gram31_run32_eq)

def box7225_12_gram31 : Tree 12 := .close 63 0x605265b1b561b541b165b19454a3b4514351b541b450b1659165b06554a343213250423021306520421096b895b85062b571b07132614031b87032502130652054104310b086b165b062b571326142514051503140316521b1703260216061304310b8a7b187b586b286b08675837183518386735163a853875360534051
private theorem box7225_12_gram31_checked : box7225_12_gram31.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram31_run (by decide +kernel)

private def box7225_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram30_right.bind (run row7225Orientation.signs 8 0xa15461534051a1835183a85364538153))).map Grid.toRows)
private def box7225_12_gram32_run0 : Option (Grid 12) := box7225_12_gram32_run0Rows.map Grid.ofRows
private theorem box7225_12_gram32_run0_eq : (box7225_12_gram30_right.bind (run row7225Orientation.signs 8 0xa15461534051a1835183a85364538153)) = box7225_12_gram32_run0 := by decide +kernel

private theorem box7225_12_gram32_run : box7225_12_gram30_right.bind (run row7225Orientation.signs 8 0xa15461534051a1835183a85364538153) = box7225_12_gram32_run0 :=
  box7225_12_gram32_run0_eq

private def box7225_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram32_run0 0 0 3 10 (-47506291158861) false).map Grid.toRows)
private def box7225_12_gram32_left : Option (Grid 12) := box7225_12_gram32_leftRows.map Grid.ofRows
private theorem box7225_12_gram32_left_eq : splitChild? row7225Orientation.signs box7225_12_gram32_run0 0 0 3 10 (-47506291158861) false = box7225_12_gram32_left := by decide +kernel

private def box7225_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram32_run0 0 0 3 10 (-47506291158861) true).map Grid.toRows)
private def box7225_12_gram32_right : Option (Grid 12) := box7225_12_gram32_rightRows.map Grid.ofRows
private theorem box7225_12_gram32_right_eq : splitChild? row7225Orientation.signs box7225_12_gram32_run0 0 0 3 10 (-47506291158861) true = box7225_12_gram32_right := by decide +kernel

private def box7225_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram32_left.bind (run row7225Orientation.signs 32 0x21b6b15454a3b271b561435172516521217051a6b165b19454a3718370839172927172614351725165219780b480217084a651a687a364a354a37251904184316431403176216521432154a021704210321091a6a986b586b086a86542a340a37083817380738163a063a653a26132617251403165212170431096b8b8a7718370836083a87386738073a163b0627251403121304310b286928687a386a375a3a183a673a853a653a0533261a631403165214310))).map Grid.toRows)
private def box7225_12_gram33_run0 : Option (Grid 12) := box7225_12_gram33_run0Rows.map Grid.ofRows
private theorem box7225_12_gram33_run0_eq : (box7225_12_gram32_left.bind (run row7225Orientation.signs 32 0x21b6b15454a3b271b561435172516521217051a6b165b19454a3718370839172927172614351725165219780b480217084a651a687a364a354a37251904184316431403176216521432154a021704210321091a6a986b586b086a86542a340a37083817380738163a063a653a26132617251403165212170431096b8b8a7718370836083a87386738073a163b0627251403121304310b286928687a386a375a3a183a673a853a653a0533261a631403165214310)) = box7225_12_gram33_run0 := by decide +kernel

private def box7225_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram33_run0.bind (run row7225Orientation.signs 32 0x21b6b15454a3b271b561435172516521217051a6b165b19454a3718370839172927172614351725165219780b480217084a651a687a364a354a37251904184316431403176216521432154a021704210321091a6a986b586b086a86542a340a37083817380738163a063a653a261326172514031))).map Grid.toRows)
private def box7225_12_gram33_run32 : Option (Grid 12) := box7225_12_gram33_run32Rows.map Grid.ofRows
private theorem box7225_12_gram33_run32_eq : (box7225_12_gram33_run0.bind (run row7225Orientation.signs 32 0x21b6b15454a3b271b561435172516521217051a6b165b19454a3718370839172927172614351725165219780b480217084a651a687a364a354a37251904184316431403176216521432154a021704210321091a6a986b586b086a86542a340a37083817380738163a063a653a261326172514031)) = box7225_12_gram33_run32 := by decide +kernel

private def box7225_12_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram33_run32.bind (run row7225Orientation.signs 26 0x21b6b15454a3b271b561435172516521217051a6b165b19454a3718370839172927172614351725165219780b480217084a651a6))).map Grid.toRows)
private def box7225_12_gram33_run64 : Option (Grid 12) := box7225_12_gram33_run64Rows.map Grid.ofRows
private theorem box7225_12_gram33_run64_eq : (box7225_12_gram33_run32.bind (run row7225Orientation.signs 26 0x21b6b15454a3b271b561435172516521217051a6b165b19454a3718370839172927172614351725165219780b480217084a651a6)) = box7225_12_gram33_run64 := by decide +kernel

private theorem box7225_12_gram33_run : box7225_12_gram32_left.bind (run row7225Orientation.signs 90 0x21b6b15454a3b271b561435172516521217051a6b165b19454a3718370839172927172614351725165219780b480217084a651a687a364a354a37251904184316431403176216521432154a021704210321091a6a986b586b086a86542a340a37083817380738163a063a653a26132617251403165212170431096b8b8a7718370836083a87386738073a163b0627251403121304310b286928687a386a375a3a183a673a853a653a0533261a631403165214310) = box7225_12_gram33_run64 :=
  run_from_eq row7225Orientation.signs 32 58 0x21b6b15454a3b271b561435172516521217051a6b165b19454a3718370839172927172614351725165219780b480217084a651a687a364a354a37251904184316431403176216521432154a021704210321091a6a986b586b086a86542a340a37083817380738163a063a653a26132617251403165212170431096b8b8a7718370836083a87386738073a163b0627251403121304310b286928687a386a375a3a183a673a853a653a0533261a631403165214310 box7225_12_gram33_run0_eq (run_from_eq row7225Orientation.signs 32 26 0x21b6b15454a3b271b561435172516521217051a6b165b19454a3718370839172927172614351725165219780b480217084a651a687a364a354a37251904184316431403176216521432154a021704210321091a6a986b586b086a86542a340a37083817380738163a063a653a261326172514031 box7225_12_gram33_run32_eq (box7225_12_gram33_run64_eq))

def box7225_12_gram33 : Tree 12 := .close 90 0x21b6b15454a3b271b561435172516521217051a6b165b19454a3718370839172927172614351725165219780b480217084a651a687a364a354a37251904184316431403176216521432154a021704210321091a6a986b586b086a86542a340a37083817380738163a063a653a26132617251403165212170431096b8b8a7718370836083a87386738073a163b0627251403121304310b286928687a386a375a3a183a673a853a653a0533261a631403165214310
private theorem box7225_12_gram33_checked : box7225_12_gram33.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram33_run (by decide +kernel)

private def box7225_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram32_right.bind (run row7225Orientation.signs 1 0xa631))).map Grid.toRows)
private def box7225_12_gram34_run0 : Option (Grid 12) := box7225_12_gram34_run0Rows.map Grid.ofRows
private theorem box7225_12_gram34_run0_eq : (box7225_12_gram32_right.bind (run row7225Orientation.signs 1 0xa631)) = box7225_12_gram34_run0 := by decide +kernel

private theorem box7225_12_gram34_run : box7225_12_gram32_right.bind (run row7225Orientation.signs 1 0xa631) = box7225_12_gram34_run0 :=
  box7225_12_gram34_run0_eq

private def box7225_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram34_run0 0 0 0 5 (119413707495229) false).map Grid.toRows)
private def box7225_12_gram34_left : Option (Grid 12) := box7225_12_gram34_leftRows.map Grid.ofRows
private theorem box7225_12_gram34_left_eq : splitChild? row7225Orientation.signs box7225_12_gram34_run0 0 0 0 5 (119413707495229) false = box7225_12_gram34_left := by decide +kernel

private def box7225_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram34_run0 0 0 0 5 (119413707495229) true).map Grid.toRows)
private def box7225_12_gram34_right : Option (Grid 12) := box7225_12_gram34_rightRows.map Grid.ofRows
private theorem box7225_12_gram34_right_eq : splitChild? row7225Orientation.signs box7225_12_gram34_run0 0 0 0 5 (119413707495229) true = box7225_12_gram34_right := by decide +kernel

private theorem box7225_12_gram35_run : box7225_12_gram34_left.bind (run row7225Orientation.signs 0 0x0) = box7225_12_gram34_left :=
  run_from_zero row7225Orientation.signs 0 box7225_12_gram34_left

private def box7225_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram34_left 0 0 3 5 (-83463907873266) false).map Grid.toRows)
private def box7225_12_gram35_left : Option (Grid 12) := box7225_12_gram35_leftRows.map Grid.ofRows
private theorem box7225_12_gram35_left_eq : splitChild? row7225Orientation.signs box7225_12_gram34_left 0 0 3 5 (-83463907873266) false = box7225_12_gram35_left := by decide +kernel

private def box7225_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram34_left 0 0 3 5 (-83463907873266) true).map Grid.toRows)
private def box7225_12_gram35_right : Option (Grid 12) := box7225_12_gram35_rightRows.map Grid.ofRows
private theorem box7225_12_gram35_right_eq : splitChild? row7225Orientation.signs box7225_12_gram34_left 0 0 3 5 (-83463907873266) true = box7225_12_gram35_right := by decide +kernel

private def box7225_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram35_left.bind (run row7225Orientation.signs 32 0x65b4b56454a3b45164514351b54165212130b5a764b5b1a454a3ba713261b4514351b4502130b5a7b16554a3ba71b571b07132614351403165214310b586b16586a3a653615354a1b571405165212150b187a15487a375a3a18351835163a8533250))).map Grid.toRows)
private def box7225_12_gram36_run0 : Option (Grid 12) := box7225_12_gram36_run0Rows.map Grid.ofRows
private theorem box7225_12_gram36_run0_eq : (box7225_12_gram35_left.bind (run row7225Orientation.signs 32 0x65b4b56454a3b45164514351b54165212130b5a764b5b1a454a3ba713261b4514351b4502130b5a7b16554a3ba71b571b07132614351403165214310b586b16586a3a653615354a1b571405165212150b187a15487a375a3a18351835163a8533250)) = box7225_12_gram36_run0 := by decide +kernel

private def box7225_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram36_run0.bind (run row7225Orientation.signs 17 0x65b4b56454a3b45164514351b54165212130b5a764b5b1a454a3ba713261b4514351))).map Grid.toRows)
private def box7225_12_gram36_run32 : Option (Grid 12) := box7225_12_gram36_run32Rows.map Grid.ofRows
private theorem box7225_12_gram36_run32_eq : (box7225_12_gram36_run0.bind (run row7225Orientation.signs 17 0x65b4b56454a3b45164514351b54165212130b5a764b5b1a454a3ba713261b4514351)) = box7225_12_gram36_run32 := by decide +kernel

private theorem box7225_12_gram36_run : box7225_12_gram35_left.bind (run row7225Orientation.signs 49 0x65b4b56454a3b45164514351b54165212130b5a764b5b1a454a3ba713261b4514351b4502130b5a7b16554a3ba71b571b07132614351403165214310b586b16586a3a653615354a1b571405165212150b187a15487a375a3a18351835163a8533250) = box7225_12_gram36_run32 :=
  run_from_eq row7225Orientation.signs 32 17 0x65b4b56454a3b45164514351b54165212130b5a764b5b1a454a3ba713261b4514351b4502130b5a7b16554a3ba71b571b07132614351403165214310b586b16586a3a653615354a1b571405165212150b187a15487a375a3a18351835163a8533250 box7225_12_gram36_run0_eq (box7225_12_gram36_run32_eq)

def box7225_12_gram36 : Tree 12 := .close 49 0x65b4b56454a3b45164514351b54165212130b5a764b5b1a454a3ba713261b4514351b4502130b5a7b16554a3ba71b571b07132614351403165214310b586b16586a3a653615354a1b571405165212150b187a15487a375a3a18351835163a8533250
private theorem box7225_12_gram36_checked : box7225_12_gram36.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram36_run (by decide +kernel)

private def box7225_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram35_right.bind (run row7225Orientation.signs 21 0x40312130431032103261403121304310321032614031213043107183615332614251405187a35183a853))).map Grid.toRows)
private def box7225_12_gram37_run0 : Option (Grid 12) := box7225_12_gram37_run0Rows.map Grid.ofRows
private theorem box7225_12_gram37_run0_eq : (box7225_12_gram35_right.bind (run row7225Orientation.signs 21 0x40312130431032103261403121304310321032614031213043107183615332614251405187a35183a853)) = box7225_12_gram37_run0 := by decide +kernel

private theorem box7225_12_gram37_run : box7225_12_gram35_right.bind (run row7225Orientation.signs 21 0x40312130431032103261403121304310321032614031213043107183615332614251405187a35183a853) = box7225_12_gram37_run0 :=
  box7225_12_gram37_run0_eq

private def box7225_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram37_run0 0 0 3 10 (-37047226321660) false).map Grid.toRows)
private def box7225_12_gram37_left : Option (Grid 12) := box7225_12_gram37_leftRows.map Grid.ofRows
private theorem box7225_12_gram37_left_eq : splitChild? row7225Orientation.signs box7225_12_gram37_run0 0 0 3 10 (-37047226321660) false = box7225_12_gram37_left := by decide +kernel

private def box7225_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram37_run0 0 0 3 10 (-37047226321660) true).map Grid.toRows)
private def box7225_12_gram37_right : Option (Grid 12) := box7225_12_gram37_rightRows.map Grid.ofRows
private theorem box7225_12_gram37_right_eq : splitChild? row7225Orientation.signs box7225_12_gram37_run0 0 0 3 10 (-37047226321660) true = box7225_12_gram37_right := by decide +kernel

private def box7225_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram37_left.bind (run row7225Orientation.signs 32 0xb05454a3b0625062605265b1b571b4514351b251b541403175214321217042503210b586b2868265b165b19454a39172927172614351725140316521432142a0978051702170b450b5869286b08690a454a390a3a98371837083608386738073b063a063a653765372514251405140316521432154a042a051702170a25072503210b8a7b3a793a6b38687a386a375a3a673a063a853a653a0537261725140316521213043103210))).map Grid.toRows)
private def box7225_12_gram38_run0 : Option (Grid 12) := box7225_12_gram38_run0Rows.map Grid.ofRows
private theorem box7225_12_gram38_run0_eq : (box7225_12_gram37_left.bind (run row7225Orientation.signs 32 0xb05454a3b0625062605265b1b571b4514351b251b541403175214321217042503210b586b2868265b165b19454a39172927172614351725140316521432142a0978051702170b450b5869286b08690a454a390a3a98371837083608386738073b063a063a653765372514251405140316521432154a042a051702170a25072503210b8a7b3a793a6b38687a386a375a3a673a063a853a653a0537261725140316521213043103210)) = box7225_12_gram38_run0 := by decide +kernel

private def box7225_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram38_run0.bind (run row7225Orientation.signs 32 0xb05454a3b0625062605265b1b571b4514351b251b541403175214321217042503210b586b2868265b165b19454a39172927172614351725140316521432142a0978051702170b450b5869286b08690a454a390a3a98371837083608386738073b063a063a6537653))).map Grid.toRows)
private def box7225_12_gram38_run32 : Option (Grid 12) := box7225_12_gram38_run32Rows.map Grid.ofRows
private theorem box7225_12_gram38_run32_eq : (box7225_12_gram38_run0.bind (run row7225Orientation.signs 32 0xb05454a3b0625062605265b1b571b4514351b251b541403175214321217042503210b586b2868265b165b19454a39172927172614351725140316521432142a0978051702170b450b5869286b08690a454a390a3a98371837083608386738073b063a063a6537653)) = box7225_12_gram38_run32 := by decide +kernel

private def box7225_12_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram38_run32.bind (run row7225Orientation.signs 20 0xb05454a3b0625062605265b1b571b4514351b251b541403175214321217042503210b586b2868265))).map Grid.toRows)
private def box7225_12_gram38_run64 : Option (Grid 12) := box7225_12_gram38_run64Rows.map Grid.ofRows
private theorem box7225_12_gram38_run64_eq : (box7225_12_gram38_run32.bind (run row7225Orientation.signs 20 0xb05454a3b0625062605265b1b571b4514351b251b541403175214321217042503210b586b2868265)) = box7225_12_gram38_run64 := by decide +kernel

private theorem box7225_12_gram38_run : box7225_12_gram37_left.bind (run row7225Orientation.signs 84 0xb05454a3b0625062605265b1b571b4514351b251b541403175214321217042503210b586b2868265b165b19454a39172927172614351725140316521432142a0978051702170b450b5869286b08690a454a390a3a98371837083608386738073b063a063a653765372514251405140316521432154a042a051702170a25072503210b8a7b3a793a6b38687a386a375a3a673a063a853a653a0537261725140316521213043103210) = box7225_12_gram38_run64 :=
  run_from_eq row7225Orientation.signs 32 52 0xb05454a3b0625062605265b1b571b4514351b251b541403175214321217042503210b586b2868265b165b19454a39172927172614351725140316521432142a0978051702170b450b5869286b08690a454a390a3a98371837083608386738073b063a063a653765372514251405140316521432154a042a051702170a25072503210b8a7b3a793a6b38687a386a375a3a673a063a853a653a0537261725140316521213043103210 box7225_12_gram38_run0_eq (run_from_eq row7225Orientation.signs 32 20 0xb05454a3b0625062605265b1b571b4514351b251b541403175214321217042503210b586b2868265b165b19454a39172927172614351725140316521432142a0978051702170b450b5869286b08690a454a390a3a98371837083608386738073b063a063a6537653 box7225_12_gram38_run32_eq (box7225_12_gram38_run64_eq))

def box7225_12_gram38 : Tree 12 := .close 84 0xb05454a3b0625062605265b1b571b4514351b251b541403175214321217042503210b586b2868265b165b19454a39172927172614351725140316521432142a0978051702170b450b5869286b08690a454a390a3a98371837083608386738073b063a063a653765372514251405140316521432154a042a051702170a25072503210b8a7b3a793a6b38687a386a375a3a673a063a853a653a0537261725140316521213043103210
private theorem box7225_12_gram38_checked : box7225_12_gram38.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram38_run (by decide +kernel)

private def box7225_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram37_right.bind (run row7225Orientation.signs 14 0x7183b573b063b3a7b187b586b38687a386a375a3a183a853a6536521))).map Grid.toRows)
private def box7225_12_gram39_run0 : Option (Grid 12) := box7225_12_gram39_run0Rows.map Grid.ofRows
private theorem box7225_12_gram39_run0_eq : (box7225_12_gram37_right.bind (run row7225Orientation.signs 14 0x7183b573b063b3a7b187b586b38687a386a375a3a183a853a6536521)) = box7225_12_gram39_run0 := by decide +kernel

private theorem box7225_12_gram39_run : box7225_12_gram37_right.bind (run row7225Orientation.signs 14 0x7183b573b063b3a7b187b586b38687a386a375a3a183a853a6536521) = box7225_12_gram39_run0 :=
  box7225_12_gram39_run0_eq

private def box7225_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram39_run0 0 0 0 5 (111077922763188) false).map Grid.toRows)
private def box7225_12_gram39_left : Option (Grid 12) := box7225_12_gram39_leftRows.map Grid.ofRows
private theorem box7225_12_gram39_left_eq : splitChild? row7225Orientation.signs box7225_12_gram39_run0 0 0 0 5 (111077922763188) false = box7225_12_gram39_left := by decide +kernel

private def box7225_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram39_run0 0 0 0 5 (111077922763188) true).map Grid.toRows)
private def box7225_12_gram39_right : Option (Grid 12) := box7225_12_gram39_rightRows.map Grid.ofRows
private theorem box7225_12_gram39_right_eq : splitChild? row7225Orientation.signs box7225_12_gram39_run0 0 0 0 5 (111077922763188) true = box7225_12_gram39_right := by decide +kernel

private def box7225_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram39_left.bind (run row7225Orientation.signs 22 0xb154b4a354a3ba73b563b453435154a065808650a085b365b165a063a6536153a05360534051652121505130))).map Grid.toRows)
private def box7225_12_gram40_run0 : Option (Grid 12) := box7225_12_gram40_run0Rows.map Grid.ofRows
private theorem box7225_12_gram40_run0_eq : (box7225_12_gram39_left.bind (run row7225Orientation.signs 22 0xb154b4a354a3ba73b563b453435154a065808650a085b365b165a063a6536153a05360534051652121505130)) = box7225_12_gram40_run0 := by decide +kernel

private theorem box7225_12_gram40_run : box7225_12_gram39_left.bind (run row7225Orientation.signs 22 0xb154b4a354a3ba73b563b453435154a065808650a085b365b165a063a6536153a05360534051652121505130) = box7225_12_gram40_run0 :=
  box7225_12_gram40_run0_eq

def box7225_12_gram40 : Tree 12 := .close 22 0xb154b4a354a3ba73b563b453435154a065808650a085b365b165a063a6536153a05360534051652121505130
private theorem box7225_12_gram40_checked : box7225_12_gram40.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box7225_12_gram40_run (by decide +kernel)

private def box7225_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram39_right.bind (run row7225Orientation.signs 32 0xb56454a364514351b54164b5b465b1a454a364514351b450b5a754a3ba716431432154a042a02170a25072506520a2858265b165a0637063a0536053605272514051652132502150))).map Grid.toRows)
private def box7225_12_gram41_run0 : Option (Grid 12) := box7225_12_gram41_run0Rows.map Grid.ofRows
private theorem box7225_12_gram41_run0_eq : (box7225_12_gram39_right.bind (run row7225Orientation.signs 32 0xb56454a364514351b54164b5b465b1a454a364514351b450b5a754a3ba716431432154a042a02170a25072506520a2858265b165a0637063a0536053605272514051652132502150)) = box7225_12_gram41_run0 := by decide +kernel

private def box7225_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram41_run0.bind (run row7225Orientation.signs 4 0xb56454a364514351))).map Grid.toRows)
private def box7225_12_gram41_run32 : Option (Grid 12) := box7225_12_gram41_run32Rows.map Grid.ofRows
private theorem box7225_12_gram41_run32_eq : (box7225_12_gram41_run0.bind (run row7225Orientation.signs 4 0xb56454a364514351)) = box7225_12_gram41_run32 := by decide +kernel

private theorem box7225_12_gram41_run : box7225_12_gram39_right.bind (run row7225Orientation.signs 36 0xb56454a364514351b54164b5b465b1a454a364514351b450b5a754a3ba716431432154a042a02170a25072506520a2858265b165a0637063a0536053605272514051652132502150) = box7225_12_gram41_run32 :=
  run_from_eq row7225Orientation.signs 32 4 0xb56454a364514351b54164b5b465b1a454a364514351b450b5a754a3ba716431432154a042a02170a25072506520a2858265b165a0637063a0536053605272514051652132502150 box7225_12_gram41_run0_eq (box7225_12_gram41_run32_eq)

def box7225_12_gram41 : Tree 12 := .close 36 0xb56454a364514351b54164b5b465b1a454a364514351b450b5a754a3ba716431432154a042a02170a25072506520a2858265b165a0637063a0536053605272514051652132502150
private theorem box7225_12_gram41_checked : box7225_12_gram41.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box7225_12_gram41_run (by decide +kernel)

def box7225_12_gram39 : Tree 12 := .split 14 0x7183b573b063b3a7b187b586b38687a386a375a3a183a853a6536521 0 5 (111077922763188) box7225_12_gram40 box7225_12_gram41
private theorem box7225_12_gram39_checked : box7225_12_gram39.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram39_run box7225_12_gram39_left_eq box7225_12_gram39_right_eq box7225_12_gram40_checked box7225_12_gram41_checked

def box7225_12_gram37 : Tree 12 := .split 21 0x40312130431032103261403121304310321032614031213043107183615332614251405187a35183a853 3 10 (-37047226321660) box7225_12_gram38 box7225_12_gram39
private theorem box7225_12_gram37_checked : box7225_12_gram37.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram37_run box7225_12_gram37_left_eq box7225_12_gram37_right_eq box7225_12_gram38_checked box7225_12_gram39_checked

def box7225_12_gram35 : Tree 12 := .split 0 0x0 3 5 (-83463907873266) box7225_12_gram36 box7225_12_gram37
private theorem box7225_12_gram35_checked : box7225_12_gram35.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box7225_12_gram35_run box7225_12_gram35_left_eq box7225_12_gram35_right_eq box7225_12_gram36_checked box7225_12_gram37_checked

private def box7225_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram34_right.bind (run row7225Orientation.signs 32 0x50424261645142514031213064b5b46554a3b57164514351b16554a354a04310b1875163a063a653b5716431403132608730753061306520431070636153a0536053605240515120))).map Grid.toRows)
private def box7225_12_gram42_run0 : Option (Grid 12) := box7225_12_gram42_run0Rows.map Grid.ofRows
private theorem box7225_12_gram42_run0_eq : (box7225_12_gram34_right.bind (run row7225Orientation.signs 32 0x50424261645142514031213064b5b46554a3b57164514351b16554a354a04310b1875163a063a653b5716431403132608730753061306520431070636153a0536053605240515120)) = box7225_12_gram42_run0 := by decide +kernel

private def box7225_12_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram42_run0.bind (run row7225Orientation.signs 4 0x5042426164514251))).map Grid.toRows)
private def box7225_12_gram42_run32 : Option (Grid 12) := box7225_12_gram42_run32Rows.map Grid.ofRows
private theorem box7225_12_gram42_run32_eq : (box7225_12_gram42_run0.bind (run row7225Orientation.signs 4 0x5042426164514251)) = box7225_12_gram42_run32 := by decide +kernel

private theorem box7225_12_gram42_run : box7225_12_gram34_right.bind (run row7225Orientation.signs 36 0x50424261645142514031213064b5b46554a3b57164514351b16554a354a04310b1875163a063a653b5716431403132608730753061306520431070636153a0536053605240515120) = box7225_12_gram42_run32 :=
  run_from_eq row7225Orientation.signs 32 4 0x50424261645142514031213064b5b46554a3b57164514351b16554a354a04310b1875163a063a653b5716431403132608730753061306520431070636153a0536053605240515120 box7225_12_gram42_run0_eq (box7225_12_gram42_run32_eq)

def box7225_12_gram42 : Tree 12 := .close 36 0x50424261645142514031213064b5b46554a3b57164514351b16554a354a04310b1875163a063a653b5716431403132608730753061306520431070636153a0536053605240515120
private theorem box7225_12_gram42_checked : box7225_12_gram42.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box7225_12_gram42_run (by decide +kernel)

def box7225_12_gram34 : Tree 12 := .split 1 0xa631 0 5 (119413707495229) box7225_12_gram35 box7225_12_gram42
private theorem box7225_12_gram34_checked : box7225_12_gram34.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram34_run box7225_12_gram34_left_eq box7225_12_gram34_right_eq box7225_12_gram35_checked box7225_12_gram42_checked

def box7225_12_gram32 : Tree 12 := .split 8 0xa15461534051a1835183a85364538153 3 10 (-47506291158861) box7225_12_gram33 box7225_12_gram34
private theorem box7225_12_gram32_checked : box7225_12_gram32.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram32_run box7225_12_gram32_left_eq box7225_12_gram32_right_eq box7225_12_gram33_checked box7225_12_gram34_checked

def box7225_12_gram30 : Tree 12 := .split 0 0x0 3 5 (-94839057151027) box7225_12_gram31 box7225_12_gram32
private theorem box7225_12_gram30_checked : box7225_12_gram30.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box7225_12_gram30_run box7225_12_gram30_left_eq box7225_12_gram30_right_eq box7225_12_gram31_checked box7225_12_gram32_checked

private def box7225_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram29_right.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_12_gram43_run0 : Option (Grid 12) := box7225_12_gram43_run0Rows.map Grid.ofRows
private theorem box7225_12_gram43_run0_eq : (box7225_12_gram29_right.bind (run row7225Orientation.signs 1 0x5130)) = box7225_12_gram43_run0 := by decide +kernel

private theorem box7225_12_gram43_run : box7225_12_gram29_right.bind (run row7225Orientation.signs 1 0x5130) = box7225_12_gram43_run0 :=
  box7225_12_gram43_run0_eq

def box7225_12_gram43 : Tree 12 := .close 1 0x5130
private theorem box7225_12_gram43_checked : box7225_12_gram43.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box7225_12_gram43_run (by decide +kernel)

def box7225_12_gram29 : Tree 12 := .split 0 0x0 0 5 (136085276959312) box7225_12_gram30 box7225_12_gram43
private theorem box7225_12_gram29_checked : box7225_12_gram29.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box7225_12_gram29_run box7225_12_gram29_left_eq box7225_12_gram29_right_eq box7225_12_gram30_checked box7225_12_gram43_checked

def box7225_12_gram27 : Tree 12 := .split 2 0x75835163 3 10 (-68424420833263) box7225_12_gram28 box7225_12_gram29
theorem box7225_12_gram27_checked : box7225_12_gram27.checkToFrom row7225Orientation.signs (fun _ => false) box7225_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box7225_12_gram27_run box7225_12_gram27_left_eq box7225_12_gram27_right_eq box7225_12_gram28_checked box7225_12_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
