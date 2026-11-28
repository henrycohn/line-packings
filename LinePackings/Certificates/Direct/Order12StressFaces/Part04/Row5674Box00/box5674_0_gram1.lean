module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box00.Bounds

/-! # Gram checks for row 5674 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram0_left.bind (run row5674Orientation.signs 8 0xb062723053203210b263506260322130321032612130321032612130321074a9326121303210))).map Grid.toRows)
private def box5674_0_gram1_run0 : Option (Grid 12) := box5674_0_gram1_run0Rows.map Grid.ofRows
private theorem box5674_0_gram1_run0_eq : (box5674_0_gram0_left.bind (run row5674Orientation.signs 8 0xb062723053203210b263506260322130321032612130321032612130321074a9326121303210)) = box5674_0_gram1_run0 := by decide +kernel

private def box5674_0_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram1_run0.bind (run row5674Orientation.signs 8 0xb062723053203210b263506260322130321032612130))).map Grid.toRows)
private def box5674_0_gram1_run8 : Option (Grid 12) := box5674_0_gram1_run8Rows.map Grid.ofRows
private theorem box5674_0_gram1_run8_eq : (box5674_0_gram1_run0.bind (run row5674Orientation.signs 8 0xb062723053203210b263506260322130321032612130)) = box5674_0_gram1_run8 := by decide +kernel

private def box5674_0_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram1_run8.bind (run row5674Orientation.signs 3 0xb06272305320))).map Grid.toRows)
private def box5674_0_gram1_run16 : Option (Grid 12) := box5674_0_gram1_run16Rows.map Grid.ofRows
private theorem box5674_0_gram1_run16_eq : (box5674_0_gram1_run8.bind (run row5674Orientation.signs 3 0xb06272305320)) = box5674_0_gram1_run16 := by decide +kernel

private theorem box5674_0_gram1_run : box5674_0_gram0_left.bind (run row5674Orientation.signs 19 0xb062723053203210b263506260322130321032612130321032612130321074a9326121303210) = box5674_0_gram1_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0xb062723053203210b263506260322130321032612130321032612130321074a9326121303210 box5674_0_gram1_run0_eq (run_from_eq row5674Orientation.signs 8 3 0xb062723053203210b263506260322130321032612130 box5674_0_gram1_run8_eq (box5674_0_gram1_run16_eq))

private def box5674_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram1_run16 0 0 1 9 (104174294742136) false).map Grid.toRows)
private def box5674_0_gram1_left : Option (Grid 12) := box5674_0_gram1_leftRows.map Grid.ofRows
private theorem box5674_0_gram1_left_eq : splitChild? row5674Orientation.signs box5674_0_gram1_run16 0 0 1 9 (104174294742136) false = box5674_0_gram1_left := by decide +kernel

private def box5674_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram1_run16 0 0 1 9 (104174294742136) true).map Grid.toRows)
private def box5674_0_gram1_right : Option (Grid 12) := box5674_0_gram1_rightRows.map Grid.ofRows
private theorem box5674_0_gram1_right_eq : splitChild? row5674Orientation.signs box5674_0_gram1_run16 0 0 1 9 (104174294742136) true = box5674_0_gram1_right := by decide +kernel

private theorem box5674_0_gram2_run : box5674_0_gram1_left.bind (run row5674Orientation.signs 0 0x0) = box5674_0_gram1_left :=
  run_from_zero row5674Orientation.signs 0 box5674_0_gram1_left

private def box5674_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram1_left 0 0 3 9 (-131604161701542) false).map Grid.toRows)
private def box5674_0_gram2_left : Option (Grid 12) := box5674_0_gram2_leftRows.map Grid.ofRows
private theorem box5674_0_gram2_left_eq : splitChild? row5674Orientation.signs box5674_0_gram1_left 0 0 3 9 (-131604161701542) false = box5674_0_gram2_left := by decide +kernel

private def box5674_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram1_left 0 0 3 9 (-131604161701542) true).map Grid.toRows)
private def box5674_0_gram2_right : Option (Grid 12) := box5674_0_gram2_rightRows.map Grid.ofRows
private theorem box5674_0_gram2_right_eq : splitChild? row5674Orientation.signs box5674_0_gram1_left 0 0 3 9 (-131604161701542) true = box5674_0_gram2_right := by decide +kernel

private theorem box5674_0_gram3_run : box5674_0_gram2_left.bind (run row5674Orientation.signs 0 0x0) = box5674_0_gram2_left :=
  run_from_zero row5674Orientation.signs 0 box5674_0_gram2_left

private def box5674_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram2_left 0 0 7 9 (-156520458802562) false).map Grid.toRows)
private def box5674_0_gram3_left : Option (Grid 12) := box5674_0_gram3_leftRows.map Grid.ofRows
private theorem box5674_0_gram3_left_eq : splitChild? row5674Orientation.signs box5674_0_gram2_left 0 0 7 9 (-156520458802562) false = box5674_0_gram3_left := by decide +kernel

private def box5674_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram2_left 0 0 7 9 (-156520458802562) true).map Grid.toRows)
private def box5674_0_gram3_right : Option (Grid 12) := box5674_0_gram3_rightRows.map Grid.ofRows
private theorem box5674_0_gram3_right_eq : splitChild? row5674Orientation.signs box5674_0_gram2_left 0 0 7 9 (-156520458802562) true = box5674_0_gram3_right := by decide +kernel

private def box5674_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram3_left.bind (run row5674Orientation.signs 2 0x98a7a397))).map Grid.toRows)
private def box5674_0_gram4_run0 : Option (Grid 12) := box5674_0_gram4_run0Rows.map Grid.ofRows
private theorem box5674_0_gram4_run0_eq : (box5674_0_gram3_left.bind (run row5674Orientation.signs 2 0x98a7a397)) = box5674_0_gram4_run0 := by decide +kernel

private theorem box5674_0_gram4_run : box5674_0_gram3_left.bind (run row5674Orientation.signs 2 0x98a7a397) = box5674_0_gram4_run0 :=
  box5674_0_gram4_run0_eq

private def box5674_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram4_run0 0 0 1 9 (58892086408023) false).map Grid.toRows)
private def box5674_0_gram4_left : Option (Grid 12) := box5674_0_gram4_leftRows.map Grid.ofRows
private theorem box5674_0_gram4_left_eq : splitChild? row5674Orientation.signs box5674_0_gram4_run0 0 0 1 9 (58892086408023) false = box5674_0_gram4_left := by decide +kernel

private def box5674_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram4_run0 0 0 1 9 (58892086408023) true).map Grid.toRows)
private def box5674_0_gram4_right : Option (Grid 12) := box5674_0_gram4_rightRows.map Grid.ofRows
private theorem box5674_0_gram4_right_eq : splitChild? row5674Orientation.signs box5674_0_gram4_run0 0 0 1 9 (58892086408023) true = box5674_0_gram4_right := by decide +kernel

private def box5674_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram4_left.bind (run row5674Orientation.signs 8 0x723171928041403172a98194439142919261))).map Grid.toRows)
private def box5674_0_gram5_run0 : Option (Grid 12) := box5674_0_gram5_run0Rows.map Grid.ofRows
private theorem box5674_0_gram5_run0_eq : (box5674_0_gram4_left.bind (run row5674Orientation.signs 8 0x723171928041403172a98194439142919261)) = box5674_0_gram5_run0 := by decide +kernel

private def box5674_0_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram5_run0.bind (run row5674Orientation.signs 1 0x7231))).map Grid.toRows)
private def box5674_0_gram5_run8 : Option (Grid 12) := box5674_0_gram5_run8Rows.map Grid.ofRows
private theorem box5674_0_gram5_run8_eq : (box5674_0_gram5_run0.bind (run row5674Orientation.signs 1 0x7231)) = box5674_0_gram5_run8 := by decide +kernel

private theorem box5674_0_gram5_run : box5674_0_gram4_left.bind (run row5674Orientation.signs 9 0x723171928041403172a98194439142919261) = box5674_0_gram5_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x723171928041403172a98194439142919261 box5674_0_gram5_run0_eq (box5674_0_gram5_run8_eq)

private def box5674_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram5_run8 0 0 3 9 (-167880740373494) false).map Grid.toRows)
private def box5674_0_gram5_left : Option (Grid 12) := box5674_0_gram5_leftRows.map Grid.ofRows
private theorem box5674_0_gram5_left_eq : splitChild? row5674Orientation.signs box5674_0_gram5_run8 0 0 3 9 (-167880740373494) false = box5674_0_gram5_left := by decide +kernel

private def box5674_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram5_run8 0 0 3 9 (-167880740373494) true).map Grid.toRows)
private def box5674_0_gram5_right : Option (Grid 12) := box5674_0_gram5_rightRows.map Grid.ofRows
private theorem box5674_0_gram5_right_eq : splitChild? row5674Orientation.signs box5674_0_gram5_run8 0 0 3 9 (-167880740373494) true = box5674_0_gram5_right := by decide +kernel

private def box5674_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram5_left.bind (run row5674Orientation.signs 8 0xb261b23121303210b184327442738192b432b1324291926174909870b430213043a972a9a2953274a4934273b073b7439043804395a29072a2914031749043a9a194a4924270429040317490827676937293a19390634391))).map Grid.toRows)
private def box5674_0_gram6_run0 : Option (Grid 12) := box5674_0_gram6_run0Rows.map Grid.ofRows
private theorem box5674_0_gram6_run0_eq : (box5674_0_gram5_left.bind (run row5674Orientation.signs 8 0xb261b23121303210b184327442738192b432b1324291926174909870b430213043a972a9a2953274a4934273b073b7439043804395a29072a2914031749043a9a194a4924270429040317490827676937293a19390634391)) = box5674_0_gram6_run0 := by decide +kernel

private def box5674_0_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram6_run0.bind (run row5674Orientation.signs 8 0xb261b23121303210b184327442738192b432b1324291926174909870b430213043a972a9a2953274a4934273b073b7439043804395a29072a2914031749043a9a194a49242704290))).map Grid.toRows)
private def box5674_0_gram6_run8 : Option (Grid 12) := box5674_0_gram6_run8Rows.map Grid.ofRows
private theorem box5674_0_gram6_run8_eq : (box5674_0_gram6_run0.bind (run row5674Orientation.signs 8 0xb261b23121303210b184327442738192b432b1324291926174909870b430213043a972a9a2953274a4934273b073b7439043804395a29072a2914031749043a9a194a49242704290)) = box5674_0_gram6_run8 := by decide +kernel

private def box5674_0_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram6_run8.bind (run row5674Orientation.signs 8 0xb261b23121303210b184327442738192b432b1324291926174909870b430213043a972a9a2953274a4934273b073b7439043804395a29072))).map Grid.toRows)
private def box5674_0_gram6_run16 : Option (Grid 12) := box5674_0_gram6_run16Rows.map Grid.ofRows
private theorem box5674_0_gram6_run16_eq : (box5674_0_gram6_run8.bind (run row5674Orientation.signs 8 0xb261b23121303210b184327442738192b432b1324291926174909870b430213043a972a9a2953274a4934273b073b7439043804395a29072)) = box5674_0_gram6_run16 := by decide +kernel

private def box5674_0_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram6_run16.bind (run row5674Orientation.signs 8 0xb261b23121303210b184327442738192b432b1324291926174909870b430213043a972a9a2953274))).map Grid.toRows)
private def box5674_0_gram6_run24 : Option (Grid 12) := box5674_0_gram6_run24Rows.map Grid.ofRows
private theorem box5674_0_gram6_run24_eq : (box5674_0_gram6_run16.bind (run row5674Orientation.signs 8 0xb261b23121303210b184327442738192b432b1324291926174909870b430213043a972a9a2953274)) = box5674_0_gram6_run24 := by decide +kernel

private def box5674_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram6_run24.bind (run row5674Orientation.signs 8 0xb261b23121303210b184327442738192b432b13242919261))).map Grid.toRows)
private def box5674_0_gram6_run32 : Option (Grid 12) := box5674_0_gram6_run32Rows.map Grid.ofRows
private theorem box5674_0_gram6_run32_eq : (box5674_0_gram6_run24.bind (run row5674Orientation.signs 8 0xb261b23121303210b184327442738192b432b13242919261)) = box5674_0_gram6_run32 := by decide +kernel

private def box5674_0_gram6_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram6_run32.bind (run row5674Orientation.signs 4 0xb261b23121303210))).map Grid.toRows)
private def box5674_0_gram6_run40 : Option (Grid 12) := box5674_0_gram6_run40Rows.map Grid.ofRows
private theorem box5674_0_gram6_run40_eq : (box5674_0_gram6_run32.bind (run row5674Orientation.signs 4 0xb261b23121303210)) = box5674_0_gram6_run40 := by decide +kernel

private theorem box5674_0_gram6_run : box5674_0_gram5_left.bind (run row5674Orientation.signs 44 0xb261b23121303210b184327442738192b432b1324291926174909870b430213043a972a9a2953274a4934273b073b7439043804395a29072a2914031749043a9a194a4924270429040317490827676937293a19390634391) = box5674_0_gram6_run40 :=
  run_from_eq row5674Orientation.signs 8 36 0xb261b23121303210b184327442738192b432b1324291926174909870b430213043a972a9a2953274a4934273b073b7439043804395a29072a2914031749043a9a194a4924270429040317490827676937293a19390634391 box5674_0_gram6_run0_eq (run_from_eq row5674Orientation.signs 8 28 0xb261b23121303210b184327442738192b432b1324291926174909870b430213043a972a9a2953274a4934273b073b7439043804395a29072a2914031749043a9a194a49242704290 box5674_0_gram6_run8_eq (run_from_eq row5674Orientation.signs 8 20 0xb261b23121303210b184327442738192b432b1324291926174909870b430213043a972a9a2953274a4934273b073b7439043804395a29072 box5674_0_gram6_run16_eq (run_from_eq row5674Orientation.signs 8 12 0xb261b23121303210b184327442738192b432b1324291926174909870b430213043a972a9a2953274 box5674_0_gram6_run24_eq (run_from_eq row5674Orientation.signs 8 4 0xb261b23121303210b184327442738192b432b13242919261 box5674_0_gram6_run32_eq (box5674_0_gram6_run40_eq)))))

def box5674_0_gram6 : Tree 12 := .close 44 0xb261b23121303210b184327442738192b432b1324291926174909870b430213043a972a9a2953274a4934273b073b7439043804395a29072a2914031749043a9a194a4924270429040317490827676937293a19390634391
private theorem box5674_0_gram6_checked : box5674_0_gram6.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram6_run (by decide +kernel)

private def box5674_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram5_right.bind (run row5674Orientation.signs 8 0x321021b6b184b432b291b498b18498704270b49880928091987080918041403143a9a4928192427082b6b263869182918241749042909870a397b3969063b9328031))).map Grid.toRows)
private def box5674_0_gram7_run0 : Option (Grid 12) := box5674_0_gram7_run0Rows.map Grid.ofRows
private theorem box5674_0_gram7_run0_eq : (box5674_0_gram5_right.bind (run row5674Orientation.signs 8 0x321021b6b184b432b291b498b18498704270b49880928091987080918041403143a9a4928192427082b6b263869182918241749042909870a397b3969063b9328031)) = box5674_0_gram7_run0 := by decide +kernel

private def box5674_0_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram7_run0.bind (run row5674Orientation.signs 8 0x321021b6b184b432b291b498b18498704270b49880928091987080918041403143a9a4928192427082b6b263869182918241))).map Grid.toRows)
private def box5674_0_gram7_run8 : Option (Grid 12) := box5674_0_gram7_run8Rows.map Grid.ofRows
private theorem box5674_0_gram7_run8_eq : (box5674_0_gram7_run0.bind (run row5674Orientation.signs 8 0x321021b6b184b432b291b498b18498704270b49880928091987080918041403143a9a4928192427082b6b263869182918241)) = box5674_0_gram7_run8 := by decide +kernel

private def box5674_0_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram7_run8.bind (run row5674Orientation.signs 8 0x321021b6b184b432b291b498b18498704270b49880928091987080918041403143a9))).map Grid.toRows)
private def box5674_0_gram7_run16 : Option (Grid 12) := box5674_0_gram7_run16Rows.map Grid.ofRows
private theorem box5674_0_gram7_run16_eq : (box5674_0_gram7_run8.bind (run row5674Orientation.signs 8 0x321021b6b184b432b291b498b18498704270b49880928091987080918041403143a9)) = box5674_0_gram7_run16 := by decide +kernel

private def box5674_0_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram7_run16.bind (run row5674Orientation.signs 8 0x321021b6b184b432b291b498b18498704270))).map Grid.toRows)
private def box5674_0_gram7_run24 : Option (Grid 12) := box5674_0_gram7_run24Rows.map Grid.ofRows
private theorem box5674_0_gram7_run24_eq : (box5674_0_gram7_run16.bind (run row5674Orientation.signs 8 0x321021b6b184b432b291b498b18498704270)) = box5674_0_gram7_run24 := by decide +kernel

private def box5674_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram7_run24.bind (run row5674Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5674_0_gram7_run32 : Option (Grid 12) := box5674_0_gram7_run32Rows.map Grid.ofRows
private theorem box5674_0_gram7_run32_eq : (box5674_0_gram7_run24.bind (run row5674Orientation.signs 1 0x3210)) = box5674_0_gram7_run32 := by decide +kernel

private theorem box5674_0_gram7_run : box5674_0_gram5_right.bind (run row5674Orientation.signs 33 0x321021b6b184b432b291b498b18498704270b49880928091987080918041403143a9a4928192427082b6b263869182918241749042909870a397b3969063b9328031) = box5674_0_gram7_run32 :=
  run_from_eq row5674Orientation.signs 8 25 0x321021b6b184b432b291b498b18498704270b49880928091987080918041403143a9a4928192427082b6b263869182918241749042909870a397b3969063b9328031 box5674_0_gram7_run0_eq (run_from_eq row5674Orientation.signs 8 17 0x321021b6b184b432b291b498b18498704270b49880928091987080918041403143a9a4928192427082b6b263869182918241 box5674_0_gram7_run8_eq (run_from_eq row5674Orientation.signs 8 9 0x321021b6b184b432b291b498b18498704270b49880928091987080918041403143a9 box5674_0_gram7_run16_eq (run_from_eq row5674Orientation.signs 8 1 0x321021b6b184b432b291b498b18498704270 box5674_0_gram7_run24_eq (box5674_0_gram7_run32_eq))))

def box5674_0_gram7 : Tree 12 := .close 33 0x321021b6b184b432b291b498b18498704270b49880928091987080918041403143a9a4928192427082b6b263869182918241749042909870a397b3969063b9328031
private theorem box5674_0_gram7_checked : box5674_0_gram7.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box5674_0_gram7_run (by decide +kernel)

def box5674_0_gram5 : Tree 12 := .split 9 0x723171928041403172a98194439142919261 3 9 (-167880740373494) box5674_0_gram6 box5674_0_gram7
private theorem box5674_0_gram5_checked : box5674_0_gram5.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box5674_0_gram5_run box5674_0_gram5_left_eq box5674_0_gram5_right_eq box5674_0_gram6_checked box5674_0_gram7_checked

private theorem box5674_0_gram8_run : box5674_0_gram4_right.bind (run row5674Orientation.signs 0 0x0) = box5674_0_gram4_right :=
  run_from_zero row5674Orientation.signs 0 box5674_0_gram4_right

private def box5674_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram4_right 0 0 3 9 (-160120705097159) false).map Grid.toRows)
private def box5674_0_gram8_left : Option (Grid 12) := box5674_0_gram8_leftRows.map Grid.ofRows
private theorem box5674_0_gram8_left_eq : splitChild? row5674Orientation.signs box5674_0_gram4_right 0 0 3 9 (-160120705097159) false = box5674_0_gram8_left := by decide +kernel

private def box5674_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram4_right 0 0 3 9 (-160120705097159) true).map Grid.toRows)
private def box5674_0_gram8_right : Option (Grid 12) := box5674_0_gram8_rightRows.map Grid.ofRows
private theorem box5674_0_gram8_right_eq : splitChild? row5674Orientation.signs box5674_0_gram4_right 0 0 3 9 (-160120705097159) true = box5674_0_gram8_right := by decide +kernel

private def box5674_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram8_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_0_gram9_run0 : Option (Grid 12) := box5674_0_gram9_run0Rows.map Grid.ofRows
private theorem box5674_0_gram9_run0_eq : (box5674_0_gram8_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_0_gram9_run0 := by decide +kernel

private theorem box5674_0_gram9_run : box5674_0_gram8_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_0_gram9_run0 :=
  box5674_0_gram9_run0_eq

def box5674_0_gram9 : Tree 12 := .close 1 0x9031
private theorem box5674_0_gram9_checked : box5674_0_gram9.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram9_run (by decide +kernel)

private def box5674_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram8_right.bind (run row5674Orientation.signs 8 0x312021b6b18481929870b470b793b062b93280417490b2a3ba93a293b9324091a397b39682767693b29372939063b932))).map Grid.toRows)
private def box5674_0_gram10_run0 : Option (Grid 12) := box5674_0_gram10_run0Rows.map Grid.ofRows
private theorem box5674_0_gram10_run0_eq : (box5674_0_gram8_right.bind (run row5674Orientation.signs 8 0x312021b6b18481929870b470b793b062b93280417490b2a3ba93a293b9324091a397b39682767693b29372939063b932)) = box5674_0_gram10_run0 := by decide +kernel

private def box5674_0_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram10_run0.bind (run row5674Orientation.signs 8 0x312021b6b18481929870b470b793b062b93280417490b2a3ba93a293b9324091))).map Grid.toRows)
private def box5674_0_gram10_run8 : Option (Grid 12) := box5674_0_gram10_run8Rows.map Grid.ofRows
private theorem box5674_0_gram10_run8_eq : (box5674_0_gram10_run0.bind (run row5674Orientation.signs 8 0x312021b6b18481929870b470b793b062b93280417490b2a3ba93a293b9324091)) = box5674_0_gram10_run8 := by decide +kernel

private def box5674_0_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram10_run8.bind (run row5674Orientation.signs 8 0x312021b6b18481929870b470b793b062))).map Grid.toRows)
private def box5674_0_gram10_run16 : Option (Grid 12) := box5674_0_gram10_run16Rows.map Grid.ofRows
private theorem box5674_0_gram10_run16_eq : (box5674_0_gram10_run8.bind (run row5674Orientation.signs 8 0x312021b6b18481929870b470b793b062)) = box5674_0_gram10_run16 := by decide +kernel

private theorem box5674_0_gram10_run : box5674_0_gram8_right.bind (run row5674Orientation.signs 24 0x312021b6b18481929870b470b793b062b93280417490b2a3ba93a293b9324091a397b39682767693b29372939063b932) = box5674_0_gram10_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0x312021b6b18481929870b470b793b062b93280417490b2a3ba93a293b9324091a397b39682767693b29372939063b932 box5674_0_gram10_run0_eq (run_from_eq row5674Orientation.signs 8 8 0x312021b6b18481929870b470b793b062b93280417490b2a3ba93a293b9324091 box5674_0_gram10_run8_eq (box5674_0_gram10_run16_eq))

def box5674_0_gram10 : Tree 12 := .close 24 0x312021b6b18481929870b470b793b062b93280417490b2a3ba93a293b9324091a397b39682767693b29372939063b932
private theorem box5674_0_gram10_checked : box5674_0_gram10.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box5674_0_gram10_run (by decide +kernel)

def box5674_0_gram8 : Tree 12 := .split 0 0x0 3 9 (-160120705097159) box5674_0_gram9 box5674_0_gram10
private theorem box5674_0_gram8_checked : box5674_0_gram8.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram8_run box5674_0_gram8_left_eq box5674_0_gram8_right_eq box5674_0_gram9_checked box5674_0_gram10_checked

def box5674_0_gram4 : Tree 12 := .split 2 0x98a7a397 1 9 (58892086408023) box5674_0_gram5 box5674_0_gram8
private theorem box5674_0_gram4_checked : box5674_0_gram4.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box5674_0_gram4_run box5674_0_gram4_left_eq box5674_0_gram4_right_eq box5674_0_gram5_checked box5674_0_gram8_checked

private theorem box5674_0_gram11_run : box5674_0_gram3_right.bind (run row5674Orientation.signs 0 0x0) = box5674_0_gram3_right :=
  run_from_zero row5674Orientation.signs 0 box5674_0_gram3_right

private def box5674_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram3_right 0 0 1 9 (58892086408023) false).map Grid.toRows)
private def box5674_0_gram11_left : Option (Grid 12) := box5674_0_gram11_leftRows.map Grid.ofRows
private theorem box5674_0_gram11_left_eq : splitChild? row5674Orientation.signs box5674_0_gram3_right 0 0 1 9 (58892086408023) false = box5674_0_gram11_left := by decide +kernel

private def box5674_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram3_right 0 0 1 9 (58892086408023) true).map Grid.toRows)
private def box5674_0_gram11_right : Option (Grid 12) := box5674_0_gram11_rightRows.map Grid.ofRows
private theorem box5674_0_gram11_right_eq : splitChild? row5674Orientation.signs box5674_0_gram3_right 0 0 1 9 (58892086408023) true = box5674_0_gram11_right := by decide +kernel

private def box5674_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram11_left.bind (run row5674Orientation.signs 3 0x719272a99261))).map Grid.toRows)
private def box5674_0_gram12_run0 : Option (Grid 12) := box5674_0_gram12_run0Rows.map Grid.ofRows
private theorem box5674_0_gram12_run0_eq : (box5674_0_gram11_left.bind (run row5674Orientation.signs 3 0x719272a99261)) = box5674_0_gram12_run0 := by decide +kernel

private theorem box5674_0_gram12_run : box5674_0_gram11_left.bind (run row5674Orientation.signs 3 0x719272a99261) = box5674_0_gram12_run0 :=
  box5674_0_gram12_run0_eq

private def box5674_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram12_run0 0 0 3 9 (-167880740373494) false).map Grid.toRows)
private def box5674_0_gram12_left : Option (Grid 12) := box5674_0_gram12_leftRows.map Grid.ofRows
private theorem box5674_0_gram12_left_eq : splitChild? row5674Orientation.signs box5674_0_gram12_run0 0 0 3 9 (-167880740373494) false = box5674_0_gram12_left := by decide +kernel

private def box5674_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram12_run0 0 0 3 9 (-167880740373494) true).map Grid.toRows)
private def box5674_0_gram12_right : Option (Grid 12) := box5674_0_gram12_rightRows.map Grid.ofRows
private theorem box5674_0_gram12_right_eq : splitChild? row5674Orientation.signs box5674_0_gram12_run0 0 0 3 9 (-167880740373494) true = box5674_0_gram12_right := by decide +kernel

private def box5674_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram12_left.bind (run row5674Orientation.signs 8 0x72a5a295a29175907290219095a250a29072a291a0919261a190219072a9a176a295a06395a29072a691a29172a9a176a295a17395a27192a092926172a9a2979173716392617290a697a397769391739063))).map Grid.toRows)
private def box5674_0_gram13_run0 : Option (Grid 12) := box5674_0_gram13_run0Rows.map Grid.ofRows
private theorem box5674_0_gram13_run0_eq : (box5674_0_gram12_left.bind (run row5674Orientation.signs 8 0x72a5a295a29175907290219095a250a29072a291a0919261a190219072a9a176a295a06395a29072a691a29172a9a176a295a17395a27192a092926172a9a2979173716392617290a697a397769391739063)) = box5674_0_gram13_run0 := by decide +kernel

private def box5674_0_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram13_run0.bind (run row5674Orientation.signs 8 0x72a5a295a29175907290219095a250a29072a291a0919261a190219072a9a176a295a06395a29072a691a29172a9a176a295a17395a27192a092926172a9a2979173))).map Grid.toRows)
private def box5674_0_gram13_run8 : Option (Grid 12) := box5674_0_gram13_run8Rows.map Grid.ofRows
private theorem box5674_0_gram13_run8_eq : (box5674_0_gram13_run0.bind (run row5674Orientation.signs 8 0x72a5a295a29175907290219095a250a29072a291a0919261a190219072a9a176a295a06395a29072a691a29172a9a176a295a17395a27192a092926172a9a2979173)) = box5674_0_gram13_run8 := by decide +kernel

private def box5674_0_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram13_run8.bind (run row5674Orientation.signs 8 0x72a5a295a29175907290219095a250a29072a291a0919261a190219072a9a176a295a06395a29072a691a29172a9a176a295))).map Grid.toRows)
private def box5674_0_gram13_run16 : Option (Grid 12) := box5674_0_gram13_run16Rows.map Grid.ofRows
private theorem box5674_0_gram13_run16_eq : (box5674_0_gram13_run8.bind (run row5674Orientation.signs 8 0x72a5a295a29175907290219095a250a29072a291a0919261a190219072a9a176a295a06395a29072a691a29172a9a176a295)) = box5674_0_gram13_run16 := by decide +kernel

private def box5674_0_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram13_run16.bind (run row5674Orientation.signs 8 0x72a5a295a29175907290219095a250a29072a291a0919261a190219072a9a176a295))).map Grid.toRows)
private def box5674_0_gram13_run24 : Option (Grid 12) := box5674_0_gram13_run24Rows.map Grid.ofRows
private theorem box5674_0_gram13_run24_eq : (box5674_0_gram13_run16.bind (run row5674Orientation.signs 8 0x72a5a295a29175907290219095a250a29072a291a0919261a190219072a9a176a295)) = box5674_0_gram13_run24 := by decide +kernel

private def box5674_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram13_run24.bind (run row5674Orientation.signs 8 0x72a5a295a29175907290219095a250a29072))).map Grid.toRows)
private def box5674_0_gram13_run32 : Option (Grid 12) := box5674_0_gram13_run32Rows.map Grid.ofRows
private theorem box5674_0_gram13_run32_eq : (box5674_0_gram13_run24.bind (run row5674Orientation.signs 8 0x72a5a295a29175907290219095a250a29072)) = box5674_0_gram13_run32 := by decide +kernel

private def box5674_0_gram13_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram13_run32.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_0_gram13_run40 : Option (Grid 12) := box5674_0_gram13_run40Rows.map Grid.ofRows
private theorem box5674_0_gram13_run40_eq : (box5674_0_gram13_run32.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_0_gram13_run40 := by decide +kernel

private theorem box5674_0_gram13_run : box5674_0_gram12_left.bind (run row5674Orientation.signs 41 0x72a5a295a29175907290219095a250a29072a291a0919261a190219072a9a176a295a06395a29072a691a29172a9a176a295a17395a27192a092926172a9a2979173716392617290a697a397769391739063) = box5674_0_gram13_run40 :=
  run_from_eq row5674Orientation.signs 8 33 0x72a5a295a29175907290219095a250a29072a291a0919261a190219072a9a176a295a06395a29072a691a29172a9a176a295a17395a27192a092926172a9a2979173716392617290a697a397769391739063 box5674_0_gram13_run0_eq (run_from_eq row5674Orientation.signs 8 25 0x72a5a295a29175907290219095a250a29072a291a0919261a190219072a9a176a295a06395a29072a691a29172a9a176a295a17395a27192a092926172a9a2979173 box5674_0_gram13_run8_eq (run_from_eq row5674Orientation.signs 8 17 0x72a5a295a29175907290219095a250a29072a291a0919261a190219072a9a176a295a06395a29072a691a29172a9a176a295 box5674_0_gram13_run16_eq (run_from_eq row5674Orientation.signs 8 9 0x72a5a295a29175907290219095a250a29072a291a0919261a190219072a9a176a295 box5674_0_gram13_run24_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a295a29175907290219095a250a29072 box5674_0_gram13_run32_eq (box5674_0_gram13_run40_eq)))))

def box5674_0_gram13 : Tree 12 := .close 41 0x72a5a295a29175907290219095a250a29072a291a0919261a190219072a9a176a295a06395a29072a691a29172a9a176a295a17395a27192a092926172a9a2979173716392617290a697a397769391739063
private theorem box5674_0_gram13_checked : box5674_0_gram13.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram13_run (by decide +kernel)

private def box5674_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram12_right.bind (run row5674Orientation.signs 8 0x72a9a295b26395a2a297b396a29595a2b93272a9a295a06395a2a697a397a297769372939063))).map Grid.toRows)
private def box5674_0_gram14_run0 : Option (Grid 12) := box5674_0_gram14_run0Rows.map Grid.ofRows
private theorem box5674_0_gram14_run0_eq : (box5674_0_gram12_right.bind (run row5674Orientation.signs 8 0x72a9a295b26395a2a297b396a29595a2b93272a9a295a06395a2a697a397a297769372939063)) = box5674_0_gram14_run0 := by decide +kernel

private def box5674_0_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram14_run0.bind (run row5674Orientation.signs 8 0x72a9a295b26395a2a297b396a29595a2b93272a9a295))).map Grid.toRows)
private def box5674_0_gram14_run8 : Option (Grid 12) := box5674_0_gram14_run8Rows.map Grid.ofRows
private theorem box5674_0_gram14_run8_eq : (box5674_0_gram14_run0.bind (run row5674Orientation.signs 8 0x72a9a295b26395a2a297b396a29595a2b93272a9a295)) = box5674_0_gram14_run8 := by decide +kernel

private def box5674_0_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram14_run8.bind (run row5674Orientation.signs 3 0x72a9a295b263))).map Grid.toRows)
private def box5674_0_gram14_run16 : Option (Grid 12) := box5674_0_gram14_run16Rows.map Grid.ofRows
private theorem box5674_0_gram14_run16_eq : (box5674_0_gram14_run8.bind (run row5674Orientation.signs 3 0x72a9a295b263)) = box5674_0_gram14_run16 := by decide +kernel

private theorem box5674_0_gram14_run : box5674_0_gram12_right.bind (run row5674Orientation.signs 19 0x72a9a295b26395a2a297b396a29595a2b93272a9a295a06395a2a697a397a297769372939063) = box5674_0_gram14_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x72a9a295b26395a2a297b396a29595a2b93272a9a295a06395a2a697a397a297769372939063 box5674_0_gram14_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x72a9a295b26395a2a297b396a29595a2b93272a9a295 box5674_0_gram14_run8_eq (box5674_0_gram14_run16_eq))

private def box5674_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram14_run16 0 0 7 9 (-132702028681120) false).map Grid.toRows)
private def box5674_0_gram14_left : Option (Grid 12) := box5674_0_gram14_leftRows.map Grid.ofRows
private theorem box5674_0_gram14_left_eq : splitChild? row5674Orientation.signs box5674_0_gram14_run16 0 0 7 9 (-132702028681120) false = box5674_0_gram14_left := by decide +kernel

private def box5674_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram14_run16 0 0 7 9 (-132702028681120) true).map Grid.toRows)
private def box5674_0_gram14_right : Option (Grid 12) := box5674_0_gram14_rightRows.map Grid.ofRows
private theorem box5674_0_gram14_right_eq : splitChild? row5674Orientation.signs box5674_0_gram14_run16 0 0 7 9 (-132702028681120) true = box5674_0_gram14_right := by decide +kernel

private def box5674_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram14_left.bind (run row5674Orientation.signs 8 0x72a992a5a29595a29521213051a9a2973297a132a12072a9a397a09751b3b162))).map Grid.toRows)
private def box5674_0_gram15_run0 : Option (Grid 12) := box5674_0_gram15_run0Rows.map Grid.ofRows
private theorem box5674_0_gram15_run0_eq : (box5674_0_gram14_left.bind (run row5674Orientation.signs 8 0x72a992a5a29595a29521213051a9a2973297a132a12072a9a397a09751b3b162)) = box5674_0_gram15_run0 := by decide +kernel

private def box5674_0_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram15_run0.bind (run row5674Orientation.signs 8 0x72a992a5a29595a29521213051a9a297))).map Grid.toRows)
private def box5674_0_gram15_run8 : Option (Grid 12) := box5674_0_gram15_run8Rows.map Grid.ofRows
private theorem box5674_0_gram15_run8_eq : (box5674_0_gram15_run0.bind (run row5674Orientation.signs 8 0x72a992a5a29595a29521213051a9a297)) = box5674_0_gram15_run8 := by decide +kernel

private theorem box5674_0_gram15_run : box5674_0_gram14_left.bind (run row5674Orientation.signs 16 0x72a992a5a29595a29521213051a9a2973297a132a12072a9a397a09751b3b162) = box5674_0_gram15_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x72a992a5a29595a29521213051a9a2973297a132a12072a9a397a09751b3b162 box5674_0_gram15_run0_eq (box5674_0_gram15_run8_eq)

def box5674_0_gram15 : Tree 12 := .close 16 0x72a992a5a29595a29521213051a9a2973297a132a12072a9a397a09751b3b162
private theorem box5674_0_gram15_checked : box5674_0_gram15.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram15_run (by decide +kernel)

private def box5674_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram14_right.bind (run row5674Orientation.signs 8 0x3120329772a5a2957593729395a292612130532053a7a2973297509772a5a29595a27590a297a29595a272a9a397a297a295729395a2))).map Grid.toRows)
private def box5674_0_gram16_run0 : Option (Grid 12) := box5674_0_gram16_run0Rows.map Grid.ofRows
private theorem box5674_0_gram16_run0_eq : (box5674_0_gram14_right.bind (run row5674Orientation.signs 8 0x3120329772a5a2957593729395a292612130532053a7a2973297509772a5a29595a27590a297a29595a272a9a397a297a295729395a2)) = box5674_0_gram16_run0 := by decide +kernel

private def box5674_0_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram16_run0.bind (run row5674Orientation.signs 8 0x3120329772a5a2957593729395a292612130532053a7a2973297509772a5a29595a27590a297))).map Grid.toRows)
private def box5674_0_gram16_run8 : Option (Grid 12) := box5674_0_gram16_run8Rows.map Grid.ofRows
private theorem box5674_0_gram16_run8_eq : (box5674_0_gram16_run0.bind (run row5674Orientation.signs 8 0x3120329772a5a2957593729395a292612130532053a7a2973297509772a5a29595a27590a297)) = box5674_0_gram16_run8 := by decide +kernel

private def box5674_0_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram16_run8.bind (run row5674Orientation.signs 8 0x3120329772a5a2957593729395a292612130532053a7))).map Grid.toRows)
private def box5674_0_gram16_run16 : Option (Grid 12) := box5674_0_gram16_run16Rows.map Grid.ofRows
private theorem box5674_0_gram16_run16_eq : (box5674_0_gram16_run8.bind (run row5674Orientation.signs 8 0x3120329772a5a2957593729395a292612130532053a7)) = box5674_0_gram16_run16 := by decide +kernel

private def box5674_0_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram16_run16.bind (run row5674Orientation.signs 3 0x3120329772a5))).map Grid.toRows)
private def box5674_0_gram16_run24 : Option (Grid 12) := box5674_0_gram16_run24Rows.map Grid.ofRows
private theorem box5674_0_gram16_run24_eq : (box5674_0_gram16_run16.bind (run row5674Orientation.signs 3 0x3120329772a5)) = box5674_0_gram16_run24 := by decide +kernel

private theorem box5674_0_gram16_run : box5674_0_gram14_right.bind (run row5674Orientation.signs 27 0x3120329772a5a2957593729395a292612130532053a7a2973297509772a5a29595a27590a297a29595a272a9a397a297a295729395a2) = box5674_0_gram16_run24 :=
  run_from_eq row5674Orientation.signs 8 19 0x3120329772a5a2957593729395a292612130532053a7a2973297509772a5a29595a27590a297a29595a272a9a397a297a295729395a2 box5674_0_gram16_run0_eq (run_from_eq row5674Orientation.signs 8 11 0x3120329772a5a2957593729395a292612130532053a7a2973297509772a5a29595a27590a297 box5674_0_gram16_run8_eq (run_from_eq row5674Orientation.signs 8 3 0x3120329772a5a2957593729395a292612130532053a7 box5674_0_gram16_run16_eq (box5674_0_gram16_run24_eq)))

def box5674_0_gram16 : Tree 12 := .close 27 0x3120329772a5a2957593729395a292612130532053a7a2973297509772a5a29595a27590a297a29595a272a9a397a297a295729395a2
private theorem box5674_0_gram16_checked : box5674_0_gram16.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box5674_0_gram16_run (by decide +kernel)

def box5674_0_gram14 : Tree 12 := .split 19 0x72a9a295b26395a2a297b396a29595a2b93272a9a295a06395a2a697a397a297769372939063 7 9 (-132702028681120) box5674_0_gram15 box5674_0_gram16
private theorem box5674_0_gram14_checked : box5674_0_gram14.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram14_run box5674_0_gram14_left_eq box5674_0_gram14_right_eq box5674_0_gram15_checked box5674_0_gram16_checked

def box5674_0_gram12 : Tree 12 := .split 3 0x719272a99261 3 9 (-167880740373494) box5674_0_gram13 box5674_0_gram14
private theorem box5674_0_gram12_checked : box5674_0_gram12.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box5674_0_gram12_run box5674_0_gram12_left_eq box5674_0_gram12_right_eq box5674_0_gram13_checked box5674_0_gram14_checked

private def box5674_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram11_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_0_gram17_run0 : Option (Grid 12) := box5674_0_gram17_run0Rows.map Grid.ofRows
private theorem box5674_0_gram17_run0_eq : (box5674_0_gram11_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_0_gram17_run0 := by decide +kernel

private theorem box5674_0_gram17_run : box5674_0_gram11_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_0_gram17_run0 :=
  box5674_0_gram17_run0_eq

private def box5674_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram17_run0 0 0 3 9 (-160120705097159) false).map Grid.toRows)
private def box5674_0_gram17_left : Option (Grid 12) := box5674_0_gram17_leftRows.map Grid.ofRows
private theorem box5674_0_gram17_left_eq : splitChild? row5674Orientation.signs box5674_0_gram17_run0 0 0 3 9 (-160120705097159) false = box5674_0_gram17_left := by decide +kernel

private def box5674_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram17_run0 0 0 3 9 (-160120705097159) true).map Grid.toRows)
private def box5674_0_gram17_right : Option (Grid 12) := box5674_0_gram17_rightRows.map Grid.ofRows
private theorem box5674_0_gram17_right_eq : splitChild? row5674Orientation.signs box5674_0_gram17_run0 0 0 3 9 (-160120705097159) true = box5674_0_gram17_right := by decide +kernel

private def box5674_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram17_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_0_gram18_run0 : Option (Grid 12) := box5674_0_gram18_run0Rows.map Grid.ofRows
private theorem box5674_0_gram18_run0_eq : (box5674_0_gram17_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_0_gram18_run0 := by decide +kernel

private theorem box5674_0_gram18_run : box5674_0_gram17_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_0_gram18_run0 :=
  box5674_0_gram18_run0_eq

def box5674_0_gram18 : Tree 12 := .close 1 0x9031
private theorem box5674_0_gram18_checked : box5674_0_gram18.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram18_run (by decide +kernel)

private def box5674_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram17_right.bind (run row5674Orientation.signs 8 0xb9328241b26380414290b396b9324091b2939063))).map Grid.toRows)
private def box5674_0_gram19_run0 : Option (Grid 12) := box5674_0_gram19_run0Rows.map Grid.ofRows
private theorem box5674_0_gram19_run0_eq : (box5674_0_gram17_right.bind (run row5674Orientation.signs 8 0xb9328241b26380414290b396b9324091b2939063)) = box5674_0_gram19_run0 := by decide +kernel

private def box5674_0_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram19_run0.bind (run row5674Orientation.signs 2 0xb9328241))).map Grid.toRows)
private def box5674_0_gram19_run8 : Option (Grid 12) := box5674_0_gram19_run8Rows.map Grid.ofRows
private theorem box5674_0_gram19_run8_eq : (box5674_0_gram19_run0.bind (run row5674Orientation.signs 2 0xb9328241)) = box5674_0_gram19_run8 := by decide +kernel

private theorem box5674_0_gram19_run : box5674_0_gram17_right.bind (run row5674Orientation.signs 10 0xb9328241b26380414290b396b9324091b2939063) = box5674_0_gram19_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0xb9328241b26380414290b396b9324091b2939063 box5674_0_gram19_run0_eq (box5674_0_gram19_run8_eq)

private def box5674_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram19_run8 0 0 7 9 (-132702028681120) false).map Grid.toRows)
private def box5674_0_gram19_left : Option (Grid 12) := box5674_0_gram19_leftRows.map Grid.ofRows
private theorem box5674_0_gram19_left_eq : splitChild? row5674Orientation.signs box5674_0_gram19_run8 0 0 7 9 (-132702028681120) false = box5674_0_gram19_left := by decide +kernel

private def box5674_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram19_run8 0 0 7 9 (-132702028681120) true).map Grid.toRows)
private def box5674_0_gram19_right : Option (Grid 12) := box5674_0_gram19_rightRows.map Grid.ofRows
private theorem box5674_0_gram19_right_eq : splitChild? row5674Orientation.signs box5674_0_gram19_run8 0 0 7 9 (-132702028681120) true = box5674_0_gram19_right := by decide +kernel

private def box5674_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram19_left.bind (run row5674Orientation.signs 8 0xb25353b2b3a2b261213032ba53a9b396b2a5a295b184a2b3b2a395a28192b162ba52b9328291b430b396a295a2b3b2a395a2b062ba52b932a29595b3a2b3b2a3ba93a293824153a7a39781929870))).map Grid.toRows)
private def box5674_0_gram20_run0 : Option (Grid 12) := box5674_0_gram20_run0Rows.map Grid.ofRows
private theorem box5674_0_gram20_run0_eq : (box5674_0_gram19_left.bind (run row5674Orientation.signs 8 0xb25353b2b3a2b261213032ba53a9b396b2a5a295b184a2b3b2a395a28192b162ba52b9328291b430b396a295a2b3b2a395a2b062ba52b932a29595b3a2b3b2a3ba93a293824153a7a39781929870)) = box5674_0_gram20_run0 := by decide +kernel

private def box5674_0_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram20_run0.bind (run row5674Orientation.signs 8 0xb25353b2b3a2b261213032ba53a9b396b2a5a295b184a2b3b2a395a28192b162ba52b9328291b430b396a295a2b3b2a395a2b062ba52b932a29595b3a2b3))).map Grid.toRows)
private def box5674_0_gram20_run8 : Option (Grid 12) := box5674_0_gram20_run8Rows.map Grid.ofRows
private theorem box5674_0_gram20_run8_eq : (box5674_0_gram20_run0.bind (run row5674Orientation.signs 8 0xb25353b2b3a2b261213032ba53a9b396b2a5a295b184a2b3b2a395a28192b162ba52b9328291b430b396a295a2b3b2a395a2b062ba52b932a29595b3a2b3)) = box5674_0_gram20_run8 := by decide +kernel

private def box5674_0_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram20_run8.bind (run row5674Orientation.signs 8 0xb25353b2b3a2b261213032ba53a9b396b2a5a295b184a2b3b2a395a28192b162ba52b9328291b430b396a295a2b3))).map Grid.toRows)
private def box5674_0_gram20_run16 : Option (Grid 12) := box5674_0_gram20_run16Rows.map Grid.ofRows
private theorem box5674_0_gram20_run16_eq : (box5674_0_gram20_run8.bind (run row5674Orientation.signs 8 0xb25353b2b3a2b261213032ba53a9b396b2a5a295b184a2b3b2a395a28192b162ba52b9328291b430b396a295a2b3)) = box5674_0_gram20_run16 := by decide +kernel

private def box5674_0_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram20_run16.bind (run row5674Orientation.signs 8 0xb25353b2b3a2b261213032ba53a9b396b2a5a295b184a2b3b2a395a28192))).map Grid.toRows)
private def box5674_0_gram20_run24 : Option (Grid 12) := box5674_0_gram20_run24Rows.map Grid.ofRows
private theorem box5674_0_gram20_run24_eq : (box5674_0_gram20_run16.bind (run row5674Orientation.signs 8 0xb25353b2b3a2b261213032ba53a9b396b2a5a295b184a2b3b2a395a28192)) = box5674_0_gram20_run24 := by decide +kernel

private def box5674_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram20_run24.bind (run row5674Orientation.signs 7 0xb25353b2b3a2b261213032ba53a9))).map Grid.toRows)
private def box5674_0_gram20_run32 : Option (Grid 12) := box5674_0_gram20_run32Rows.map Grid.ofRows
private theorem box5674_0_gram20_run32_eq : (box5674_0_gram20_run24.bind (run row5674Orientation.signs 7 0xb25353b2b3a2b261213032ba53a9)) = box5674_0_gram20_run32 := by decide +kernel

private theorem box5674_0_gram20_run : box5674_0_gram19_left.bind (run row5674Orientation.signs 39 0xb25353b2b3a2b261213032ba53a9b396b2a5a295b184a2b3b2a395a28192b162ba52b9328291b430b396a295a2b3b2a395a2b062ba52b932a29595b3a2b3b2a3ba93a293824153a7a39781929870) = box5674_0_gram20_run32 :=
  run_from_eq row5674Orientation.signs 8 31 0xb25353b2b3a2b261213032ba53a9b396b2a5a295b184a2b3b2a395a28192b162ba52b9328291b430b396a295a2b3b2a395a2b062ba52b932a29595b3a2b3b2a3ba93a293824153a7a39781929870 box5674_0_gram20_run0_eq (run_from_eq row5674Orientation.signs 8 23 0xb25353b2b3a2b261213032ba53a9b396b2a5a295b184a2b3b2a395a28192b162ba52b9328291b430b396a295a2b3b2a395a2b062ba52b932a29595b3a2b3 box5674_0_gram20_run8_eq (run_from_eq row5674Orientation.signs 8 15 0xb25353b2b3a2b261213032ba53a9b396b2a5a295b184a2b3b2a395a28192b162ba52b9328291b430b396a295a2b3 box5674_0_gram20_run16_eq (run_from_eq row5674Orientation.signs 8 7 0xb25353b2b3a2b261213032ba53a9b396b2a5a295b184a2b3b2a395a28192 box5674_0_gram20_run24_eq (box5674_0_gram20_run32_eq))))

def box5674_0_gram20 : Tree 12 := .close 39 0xb25353b2b3a2b261213032ba53a9b396b2a5a295b184a2b3b2a395a28192b162ba52b9328291b430b396a295a2b3b2a395a2b062ba52b932a29595b3a2b3b2a3ba93a293824153a7a39781929870
private theorem box5674_0_gram20_checked : box5674_0_gram20.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram20_run (by decide +kernel)

private def box5674_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram19_right.bind (run row5674Orientation.signs 8 0xb062b2a3ba93a297b396a29595a2b93272a9a297a295b2a3ba9395a2987072a9b396a29595a2b932439140919031a295a2b3b2a3ba93a19391737163a06395a2a397a297827676937293))).map Grid.toRows)
private def box5674_0_gram21_run0 : Option (Grid 12) := box5674_0_gram21_run0Rows.map Grid.ofRows
private theorem box5674_0_gram21_run0_eq : (box5674_0_gram19_right.bind (run row5674Orientation.signs 8 0xb062b2a3ba93a297b396a29595a2b93272a9a297a295b2a3ba9395a2987072a9b396a29595a2b932439140919031a295a2b3b2a3ba93a19391737163a06395a2a397a297827676937293)) = box5674_0_gram21_run0 := by decide +kernel

private def box5674_0_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram21_run0.bind (run row5674Orientation.signs 8 0xb062b2a3ba93a297b396a29595a2b93272a9a297a295b2a3ba9395a2987072a9b396a29595a2b932439140919031a295a2b3b2a3ba93a1939173))).map Grid.toRows)
private def box5674_0_gram21_run8 : Option (Grid 12) := box5674_0_gram21_run8Rows.map Grid.ofRows
private theorem box5674_0_gram21_run8_eq : (box5674_0_gram21_run0.bind (run row5674Orientation.signs 8 0xb062b2a3ba93a297b396a29595a2b93272a9a297a295b2a3ba9395a2987072a9b396a29595a2b932439140919031a295a2b3b2a3ba93a1939173)) = box5674_0_gram21_run8 := by decide +kernel

private def box5674_0_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram21_run8.bind (run row5674Orientation.signs 8 0xb062b2a3ba93a297b396a29595a2b93272a9a297a295b2a3ba9395a2987072a9b396a29595a2b9324391))).map Grid.toRows)
private def box5674_0_gram21_run16 : Option (Grid 12) := box5674_0_gram21_run16Rows.map Grid.ofRows
private theorem box5674_0_gram21_run16_eq : (box5674_0_gram21_run8.bind (run row5674Orientation.signs 8 0xb062b2a3ba93a297b396a29595a2b93272a9a297a295b2a3ba9395a2987072a9b396a29595a2b9324391)) = box5674_0_gram21_run16 := by decide +kernel

private def box5674_0_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram21_run16.bind (run row5674Orientation.signs 8 0xb062b2a3ba93a297b396a29595a2b93272a9a297a295b2a3ba93))).map Grid.toRows)
private def box5674_0_gram21_run24 : Option (Grid 12) := box5674_0_gram21_run24Rows.map Grid.ofRows
private theorem box5674_0_gram21_run24_eq : (box5674_0_gram21_run16.bind (run row5674Orientation.signs 8 0xb062b2a3ba93a297b396a29595a2b93272a9a297a295b2a3ba93)) = box5674_0_gram21_run24 := by decide +kernel

private def box5674_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram21_run24.bind (run row5674Orientation.signs 5 0xb062b2a3ba93a297b396))).map Grid.toRows)
private def box5674_0_gram21_run32 : Option (Grid 12) := box5674_0_gram21_run32Rows.map Grid.ofRows
private theorem box5674_0_gram21_run32_eq : (box5674_0_gram21_run24.bind (run row5674Orientation.signs 5 0xb062b2a3ba93a297b396)) = box5674_0_gram21_run32 := by decide +kernel

private theorem box5674_0_gram21_run : box5674_0_gram19_right.bind (run row5674Orientation.signs 37 0xb062b2a3ba93a297b396a29595a2b93272a9a297a295b2a3ba9395a2987072a9b396a29595a2b932439140919031a295a2b3b2a3ba93a19391737163a06395a2a397a297827676937293) = box5674_0_gram21_run32 :=
  run_from_eq row5674Orientation.signs 8 29 0xb062b2a3ba93a297b396a29595a2b93272a9a297a295b2a3ba9395a2987072a9b396a29595a2b932439140919031a295a2b3b2a3ba93a19391737163a06395a2a397a297827676937293 box5674_0_gram21_run0_eq (run_from_eq row5674Orientation.signs 8 21 0xb062b2a3ba93a297b396a29595a2b93272a9a297a295b2a3ba9395a2987072a9b396a29595a2b932439140919031a295a2b3b2a3ba93a1939173 box5674_0_gram21_run8_eq (run_from_eq row5674Orientation.signs 8 13 0xb062b2a3ba93a297b396a29595a2b93272a9a297a295b2a3ba9395a2987072a9b396a29595a2b9324391 box5674_0_gram21_run16_eq (run_from_eq row5674Orientation.signs 8 5 0xb062b2a3ba93a297b396a29595a2b93272a9a297a295b2a3ba93 box5674_0_gram21_run24_eq (box5674_0_gram21_run32_eq))))

private def box5674_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram21_run32 0 0 1 9 (75166639176308) false).map Grid.toRows)
private def box5674_0_gram21_left : Option (Grid 12) := box5674_0_gram21_leftRows.map Grid.ofRows
private theorem box5674_0_gram21_left_eq : splitChild? row5674Orientation.signs box5674_0_gram21_run32 0 0 1 9 (75166639176308) false = box5674_0_gram21_left := by decide +kernel

private def box5674_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram21_run32 0 0 1 9 (75166639176308) true).map Grid.toRows)
private def box5674_0_gram21_right : Option (Grid 12) := box5674_0_gram21_rightRows.map Grid.ofRows
private theorem box5674_0_gram21_right_eq : splitChild? row5674Orientation.signs box5674_0_gram21_run32 0 0 1 9 (75166639176308) true = box5674_0_gram21_right := by decide +kernel

private def box5674_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram21_left.bind (run row5674Orientation.signs 8 0x3210329721b672a5b1848192b432b291a291829175909870b184a1b3804395a28192b162b432439142919031b430))).map Grid.toRows)
private def box5674_0_gram22_run0 : Option (Grid 12) := box5674_0_gram22_run0Rows.map Grid.ofRows
private theorem box5674_0_gram22_run0_eq : (box5674_0_gram21_left.bind (run row5674Orientation.signs 8 0x3210329721b672a5b1848192b432b291a291829175909870b184a1b3804395a28192b162b432439142919031b430)) = box5674_0_gram22_run0 := by decide +kernel

private def box5674_0_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram22_run0.bind (run row5674Orientation.signs 8 0x3210329721b672a5b1848192b432b291a291829175909870b184a1b38043))).map Grid.toRows)
private def box5674_0_gram22_run8 : Option (Grid 12) := box5674_0_gram22_run8Rows.map Grid.ofRows
private theorem box5674_0_gram22_run8_eq : (box5674_0_gram22_run0.bind (run row5674Orientation.signs 8 0x3210329721b672a5b1848192b432b291a291829175909870b184a1b38043)) = box5674_0_gram22_run8 := by decide +kernel

private def box5674_0_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram22_run8.bind (run row5674Orientation.signs 7 0x3210329721b672a5b1848192b432))).map Grid.toRows)
private def box5674_0_gram22_run16 : Option (Grid 12) := box5674_0_gram22_run16Rows.map Grid.ofRows
private theorem box5674_0_gram22_run16_eq : (box5674_0_gram22_run8.bind (run row5674Orientation.signs 7 0x3210329721b672a5b1848192b432)) = box5674_0_gram22_run16 := by decide +kernel

private theorem box5674_0_gram22_run : box5674_0_gram21_left.bind (run row5674Orientation.signs 23 0x3210329721b672a5b1848192b432b291a291829175909870b184a1b3804395a28192b162b432439142919031b430) = box5674_0_gram22_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0x3210329721b672a5b1848192b432b291a291829175909870b184a1b3804395a28192b162b432439142919031b430 box5674_0_gram22_run0_eq (run_from_eq row5674Orientation.signs 8 7 0x3210329721b672a5b1848192b432b291a291829175909870b184a1b38043 box5674_0_gram22_run8_eq (box5674_0_gram22_run16_eq))

def box5674_0_gram22 : Tree 12 := .close 23 0x3210329721b672a5b1848192b432b291a291829175909870b184a1b3804395a28192b162b432439142919031b430
private theorem box5674_0_gram22_checked : box5674_0_gram22.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram22_run (by decide +kernel)

private def box5674_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram21_right.bind (run row5674Orientation.signs 8 0xb043b0a2a092b062ba52a291a097a1b3a1936093b243b162b4324391429140919031b430))).map Grid.toRows)
private def box5674_0_gram23_run0 : Option (Grid 12) := box5674_0_gram23_run0Rows.map Grid.ofRows
private theorem box5674_0_gram23_run0_eq : (box5674_0_gram21_right.bind (run row5674Orientation.signs 8 0xb043b0a2a092b062ba52a291a097a1b3a1936093b243b162b4324391429140919031b430)) = box5674_0_gram23_run0 := by decide +kernel

private def box5674_0_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram23_run0.bind (run row5674Orientation.signs 8 0xb043b0a2a092b062ba52a291a097a1b3a1936093))).map Grid.toRows)
private def box5674_0_gram23_run8 : Option (Grid 12) := box5674_0_gram23_run8Rows.map Grid.ofRows
private theorem box5674_0_gram23_run8_eq : (box5674_0_gram23_run0.bind (run row5674Orientation.signs 8 0xb043b0a2a092b062ba52a291a097a1b3a1936093)) = box5674_0_gram23_run8 := by decide +kernel

private def box5674_0_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram23_run8.bind (run row5674Orientation.signs 2 0xb043b0a2))).map Grid.toRows)
private def box5674_0_gram23_run16 : Option (Grid 12) := box5674_0_gram23_run16Rows.map Grid.ofRows
private theorem box5674_0_gram23_run16_eq : (box5674_0_gram23_run8.bind (run row5674Orientation.signs 2 0xb043b0a2)) = box5674_0_gram23_run16 := by decide +kernel

private theorem box5674_0_gram23_run : box5674_0_gram21_right.bind (run row5674Orientation.signs 18 0xb043b0a2a092b062ba52a291a097a1b3a1936093b243b162b4324391429140919031b430) = box5674_0_gram23_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0xb043b0a2a092b062ba52a291a097a1b3a1936093b243b162b4324391429140919031b430 box5674_0_gram23_run0_eq (run_from_eq row5674Orientation.signs 8 2 0xb043b0a2a092b062ba52a291a097a1b3a1936093 box5674_0_gram23_run8_eq (box5674_0_gram23_run16_eq))

def box5674_0_gram23 : Tree 12 := .close 18 0xb043b0a2a092b062ba52a291a097a1b3a1936093b243b162b4324391429140919031b430
private theorem box5674_0_gram23_checked : box5674_0_gram23.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box5674_0_gram23_run (by decide +kernel)

def box5674_0_gram21 : Tree 12 := .split 37 0xb062b2a3ba93a297b396a29595a2b93272a9a297a295b2a3ba9395a2987072a9b396a29595a2b932439140919031a295a2b3b2a3ba93a19391737163a06395a2a397a297827676937293 1 9 (75166639176308) box5674_0_gram22 box5674_0_gram23
private theorem box5674_0_gram21_checked : box5674_0_gram21.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram21_run box5674_0_gram21_left_eq box5674_0_gram21_right_eq box5674_0_gram22_checked box5674_0_gram23_checked

def box5674_0_gram19 : Tree 12 := .split 10 0xb9328241b26380414290b396b9324091b2939063 7 9 (-132702028681120) box5674_0_gram20 box5674_0_gram21
private theorem box5674_0_gram19_checked : box5674_0_gram19.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram19_run box5674_0_gram19_left_eq box5674_0_gram19_right_eq box5674_0_gram20_checked box5674_0_gram21_checked

def box5674_0_gram17 : Tree 12 := .split 1 0x4391 3 9 (-160120705097159) box5674_0_gram18 box5674_0_gram19
private theorem box5674_0_gram17_checked : box5674_0_gram17.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram17_run box5674_0_gram17_left_eq box5674_0_gram17_right_eq box5674_0_gram18_checked box5674_0_gram19_checked

def box5674_0_gram11 : Tree 12 := .split 0 0x0 1 9 (58892086408023) box5674_0_gram12 box5674_0_gram17
private theorem box5674_0_gram11_checked : box5674_0_gram11.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram11_run box5674_0_gram11_left_eq box5674_0_gram11_right_eq box5674_0_gram12_checked box5674_0_gram17_checked

def box5674_0_gram3 : Tree 12 := .split 0 0x0 7 9 (-156520458802562) box5674_0_gram4 box5674_0_gram11
private theorem box5674_0_gram3_checked : box5674_0_gram3.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box5674_0_gram3_run box5674_0_gram3_left_eq box5674_0_gram3_right_eq box5674_0_gram4_checked box5674_0_gram11_checked

private def box5674_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram2_right.bind (run row5674Orientation.signs 8 0xb9329132603293212130321021303210a295213095b63296b293b932))).map Grid.toRows)
private def box5674_0_gram24_run0 : Option (Grid 12) := box5674_0_gram24_run0Rows.map Grid.ofRows
private theorem box5674_0_gram24_run0_eq : (box5674_0_gram2_right.bind (run row5674Orientation.signs 8 0xb9329132603293212130321021303210a295213095b63296b293b932)) = box5674_0_gram24_run0 := by decide +kernel

private def box5674_0_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram24_run0.bind (run row5674Orientation.signs 6 0xb93291326032932121303210))).map Grid.toRows)
private def box5674_0_gram24_run8 : Option (Grid 12) := box5674_0_gram24_run8Rows.map Grid.ofRows
private theorem box5674_0_gram24_run8_eq : (box5674_0_gram24_run0.bind (run row5674Orientation.signs 6 0xb93291326032932121303210)) = box5674_0_gram24_run8 := by decide +kernel

private theorem box5674_0_gram24_run : box5674_0_gram2_right.bind (run row5674Orientation.signs 14 0xb9329132603293212130321021303210a295213095b63296b293b932) = box5674_0_gram24_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0xb9329132603293212130321021303210a295213095b63296b293b932 box5674_0_gram24_run0_eq (box5674_0_gram24_run8_eq)

private def box5674_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram24_run8 0 0 7 9 (-156520458802562) false).map Grid.toRows)
private def box5674_0_gram24_left : Option (Grid 12) := box5674_0_gram24_leftRows.map Grid.ofRows
private theorem box5674_0_gram24_left_eq : splitChild? row5674Orientation.signs box5674_0_gram24_run8 0 0 7 9 (-156520458802562) false = box5674_0_gram24_left := by decide +kernel

private def box5674_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram24_run8 0 0 7 9 (-156520458802562) true).map Grid.toRows)
private def box5674_0_gram24_right : Option (Grid 12) := box5674_0_gram24_rightRows.map Grid.ofRows
private theorem box5674_0_gram24_right_eq : splitChild? row5674Orientation.signs box5674_0_gram24_run8 0 0 7 9 (-156520458802562) true = box5674_0_gram24_right := by decide +kernel

private def box5674_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram24_left.bind (run row5674Orientation.signs 8 0xba3232b121303296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192b062ba52b93282b5a295a2b3b2a3ba93a293403174a943a995b898a7a3977693))).map Grid.toRows)
private def box5674_0_gram25_run0 : Option (Grid 12) := box5674_0_gram25_run0Rows.map Grid.ofRows
private theorem box5674_0_gram25_run0_eq : (box5674_0_gram24_left.bind (run row5674Orientation.signs 8 0xba3232b121303296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192b062ba52b93282b5a295a2b3b2a3ba93a293403174a943a995b898a7a3977693)) = box5674_0_gram25_run0 := by decide +kernel

private def box5674_0_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram25_run0.bind (run row5674Orientation.signs 8 0xba3232b121303296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192b062ba52b93282b5a295a2b3b2a3ba93))).map Grid.toRows)
private def box5674_0_gram25_run8 : Option (Grid 12) := box5674_0_gram25_run8Rows.map Grid.ofRows
private theorem box5674_0_gram25_run8_eq : (box5674_0_gram25_run0.bind (run row5674Orientation.signs 8 0xba3232b121303296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192b062ba52b93282b5a295a2b3b2a3ba93)) = box5674_0_gram25_run8 := by decide +kernel

private def box5674_0_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram25_run8.bind (run row5674Orientation.signs 8 0xba3232b121303296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192))).map Grid.toRows)
private def box5674_0_gram25_run16 : Option (Grid 12) := box5674_0_gram25_run16Rows.map Grid.ofRows
private theorem box5674_0_gram25_run16_eq : (box5674_0_gram25_run8.bind (run row5674Orientation.signs 8 0xba3232b121303296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192)) = box5674_0_gram25_run16 := by decide +kernel

private def box5674_0_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram25_run16.bind (run row5674Orientation.signs 8 0xba3232b121303296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52))).map Grid.toRows)
private def box5674_0_gram25_run24 : Option (Grid 12) := box5674_0_gram25_run24Rows.map Grid.ofRows
private theorem box5674_0_gram25_run24_eq : (box5674_0_gram25_run16.bind (run row5674Orientation.signs 8 0xba3232b121303296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52)) = box5674_0_gram25_run24 := by decide +kernel

private def box5674_0_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram25_run24.bind (run row5674Orientation.signs 7 0xba3232b121303296b2a592a5a295))).map Grid.toRows)
private def box5674_0_gram25_run32 : Option (Grid 12) := box5674_0_gram25_run32Rows.map Grid.ofRows
private theorem box5674_0_gram25_run32_eq : (box5674_0_gram25_run24.bind (run row5674Orientation.signs 7 0xba3232b121303296b2a592a5a295)) = box5674_0_gram25_run32 := by decide +kernel

private theorem box5674_0_gram25_run : box5674_0_gram24_left.bind (run row5674Orientation.signs 39 0xba3232b121303296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192b062ba52b93282b5a295a2b3b2a3ba93a293403174a943a995b898a7a3977693) = box5674_0_gram25_run32 :=
  run_from_eq row5674Orientation.signs 8 31 0xba3232b121303296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192b062ba52b93282b5a295a2b3b2a3ba93a293403174a943a995b898a7a3977693 box5674_0_gram25_run0_eq (run_from_eq row5674Orientation.signs 8 23 0xba3232b121303296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192b062ba52b93282b5a295a2b3b2a3ba93 box5674_0_gram25_run8_eq (run_from_eq row5674Orientation.signs 8 15 0xba3232b121303296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192 box5674_0_gram25_run16_eq (run_from_eq row5674Orientation.signs 8 7 0xba3232b121303296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52 box5674_0_gram25_run24_eq (box5674_0_gram25_run32_eq))))

def box5674_0_gram25 : Tree 12 := .close 39 0xba3232b121303296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b470b796a295a2b3b2a3a3b295a28192b062ba52b93282b5a295a2b3b2a3ba93a293403174a943a995b898a7a3977693
private theorem box5674_0_gram25_checked : box5674_0_gram25.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram25_run (by decide +kernel)

private def box5674_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram24_right.bind (run row5674Orientation.signs 7 0xa29595a2a2b3b2a3ba93a293a397))).map Grid.toRows)
private def box5674_0_gram26_run0 : Option (Grid 12) := box5674_0_gram26_run0Rows.map Grid.ofRows
private theorem box5674_0_gram26_run0_eq : (box5674_0_gram24_right.bind (run row5674Orientation.signs 7 0xa29595a2a2b3b2a3ba93a293a397)) = box5674_0_gram26_run0 := by decide +kernel

private theorem box5674_0_gram26_run : box5674_0_gram24_right.bind (run row5674Orientation.signs 7 0xa29595a2a2b3b2a3ba93a293a397) = box5674_0_gram26_run0 :=
  box5674_0_gram26_run0_eq

private def box5674_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram26_run0 0 0 1 9 (69567963330741) false).map Grid.toRows)
private def box5674_0_gram26_left : Option (Grid 12) := box5674_0_gram26_leftRows.map Grid.ofRows
private theorem box5674_0_gram26_left_eq : splitChild? row5674Orientation.signs box5674_0_gram26_run0 0 0 1 9 (69567963330741) false = box5674_0_gram26_left := by decide +kernel

private def box5674_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram26_run0 0 0 1 9 (69567963330741) true).map Grid.toRows)
private def box5674_0_gram26_right : Option (Grid 12) := box5674_0_gram26_rightRows.map Grid.ofRows
private theorem box5674_0_gram26_right_eq : splitChild? row5674Orientation.signs box5674_0_gram26_run0 0 0 1 9 (69567963330741) true = box5674_0_gram26_right := by decide +kernel

private def box5674_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram26_left.bind (run row5674Orientation.signs 8 0x72a5a295a2b3b2a37293a3b295a2b3a2ba329321759021303210a295a2b3b2a3ba93906395a2603232919261903193212130b396a295a2b3b2a3ba93906395a2b9329132329192619321))).map Grid.toRows)
private def box5674_0_gram27_run0 : Option (Grid 12) := box5674_0_gram27_run0Rows.map Grid.ofRows
private theorem box5674_0_gram27_run0_eq : (box5674_0_gram26_left.bind (run row5674Orientation.signs 8 0x72a5a295a2b3b2a37293a3b295a2b3a2ba329321759021303210a295a2b3b2a3ba93906395a2603232919261903193212130b396a295a2b3b2a3ba93906395a2b9329132329192619321)) = box5674_0_gram27_run0 := by decide +kernel

private def box5674_0_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram27_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b3b2a37293a3b295a2b3a2ba329321759021303210a295a2b3b2a3ba93906395a2603232919261903193212130b396a295a2b3b2a3))).map Grid.toRows)
private def box5674_0_gram27_run8 : Option (Grid 12) := box5674_0_gram27_run8Rows.map Grid.ofRows
private theorem box5674_0_gram27_run8_eq : (box5674_0_gram27_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b3b2a37293a3b295a2b3a2ba329321759021303210a295a2b3b2a3ba93906395a2603232919261903193212130b396a295a2b3b2a3)) = box5674_0_gram27_run8 := by decide +kernel

private def box5674_0_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram27_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2b3b2a37293a3b295a2b3a2ba329321759021303210a295a2b3b2a3ba93906395a260323291))).map Grid.toRows)
private def box5674_0_gram27_run16 : Option (Grid 12) := box5674_0_gram27_run16Rows.map Grid.ofRows
private theorem box5674_0_gram27_run16_eq : (box5674_0_gram27_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2b3b2a37293a3b295a2b3a2ba329321759021303210a295a2b3b2a3ba93906395a260323291)) = box5674_0_gram27_run16 := by decide +kernel

private def box5674_0_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram27_run16.bind (run row5674Orientation.signs 8 0x72a5a295a2b3b2a37293a3b295a2b3a2ba329321759021303210))).map Grid.toRows)
private def box5674_0_gram27_run24 : Option (Grid 12) := box5674_0_gram27_run24Rows.map Grid.ofRows
private theorem box5674_0_gram27_run24_eq : (box5674_0_gram27_run16.bind (run row5674Orientation.signs 8 0x72a5a295a2b3b2a37293a3b295a2b3a2ba329321759021303210)) = box5674_0_gram27_run24 := by decide +kernel

private def box5674_0_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram27_run24.bind (run row5674Orientation.signs 5 0x72a5a295a2b3b2a37293))).map Grid.toRows)
private def box5674_0_gram27_run32 : Option (Grid 12) := box5674_0_gram27_run32Rows.map Grid.ofRows
private theorem box5674_0_gram27_run32_eq : (box5674_0_gram27_run24.bind (run row5674Orientation.signs 5 0x72a5a295a2b3b2a37293)) = box5674_0_gram27_run32 := by decide +kernel

private theorem box5674_0_gram27_run : box5674_0_gram26_left.bind (run row5674Orientation.signs 37 0x72a5a295a2b3b2a37293a3b295a2b3a2ba329321759021303210a295a2b3b2a3ba93906395a2603232919261903193212130b396a295a2b3b2a3ba93906395a2b9329132329192619321) = box5674_0_gram27_run32 :=
  run_from_eq row5674Orientation.signs 8 29 0x72a5a295a2b3b2a37293a3b295a2b3a2ba329321759021303210a295a2b3b2a3ba93906395a2603232919261903193212130b396a295a2b3b2a3ba93906395a2b9329132329192619321 box5674_0_gram27_run0_eq (run_from_eq row5674Orientation.signs 8 21 0x72a5a295a2b3b2a37293a3b295a2b3a2ba329321759021303210a295a2b3b2a3ba93906395a2603232919261903193212130b396a295a2b3b2a3 box5674_0_gram27_run8_eq (run_from_eq row5674Orientation.signs 8 13 0x72a5a295a2b3b2a37293a3b295a2b3a2ba329321759021303210a295a2b3b2a3ba93906395a260323291 box5674_0_gram27_run16_eq (run_from_eq row5674Orientation.signs 8 5 0x72a5a295a2b3b2a37293a3b295a2b3a2ba329321759021303210 box5674_0_gram27_run24_eq (box5674_0_gram27_run32_eq))))

def box5674_0_gram27 : Tree 12 := .close 37 0x72a5a295a2b3b2a37293a3b295a2b3a2ba329321759021303210a295a2b3b2a3ba93906395a2603232919261903193212130b396a295a2b3b2a3ba93906395a2b9329132329192619321
private theorem box5674_0_gram27_checked : box5674_0_gram27.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram27_run (by decide +kernel)

private theorem box5674_0_gram28_run : box5674_0_gram26_right.bind (run row5674Orientation.signs 0 0x0) = box5674_0_gram26_right :=
  run_from_zero row5674Orientation.signs 0 box5674_0_gram26_right

private def box5674_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram26_right 0 0 3 9 (-101500742869072) false).map Grid.toRows)
private def box5674_0_gram28_left : Option (Grid 12) := box5674_0_gram28_leftRows.map Grid.ofRows
private theorem box5674_0_gram28_left_eq : splitChild? row5674Orientation.signs box5674_0_gram26_right 0 0 3 9 (-101500742869072) false = box5674_0_gram28_left := by decide +kernel

private def box5674_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram26_right 0 0 3 9 (-101500742869072) true).map Grid.toRows)
private def box5674_0_gram28_right : Option (Grid 12) := box5674_0_gram28_rightRows.map Grid.ofRows
private theorem box5674_0_gram28_right_eq : splitChild? row5674Orientation.signs box5674_0_gram26_right 0 0 3 9 (-101500742869072) true = box5674_0_gram28_right := by decide +kernel

private def box5674_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram28_left.bind (run row5674Orientation.signs 8 0x321021b6b194b932b430b2a3ba93b0624091b39690634391))).map Grid.toRows)
private def box5674_0_gram29_run0 : Option (Grid 12) := box5674_0_gram29_run0Rows.map Grid.ofRows
private theorem box5674_0_gram29_run0_eq : (box5674_0_gram28_left.bind (run row5674Orientation.signs 8 0x321021b6b194b932b430b2a3ba93b0624091b39690634391)) = box5674_0_gram29_run0 := by decide +kernel

private def box5674_0_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram29_run0.bind (run row5674Orientation.signs 4 0x321021b6b194b932))).map Grid.toRows)
private def box5674_0_gram29_run8 : Option (Grid 12) := box5674_0_gram29_run8Rows.map Grid.ofRows
private theorem box5674_0_gram29_run8_eq : (box5674_0_gram29_run0.bind (run row5674Orientation.signs 4 0x321021b6b194b932)) = box5674_0_gram29_run8 := by decide +kernel

private theorem box5674_0_gram29_run : box5674_0_gram28_left.bind (run row5674Orientation.signs 12 0x321021b6b194b932b430b2a3ba93b0624091b39690634391) = box5674_0_gram29_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0x321021b6b194b932b430b2a3ba93b0624091b39690634391 box5674_0_gram29_run0_eq (box5674_0_gram29_run8_eq)

def box5674_0_gram29 : Tree 12 := .close 12 0x321021b6b194b932b430b2a3ba93b0624091b39690634391
private theorem box5674_0_gram29_checked : box5674_0_gram29.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram29_run (by decide +kernel)

private def box5674_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram28_right.bind (run row5674Orientation.signs 8 0x92a5a2b39263b3a2ba32a3973296ba93b293))).map Grid.toRows)
private def box5674_0_gram30_run0 : Option (Grid 12) := box5674_0_gram30_run0Rows.map Grid.ofRows
private theorem box5674_0_gram30_run0_eq : (box5674_0_gram28_right.bind (run row5674Orientation.signs 8 0x92a5a2b39263b3a2ba32a3973296ba93b293)) = box5674_0_gram30_run0 := by decide +kernel

private def box5674_0_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram30_run0.bind (run row5674Orientation.signs 1 0x92a5))).map Grid.toRows)
private def box5674_0_gram30_run8 : Option (Grid 12) := box5674_0_gram30_run8Rows.map Grid.ofRows
private theorem box5674_0_gram30_run8_eq : (box5674_0_gram30_run0.bind (run row5674Orientation.signs 1 0x92a5)) = box5674_0_gram30_run8 := by decide +kernel

private theorem box5674_0_gram30_run : box5674_0_gram28_right.bind (run row5674Orientation.signs 9 0x92a5a2b39263b3a2ba32a3973296ba93b293) = box5674_0_gram30_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x92a5a2b39263b3a2ba32a3973296ba93b293 box5674_0_gram30_run0_eq (box5674_0_gram30_run8_eq)

def box5674_0_gram30 : Tree 12 := .close 9 0x92a5a2b39263b3a2ba32a3973296ba93b293
private theorem box5674_0_gram30_checked : box5674_0_gram30.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box5674_0_gram30_run (by decide +kernel)

def box5674_0_gram28 : Tree 12 := .split 0 0x0 3 9 (-101500742869072) box5674_0_gram29 box5674_0_gram30
private theorem box5674_0_gram28_checked : box5674_0_gram28.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram28_run box5674_0_gram28_left_eq box5674_0_gram28_right_eq box5674_0_gram29_checked box5674_0_gram30_checked

def box5674_0_gram26 : Tree 12 := .split 7 0xa29595a2a2b3b2a3ba93a293a397 1 9 (69567963330741) box5674_0_gram27 box5674_0_gram28
private theorem box5674_0_gram26_checked : box5674_0_gram26.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram26_run box5674_0_gram26_left_eq box5674_0_gram26_right_eq box5674_0_gram27_checked box5674_0_gram28_checked

def box5674_0_gram24 : Tree 12 := .split 14 0xb9329132603293212130321021303210a295213095b63296b293b932 7 9 (-156520458802562) box5674_0_gram25 box5674_0_gram26
private theorem box5674_0_gram24_checked : box5674_0_gram24.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram24_run box5674_0_gram24_left_eq box5674_0_gram24_right_eq box5674_0_gram25_checked box5674_0_gram26_checked

def box5674_0_gram2 : Tree 12 := .split 0 0x0 3 9 (-131604161701542) box5674_0_gram3 box5674_0_gram24
private theorem box5674_0_gram2_checked : box5674_0_gram2.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box5674_0_gram2_run box5674_0_gram2_left_eq box5674_0_gram2_right_eq box5674_0_gram3_checked box5674_0_gram24_checked

private def box5674_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram1_right.bind (run row5674Orientation.signs 1 0x8194))).map Grid.toRows)
private def box5674_0_gram31_run0 : Option (Grid 12) := box5674_0_gram31_run0Rows.map Grid.ofRows
private theorem box5674_0_gram31_run0_eq : (box5674_0_gram1_right.bind (run row5674Orientation.signs 1 0x8194)) = box5674_0_gram31_run0 := by decide +kernel

private theorem box5674_0_gram31_run : box5674_0_gram1_right.bind (run row5674Orientation.signs 1 0x8194) = box5674_0_gram31_run0 :=
  box5674_0_gram31_run0_eq

private def box5674_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram31_run0 0 0 3 9 (-100521815635474) false).map Grid.toRows)
private def box5674_0_gram31_left : Option (Grid 12) := box5674_0_gram31_leftRows.map Grid.ofRows
private theorem box5674_0_gram31_left_eq : splitChild? row5674Orientation.signs box5674_0_gram31_run0 0 0 3 9 (-100521815635474) false = box5674_0_gram31_left := by decide +kernel

private def box5674_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram31_run0 0 0 3 9 (-100521815635474) true).map Grid.toRows)
private def box5674_0_gram31_right : Option (Grid 12) := box5674_0_gram31_rightRows.map Grid.ofRows
private theorem box5674_0_gram31_right_eq : splitChild? row5674Orientation.signs box5674_0_gram31_run0 0 0 3 9 (-100521815635474) true = box5674_0_gram31_right := by decide +kernel

private def box5674_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram31_left.bind (run row5674Orientation.signs 8 0x329691329031932121303210b3963296b2939063b9329132932121303210329691329321213032103296913293212130321032969132403193212130321032969132932121303210329691329321213032103296913243919321213032103296913293212130329693219132))).map Grid.toRows)
private def box5674_0_gram32_run0 : Option (Grid 12) := box5674_0_gram32_run0Rows.map Grid.ofRows
private theorem box5674_0_gram32_run0_eq : (box5674_0_gram31_left.bind (run row5674Orientation.signs 8 0x329691329031932121303210b3963296b2939063b9329132932121303210329691329321213032103296913293212130321032969132403193212130321032969132932121303210329691329321213032103296913243919321213032103296913293212130329693219132)) = box5674_0_gram32_run0 := by decide +kernel

private def box5674_0_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram32_run0.bind (run row5674Orientation.signs 8 0x329691329031932121303210b3963296b2939063b93291329321213032103296913293212130321032969132932121303210329691324031932121303210329691329321213032103296913293212130321032969132439193212130))).map Grid.toRows)
private def box5674_0_gram32_run8 : Option (Grid 12) := box5674_0_gram32_run8Rows.map Grid.ofRows
private theorem box5674_0_gram32_run8_eq : (box5674_0_gram32_run0.bind (run row5674Orientation.signs 8 0x329691329031932121303210b3963296b2939063b93291329321213032103296913293212130321032969132932121303210329691324031932121303210329691329321213032103296913293212130321032969132439193212130)) = box5674_0_gram32_run8 := by decide +kernel

private def box5674_0_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram32_run8.bind (run row5674Orientation.signs 8 0x329691329031932121303210b3963296b2939063b932913293212130321032969132932121303210329691329321213032103296913240319321213032103296913293212130321032969132))).map Grid.toRows)
private def box5674_0_gram32_run16 : Option (Grid 12) := box5674_0_gram32_run16Rows.map Grid.ofRows
private theorem box5674_0_gram32_run16_eq : (box5674_0_gram32_run8.bind (run row5674Orientation.signs 8 0x329691329031932121303210b3963296b2939063b932913293212130321032969132932121303210329691329321213032103296913240319321213032103296913293212130321032969132)) = box5674_0_gram32_run16 := by decide +kernel

private def box5674_0_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram32_run16.bind (run row5674Orientation.signs 8 0x329691329031932121303210b3963296b2939063b9329132932121303210329691329321213032103296913293212130321032969132403193212130))).map Grid.toRows)
private def box5674_0_gram32_run24 : Option (Grid 12) := box5674_0_gram32_run24Rows.map Grid.ofRows
private theorem box5674_0_gram32_run24_eq : (box5674_0_gram32_run16.bind (run row5674Orientation.signs 8 0x329691329031932121303210b3963296b2939063b9329132932121303210329691329321213032103296913293212130321032969132403193212130)) = box5674_0_gram32_run24 := by decide +kernel

private def box5674_0_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram32_run24.bind (run row5674Orientation.signs 8 0x329691329031932121303210b3963296b2939063b93291329321213032103296913293212130321032969132))).map Grid.toRows)
private def box5674_0_gram32_run32 : Option (Grid 12) := box5674_0_gram32_run32Rows.map Grid.ofRows
private theorem box5674_0_gram32_run32_eq : (box5674_0_gram32_run24.bind (run row5674Orientation.signs 8 0x329691329031932121303210b3963296b2939063b93291329321213032103296913293212130321032969132)) = box5674_0_gram32_run32 := by decide +kernel

private def box5674_0_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram32_run32.bind (run row5674Orientation.signs 8 0x329691329031932121303210b3963296b2939063b932913293212130))).map Grid.toRows)
private def box5674_0_gram32_run40 : Option (Grid 12) := box5674_0_gram32_run40Rows.map Grid.ofRows
private theorem box5674_0_gram32_run40_eq : (box5674_0_gram32_run32.bind (run row5674Orientation.signs 8 0x329691329031932121303210b3963296b2939063b932913293212130)) = box5674_0_gram32_run40 := by decide +kernel

private def box5674_0_gram32_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram32_run40.bind (run row5674Orientation.signs 6 0x329691329031932121303210))).map Grid.toRows)
private def box5674_0_gram32_run48 : Option (Grid 12) := box5674_0_gram32_run48Rows.map Grid.ofRows
private theorem box5674_0_gram32_run48_eq : (box5674_0_gram32_run40.bind (run row5674Orientation.signs 6 0x329691329031932121303210)) = box5674_0_gram32_run48 := by decide +kernel

private theorem box5674_0_gram32_run : box5674_0_gram31_left.bind (run row5674Orientation.signs 54 0x329691329031932121303210b3963296b2939063b9329132932121303210329691329321213032103296913293212130321032969132403193212130321032969132932121303210329691329321213032103296913243919321213032103296913293212130329693219132) = box5674_0_gram32_run48 :=
  run_from_eq row5674Orientation.signs 8 46 0x329691329031932121303210b3963296b2939063b9329132932121303210329691329321213032103296913293212130321032969132403193212130321032969132932121303210329691329321213032103296913243919321213032103296913293212130329693219132 box5674_0_gram32_run0_eq (run_from_eq row5674Orientation.signs 8 38 0x329691329031932121303210b3963296b2939063b93291329321213032103296913293212130321032969132932121303210329691324031932121303210329691329321213032103296913293212130321032969132439193212130 box5674_0_gram32_run8_eq (run_from_eq row5674Orientation.signs 8 30 0x329691329031932121303210b3963296b2939063b932913293212130321032969132932121303210329691329321213032103296913240319321213032103296913293212130321032969132 box5674_0_gram32_run16_eq (run_from_eq row5674Orientation.signs 8 22 0x329691329031932121303210b3963296b2939063b9329132932121303210329691329321213032103296913293212130321032969132403193212130 box5674_0_gram32_run24_eq (run_from_eq row5674Orientation.signs 8 14 0x329691329031932121303210b3963296b2939063b93291329321213032103296913293212130321032969132 box5674_0_gram32_run32_eq (run_from_eq row5674Orientation.signs 8 6 0x329691329031932121303210b3963296b2939063b932913293212130 box5674_0_gram32_run40_eq (box5674_0_gram32_run48_eq))))))

private def box5674_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram32_run48 0 0 7 9 (-156520458802562) false).map Grid.toRows)
private def box5674_0_gram32_left : Option (Grid 12) := box5674_0_gram32_leftRows.map Grid.ofRows
private theorem box5674_0_gram32_left_eq : splitChild? row5674Orientation.signs box5674_0_gram32_run48 0 0 7 9 (-156520458802562) false = box5674_0_gram32_left := by decide +kernel

private def box5674_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram32_run48 0 0 7 9 (-156520458802562) true).map Grid.toRows)
private def box5674_0_gram32_right : Option (Grid 12) := box5674_0_gram32_rightRows.map Grid.ofRows
private theorem box5674_0_gram32_right_eq : splitChild? row5674Orientation.signs box5674_0_gram32_run48 0 0 7 9 (-156520458802562) true = box5674_0_gram32_right := by decide +kernel

private def box5674_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram32_left.bind (run row5674Orientation.signs 8 0x321021b6b184b2a3ba9381929870b470a397b79390638043b062b9329132439140918241804193217490429021303210))).map Grid.toRows)
private def box5674_0_gram33_run0 : Option (Grid 12) := box5674_0_gram33_run0Rows.map Grid.ofRows
private theorem box5674_0_gram33_run0_eq : (box5674_0_gram32_left.bind (run row5674Orientation.signs 8 0x321021b6b184b2a3ba9381929870b470a397b79390638043b062b9329132439140918241804193217490429021303210)) = box5674_0_gram33_run0 := by decide +kernel

private def box5674_0_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram33_run0.bind (run row5674Orientation.signs 8 0x321021b6b184b2a3ba9381929870b470a397b79390638043b062b93291324391))).map Grid.toRows)
private def box5674_0_gram33_run8 : Option (Grid 12) := box5674_0_gram33_run8Rows.map Grid.ofRows
private theorem box5674_0_gram33_run8_eq : (box5674_0_gram33_run0.bind (run row5674Orientation.signs 8 0x321021b6b184b2a3ba9381929870b470a397b79390638043b062b93291324391)) = box5674_0_gram33_run8 := by decide +kernel

private def box5674_0_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram33_run8.bind (run row5674Orientation.signs 8 0x321021b6b184b2a3ba9381929870b470))).map Grid.toRows)
private def box5674_0_gram33_run16 : Option (Grid 12) := box5674_0_gram33_run16Rows.map Grid.ofRows
private theorem box5674_0_gram33_run16_eq : (box5674_0_gram33_run8.bind (run row5674Orientation.signs 8 0x321021b6b184b2a3ba9381929870b470)) = box5674_0_gram33_run16 := by decide +kernel

private theorem box5674_0_gram33_run : box5674_0_gram32_left.bind (run row5674Orientation.signs 24 0x321021b6b184b2a3ba9381929870b470a397b79390638043b062b9329132439140918241804193217490429021303210) = box5674_0_gram33_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0x321021b6b184b2a3ba9381929870b470a397b79390638043b062b9329132439140918241804193217490429021303210 box5674_0_gram33_run0_eq (run_from_eq row5674Orientation.signs 8 8 0x321021b6b184b2a3ba9381929870b470a397b79390638043b062b93291324391 box5674_0_gram33_run8_eq (box5674_0_gram33_run16_eq))

def box5674_0_gram33 : Tree 12 := .close 24 0x321021b6b184b2a3ba9381929870b470a397b79390638043b062b9329132439140918241804193217490429021303210
private theorem box5674_0_gram33_checked : box5674_0_gram33.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram33_run (by decide +kernel)

private def box5674_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram32_right.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b291932121303210329691329321213032103296b194932121303210329693214290b43021303210b39632969063b162b062b93291326032409190319321213032103296ba93a2939063b9329132932121303210a39732969132932121303210))).map Grid.toRows)
private def box5674_0_gram34_run0 : Option (Grid 12) := box5674_0_gram34_run0Rows.map Grid.ofRows
private theorem box5674_0_gram34_run0_eq : (box5674_0_gram32_right.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b291932121303210329691329321213032103296b194932121303210329693214290b43021303210b39632969063b162b062b93291326032409190319321213032103296ba93a2939063b9329132932121303210a39732969132932121303210)) = box5674_0_gram34_run0 := by decide +kernel

private def box5674_0_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram34_run0.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b291932121303210329691329321213032103296b194932121303210329693214290b43021303210b39632969063b162b062b93291326032409190319321213032103296ba93a2939063b93291329321))).map Grid.toRows)
private def box5674_0_gram34_run8 : Option (Grid 12) := box5674_0_gram34_run8Rows.map Grid.ofRows
private theorem box5674_0_gram34_run8_eq : (box5674_0_gram34_run0.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b291932121303210329691329321213032103296b194932121303210329693214290b43021303210b39632969063b162b062b93291326032409190319321213032103296ba93a2939063b93291329321)) = box5674_0_gram34_run8 := by decide +kernel

private def box5674_0_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram34_run8.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b291932121303210329691329321213032103296b194932121303210329693214290b43021303210b39632969063b162b062b932913260324091903193212130))).map Grid.toRows)
private def box5674_0_gram34_run16 : Option (Grid 12) := box5674_0_gram34_run16Rows.map Grid.ofRows
private theorem box5674_0_gram34_run16_eq : (box5674_0_gram34_run8.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b291932121303210329691329321213032103296b194932121303210329693214290b43021303210b39632969063b162b062b932913260324091903193212130)) = box5674_0_gram34_run16 := by decide +kernel

private def box5674_0_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram34_run16.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b291932121303210329691329321213032103296b194932121303210329693214290b43021303210b39632969063b162))).map Grid.toRows)
private def box5674_0_gram34_run24 : Option (Grid 12) := box5674_0_gram34_run24Rows.map Grid.ofRows
private theorem box5674_0_gram34_run24_eq : (box5674_0_gram34_run16.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b291932121303210329691329321213032103296b194932121303210329693214290b43021303210b39632969063b162)) = box5674_0_gram34_run24 := by decide +kernel

private def box5674_0_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram34_run24.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b291932121303210329691329321213032103296b19493212130321032969321))).map Grid.toRows)
private def box5674_0_gram34_run32 : Option (Grid 12) := box5674_0_gram34_run32Rows.map Grid.ofRows
private theorem box5674_0_gram34_run32_eq : (box5674_0_gram34_run24.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b291932121303210329691329321213032103296b19493212130321032969321)) = box5674_0_gram34_run32 := by decide +kernel

private def box5674_0_gram34_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram34_run32.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b2919321213032103296913293212130))).map Grid.toRows)
private def box5674_0_gram34_run40 : Option (Grid 12) := box5674_0_gram34_run40Rows.map Grid.ofRows
private theorem box5674_0_gram34_run40_eq : (box5674_0_gram34_run32.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b2919321213032103296913293212130)) = box5674_0_gram34_run40 := by decide +kernel

private def box5674_0_gram34_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram34_run40.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132))).map Grid.toRows)
private def box5674_0_gram34_run48 : Option (Grid 12) := box5674_0_gram34_run48Rows.map Grid.ofRows
private theorem box5674_0_gram34_run48_eq : (box5674_0_gram34_run40.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132)) = box5674_0_gram34_run48 := by decide +kernel

private def box5674_0_gram34_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram34_run48.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194))).map Grid.toRows)
private def box5674_0_gram34_run56 : Option (Grid 12) := box5674_0_gram34_run56Rows.map Grid.ofRows
private theorem box5674_0_gram34_run56_eq : (box5674_0_gram34_run48.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194)) = box5674_0_gram34_run56 := by decide +kernel

private def box5674_0_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram34_run56.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b932913293212130))).map Grid.toRows)
private def box5674_0_gram34_run64 : Option (Grid 12) := box5674_0_gram34_run64Rows.map Grid.ofRows
private theorem box5674_0_gram34_run64_eq : (box5674_0_gram34_run56.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b932913293212130)) = box5674_0_gram34_run64 := by decide +kernel

private def box5674_0_gram34_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram34_run64.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b291804193214021321042912130))).map Grid.toRows)
private def box5674_0_gram34_run72 : Option (Grid 12) := box5674_0_gram34_run72Rows.map Grid.ofRows
private theorem box5674_0_gram34_run72_eq : (box5674_0_gram34_run64.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b291804193214021321042912130)) = box5674_0_gram34_run72 := by decide +kernel

private def box5674_0_gram34_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram34_run72.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b9329132))).map Grid.toRows)
private def box5674_0_gram34_run80 : Option (Grid 12) := box5674_0_gram34_run80Rows.map Grid.ofRows
private theorem box5674_0_gram34_run80_eq : (box5674_0_gram34_run72.bind (run row5674Orientation.signs 8 0xb496b3963296a2958294b194a2b39063804395a26492b9329132)) = box5674_0_gram34_run80 := by decide +kernel

private def box5674_0_gram34_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram34_run80.bind (run row5674Orientation.signs 5 0xb496b3963296a2958294))).map Grid.toRows)
private def box5674_0_gram34_run88 : Option (Grid 12) := box5674_0_gram34_run88Rows.map Grid.ofRows
private theorem box5674_0_gram34_run88_eq : (box5674_0_gram34_run80.bind (run row5674Orientation.signs 5 0xb496b3963296a2958294)) = box5674_0_gram34_run88 := by decide +kernel

private theorem box5674_0_gram34_run : box5674_0_gram32_right.bind (run row5674Orientation.signs 93 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b291932121303210329691329321213032103296b194932121303210329693214290b43021303210b39632969063b162b062b93291326032409190319321213032103296ba93a2939063b9329132932121303210a39732969132932121303210) = box5674_0_gram34_run88 :=
  run_from_eq row5674Orientation.signs 8 85 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b291932121303210329691329321213032103296b194932121303210329693214290b43021303210b39632969063b162b062b93291326032409190319321213032103296ba93a2939063b9329132932121303210a39732969132932121303210 box5674_0_gram34_run0_eq (run_from_eq row5674Orientation.signs 8 77 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b291932121303210329691329321213032103296b194932121303210329693214290b43021303210b39632969063b162b062b93291326032409190319321213032103296ba93a2939063b93291329321 box5674_0_gram34_run8_eq (run_from_eq row5674Orientation.signs 8 69 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b291932121303210329691329321213032103296b194932121303210329693214290b43021303210b39632969063b162b062b932913260324091903193212130 box5674_0_gram34_run16_eq (run_from_eq row5674Orientation.signs 8 61 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b291932121303210329691329321213032103296b194932121303210329693214290b43021303210b39632969063b162 box5674_0_gram34_run24_eq (run_from_eq row5674Orientation.signs 8 53 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b291932121303210329691329321213032103296b19493212130321032969321 box5674_0_gram34_run32_eq (run_from_eq row5674Orientation.signs 8 45 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b2919321213032103296913293212130 box5674_0_gram34_run40_eq (run_from_eq row5674Orientation.signs 8 37 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132 box5674_0_gram34_run48_eq (run_from_eq row5674Orientation.signs 8 29 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194 box5674_0_gram34_run56_eq (run_from_eq row5674Orientation.signs 8 21 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b932913293212130 box5674_0_gram34_run64_eq (run_from_eq row5674Orientation.signs 8 13 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b291804193214021321042912130 box5674_0_gram34_run72_eq (run_from_eq row5674Orientation.signs 8 5 0xb496b3963296a2958294b194a2b39063804395a26492b9329132 box5674_0_gram34_run80_eq (box5674_0_gram34_run88_eq)))))))))))

private def box5674_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram34_run88 0 0 7 9 (-132702028681120) false).map Grid.toRows)
private def box5674_0_gram34_left : Option (Grid 12) := box5674_0_gram34_leftRows.map Grid.ofRows
private theorem box5674_0_gram34_left_eq : splitChild? row5674Orientation.signs box5674_0_gram34_run88 0 0 7 9 (-132702028681120) false = box5674_0_gram34_left := by decide +kernel

private def box5674_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram34_run88 0 0 7 9 (-132702028681120) true).map Grid.toRows)
private def box5674_0_gram34_right : Option (Grid 12) := box5674_0_gram34_rightRows.map Grid.ofRows
private theorem box5674_0_gram34_right_eq : splitChild? row5674Orientation.signs box5674_0_gram34_run88 0 0 7 9 (-132702028681120) true = box5674_0_gram34_right := by decide +kernel

private def box5674_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram34_left.bind (run row5674Orientation.signs 8 0x21b6b2a5b194a2b3b2a3ba93b941b921932121303210a397b496b3963296a295b184a2b3ba9395a264928192b162b9329132b29182914291932198702130))).map Grid.toRows)
private def box5674_0_gram35_run0 : Option (Grid 12) := box5674_0_gram35_run0Rows.map Grid.ofRows
private theorem box5674_0_gram35_run0_eq : (box5674_0_gram34_left.bind (run row5674Orientation.signs 8 0x21b6b2a5b194a2b3b2a3ba93b941b921932121303210a397b496b3963296a295b184a2b3ba9395a264928192b162b9329132b29182914291932198702130)) = box5674_0_gram35_run0 := by decide +kernel

private def box5674_0_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram35_run0.bind (run row5674Orientation.signs 8 0x21b6b2a5b194a2b3b2a3ba93b941b921932121303210a397b496b3963296a295b184a2b3ba9395a264928192b162))).map Grid.toRows)
private def box5674_0_gram35_run8 : Option (Grid 12) := box5674_0_gram35_run8Rows.map Grid.ofRows
private theorem box5674_0_gram35_run8_eq : (box5674_0_gram35_run0.bind (run row5674Orientation.signs 8 0x21b6b2a5b194a2b3b2a3ba93b941b921932121303210a397b496b3963296a295b184a2b3ba9395a264928192b162)) = box5674_0_gram35_run8 := by decide +kernel

private def box5674_0_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram35_run8.bind (run row5674Orientation.signs 8 0x21b6b2a5b194a2b3b2a3ba93b941b921932121303210a397b496b3963296))).map Grid.toRows)
private def box5674_0_gram35_run16 : Option (Grid 12) := box5674_0_gram35_run16Rows.map Grid.ofRows
private theorem box5674_0_gram35_run16_eq : (box5674_0_gram35_run8.bind (run row5674Orientation.signs 8 0x21b6b2a5b194a2b3b2a3ba93b941b921932121303210a397b496b3963296)) = box5674_0_gram35_run16 := by decide +kernel

private def box5674_0_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram35_run16.bind (run row5674Orientation.signs 7 0x21b6b2a5b194a2b3b2a3ba93b941))).map Grid.toRows)
private def box5674_0_gram35_run24 : Option (Grid 12) := box5674_0_gram35_run24Rows.map Grid.ofRows
private theorem box5674_0_gram35_run24_eq : (box5674_0_gram35_run16.bind (run row5674Orientation.signs 7 0x21b6b2a5b194a2b3b2a3ba93b941)) = box5674_0_gram35_run24 := by decide +kernel

private theorem box5674_0_gram35_run : box5674_0_gram34_left.bind (run row5674Orientation.signs 31 0x21b6b2a5b194a2b3b2a3ba93b941b921932121303210a397b496b3963296a295b184a2b3ba9395a264928192b162b9329132b29182914291932198702130) = box5674_0_gram35_run24 :=
  run_from_eq row5674Orientation.signs 8 23 0x21b6b2a5b194a2b3b2a3ba93b941b921932121303210a397b496b3963296a295b184a2b3ba9395a264928192b162b9329132b29182914291932198702130 box5674_0_gram35_run0_eq (run_from_eq row5674Orientation.signs 8 15 0x21b6b2a5b194a2b3b2a3ba93b941b921932121303210a397b496b3963296a295b184a2b3ba9395a264928192b162 box5674_0_gram35_run8_eq (run_from_eq row5674Orientation.signs 8 7 0x21b6b2a5b194a2b3b2a3ba93b941b921932121303210a397b496b3963296 box5674_0_gram35_run16_eq (box5674_0_gram35_run24_eq)))

def box5674_0_gram35 : Tree 12 := .close 31 0x21b6b2a5b194a2b3b2a3ba93b941b921932121303210a397b496b3963296a295b184a2b3ba9395a264928192b162b9329132b29182914291932198702130
private theorem box5674_0_gram35_checked : box5674_0_gram35.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram34_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram35_run (by decide +kernel)

private def box5674_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram34_right.bind (run row5674Orientation.signs 8 0x21b6b194b941b4966492b162b93242919321b2a3ba93a29391737163a3977693))).map Grid.toRows)
private def box5674_0_gram36_run0 : Option (Grid 12) := box5674_0_gram36_run0Rows.map Grid.ofRows
private theorem box5674_0_gram36_run0_eq : (box5674_0_gram34_right.bind (run row5674Orientation.signs 8 0x21b6b194b941b4966492b162b93242919321b2a3ba93a29391737163a3977693)) = box5674_0_gram36_run0 := by decide +kernel

private def box5674_0_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram36_run0.bind (run row5674Orientation.signs 8 0x21b6b194b941b4966492b162b9324291))).map Grid.toRows)
private def box5674_0_gram36_run8 : Option (Grid 12) := box5674_0_gram36_run8Rows.map Grid.ofRows
private theorem box5674_0_gram36_run8_eq : (box5674_0_gram36_run0.bind (run row5674Orientation.signs 8 0x21b6b194b941b4966492b162b9324291)) = box5674_0_gram36_run8 := by decide +kernel

private theorem box5674_0_gram36_run : box5674_0_gram34_right.bind (run row5674Orientation.signs 16 0x21b6b194b941b4966492b162b93242919321b2a3ba93a29391737163a3977693) = box5674_0_gram36_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x21b6b194b941b4966492b162b93242919321b2a3ba93a29391737163a3977693 box5674_0_gram36_run0_eq (box5674_0_gram36_run8_eq)

def box5674_0_gram36 : Tree 12 := .close 16 0x21b6b194b941b4966492b162b93242919321b2a3ba93a29391737163a3977693
private theorem box5674_0_gram36_checked : box5674_0_gram36.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box5674_0_gram36_run (by decide +kernel)

def box5674_0_gram34 : Tree 12 := .split 93 0xb496b3963296a2958294b194a2b39063804395a26492b93291324391b2918041932140213210429121303210a397b3963296b9329132932121303210329691329321213032103296b194a2b391329321213032103296b9329132b291932121303210329691329321213032103296b194932121303210329693214290b43021303210b39632969063b162b062b93291326032409190319321213032103296ba93a2939063b9329132932121303210a39732969132932121303210 7 9 (-132702028681120) box5674_0_gram35 box5674_0_gram36
private theorem box5674_0_gram34_checked : box5674_0_gram34.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram32_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram34_run box5674_0_gram34_left_eq box5674_0_gram34_right_eq box5674_0_gram35_checked box5674_0_gram36_checked

def box5674_0_gram32 : Tree 12 := .split 54 0x329691329031932121303210b3963296b2939063b9329132932121303210329691329321213032103296913293212130321032969132403193212130321032969132932121303210329691329321213032103296913243919321213032103296913293212130329693219132 7 9 (-156520458802562) box5674_0_gram33 box5674_0_gram34
private theorem box5674_0_gram32_checked : box5674_0_gram32.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram31_left = true :=
  Tree.checkToFrom_split_eq box5674_0_gram32_run box5674_0_gram32_left_eq box5674_0_gram32_right_eq box5674_0_gram33_checked box5674_0_gram34_checked

private def box5674_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram31_right.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b9326132903260324091926121303210b29390639362916290326032902121303296))).map Grid.toRows)
private def box5674_0_gram37_run0 : Option (Grid 12) := box5674_0_gram37_run0Rows.map Grid.ofRows
private theorem box5674_0_gram37_run0_eq : (box5674_0_gram31_right.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b9326132903260324091926121303210b29390639362916290326032902121303296)) = box5674_0_gram37_run0 := by decide +kernel

private def box5674_0_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram37_run0.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b9326132903260324091926121303210b293))).map Grid.toRows)
private def box5674_0_gram37_run8 : Option (Grid 12) := box5674_0_gram37_run8Rows.map Grid.ofRows
private theorem box5674_0_gram37_run8_eq : (box5674_0_gram37_run0.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b9326132903260324091926121303210b293)) = box5674_0_gram37_run8 := by decide +kernel

private def box5674_0_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram37_run8.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b932))).map Grid.toRows)
private def box5674_0_gram37_run16 : Option (Grid 12) := box5674_0_gram37_run16Rows.map Grid.ofRows
private theorem box5674_0_gram37_run16_eq : (box5674_0_gram37_run8.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b932)) = box5674_0_gram37_run16 := by decide +kernel

private def box5674_0_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram37_run16.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b4702130))).map Grid.toRows)
private def box5674_0_gram37_run24 : Option (Grid 12) := box5674_0_gram37_run24Rows.map Grid.ofRows
private theorem box5674_0_gram37_run24_eq : (box5674_0_gram37_run16.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b4702130)) = box5674_0_gram37_run24 := by decide +kernel

private def box5674_0_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram37_run24.bind (run row5674Orientation.signs 2 0xb1848192))).map Grid.toRows)
private def box5674_0_gram37_run32 : Option (Grid 12) := box5674_0_gram37_run32Rows.map Grid.ofRows
private theorem box5674_0_gram37_run32_eq : (box5674_0_gram37_run24.bind (run row5674Orientation.signs 2 0xb1848192)) = box5674_0_gram37_run32 := by decide +kernel

private theorem box5674_0_gram37_run : box5674_0_gram31_right.bind (run row5674Orientation.signs 34 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b9326132903260324091926121303210b29390639362916290326032902121303296) = box5674_0_gram37_run32 :=
  run_from_eq row5674Orientation.signs 8 26 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b9326132903260324091926121303210b29390639362916290326032902121303296 box5674_0_gram37_run0_eq (run_from_eq row5674Orientation.signs 8 18 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b9326132903260324091926121303210b293 box5674_0_gram37_run8_eq (run_from_eq row5674Orientation.signs 8 10 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b932 box5674_0_gram37_run16_eq (run_from_eq row5674Orientation.signs 8 2 0xb1848192b16291626132829182414290b4702130 box5674_0_gram37_run24_eq (box5674_0_gram37_run32_eq))))

def box5674_0_gram37 : Tree 12 := .close 34 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b9326132903260324091926121303210b29390639362916290326032902121303296
private theorem box5674_0_gram37_checked : box5674_0_gram37.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box5674_0_gram37_run (by decide +kernel)

def box5674_0_gram31 : Tree 12 := .split 1 0x8194 3 9 (-100521815635474) box5674_0_gram32 box5674_0_gram37
private theorem box5674_0_gram31_checked : box5674_0_gram31.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram31_run box5674_0_gram31_left_eq box5674_0_gram31_right_eq box5674_0_gram32_checked box5674_0_gram37_checked

def box5674_0_gram1 : Tree 12 := .split 19 0xb062723053203210b263506260322130321032612130321032612130321074a9326121303210 1 9 (104174294742136) box5674_0_gram2 box5674_0_gram31
theorem box5674_0_gram1_checked : box5674_0_gram1.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box5674_0_gram1_run box5674_0_gram1_left_eq box5674_0_gram1_right_eq box5674_0_gram2_checked box5674_0_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
