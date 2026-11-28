module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27074 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27074_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27074Pattern row27074Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27074_1_start : Option (Grid 12) := box27074_1_startRows.map Grid.ofRows
private theorem box27074_1_start_eq : (some (angleStart row27074Pattern row27074Cuts (204157319045446, 204526754952379))) = box27074_1_start := by decide +kernel

private def box27074_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_1_start.bind (run row27074Orientation.signs 7 0xa25332102150a043904150212150))).map Grid.toRows)
private def box27074_1_gram0_run0 : Option (Grid 12) := box27074_1_gram0_run0Rows.map Grid.ofRows
private theorem box27074_1_gram0_run0_eq : (box27074_1_start.bind (run row27074Orientation.signs 7 0xa25332102150a043904150212150)) = box27074_1_gram0_run0 := by decide +kernel

private theorem box27074_1_gram0_run : box27074_1_start.bind (run row27074Orientation.signs 7 0xa25332102150a043904150212150) = box27074_1_gram0_run0 :=
  box27074_1_gram0_run0_eq

private def box27074_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_1_gram0_run0 0 0 0 7 (109603744591009) false).map Grid.toRows)
private def box27074_1_gram0_left : Option (Grid 12) := box27074_1_gram0_leftRows.map Grid.ofRows
private theorem box27074_1_gram0_left_eq : splitChild? row27074Orientation.signs box27074_1_gram0_run0 0 0 0 7 (109603744591009) false = box27074_1_gram0_left := by decide +kernel

private def box27074_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_1_gram0_run0 0 0 0 7 (109603744591009) true).map Grid.toRows)
private def box27074_1_gram0_right : Option (Grid 12) := box27074_1_gram0_rightRows.map Grid.ofRows
private theorem box27074_1_gram0_right_eq : splitChild? row27074Orientation.signs box27074_1_gram0_run0 0 0 0 7 (109603744591009) true = box27074_1_gram0_right := by decide +kernel

private theorem box27074_1_gram1_run : box27074_1_gram0_left.bind (run row27074Orientation.signs 0 0x0) = box27074_1_gram0_left :=
  run_from_zero row27074Orientation.signs 0 box27074_1_gram0_left

private def box27074_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_1_gram0_left 0 0 4 7 (-109603744591010) false).map Grid.toRows)
private def box27074_1_gram1_left : Option (Grid 12) := box27074_1_gram1_leftRows.map Grid.ofRows
private theorem box27074_1_gram1_left_eq : splitChild? row27074Orientation.signs box27074_1_gram0_left 0 0 4 7 (-109603744591010) false = box27074_1_gram1_left := by decide +kernel

private def box27074_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_1_gram0_left 0 0 4 7 (-109603744591010) true).map Grid.toRows)
private def box27074_1_gram1_right : Option (Grid 12) := box27074_1_gram1_rightRows.map Grid.ofRows
private theorem box27074_1_gram1_right_eq : splitChild? row27074Orientation.signs box27074_1_gram0_left 0 0 4 7 (-109603744591010) true = box27074_1_gram1_right := by decide +kernel

private theorem box27074_1_gram2_run : box27074_1_gram1_left.bind (run row27074Orientation.signs 0 0x0) = box27074_1_gram1_left :=
  run_from_zero row27074Orientation.signs 0 box27074_1_gram1_left

private def box27074_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_1_gram1_left 0 0 0 7 (62142239410324) false).map Grid.toRows)
private def box27074_1_gram2_left : Option (Grid 12) := box27074_1_gram2_leftRows.map Grid.ofRows
private theorem box27074_1_gram2_left_eq : splitChild? row27074Orientation.signs box27074_1_gram1_left 0 0 0 7 (62142239410324) false = box27074_1_gram2_left := by decide +kernel

private def box27074_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_1_gram1_left 0 0 0 7 (62142239410324) true).map Grid.toRows)
private def box27074_1_gram2_right : Option (Grid 12) := box27074_1_gram2_rightRows.map Grid.ofRows
private theorem box27074_1_gram2_right_eq : splitChild? row27074Orientation.signs box27074_1_gram1_left 0 0 0 7 (62142239410324) true = box27074_1_gram2_right := by decide +kernel

private def box27074_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_1_gram2_left.bind (run row27074Orientation.signs 16 0xa542a570547074304230541042a732a770a4a074a573a2735073a07273407430))).map Grid.toRows)
private def box27074_1_gram3_run0 : Option (Grid 12) := box27074_1_gram3_run0Rows.map Grid.ofRows
private theorem box27074_1_gram3_run0_eq : (box27074_1_gram2_left.bind (run row27074Orientation.signs 16 0xa542a570547074304230541042a732a770a4a074a573a2735073a07273407430)) = box27074_1_gram3_run0 := by decide +kernel

private theorem box27074_1_gram3_run : box27074_1_gram2_left.bind (run row27074Orientation.signs 16 0xa542a570547074304230541042a732a770a4a074a573a2735073a07273407430) = box27074_1_gram3_run0 :=
  box27074_1_gram3_run0_eq

def box27074_1_gram3 : Tree 12 := .close 16 0xa542a570547074304230541042a732a770a4a074a573a2735073a07273407430
private theorem box27074_1_gram3_checked : box27074_1_gram3.checkToFrom row27074Orientation.signs (fun _ => false) box27074_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27074_1_gram3_run (by decide +kernel)

private def box27074_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_1_gram2_right.bind (run row27074Orientation.signs 2 0x70a4a072))).map Grid.toRows)
private def box27074_1_gram4_run0 : Option (Grid 12) := box27074_1_gram4_run0Rows.map Grid.ofRows
private theorem box27074_1_gram4_run0_eq : (box27074_1_gram2_right.bind (run row27074Orientation.signs 2 0x70a4a072)) = box27074_1_gram4_run0 := by decide +kernel

private theorem box27074_1_gram4_run : box27074_1_gram2_right.bind (run row27074Orientation.signs 2 0x70a4a072) = box27074_1_gram4_run0 :=
  box27074_1_gram4_run0_eq

def box27074_1_gram4 : Tree 12 := .close 2 0x70a4a072
private theorem box27074_1_gram4_checked : box27074_1_gram4.checkToFrom row27074Orientation.signs (fun _ => false) box27074_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box27074_1_gram4_run (by decide +kernel)

def box27074_1_gram2 : Tree 12 := .split 0 0x0 0 7 (62142239410324) box27074_1_gram3 box27074_1_gram4
private theorem box27074_1_gram2_checked : box27074_1_gram2.checkToFrom row27074Orientation.signs (fun _ => false) box27074_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27074_1_gram2_run box27074_1_gram2_left_eq box27074_1_gram2_right_eq box27074_1_gram3_checked box27074_1_gram4_checked

private theorem box27074_1_gram5_run : box27074_1_gram1_right.bind (run row27074Orientation.signs 0 0x0) = box27074_1_gram1_right :=
  run_from_zero row27074Orientation.signs 0 box27074_1_gram1_right

private def box27074_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_1_gram1_right 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27074_1_gram5_left : Option (Grid 12) := box27074_1_gram5_leftRows.map Grid.ofRows
private theorem box27074_1_gram5_left_eq : splitChild? row27074Orientation.signs box27074_1_gram1_right 0 0 4 7 (-62142239410325) false = box27074_1_gram5_left := by decide +kernel

private def box27074_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_1_gram1_right 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27074_1_gram5_right : Option (Grid 12) := box27074_1_gram5_rightRows.map Grid.ofRows
private theorem box27074_1_gram5_right_eq : splitChild? row27074Orientation.signs box27074_1_gram1_right 0 0 4 7 (-62142239410325) true = box27074_1_gram5_right := by decide +kernel

private def box27074_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_1_gram5_left.bind (run row27074Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box27074_1_gram6_run0 : Option (Grid 12) := box27074_1_gram6_run0Rows.map Grid.ofRows
private theorem box27074_1_gram6_run0_eq : (box27074_1_gram5_left.bind (run row27074Orientation.signs 1 0x42a7)) = box27074_1_gram6_run0 := by decide +kernel

private theorem box27074_1_gram6_run : box27074_1_gram5_left.bind (run row27074Orientation.signs 1 0x42a7) = box27074_1_gram6_run0 :=
  box27074_1_gram6_run0_eq

private def box27074_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_1_gram6_run0 0 0 0 7 (62142239410324) false).map Grid.toRows)
private def box27074_1_gram6_left : Option (Grid 12) := box27074_1_gram6_leftRows.map Grid.ofRows
private theorem box27074_1_gram6_left_eq : splitChild? row27074Orientation.signs box27074_1_gram6_run0 0 0 0 7 (62142239410324) false = box27074_1_gram6_left := by decide +kernel

private def box27074_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_1_gram6_run0 0 0 0 7 (62142239410324) true).map Grid.toRows)
private def box27074_1_gram6_right : Option (Grid 12) := box27074_1_gram6_rightRows.map Grid.ofRows
private theorem box27074_1_gram6_right_eq : splitChild? row27074Orientation.signs box27074_1_gram6_run0 0 0 0 7 (62142239410324) true = box27074_1_gram6_right := by decide +kernel

private def box27074_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_1_gram6_left.bind (run row27074Orientation.signs 8 0x40323241423132402130427032707340))).map Grid.toRows)
private def box27074_1_gram7_run0 : Option (Grid 12) := box27074_1_gram7_run0Rows.map Grid.ofRows
private theorem box27074_1_gram7_run0_eq : (box27074_1_gram6_left.bind (run row27074Orientation.signs 8 0x40323241423132402130427032707340)) = box27074_1_gram7_run0 := by decide +kernel

private theorem box27074_1_gram7_run : box27074_1_gram6_left.bind (run row27074Orientation.signs 8 0x40323241423132402130427032707340) = box27074_1_gram7_run0 :=
  box27074_1_gram7_run0_eq

def box27074_1_gram7 : Tree 12 := .close 8 0x40323241423132402130427032707340
private theorem box27074_1_gram7_checked : box27074_1_gram7.checkToFrom row27074Orientation.signs (fun _ => false) box27074_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box27074_1_gram7_run (by decide +kernel)

private def box27074_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_1_gram6_right.bind (run row27074Orientation.signs 2 0xa074a072))).map Grid.toRows)
private def box27074_1_gram8_run0 : Option (Grid 12) := box27074_1_gram8_run0Rows.map Grid.ofRows
private theorem box27074_1_gram8_run0_eq : (box27074_1_gram6_right.bind (run row27074Orientation.signs 2 0xa074a072)) = box27074_1_gram8_run0 := by decide +kernel

private theorem box27074_1_gram8_run : box27074_1_gram6_right.bind (run row27074Orientation.signs 2 0xa074a072) = box27074_1_gram8_run0 :=
  box27074_1_gram8_run0_eq

def box27074_1_gram8 : Tree 12 := .close 2 0xa074a072
private theorem box27074_1_gram8_checked : box27074_1_gram8.checkToFrom row27074Orientation.signs (fun _ => false) box27074_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box27074_1_gram8_run (by decide +kernel)

def box27074_1_gram6 : Tree 12 := .split 1 0x42a7 0 7 (62142239410324) box27074_1_gram7 box27074_1_gram8
private theorem box27074_1_gram6_checked : box27074_1_gram6.checkToFrom row27074Orientation.signs (fun _ => false) box27074_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box27074_1_gram6_run box27074_1_gram6_left_eq box27074_1_gram6_right_eq box27074_1_gram7_checked box27074_1_gram8_checked

private def box27074_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_1_gram5_right.bind (run row27074Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box27074_1_gram9_run0 : Option (Grid 12) := box27074_1_gram9_run0Rows.map Grid.ofRows
private theorem box27074_1_gram9_run0_eq : (box27074_1_gram5_right.bind (run row27074Orientation.signs 1 0x42a7)) = box27074_1_gram9_run0 := by decide +kernel

private theorem box27074_1_gram9_run : box27074_1_gram5_right.bind (run row27074Orientation.signs 1 0x42a7) = box27074_1_gram9_run0 :=
  box27074_1_gram9_run0_eq

private def box27074_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_1_gram9_run0 0 0 0 7 (62142239410324) false).map Grid.toRows)
private def box27074_1_gram9_left : Option (Grid 12) := box27074_1_gram9_leftRows.map Grid.ofRows
private theorem box27074_1_gram9_left_eq : splitChild? row27074Orientation.signs box27074_1_gram9_run0 0 0 0 7 (62142239410324) false = box27074_1_gram9_left := by decide +kernel

private def box27074_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_1_gram9_run0 0 0 0 7 (62142239410324) true).map Grid.toRows)
private def box27074_1_gram9_right : Option (Grid 12) := box27074_1_gram9_rightRows.map Grid.ofRows
private theorem box27074_1_gram9_right_eq : splitChild? row27074Orientation.signs box27074_1_gram9_run0 0 0 0 7 (62142239410324) true = box27074_1_gram9_right := by decide +kernel

private def box27074_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_1_gram9_left.bind (run row27074Orientation.signs 15 0x547074507430732054103210507450212130541050745471327073407140))).map Grid.toRows)
private def box27074_1_gram10_run0 : Option (Grid 12) := box27074_1_gram10_run0Rows.map Grid.ofRows
private theorem box27074_1_gram10_run0_eq : (box27074_1_gram9_left.bind (run row27074Orientation.signs 15 0x547074507430732054103210507450212130541050745471327073407140)) = box27074_1_gram10_run0 := by decide +kernel

private theorem box27074_1_gram10_run : box27074_1_gram9_left.bind (run row27074Orientation.signs 15 0x547074507430732054103210507450212130541050745471327073407140) = box27074_1_gram10_run0 :=
  box27074_1_gram10_run0_eq

def box27074_1_gram10 : Tree 12 := .close 15 0x547074507430732054103210507450212130541050745471327073407140
private theorem box27074_1_gram10_checked : box27074_1_gram10.checkToFrom row27074Orientation.signs (fun _ => false) box27074_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box27074_1_gram10_run (by decide +kernel)

private def box27074_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_1_gram9_right.bind (run row27074Orientation.signs 32 0x918798b597428532813282919781928142319821952153213240214082304230321085b995b8328792a64296a25398438291a9819281952185219321532184a093402140a5308230321085b964a995b8328792a6a2539843904380438291a981908142319821952185219321502184a032808270a94093402140a530321092a6a2539043a9628291a9819281908142319821932150212140a530321092a6a2538043a962a981928142319821502184a0827021404230321092a6a2538043a9814231982184a08270a140a5302130321092a68043a981a041502184a042a0a130213080a3a0728271327073407140))).map Grid.toRows)
private def box27074_1_gram11_run0 : Option (Grid 12) := box27074_1_gram11_run0Rows.map Grid.ofRows
private theorem box27074_1_gram11_run0_eq : (box27074_1_gram9_right.bind (run row27074Orientation.signs 32 0x918798b597428532813282919781928142319821952153213240214082304230321085b995b8328792a64296a25398438291a9819281952185219321532184a093402140a5308230321085b964a995b8328792a6a2539843904380438291a981908142319821952185219321502184a032808270a94093402140a530321092a6a2539043a9628291a9819281908142319821932150212140a530321092a6a2538043a962a981928142319821502184a0827021404230321092a6a2538043a9814231982184a08270a140a5302130321092a68043a981a041502184a042a0a130213080a3a0728271327073407140)) = box27074_1_gram11_run0 := by decide +kernel

private def box27074_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_1_gram11_run0.bind (run row27074Orientation.signs 32 0x918798b597428532813282919781928142319821952153213240214082304230321085b995b8328792a64296a25398438291a9819281952185219321532184a093402140a5308230321085b964a995b8328792a6a2539843904380438291a981908142319821952185219321502184a032808270a94093402140a530321092a6a2539043a9628291a9819281908142319821932150212140a530321092a6a2538043a962a9819281423198215021))).map Grid.toRows)
private def box27074_1_gram11_run32 : Option (Grid 12) := box27074_1_gram11_run32Rows.map Grid.ofRows
private theorem box27074_1_gram11_run32_eq : (box27074_1_gram11_run0.bind (run row27074Orientation.signs 32 0x918798b597428532813282919781928142319821952153213240214082304230321085b995b8328792a64296a25398438291a9819281952185219321532184a093402140a5308230321085b964a995b8328792a6a2539843904380438291a981908142319821952185219321502184a032808270a94093402140a530321092a6a2539043a9628291a9819281908142319821932150212140a530321092a6a2538043a962a9819281423198215021)) = box27074_1_gram11_run32 := by decide +kernel

private def box27074_1_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_1_gram11_run32.bind (run row27074Orientation.signs 32 0x918798b597428532813282919781928142319821952153213240214082304230321085b995b8328792a64296a25398438291a9819281952185219321532184a093402140a5308230321085b964a995b8328792a6a2539843904380438291a9819081423198219521852193215021))).map Grid.toRows)
private def box27074_1_gram11_run64 : Option (Grid 12) := box27074_1_gram11_run64Rows.map Grid.ofRows
private theorem box27074_1_gram11_run64_eq : (box27074_1_gram11_run32.bind (run row27074Orientation.signs 32 0x918798b597428532813282919781928142319821952153213240214082304230321085b995b8328792a64296a25398438291a9819281952185219321532184a093402140a5308230321085b964a995b8328792a6a2539843904380438291a9819081423198219521852193215021)) = box27074_1_gram11_run64 := by decide +kernel

private def box27074_1_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_1_gram11_run64.bind (run row27074Orientation.signs 23 0x918798b597428532813282919781928142319821952153213240214082304230321085b995b8328792a64296a253))).map Grid.toRows)
private def box27074_1_gram11_run96 : Option (Grid 12) := box27074_1_gram11_run96Rows.map Grid.ofRows
private theorem box27074_1_gram11_run96_eq : (box27074_1_gram11_run64.bind (run row27074Orientation.signs 23 0x918798b597428532813282919781928142319821952153213240214082304230321085b995b8328792a64296a253)) = box27074_1_gram11_run96 := by decide +kernel

private theorem box27074_1_gram11_run : box27074_1_gram9_right.bind (run row27074Orientation.signs 119 0x918798b597428532813282919781928142319821952153213240214082304230321085b995b8328792a64296a25398438291a9819281952185219321532184a093402140a5308230321085b964a995b8328792a6a2539843904380438291a981908142319821952185219321502184a032808270a94093402140a530321092a6a2539043a9628291a9819281908142319821932150212140a530321092a6a2538043a962a981928142319821502184a0827021404230321092a6a2538043a9814231982184a08270a140a5302130321092a68043a981a041502184a042a0a130213080a3a0728271327073407140) = box27074_1_gram11_run96 :=
  run_from_eq row27074Orientation.signs 32 87 0x918798b597428532813282919781928142319821952153213240214082304230321085b995b8328792a64296a25398438291a9819281952185219321532184a093402140a5308230321085b964a995b8328792a6a2539843904380438291a981908142319821952185219321502184a032808270a94093402140a530321092a6a2539043a9628291a9819281908142319821932150212140a530321092a6a2538043a962a981928142319821502184a0827021404230321092a6a2538043a9814231982184a08270a140a5302130321092a68043a981a041502184a042a0a130213080a3a0728271327073407140 box27074_1_gram11_run0_eq (run_from_eq row27074Orientation.signs 32 55 0x918798b597428532813282919781928142319821952153213240214082304230321085b995b8328792a64296a25398438291a9819281952185219321532184a093402140a5308230321085b964a995b8328792a6a2539843904380438291a981908142319821952185219321502184a032808270a94093402140a530321092a6a2539043a9628291a9819281908142319821932150212140a530321092a6a2538043a962a9819281423198215021 box27074_1_gram11_run32_eq (run_from_eq row27074Orientation.signs 32 23 0x918798b597428532813282919781928142319821952153213240214082304230321085b995b8328792a64296a25398438291a9819281952185219321532184a093402140a5308230321085b964a995b8328792a6a2539843904380438291a9819081423198219521852193215021 box27074_1_gram11_run64_eq (box27074_1_gram11_run96_eq)))

def box27074_1_gram11 : Tree 12 := .close 119 0x918798b597428532813282919781928142319821952153213240214082304230321085b995b8328792a64296a25398438291a9819281952185219321532184a093402140a5308230321085b964a995b8328792a6a2539843904380438291a981908142319821952185219321502184a032808270a94093402140a530321092a6a2539043a9628291a9819281908142319821932150212140a530321092a6a2538043a962a981928142319821502184a0827021404230321092a6a2538043a9814231982184a08270a140a5302130321092a68043a981a041502184a042a0a130213080a3a0728271327073407140
private theorem box27074_1_gram11_checked : box27074_1_gram11.checkToFrom row27074Orientation.signs (fun _ => false) box27074_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box27074_1_gram11_run (by decide +kernel)

def box27074_1_gram9 : Tree 12 := .split 1 0x42a7 0 7 (62142239410324) box27074_1_gram10 box27074_1_gram11
private theorem box27074_1_gram9_checked : box27074_1_gram9.checkToFrom row27074Orientation.signs (fun _ => false) box27074_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box27074_1_gram9_run box27074_1_gram9_left_eq box27074_1_gram9_right_eq box27074_1_gram10_checked box27074_1_gram11_checked

def box27074_1_gram5 : Tree 12 := .split 0 0x0 4 7 (-62142239410325) box27074_1_gram6 box27074_1_gram9
private theorem box27074_1_gram5_checked : box27074_1_gram5.checkToFrom row27074Orientation.signs (fun _ => false) box27074_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27074_1_gram5_run box27074_1_gram5_left_eq box27074_1_gram5_right_eq box27074_1_gram6_checked box27074_1_gram9_checked

def box27074_1_gram1 : Tree 12 := .split 0 0x0 4 7 (-109603744591010) box27074_1_gram2 box27074_1_gram5
private theorem box27074_1_gram1_checked : box27074_1_gram1.checkToFrom row27074Orientation.signs (fun _ => false) box27074_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27074_1_gram1_run box27074_1_gram1_left_eq box27074_1_gram1_right_eq box27074_1_gram2_checked box27074_1_gram5_checked

private def box27074_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_1_gram0_right.bind (run row27074Orientation.signs 5 0x84a0a13080a3a0727130))).map Grid.toRows)
private def box27074_1_gram12_run0 : Option (Grid 12) := box27074_1_gram12_run0Rows.map Grid.ofRows
private theorem box27074_1_gram12_run0_eq : (box27074_1_gram0_right.bind (run row27074Orientation.signs 5 0x84a0a13080a3a0727130)) = box27074_1_gram12_run0 := by decide +kernel

private theorem box27074_1_gram12_run : box27074_1_gram0_right.bind (run row27074Orientation.signs 5 0x84a0a13080a3a0727130) = box27074_1_gram12_run0 :=
  box27074_1_gram12_run0_eq

private def box27074_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_1_gram12_run0 0 0 4 7 (-109603744591010) false).map Grid.toRows)
private def box27074_1_gram12_left : Option (Grid 12) := box27074_1_gram12_leftRows.map Grid.ofRows
private theorem box27074_1_gram12_left_eq : splitChild? row27074Orientation.signs box27074_1_gram12_run0 0 0 4 7 (-109603744591010) false = box27074_1_gram12_left := by decide +kernel

private def box27074_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_1_gram12_run0 0 0 4 7 (-109603744591010) true).map Grid.toRows)
private def box27074_1_gram12_right : Option (Grid 12) := box27074_1_gram12_rightRows.map Grid.ofRows
private theorem box27074_1_gram12_right_eq : splitChild? row27074Orientation.signs box27074_1_gram12_run0 0 0 4 7 (-109603744591010) true = box27074_1_gram12_right := by decide +kernel

private def box27074_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_1_gram12_left.bind (run row27074Orientation.signs 27 0xa741748071808170a140741071a470a4a17480a3a083a0728072708184a07480a1808240713080a3a07270818271807184a742a771a4))).map Grid.toRows)
private def box27074_1_gram13_run0 : Option (Grid 12) := box27074_1_gram13_run0Rows.map Grid.ofRows
private theorem box27074_1_gram13_run0_eq : (box27074_1_gram12_left.bind (run row27074Orientation.signs 27 0xa741748071808170a140741071a470a4a17480a3a083a0728072708184a07480a1808240713080a3a07270818271807184a742a771a4)) = box27074_1_gram13_run0 := by decide +kernel

private theorem box27074_1_gram13_run : box27074_1_gram12_left.bind (run row27074Orientation.signs 27 0xa741748071808170a140741071a470a4a17480a3a083a0728072708184a07480a1808240713080a3a07270818271807184a742a771a4) = box27074_1_gram13_run0 :=
  box27074_1_gram13_run0_eq

def box27074_1_gram13 : Tree 12 := .close 27 0xa741748071808170a140741071a470a4a17480a3a083a0728072708184a07480a1808240713080a3a07270818271807184a742a771a4
private theorem box27074_1_gram13_checked : box27074_1_gram13.checkToFrom row27074Orientation.signs (fun _ => false) box27074_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box27074_1_gram13_run (by decide +kernel)

private theorem box27074_1_gram14_run : box27074_1_gram12_right.bind (run row27074Orientation.signs 0 0x0) = box27074_1_gram12_right :=
  run_from_zero row27074Orientation.signs 0 box27074_1_gram12_right

private def box27074_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_1_gram12_right 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27074_1_gram14_left : Option (Grid 12) := box27074_1_gram14_leftRows.map Grid.ofRows
private theorem box27074_1_gram14_left_eq : splitChild? row27074Orientation.signs box27074_1_gram12_right 0 0 4 7 (-62142239410325) false = box27074_1_gram14_left := by decide +kernel

private def box27074_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_1_gram12_right 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27074_1_gram14_right : Option (Grid 12) := box27074_1_gram14_rightRows.map Grid.ofRows
private theorem box27074_1_gram14_right_eq : splitChild? row27074Orientation.signs box27074_1_gram12_right 0 0 4 7 (-62142239410325) true = box27074_1_gram14_right := by decide +kernel

private def box27074_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_1_gram14_left.bind (run row27074Orientation.signs 11 0x8072829192a670a4a981a041a031a174a07270417140))).map Grid.toRows)
private def box27074_1_gram15_run0 : Option (Grid 12) := box27074_1_gram15_run0Rows.map Grid.ofRows
private theorem box27074_1_gram15_run0_eq : (box27074_1_gram14_left.bind (run row27074Orientation.signs 11 0x8072829192a670a4a981a041a031a174a07270417140)) = box27074_1_gram15_run0 := by decide +kernel

private theorem box27074_1_gram15_run : box27074_1_gram14_left.bind (run row27074Orientation.signs 11 0x8072829192a670a4a981a041a031a174a07270417140) = box27074_1_gram15_run0 :=
  box27074_1_gram15_run0_eq

def box27074_1_gram15 : Tree 12 := .close 11 0x8072829192a670a4a981a041a031a174a07270417140
private theorem box27074_1_gram15_checked : box27074_1_gram15.checkToFrom row27074Orientation.signs (fun _ => false) box27074_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box27074_1_gram15_run (by decide +kernel)

private def box27074_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_1_gram14_right.bind (run row27074Orientation.signs 32 0x8072829121808270813092a6804380728291a981982184a02180827092a6a2538043a981a57184a0a1403210a174a041218082707140a130a17480a3a07270417140))).map Grid.toRows)
private def box27074_1_gram16_run0 : Option (Grid 12) := box27074_1_gram16_run0Rows.map Grid.ofRows
private theorem box27074_1_gram16_run0_eq : (box27074_1_gram14_right.bind (run row27074Orientation.signs 32 0x8072829121808270813092a6804380728291a981982184a02180827092a6a2538043a981a57184a0a1403210a174a041218082707140a130a17480a3a07270417140)) = box27074_1_gram16_run0 := by decide +kernel

private def box27074_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_1_gram16_run0.bind (run row27074Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27074_1_gram16_run32 : Option (Grid 12) := box27074_1_gram16_run32Rows.map Grid.ofRows
private theorem box27074_1_gram16_run32_eq : (box27074_1_gram16_run0.bind (run row27074Orientation.signs 1 0x8072)) = box27074_1_gram16_run32 := by decide +kernel

private theorem box27074_1_gram16_run : box27074_1_gram14_right.bind (run row27074Orientation.signs 33 0x8072829121808270813092a6804380728291a981982184a02180827092a6a2538043a981a57184a0a1403210a174a041218082707140a130a17480a3a07270417140) = box27074_1_gram16_run32 :=
  run_from_eq row27074Orientation.signs 32 1 0x8072829121808270813092a6804380728291a981982184a02180827092a6a2538043a981a57184a0a1403210a174a041218082707140a130a17480a3a07270417140 box27074_1_gram16_run0_eq (box27074_1_gram16_run32_eq)

def box27074_1_gram16 : Tree 12 := .close 33 0x8072829121808270813092a6804380728291a981982184a02180827092a6a2538043a981a57184a0a1403210a174a041218082707140a130a17480a3a07270417140
private theorem box27074_1_gram16_checked : box27074_1_gram16.checkToFrom row27074Orientation.signs (fun _ => false) box27074_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box27074_1_gram16_run (by decide +kernel)

def box27074_1_gram14 : Tree 12 := .split 0 0x0 4 7 (-62142239410325) box27074_1_gram15 box27074_1_gram16
private theorem box27074_1_gram14_checked : box27074_1_gram14.checkToFrom row27074Orientation.signs (fun _ => false) box27074_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box27074_1_gram14_run box27074_1_gram14_left_eq box27074_1_gram14_right_eq box27074_1_gram15_checked box27074_1_gram16_checked

def box27074_1_gram12 : Tree 12 := .split 5 0x84a0a13080a3a0727130 4 7 (-109603744591010) box27074_1_gram13 box27074_1_gram14
private theorem box27074_1_gram12_checked : box27074_1_gram12.checkToFrom row27074Orientation.signs (fun _ => false) box27074_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27074_1_gram12_run box27074_1_gram12_left_eq box27074_1_gram12_right_eq box27074_1_gram13_checked box27074_1_gram14_checked

def box27074_1_gram0 : Tree 12 := .split 7 0xa25332102150a043904150212150 0 7 (109603744591009) box27074_1_gram1 box27074_1_gram12
private theorem box27074_1_gram0_checked : box27074_1_gram0.checkToFrom row27074Orientation.signs (fun _ => false) box27074_1_start = true :=
  Tree.checkToFrom_split_eq box27074_1_gram0_run box27074_1_gram0_left_eq box27074_1_gram0_right_eq box27074_1_gram1_checked box27074_1_gram12_checked

def box27074_1 : CoherenceTree 12 := .box box27074_1_gram0

theorem box27074_1_checked : box27074_1.withAngles row27074Pattern row27074Orientation.signs row27074Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27074Pattern) (s := row27074Orientation.signs) (cuts := row27074Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27074_1_gram0)
    box27074_1_start_eq box27074_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
