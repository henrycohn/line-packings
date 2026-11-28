module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29715 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29715_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29715Pattern row29715Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box29715_3_start : Option (Grid 12) := box29715_3_startRows.map Grid.ofRows
private theorem box29715_3_start_eq : (some (angleStart row29715Pattern row29715Cuts (205265626766245, 205635062673177))) = box29715_3_start := by decide +kernel

private def box29715_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_start.bind (run row29715Orientation.signs 10 0x21303210213032102130948673a550a4b891a470))).map Grid.toRows)
private def box29715_3_gram0_run0 : Option (Grid 12) := box29715_3_gram0_run0Rows.map Grid.ofRows
private theorem box29715_3_gram0_run0_eq : (box29715_3_start.bind (run row29715Orientation.signs 10 0x21303210213032102130948673a550a4b891a470)) = box29715_3_gram0_run0 := by decide +kernel

private theorem box29715_3_gram0_run : box29715_3_start.bind (run row29715Orientation.signs 10 0x21303210213032102130948673a550a4b891a470) = box29715_3_gram0_run0 :=
  box29715_3_gram0_run0_eq

private def box29715_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_3_gram0_run0 0 0 2 4 (-109742823255520) false).map Grid.toRows)
private def box29715_3_gram0_left : Option (Grid 12) := box29715_3_gram0_leftRows.map Grid.ofRows
private theorem box29715_3_gram0_left_eq : splitChild? row29715Orientation.signs box29715_3_gram0_run0 0 0 2 4 (-109742823255520) false = box29715_3_gram0_left := by decide +kernel

private def box29715_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_3_gram0_run0 0 0 2 4 (-109742823255520) true).map Grid.toRows)
private def box29715_3_gram0_right : Option (Grid 12) := box29715_3_gram0_rightRows.map Grid.ofRows
private theorem box29715_3_gram0_right_eq : splitChild? row29715Orientation.signs box29715_3_gram0_run0 0 0 2 4 (-109742823255520) true = box29715_3_gram0_right := by decide +kernel

private def box29715_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram0_left.bind (run row29715Orientation.signs 1 0x2140))).map Grid.toRows)
private def box29715_3_gram1_run0 : Option (Grid 12) := box29715_3_gram1_run0Rows.map Grid.ofRows
private theorem box29715_3_gram1_run0_eq : (box29715_3_gram0_left.bind (run row29715Orientation.signs 1 0x2140)) = box29715_3_gram1_run0 := by decide +kernel

private theorem box29715_3_gram1_run : box29715_3_gram0_left.bind (run row29715Orientation.signs 1 0x2140) = box29715_3_gram1_run0 :=
  box29715_3_gram1_run0_eq

private def box29715_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_3_gram1_run0 0 0 1 2 (78792187675605) false).map Grid.toRows)
private def box29715_3_gram1_left : Option (Grid 12) := box29715_3_gram1_leftRows.map Grid.ofRows
private theorem box29715_3_gram1_left_eq : splitChild? row29715Orientation.signs box29715_3_gram1_run0 0 0 1 2 (78792187675605) false = box29715_3_gram1_left := by decide +kernel

private def box29715_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_3_gram1_run0 0 0 1 2 (78792187675605) true).map Grid.toRows)
private def box29715_3_gram1_right : Option (Grid 12) := box29715_3_gram1_rightRows.map Grid.ofRows
private theorem box29715_3_gram1_right_eq : splitChild? row29715Orientation.signs box29715_3_gram1_run0 0 0 1 2 (78792187675605) true = box29715_3_gram1_right := by decide +kernel

private def box29715_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram1_left.bind (run row29715Orientation.signs 2 0xb2815241))).map Grid.toRows)
private def box29715_3_gram2_run0 : Option (Grid 12) := box29715_3_gram2_run0Rows.map Grid.ofRows
private theorem box29715_3_gram2_run0_eq : (box29715_3_gram1_left.bind (run row29715Orientation.signs 2 0xb2815241)) = box29715_3_gram2_run0 := by decide +kernel

private theorem box29715_3_gram2_run : box29715_3_gram1_left.bind (run row29715Orientation.signs 2 0xb2815241) = box29715_3_gram2_run0 :=
  box29715_3_gram2_run0_eq

private def box29715_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_3_gram2_run0 0 0 2 4 (-144476220122439) false).map Grid.toRows)
private def box29715_3_gram2_left : Option (Grid 12) := box29715_3_gram2_leftRows.map Grid.ofRows
private theorem box29715_3_gram2_left_eq : splitChild? row29715Orientation.signs box29715_3_gram2_run0 0 0 2 4 (-144476220122439) false = box29715_3_gram2_left := by decide +kernel

private def box29715_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_3_gram2_run0 0 0 2 4 (-144476220122439) true).map Grid.toRows)
private def box29715_3_gram2_right : Option (Grid 12) := box29715_3_gram2_rightRows.map Grid.ofRows
private theorem box29715_3_gram2_right_eq : splitChild? row29715Orientation.signs box29715_3_gram2_run0 0 0 2 4 (-144476220122439) true = box29715_3_gram2_right := by decide +kernel

private def box29715_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram2_left.bind (run row29715Orientation.signs 2 0x61426042))).map Grid.toRows)
private def box29715_3_gram3_run0 : Option (Grid 12) := box29715_3_gram3_run0Rows.map Grid.ofRows
private theorem box29715_3_gram3_run0_eq : (box29715_3_gram2_left.bind (run row29715Orientation.signs 2 0x61426042)) = box29715_3_gram3_run0 := by decide +kernel

private theorem box29715_3_gram3_run : box29715_3_gram2_left.bind (run row29715Orientation.signs 2 0x61426042) = box29715_3_gram3_run0 :=
  box29715_3_gram3_run0_eq

private def box29715_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_3_gram3_run0 0 0 1 2 (48348563801757) false).map Grid.toRows)
private def box29715_3_gram3_left : Option (Grid 12) := box29715_3_gram3_leftRows.map Grid.ofRows
private theorem box29715_3_gram3_left_eq : splitChild? row29715Orientation.signs box29715_3_gram3_run0 0 0 1 2 (48348563801757) false = box29715_3_gram3_left := by decide +kernel

private def box29715_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_3_gram3_run0 0 0 1 2 (48348563801757) true).map Grid.toRows)
private def box29715_3_gram3_right : Option (Grid 12) := box29715_3_gram3_rightRows.map Grid.ofRows
private theorem box29715_3_gram3_right_eq : splitChild? row29715Orientation.signs box29715_3_gram3_run0 0 0 1 2 (48348563801757) true = box29715_3_gram3_right := by decide +kernel

private def box29715_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram3_left.bind (run row29715Orientation.signs 32 0x83baa8b9b387839673a58375b365a8727352b891b781b82185215321b7a06320b0a7638752b6839673a532a5a275b265b1658154a253b0626152a942b291b78185215321631052b6a275b265b165768471828572715261528742b042b29192814251524183213210))).map Grid.toRows)
private def box29715_3_gram4_run0 : Option (Grid 12) := box29715_3_gram4_run0Rows.map Grid.ofRows
private theorem box29715_3_gram4_run0_eq : (box29715_3_gram3_left.bind (run row29715Orientation.signs 32 0x83baa8b9b387839673a58375b365a8727352b891b781b82185215321b7a06320b0a7638752b6839673a532a5a275b265b1658154a253b0626152a942b291b78185215321631052b6a275b265b165768471828572715261528742b042b29192814251524183213210)) = box29715_3_gram4_run0 := by decide +kernel

private def box29715_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram4_run0.bind (run row29715Orientation.signs 20 0x83baa8b9b387839673a58375b365a8727352b891b781b82185215321b7a06320b0a7638752b68396))).map Grid.toRows)
private def box29715_3_gram4_run32 : Option (Grid 12) := box29715_3_gram4_run32Rows.map Grid.ofRows
private theorem box29715_3_gram4_run32_eq : (box29715_3_gram4_run0.bind (run row29715Orientation.signs 20 0x83baa8b9b387839673a58375b365a8727352b891b781b82185215321b7a06320b0a7638752b68396)) = box29715_3_gram4_run32 := by decide +kernel

private theorem box29715_3_gram4_run : box29715_3_gram3_left.bind (run row29715Orientation.signs 52 0x83baa8b9b387839673a58375b365a8727352b891b781b82185215321b7a06320b0a7638752b6839673a532a5a275b265b1658154a253b0626152a942b291b78185215321631052b6a275b265b165768471828572715261528742b042b29192814251524183213210) = box29715_3_gram4_run32 :=
  run_from_eq row29715Orientation.signs 32 20 0x83baa8b9b387839673a58375b365a8727352b891b781b82185215321b7a06320b0a7638752b6839673a532a5a275b265b1658154a253b0626152a942b291b78185215321631052b6a275b265b165768471828572715261528742b042b29192814251524183213210 box29715_3_gram4_run0_eq (box29715_3_gram4_run32_eq)

def box29715_3_gram4 : Tree 12 := .close 52 0x83baa8b9b387839673a58375b365a8727352b891b781b82185215321b7a06320b0a7638752b6839673a532a5a275b265b1658154a253b0626152a942b291b78185215321631052b6a275b265b165768471828572715261528742b042b29192814251524183213210
private theorem box29715_3_gram4_checked : box29715_3_gram4.checkToFrom row29715Orientation.signs (fun _ => false) box29715_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box29715_3_gram4_run (by decide +kernel)

private def box29715_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram3_right.bind (run row29715Orientation.signs 3 0x753252413210))).map Grid.toRows)
private def box29715_3_gram5_run0 : Option (Grid 12) := box29715_3_gram5_run0Rows.map Grid.ofRows
private theorem box29715_3_gram5_run0_eq : (box29715_3_gram3_right.bind (run row29715Orientation.signs 3 0x753252413210)) = box29715_3_gram5_run0 := by decide +kernel

private theorem box29715_3_gram5_run : box29715_3_gram3_right.bind (run row29715Orientation.signs 3 0x753252413210) = box29715_3_gram5_run0 :=
  box29715_3_gram5_run0_eq

def box29715_3_gram5 : Tree 12 := .close 3 0x753252413210
private theorem box29715_3_gram5_checked : box29715_3_gram5.checkToFrom row29715Orientation.signs (fun _ => false) box29715_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box29715_3_gram5_run (by decide +kernel)

def box29715_3_gram3 : Tree 12 := .split 2 0x61426042 1 2 (48348563801757) box29715_3_gram4 box29715_3_gram5
private theorem box29715_3_gram3_checked : box29715_3_gram3.checkToFrom row29715Orientation.signs (fun _ => false) box29715_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box29715_3_gram3_run box29715_3_gram3_left_eq box29715_3_gram3_right_eq box29715_3_gram4_checked box29715_3_gram5_checked

private def box29715_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram2_right.bind (run row29715Orientation.signs 6 0xb26552b6b26552b6b2658742))).map Grid.toRows)
private def box29715_3_gram6_run0 : Option (Grid 12) := box29715_3_gram6_run0Rows.map Grid.ofRows
private theorem box29715_3_gram6_run0_eq : (box29715_3_gram2_right.bind (run row29715Orientation.signs 6 0xb26552b6b26552b6b2658742)) = box29715_3_gram6_run0 := by decide +kernel

private theorem box29715_3_gram6_run : box29715_3_gram2_right.bind (run row29715Orientation.signs 6 0xb26552b6b26552b6b2658742) = box29715_3_gram6_run0 :=
  box29715_3_gram6_run0_eq

private def box29715_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_3_gram6_run0 0 0 1 2 (48348563801757) false).map Grid.toRows)
private def box29715_3_gram6_left : Option (Grid 12) := box29715_3_gram6_leftRows.map Grid.ofRows
private theorem box29715_3_gram6_left_eq : splitChild? row29715Orientation.signs box29715_3_gram6_run0 0 0 1 2 (48348563801757) false = box29715_3_gram6_left := by decide +kernel

private def box29715_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_3_gram6_run0 0 0 1 2 (48348563801757) true).map Grid.toRows)
private def box29715_3_gram6_right : Option (Grid 12) := box29715_3_gram6_rightRows.map Grid.ofRows
private theorem box29715_3_gram6_right_eq : splitChild? row29715Orientation.signs box29715_3_gram6_run0 0 0 1 2 (48348563801757) true = box29715_3_gram6_right := by decide +kernel

private def box29715_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram6_left.bind (run row29715Orientation.signs 32 0x715475a371a37183876371437692639297827382438287428632813292b143a1928132814251a431832153212130632032bab3a852b6839673a5a275b365b2657584815497a3a183a25373824382a8728572a152a94287428532b891b291928132814251a831832153216320a8b9639852b6839673a532a5a275b2658154857287428532b29132814251b82183215321632052b6839632a5a275b265b165a2536192a152615292b1b29183215321632052b632a5a275b265b165a25361926152a94292b1b2916321532152b6b265b165615252b6a275b265602152b66192b29192813210))).map Grid.toRows)
private def box29715_3_gram7_run0 : Option (Grid 12) := box29715_3_gram7_run0Rows.map Grid.ofRows
private theorem box29715_3_gram7_run0_eq : (box29715_3_gram6_left.bind (run row29715Orientation.signs 32 0x715475a371a37183876371437692639297827382438287428632813292b143a1928132814251a431832153212130632032bab3a852b6839673a5a275b365b2657584815497a3a183a25373824382a8728572a152a94287428532b891b291928132814251a831832153216320a8b9639852b6839673a532a5a275b2658154857287428532b29132814251b82183215321632052b6839632a5a275b265b165a2536192a152615292b1b29183215321632052b632a5a275b265b165a25361926152a94292b1b2916321532152b6b265b165615252b6a275b265602152b66192b29192813210)) = box29715_3_gram7_run0 := by decide +kernel

private def box29715_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram7_run0.bind (run row29715Orientation.signs 32 0x715475a371a37183876371437692639297827382438287428632813292b143a1928132814251a431832153212130632032bab3a852b6839673a5a275b365b2657584815497a3a183a25373824382a8728572a152a94287428532b891b291928132814251a831832153216320a8b9639852b6839673a532a5a275b2658154857287428532b29132814251b82183215321632052b6839632a5a275b265b165a2536192a152))).map Grid.toRows)
private def box29715_3_gram7_run32 : Option (Grid 12) := box29715_3_gram7_run32Rows.map Grid.ofRows
private theorem box29715_3_gram7_run32_eq : (box29715_3_gram7_run0.bind (run row29715Orientation.signs 32 0x715475a371a37183876371437692639297827382438287428632813292b143a1928132814251a431832153212130632032bab3a852b6839673a5a275b365b2657584815497a3a183a25373824382a8728572a152a94287428532b891b291928132814251a831832153216320a8b9639852b6839673a532a5a275b2658154857287428532b29132814251b82183215321632052b6839632a5a275b265b165a2536192a152)) = box29715_3_gram7_run32 := by decide +kernel

private def box29715_3_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram7_run32.bind (run row29715Orientation.signs 32 0x715475a371a37183876371437692639297827382438287428632813292b143a1928132814251a431832153212130632032bab3a852b6839673a5a275b365b2657584815497a3a183a25373824382a8728572a152a94287428532b891b291928132814251))).map Grid.toRows)
private def box29715_3_gram7_run64 : Option (Grid 12) := box29715_3_gram7_run64Rows.map Grid.ofRows
private theorem box29715_3_gram7_run64_eq : (box29715_3_gram7_run32.bind (run row29715Orientation.signs 32 0x715475a371a37183876371437692639297827382438287428632813292b143a1928132814251a431832153212130632032bab3a852b6839673a5a275b365b2657584815497a3a183a25373824382a8728572a152a94287428532b891b291928132814251)) = box29715_3_gram7_run64 := by decide +kernel

private def box29715_3_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram7_run64.bind (run row29715Orientation.signs 18 0x715475a371a37183876371437692639297827382438287428632813292b143a192813281))).map Grid.toRows)
private def box29715_3_gram7_run96 : Option (Grid 12) := box29715_3_gram7_run96Rows.map Grid.ofRows
private theorem box29715_3_gram7_run96_eq : (box29715_3_gram7_run64.bind (run row29715Orientation.signs 18 0x715475a371a37183876371437692639297827382438287428632813292b143a192813281)) = box29715_3_gram7_run96 := by decide +kernel

private theorem box29715_3_gram7_run : box29715_3_gram6_left.bind (run row29715Orientation.signs 114 0x715475a371a37183876371437692639297827382438287428632813292b143a1928132814251a431832153212130632032bab3a852b6839673a5a275b365b2657584815497a3a183a25373824382a8728572a152a94287428532b891b291928132814251a831832153216320a8b9639852b6839673a532a5a275b2658154857287428532b29132814251b82183215321632052b6839632a5a275b265b165a2536192a152615292b1b29183215321632052b632a5a275b265b165a25361926152a94292b1b2916321532152b6b265b165615252b6a275b265602152b66192b29192813210) = box29715_3_gram7_run96 :=
  run_from_eq row29715Orientation.signs 32 82 0x715475a371a37183876371437692639297827382438287428632813292b143a1928132814251a431832153212130632032bab3a852b6839673a5a275b365b2657584815497a3a183a25373824382a8728572a152a94287428532b891b291928132814251a831832153216320a8b9639852b6839673a532a5a275b2658154857287428532b29132814251b82183215321632052b6839632a5a275b265b165a2536192a152615292b1b29183215321632052b632a5a275b265b165a25361926152a94292b1b2916321532152b6b265b165615252b6a275b265602152b66192b29192813210 box29715_3_gram7_run0_eq (run_from_eq row29715Orientation.signs 32 50 0x715475a371a37183876371437692639297827382438287428632813292b143a1928132814251a431832153212130632032bab3a852b6839673a5a275b365b2657584815497a3a183a25373824382a8728572a152a94287428532b891b291928132814251a831832153216320a8b9639852b6839673a532a5a275b2658154857287428532b29132814251b82183215321632052b6839632a5a275b265b165a2536192a152 box29715_3_gram7_run32_eq (run_from_eq row29715Orientation.signs 32 18 0x715475a371a37183876371437692639297827382438287428632813292b143a1928132814251a431832153212130632032bab3a852b6839673a5a275b365b2657584815497a3a183a25373824382a8728572a152a94287428532b891b291928132814251 box29715_3_gram7_run64_eq (box29715_3_gram7_run96_eq)))

def box29715_3_gram7 : Tree 12 := .close 114 0x715475a371a37183876371437692639297827382438287428632813292b143a1928132814251a431832153212130632032bab3a852b6839673a5a275b365b2657584815497a3a183a25373824382a8728572a152a94287428532b891b291928132814251a831832153216320a8b9639852b6839673a532a5a275b2658154857287428532b29132814251b82183215321632052b6839632a5a275b265b165a2536192a152615292b1b29183215321632052b632a5a275b265b165a25361926152a94292b1b2916321532152b6b265b165615252b6a275b265602152b66192b29192813210
private theorem box29715_3_gram7_checked : box29715_3_gram7.checkToFrom row29715Orientation.signs (fun _ => false) box29715_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box29715_3_gram7_run (by decide +kernel)

private def box29715_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram6_right.bind (run row29715Orientation.signs 7 0x4382837243727352524143213210))).map Grid.toRows)
private def box29715_3_gram8_run0 : Option (Grid 12) := box29715_3_gram8_run0Rows.map Grid.ofRows
private theorem box29715_3_gram8_run0_eq : (box29715_3_gram6_right.bind (run row29715Orientation.signs 7 0x4382837243727352524143213210)) = box29715_3_gram8_run0 := by decide +kernel

private theorem box29715_3_gram8_run : box29715_3_gram6_right.bind (run row29715Orientation.signs 7 0x4382837243727352524143213210) = box29715_3_gram8_run0 :=
  box29715_3_gram8_run0_eq

def box29715_3_gram8 : Tree 12 := .close 7 0x4382837243727352524143213210
private theorem box29715_3_gram8_checked : box29715_3_gram8.checkToFrom row29715Orientation.signs (fun _ => false) box29715_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box29715_3_gram8_run (by decide +kernel)

def box29715_3_gram6 : Tree 12 := .split 6 0xb26552b6b26552b6b2658742 1 2 (48348563801757) box29715_3_gram7 box29715_3_gram8
private theorem box29715_3_gram6_checked : box29715_3_gram6.checkToFrom row29715Orientation.signs (fun _ => false) box29715_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box29715_3_gram6_run box29715_3_gram6_left_eq box29715_3_gram6_right_eq box29715_3_gram7_checked box29715_3_gram8_checked

def box29715_3_gram2 : Tree 12 := .split 2 0xb2815241 2 4 (-144476220122439) box29715_3_gram3 box29715_3_gram6
private theorem box29715_3_gram2_checked : box29715_3_gram2.checkToFrom row29715Orientation.signs (fun _ => false) box29715_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box29715_3_gram2_run box29715_3_gram2_left_eq box29715_3_gram2_right_eq box29715_3_gram3_checked box29715_3_gram6_checked

private def box29715_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram1_right.bind (run row29715Orientation.signs 7 0x3182837287424251213052103210))).map Grid.toRows)
private def box29715_3_gram9_run0 : Option (Grid 12) := box29715_3_gram9_run0Rows.map Grid.ofRows
private theorem box29715_3_gram9_run0_eq : (box29715_3_gram1_right.bind (run row29715Orientation.signs 7 0x3182837287424251213052103210)) = box29715_3_gram9_run0 := by decide +kernel

private theorem box29715_3_gram9_run : box29715_3_gram1_right.bind (run row29715Orientation.signs 7 0x3182837287424251213052103210) = box29715_3_gram9_run0 :=
  box29715_3_gram9_run0_eq

def box29715_3_gram9 : Tree 12 := .close 7 0x3182837287424251213052103210
private theorem box29715_3_gram9_checked : box29715_3_gram9.checkToFrom row29715Orientation.signs (fun _ => false) box29715_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box29715_3_gram9_run (by decide +kernel)

def box29715_3_gram1 : Tree 12 := .split 1 0x2140 1 2 (78792187675605) box29715_3_gram2 box29715_3_gram9
private theorem box29715_3_gram1_checked : box29715_3_gram1.checkToFrom row29715Orientation.signs (fun _ => false) box29715_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box29715_3_gram1_run box29715_3_gram1_left_eq box29715_3_gram1_right_eq box29715_3_gram2_checked box29715_3_gram9_checked

private def box29715_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram0_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_3_gram10_run0 : Option (Grid 12) := box29715_3_gram10_run0Rows.map Grid.ofRows
private theorem box29715_3_gram10_run0_eq : (box29715_3_gram0_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_3_gram10_run0 := by decide +kernel

private theorem box29715_3_gram10_run : box29715_3_gram0_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_3_gram10_run0 :=
  box29715_3_gram10_run0_eq

private def box29715_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_3_gram10_run0 0 0 1 2 (84267444761791) false).map Grid.toRows)
private def box29715_3_gram10_left : Option (Grid 12) := box29715_3_gram10_leftRows.map Grid.ofRows
private theorem box29715_3_gram10_left_eq : splitChild? row29715Orientation.signs box29715_3_gram10_run0 0 0 1 2 (84267444761791) false = box29715_3_gram10_left := by decide +kernel

private def box29715_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_3_gram10_run0 0 0 1 2 (84267444761791) true).map Grid.toRows)
private def box29715_3_gram10_right : Option (Grid 12) := box29715_3_gram10_rightRows.map Grid.ofRows
private theorem box29715_3_gram10_right_eq : splitChild? row29715Orientation.signs box29715_3_gram10_run0 0 0 1 2 (84267444761791) true = box29715_3_gram10_right := by decide +kernel

private def box29715_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram10_left.bind (run row29715Orientation.signs 5 0x52b6b26552b6b2819281))).map Grid.toRows)
private def box29715_3_gram11_run0 : Option (Grid 12) := box29715_3_gram11_run0Rows.map Grid.ofRows
private theorem box29715_3_gram11_run0_eq : (box29715_3_gram10_left.bind (run row29715Orientation.signs 5 0x52b6b26552b6b2819281)) = box29715_3_gram11_run0 := by decide +kernel

private theorem box29715_3_gram11_run : box29715_3_gram10_left.bind (run row29715Orientation.signs 5 0x52b6b26552b6b2819281) = box29715_3_gram11_run0 :=
  box29715_3_gram11_run0_eq

private def box29715_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_3_gram11_run0 0 0 2 4 (-68289710927267) false).map Grid.toRows)
private def box29715_3_gram11_left : Option (Grid 12) := box29715_3_gram11_leftRows.map Grid.ofRows
private theorem box29715_3_gram11_left_eq : splitChild? row29715Orientation.signs box29715_3_gram11_run0 0 0 2 4 (-68289710927267) false = box29715_3_gram11_left := by decide +kernel

private def box29715_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_3_gram11_run0 0 0 2 4 (-68289710927267) true).map Grid.toRows)
private def box29715_3_gram11_right : Option (Grid 12) := box29715_3_gram11_rightRows.map Grid.ofRows
private theorem box29715_3_gram11_right_eq : splitChild? row29715Orientation.signs box29715_3_gram11_run0 0 0 2 4 (-68289710927267) true = box29715_3_gram11_right := by decide +kernel

private def box29715_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram11_left.bind (run row29715Orientation.signs 4 0x52b6b26552b6b265))).map Grid.toRows)
private def box29715_3_gram12_run0 : Option (Grid 12) := box29715_3_gram12_run0Rows.map Grid.ofRows
private theorem box29715_3_gram12_run0_eq : (box29715_3_gram11_left.bind (run row29715Orientation.signs 4 0x52b6b26552b6b265)) = box29715_3_gram12_run0 := by decide +kernel

private theorem box29715_3_gram12_run : box29715_3_gram11_left.bind (run row29715Orientation.signs 4 0x52b6b26552b6b265) = box29715_3_gram12_run0 :=
  box29715_3_gram12_run0_eq

private def box29715_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_3_gram12_run0 0 0 1 2 (51086192344850) false).map Grid.toRows)
private def box29715_3_gram12_left : Option (Grid 12) := box29715_3_gram12_leftRows.map Grid.ofRows
private theorem box29715_3_gram12_left_eq : splitChild? row29715Orientation.signs box29715_3_gram12_run0 0 0 1 2 (51086192344850) false = box29715_3_gram12_left := by decide +kernel

private def box29715_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_3_gram12_run0 0 0 1 2 (51086192344850) true).map Grid.toRows)
private def box29715_3_gram12_right : Option (Grid 12) := box29715_3_gram12_rightRows.map Grid.ofRows
private theorem box29715_3_gram12_right_eq : splitChild? row29715Orientation.signs box29715_3_gram12_run0 0 0 1 2 (51086192344850) true = box29715_3_gram12_right := by decide +kernel

private def box29715_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram12_left.bind (run row29715Orientation.signs 4 0x52b6b265b2815241))).map Grid.toRows)
private def box29715_3_gram13_run0 : Option (Grid 12) := box29715_3_gram13_run0Rows.map Grid.ofRows
private theorem box29715_3_gram13_run0_eq : (box29715_3_gram12_left.bind (run row29715Orientation.signs 4 0x52b6b265b2815241)) = box29715_3_gram13_run0 := by decide +kernel

private theorem box29715_3_gram13_run : box29715_3_gram12_left.bind (run row29715Orientation.signs 4 0x52b6b265b2815241) = box29715_3_gram13_run0 :=
  box29715_3_gram13_run0_eq

def box29715_3_gram13 : Tree 12 := .close 4 0x52b6b265b2815241
private theorem box29715_3_gram13_checked : box29715_3_gram13.checkToFrom row29715Orientation.signs (fun _ => false) box29715_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box29715_3_gram13_run (by decide +kernel)

private def box29715_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram12_right.bind (run row29715Orientation.signs 16 0x427342534372735243514251532152b673a5b26552737382b281832153213210))).map Grid.toRows)
private def box29715_3_gram14_run0 : Option (Grid 12) := box29715_3_gram14_run0Rows.map Grid.ofRows
private theorem box29715_3_gram14_run0_eq : (box29715_3_gram12_right.bind (run row29715Orientation.signs 16 0x427342534372735243514251532152b673a5b26552737382b281832153213210)) = box29715_3_gram14_run0 := by decide +kernel

private theorem box29715_3_gram14_run : box29715_3_gram12_right.bind (run row29715Orientation.signs 16 0x427342534372735243514251532152b673a5b26552737382b281832153213210) = box29715_3_gram14_run0 :=
  box29715_3_gram14_run0_eq

def box29715_3_gram14 : Tree 12 := .close 16 0x427342534372735243514251532152b673a5b26552737382b281832153213210
private theorem box29715_3_gram14_checked : box29715_3_gram14.checkToFrom row29715Orientation.signs (fun _ => false) box29715_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box29715_3_gram14_run (by decide +kernel)

def box29715_3_gram12 : Tree 12 := .split 4 0x52b6b26552b6b265 1 2 (51086192344850) box29715_3_gram13 box29715_3_gram14
private theorem box29715_3_gram12_checked : box29715_3_gram12.checkToFrom row29715Orientation.signs (fun _ => false) box29715_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box29715_3_gram12_run box29715_3_gram12_left_eq box29715_3_gram12_right_eq box29715_3_gram13_checked box29715_3_gram14_checked

private def box29715_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram11_right.bind (run row29715Orientation.signs 7 0x425152b6b2652194926452419421))).map Grid.toRows)
private def box29715_3_gram15_run0 : Option (Grid 12) := box29715_3_gram15_run0Rows.map Grid.ofRows
private theorem box29715_3_gram15_run0_eq : (box29715_3_gram11_right.bind (run row29715Orientation.signs 7 0x425152b6b2652194926452419421)) = box29715_3_gram15_run0 := by decide +kernel

private theorem box29715_3_gram15_run : box29715_3_gram11_right.bind (run row29715Orientation.signs 7 0x425152b6b2652194926452419421) = box29715_3_gram15_run0 :=
  box29715_3_gram15_run0_eq

def box29715_3_gram15 : Tree 12 := .close 7 0x425152b6b2652194926452419421
private theorem box29715_3_gram15_checked : box29715_3_gram15.checkToFrom row29715Orientation.signs (fun _ => false) box29715_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box29715_3_gram15_run (by decide +kernel)

def box29715_3_gram11 : Tree 12 := .split 5 0x52b6b26552b6b2819281 2 4 (-68289710927267) box29715_3_gram12 box29715_3_gram15
private theorem box29715_3_gram11_checked : box29715_3_gram11.checkToFrom row29715Orientation.signs (fun _ => false) box29715_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box29715_3_gram11_run box29715_3_gram11_left_eq box29715_3_gram11_right_eq box29715_3_gram12_checked box29715_3_gram15_checked

private def box29715_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_3_gram10_right.bind (run row29715Orientation.signs 8 0x82737382873283212130321021303210))).map Grid.toRows)
private def box29715_3_gram16_run0 : Option (Grid 12) := box29715_3_gram16_run0Rows.map Grid.ofRows
private theorem box29715_3_gram16_run0_eq : (box29715_3_gram10_right.bind (run row29715Orientation.signs 8 0x82737382873283212130321021303210)) = box29715_3_gram16_run0 := by decide +kernel

private theorem box29715_3_gram16_run : box29715_3_gram10_right.bind (run row29715Orientation.signs 8 0x82737382873283212130321021303210) = box29715_3_gram16_run0 :=
  box29715_3_gram16_run0_eq

def box29715_3_gram16 : Tree 12 := .close 8 0x82737382873283212130321021303210
private theorem box29715_3_gram16_checked : box29715_3_gram16.checkToFrom row29715Orientation.signs (fun _ => false) box29715_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box29715_3_gram16_run (by decide +kernel)

def box29715_3_gram10 : Tree 12 := .split 1 0x8742 1 2 (84267444761791) box29715_3_gram11 box29715_3_gram16
private theorem box29715_3_gram10_checked : box29715_3_gram10.checkToFrom row29715Orientation.signs (fun _ => false) box29715_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box29715_3_gram10_run box29715_3_gram10_left_eq box29715_3_gram10_right_eq box29715_3_gram11_checked box29715_3_gram16_checked

def box29715_3_gram0 : Tree 12 := .split 10 0x21303210213032102130948673a550a4b891a470 2 4 (-109742823255520) box29715_3_gram1 box29715_3_gram10
private theorem box29715_3_gram0_checked : box29715_3_gram0.checkToFrom row29715Orientation.signs (fun _ => false) box29715_3_start = true :=
  Tree.checkToFrom_split_eq box29715_3_gram0_run box29715_3_gram0_left_eq box29715_3_gram0_right_eq box29715_3_gram1_checked box29715_3_gram10_checked

def box29715_3 : CoherenceTree 12 := .box box29715_3_gram0

theorem box29715_3_checked : box29715_3.withAngles row29715Pattern row29715Orientation.signs row29715Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29715Pattern) (s := row29715Orientation.signs) (cuts := row29715Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box29715_3_gram0)
    box29715_3_start_eq box29715_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
