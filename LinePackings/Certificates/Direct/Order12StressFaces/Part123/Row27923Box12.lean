module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27923 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27923_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27923Pattern row27923Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27923_12_start : Option (Grid 12) := box27923_12_startRows.map Grid.ofRows
private theorem box27923_12_start_eq : (some (angleStart row27923Pattern row27923Cuts (208221114021707, 208590549928640))) = box27923_12_start := by decide +kernel

private def box27923_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_start.bind (run row27923Orientation.signs 5 0xb4817190b152b0527052))).map Grid.toRows)
private def box27923_12_gram0_run0 : Option (Grid 12) := box27923_12_gram0_run0Rows.map Grid.ofRows
private theorem box27923_12_gram0_run0_eq : (box27923_12_start.bind (run row27923Orientation.signs 5 0xb4817190b152b0527052)) = box27923_12_gram0_run0 := by decide +kernel

private theorem box27923_12_gram0_run : box27923_12_start.bind (run row27923Orientation.signs 5 0xb4817190b152b0527052) = box27923_12_gram0_run0 :=
  box27923_12_gram0_run0_eq

private def box27923_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram0_run0 0 0 3 7 (119042240937054) false).map Grid.toRows)
private def box27923_12_gram0_left : Option (Grid 12) := box27923_12_gram0_leftRows.map Grid.ofRows
private theorem box27923_12_gram0_left_eq : splitChild? row27923Orientation.signs box27923_12_gram0_run0 0 0 3 7 (119042240937054) false = box27923_12_gram0_left := by decide +kernel

private def box27923_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram0_run0 0 0 3 7 (119042240937054) true).map Grid.toRows)
private def box27923_12_gram0_right : Option (Grid 12) := box27923_12_gram0_rightRows.map Grid.ofRows
private theorem box27923_12_gram0_right_eq : splitChild? row27923Orientation.signs box27923_12_gram0_run0 0 0 3 7 (119042240937054) true = box27923_12_gram0_right := by decide +kernel

private theorem box27923_12_gram1_run : box27923_12_gram0_left.bind (run row27923Orientation.signs 0 0x0) = box27923_12_gram0_left :=
  run_from_zero row27923Orientation.signs 0 box27923_12_gram0_left

private def box27923_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram0_left 0 0 1 7 (-113087272507697) false).map Grid.toRows)
private def box27923_12_gram1_left : Option (Grid 12) := box27923_12_gram1_leftRows.map Grid.ofRows
private theorem box27923_12_gram1_left_eq : splitChild? row27923Orientation.signs box27923_12_gram0_left 0 0 1 7 (-113087272507697) false = box27923_12_gram1_left := by decide +kernel

private def box27923_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram0_left 0 0 1 7 (-113087272507697) true).map Grid.toRows)
private def box27923_12_gram1_right : Option (Grid 12) := box27923_12_gram1_rightRows.map Grid.ofRows
private theorem box27923_12_gram1_right_eq : splitChild? row27923Orientation.signs box27923_12_gram0_left 0 0 1 7 (-113087272507697) true = box27923_12_gram1_right := by decide +kernel

private def box27923_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram1_left.bind (run row27923Orientation.signs 11 0xb38282b1b2312130321032b8b28721b5b175b7818271))).map Grid.toRows)
private def box27923_12_gram2_run0 : Option (Grid 12) := box27923_12_gram2_run0Rows.map Grid.ofRows
private theorem box27923_12_gram2_run0_eq : (box27923_12_gram1_left.bind (run row27923Orientation.signs 11 0xb38282b1b2312130321032b8b28721b5b175b7818271)) = box27923_12_gram2_run0 := by decide +kernel

private theorem box27923_12_gram2_run : box27923_12_gram1_left.bind (run row27923Orientation.signs 11 0xb38282b1b2312130321032b8b28721b5b175b7818271) = box27923_12_gram2_run0 :=
  box27923_12_gram2_run0_eq

def box27923_12_gram2 : Tree 12 := .close 11 0xb38282b1b2312130321032b8b28721b5b175b7818271
private theorem box27923_12_gram2_checked : box27923_12_gram2.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box27923_12_gram2_run (by decide +kernel)

private theorem box27923_12_gram3_run : box27923_12_gram1_right.bind (run row27923Orientation.signs 0 0x0) = box27923_12_gram1_right :=
  run_from_zero row27923Orientation.signs 0 box27923_12_gram1_right

private def box27923_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram1_right 0 0 3 7 (74847429221411) false).map Grid.toRows)
private def box27923_12_gram3_left : Option (Grid 12) := box27923_12_gram3_leftRows.map Grid.ofRows
private theorem box27923_12_gram3_left_eq : splitChild? row27923Orientation.signs box27923_12_gram1_right 0 0 3 7 (74847429221411) false = box27923_12_gram3_left := by decide +kernel

private def box27923_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram1_right 0 0 3 7 (74847429221411) true).map Grid.toRows)
private def box27923_12_gram3_right : Option (Grid 12) := box27923_12_gram3_rightRows.map Grid.ofRows
private theorem box27923_12_gram3_right_eq : splitChild? row27923Orientation.signs box27923_12_gram1_right 0 0 3 7 (74847429221411) true = box27923_12_gram3_right := by decide +kernel

private def box27923_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram3_left.bind (run row27923Orientation.signs 16 0x71b4b398b475b783b9735471b398b973b398b97397b873b8b398b783b973b753))).map Grid.toRows)
private def box27923_12_gram4_run0 : Option (Grid 12) := box27923_12_gram4_run0Rows.map Grid.ofRows
private theorem box27923_12_gram4_run0_eq : (box27923_12_gram3_left.bind (run row27923Orientation.signs 16 0x71b4b398b475b783b9735471b398b973b398b97397b873b8b398b783b973b753)) = box27923_12_gram4_run0 := by decide +kernel

private theorem box27923_12_gram4_run : box27923_12_gram3_left.bind (run row27923Orientation.signs 16 0x71b4b398b475b783b9735471b398b973b398b97397b873b8b398b783b973b753) = box27923_12_gram4_run0 :=
  box27923_12_gram4_run0_eq

private def box27923_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram4_run0 0 0 1 7 (-74599790416969) false).map Grid.toRows)
private def box27923_12_gram4_left : Option (Grid 12) := box27923_12_gram4_leftRows.map Grid.ofRows
private theorem box27923_12_gram4_left_eq : splitChild? row27923Orientation.signs box27923_12_gram4_run0 0 0 1 7 (-74599790416969) false = box27923_12_gram4_left := by decide +kernel

private def box27923_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram4_run0 0 0 1 7 (-74599790416969) true).map Grid.toRows)
private def box27923_12_gram4_right : Option (Grid 12) := box27923_12_gram4_rightRows.map Grid.ofRows
private theorem box27923_12_gram4_right_eq : splitChild? row27923Orientation.signs box27923_12_gram4_run0 0 0 1 7 (-74599790416969) true = box27923_12_gram4_right := by decide +kernel

private def box27923_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram4_left.bind (run row27923Orientation.signs 32 0xb18771b5b17581937193b7839173b152b231b3212130321073b891b8b198b17581937193b783b2739173b75332b153212130321073b891b8b398b198b1758193b783b273b75332b1b981b23153212130321091b8b398b1988193b973b273917332b191302130321091b8b17521b3b783b273907332b170b1b031321021b5b175b273))).map Grid.toRows)
private def box27923_12_gram5_run0 : Option (Grid 12) := box27923_12_gram5_run0Rows.map Grid.ofRows
private theorem box27923_12_gram5_run0_eq : (box27923_12_gram4_left.bind (run row27923Orientation.signs 32 0xb18771b5b17581937193b7839173b152b231b3212130321073b891b8b198b17581937193b783b2739173b75332b153212130321073b891b8b398b198b1758193b783b273b75332b1b981b23153212130321091b8b398b1988193b973b273917332b191302130321091b8b17521b3b783b273907332b170b1b031321021b5b175b273)) = box27923_12_gram5_run0 := by decide +kernel

private def box27923_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram5_run0.bind (run row27923Orientation.signs 32 0xb18771b5b17581937193b7839173b152b231b3212130321073b891b8b198b17581937193b783b2739173b75332b153212130321073b891b8b398b198b1758193b783))).map Grid.toRows)
private def box27923_12_gram5_run32 : Option (Grid 12) := box27923_12_gram5_run32Rows.map Grid.ofRows
private theorem box27923_12_gram5_run32_eq : (box27923_12_gram5_run0.bind (run row27923Orientation.signs 32 0xb18771b5b17581937193b7839173b152b231b3212130321073b891b8b198b17581937193b783b2739173b75332b153212130321073b891b8b398b198b1758193b783)) = box27923_12_gram5_run32 := by decide +kernel

private def box27923_12_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram5_run32.bind (run row27923Orientation.signs 1 0xb187))).map Grid.toRows)
private def box27923_12_gram5_run64 : Option (Grid 12) := box27923_12_gram5_run64Rows.map Grid.ofRows
private theorem box27923_12_gram5_run64_eq : (box27923_12_gram5_run32.bind (run row27923Orientation.signs 1 0xb187)) = box27923_12_gram5_run64 := by decide +kernel

private theorem box27923_12_gram5_run : box27923_12_gram4_left.bind (run row27923Orientation.signs 65 0xb18771b5b17581937193b7839173b152b231b3212130321073b891b8b198b17581937193b783b2739173b75332b153212130321073b891b8b398b198b1758193b783b273b75332b1b981b23153212130321091b8b398b1988193b973b273917332b191302130321091b8b17521b3b783b273907332b170b1b031321021b5b175b273) = box27923_12_gram5_run64 :=
  run_from_eq row27923Orientation.signs 32 33 0xb18771b5b17581937193b7839173b152b231b3212130321073b891b8b198b17581937193b783b2739173b75332b153212130321073b891b8b398b198b1758193b783b273b75332b1b981b23153212130321091b8b398b1988193b973b273917332b191302130321091b8b17521b3b783b273907332b170b1b031321021b5b175b273 box27923_12_gram5_run0_eq (run_from_eq row27923Orientation.signs 32 1 0xb18771b5b17581937193b7839173b152b231b3212130321073b891b8b198b17581937193b783b2739173b75332b153212130321073b891b8b398b198b1758193b783 box27923_12_gram5_run32_eq (box27923_12_gram5_run64_eq))

def box27923_12_gram5 : Tree 12 := .close 65 0xb18771b5b17581937193b7839173b152b231b3212130321073b891b8b198b17581937193b783b2739173b75332b153212130321073b891b8b398b198b1758193b783b273b75332b1b981b23153212130321091b8b398b1988193b973b273917332b191302130321091b8b17521b3b783b273907332b170b1b031321021b5b175b273
private theorem box27923_12_gram5_checked : box27923_12_gram5.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27923_12_gram5_run (by decide +kernel)

private def box27923_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram4_right.bind (run row27923Orientation.signs 9 0x73b8b731b398b1757154b783b973b1735471))).map Grid.toRows)
private def box27923_12_gram6_run0 : Option (Grid 12) := box27923_12_gram6_run0Rows.map Grid.ofRows
private theorem box27923_12_gram6_run0_eq : (box27923_12_gram4_right.bind (run row27923Orientation.signs 9 0x73b8b731b398b1757154b783b973b1735471)) = box27923_12_gram6_run0 := by decide +kernel

private theorem box27923_12_gram6_run : box27923_12_gram4_right.bind (run row27923Orientation.signs 9 0x73b8b731b398b1757154b783b973b1735471) = box27923_12_gram6_run0 :=
  box27923_12_gram6_run0_eq

def box27923_12_gram6 : Tree 12 := .close 9 0x73b8b731b398b1757154b783b973b1735471
private theorem box27923_12_gram6_checked : box27923_12_gram6.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box27923_12_gram6_run (by decide +kernel)

def box27923_12_gram4 : Tree 12 := .split 16 0x71b4b398b475b783b9735471b398b973b398b97397b873b8b398b783b973b753 1 7 (-74599790416969) box27923_12_gram5 box27923_12_gram6
private theorem box27923_12_gram4_checked : box27923_12_gram4.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box27923_12_gram4_run box27923_12_gram4_left_eq box27923_12_gram4_right_eq box27923_12_gram5_checked box27923_12_gram6_checked

private theorem box27923_12_gram7_run : box27923_12_gram3_right.bind (run row27923Orientation.signs 0 0x0) = box27923_12_gram3_right :=
  run_from_zero row27923Orientation.signs 0 box27923_12_gram3_right

private def box27923_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram3_right 0 0 1 7 (-69837716996078) false).map Grid.toRows)
private def box27923_12_gram7_left : Option (Grid 12) := box27923_12_gram7_leftRows.map Grid.ofRows
private theorem box27923_12_gram7_left_eq : splitChild? row27923Orientation.signs box27923_12_gram3_right 0 0 1 7 (-69837716996078) false = box27923_12_gram7_left := by decide +kernel

private def box27923_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram3_right 0 0 1 7 (-69837716996078) true).map Grid.toRows)
private def box27923_12_gram7_right : Option (Grid 12) := box27923_12_gram7_rightRows.map Grid.ofRows
private theorem box27923_12_gram7_right_eq : splitChild? row27923Orientation.signs box27923_12_gram3_right 0 0 1 7 (-69837716996078) true = box27923_12_gram7_right := by decide +kernel

private def box27923_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram7_left.bind (run row27923Orientation.signs 5 0x92833210213032103271))).map Grid.toRows)
private def box27923_12_gram8_run0 : Option (Grid 12) := box27923_12_gram8_run0Rows.map Grid.ofRows
private theorem box27923_12_gram8_run0_eq : (box27923_12_gram7_left.bind (run row27923Orientation.signs 5 0x92833210213032103271)) = box27923_12_gram8_run0 := by decide +kernel

private theorem box27923_12_gram8_run : box27923_12_gram7_left.bind (run row27923Orientation.signs 5 0x92833210213032103271) = box27923_12_gram8_run0 :=
  box27923_12_gram8_run0_eq

private def box27923_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram8_run0 0 0 3 7 (96944835079232) false).map Grid.toRows)
private def box27923_12_gram8_left : Option (Grid 12) := box27923_12_gram8_leftRows.map Grid.ofRows
private theorem box27923_12_gram8_left_eq : splitChild? row27923Orientation.signs box27923_12_gram8_run0 0 0 3 7 (96944835079232) false = box27923_12_gram8_left := by decide +kernel

private def box27923_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram8_run0 0 0 3 7 (96944835079232) true).map Grid.toRows)
private def box27923_12_gram8_right : Option (Grid 12) := box27923_12_gram8_rightRows.map Grid.ofRows
private theorem box27923_12_gram8_right_eq : splitChild? row27923Orientation.signs box27923_12_gram8_run0 0 0 3 7 (96944835079232) true = box27923_12_gram8_right := by decide +kernel

private theorem box27923_12_gram9_run : box27923_12_gram8_left.bind (run row27923Orientation.signs 0 0x0) = box27923_12_gram8_left :=
  run_from_zero row27923Orientation.signs 0 box27923_12_gram8_left

private def box27923_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram8_left 0 0 1 7 (-91462494751888) false).map Grid.toRows)
private def box27923_12_gram9_left : Option (Grid 12) := box27923_12_gram9_leftRows.map Grid.ofRows
private theorem box27923_12_gram9_left_eq : splitChild? row27923Orientation.signs box27923_12_gram8_left 0 0 1 7 (-91462494751888) false = box27923_12_gram9_left := by decide +kernel

private def box27923_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram8_left 0 0 1 7 (-91462494751888) true).map Grid.toRows)
private def box27923_12_gram9_right : Option (Grid 12) := box27923_12_gram9_rightRows.map Grid.ofRows
private theorem box27923_12_gram9_right_eq : splitChild? row27923Orientation.signs box27923_12_gram8_left 0 0 1 7 (-91462494751888) true = box27923_12_gram9_right := by decide +kernel

private def box27923_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram9_left.bind (run row27923Orientation.signs 32 0xb175b783b283b1327032b32153215021213063203210b175b783b28321303210b398b973b75365b2605252718521532121303210b2832130321082732173547182713271))).map Grid.toRows)
private def box27923_12_gram10_run0 : Option (Grid 12) := box27923_12_gram10_run0Rows.map Grid.ofRows
private theorem box27923_12_gram10_run0_eq : (box27923_12_gram9_left.bind (run row27923Orientation.signs 32 0xb175b783b283b1327032b32153215021213063203210b175b783b28321303210b398b973b75365b2605252718521532121303210b2832130321082732173547182713271)) = box27923_12_gram10_run0 := by decide +kernel

private def box27923_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram10_run0.bind (run row27923Orientation.signs 2 0xb175b783))).map Grid.toRows)
private def box27923_12_gram10_run32 : Option (Grid 12) := box27923_12_gram10_run32Rows.map Grid.ofRows
private theorem box27923_12_gram10_run32_eq : (box27923_12_gram10_run0.bind (run row27923Orientation.signs 2 0xb175b783)) = box27923_12_gram10_run32 := by decide +kernel

private theorem box27923_12_gram10_run : box27923_12_gram9_left.bind (run row27923Orientation.signs 34 0xb175b783b283b1327032b32153215021213063203210b175b783b28321303210b398b973b75365b2605252718521532121303210b2832130321082732173547182713271) = box27923_12_gram10_run32 :=
  run_from_eq row27923Orientation.signs 32 2 0xb175b783b283b1327032b32153215021213063203210b175b783b28321303210b398b973b75365b2605252718521532121303210b2832130321082732173547182713271 box27923_12_gram10_run0_eq (box27923_12_gram10_run32_eq)

private def box27923_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram10_run32 0 0 3 7 (85896132150321) false).map Grid.toRows)
private def box27923_12_gram10_left : Option (Grid 12) := box27923_12_gram10_leftRows.map Grid.ofRows
private theorem box27923_12_gram10_left_eq : splitChild? row27923Orientation.signs box27923_12_gram10_run32 0 0 3 7 (85896132150321) false = box27923_12_gram10_left := by decide +kernel

private def box27923_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram10_run32 0 0 3 7 (85896132150321) true).map Grid.toRows)
private def box27923_12_gram10_right : Option (Grid 12) := box27923_12_gram10_rightRows.map Grid.ofRows
private theorem box27923_12_gram10_right_eq : splitChild? row27923Orientation.signs box27923_12_gram10_run32 0 0 3 7 (85896132150321) true = box27923_12_gram10_right := by decide +kernel

private def box27923_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram10_left.bind (run row27923Orientation.signs 32 0x709670b5609596a476b364b3b7839073b75363b260b296526352703232b170b150b1b051b231b031b32153219470435095b843b85287b4759475b175b783b2839673957385739273b75376b265b26352b15250b1b231b0314031b3215321435095b843b8b3875287b475b175b7839783b283857390735073b753b132b2317031b321))).map Grid.toRows)
private def box27923_12_gram11_run0 : Option (Grid 12) := box27923_12_gram11_run0Rows.map Grid.ofRows
private theorem box27923_12_gram11_run0_eq : (box27923_12_gram10_left.bind (run row27923Orientation.signs 32 0x709670b5609596a476b364b3b7839073b75363b260b296526352703232b170b150b1b051b231b031b32153219470435095b843b85287b4759475b175b783b2839673957385739273b75376b265b26352b15250b1b231b0314031b3215321435095b843b8b3875287b475b175b7839783b283857390735073b753b132b2317031b321)) = box27923_12_gram11_run0 := by decide +kernel

private def box27923_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram11_run0.bind (run row27923Orientation.signs 32 0x709670b5609596a476b364b3b7839073b75363b260b296526352703232b170b150b1b051b231b031b32153219470435095b843b85287b4759475b175b783b2839673))).map Grid.toRows)
private def box27923_12_gram11_run32 : Option (Grid 12) := box27923_12_gram11_run32Rows.map Grid.ofRows
private theorem box27923_12_gram11_run32_eq : (box27923_12_gram11_run0.bind (run row27923Orientation.signs 32 0x709670b5609596a476b364b3b7839073b75363b260b296526352703232b170b150b1b051b231b031b32153219470435095b843b85287b4759475b175b783b2839673)) = box27923_12_gram11_run32 := by decide +kernel

private def box27923_12_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram11_run32.bind (run row27923Orientation.signs 1 0x7096))).map Grid.toRows)
private def box27923_12_gram11_run64 : Option (Grid 12) := box27923_12_gram11_run64Rows.map Grid.ofRows
private theorem box27923_12_gram11_run64_eq : (box27923_12_gram11_run32.bind (run row27923Orientation.signs 1 0x7096)) = box27923_12_gram11_run64 := by decide +kernel

private theorem box27923_12_gram11_run : box27923_12_gram10_left.bind (run row27923Orientation.signs 65 0x709670b5609596a476b364b3b7839073b75363b260b296526352703232b170b150b1b051b231b031b32153219470435095b843b85287b4759475b175b783b2839673957385739273b75376b265b26352b15250b1b231b0314031b3215321435095b843b8b3875287b475b175b7839783b283857390735073b753b132b2317031b321) = box27923_12_gram11_run64 :=
  run_from_eq row27923Orientation.signs 32 33 0x709670b5609596a476b364b3b7839073b75363b260b296526352703232b170b150b1b051b231b031b32153219470435095b843b85287b4759475b175b783b2839673957385739273b75376b265b26352b15250b1b231b0314031b3215321435095b843b8b3875287b475b175b7839783b283857390735073b753b132b2317031b321 box27923_12_gram11_run0_eq (run_from_eq row27923Orientation.signs 32 1 0x709670b5609596a476b364b3b7839073b75363b260b296526352703232b170b150b1b051b231b031b32153219470435095b843b85287b4759475b175b783b2839673 box27923_12_gram11_run32_eq (box27923_12_gram11_run64_eq))

def box27923_12_gram11 : Tree 12 := .close 65 0x709670b5609596a476b364b3b7839073b75363b260b296526352703232b170b150b1b051b231b031b32153219470435095b843b85287b4759475b175b783b2839673957385739273b75376b265b26352b15250b1b231b0314031b3215321435095b843b8b3875287b475b175b7839783b283857390735073b753b132b2317031b321
private theorem box27923_12_gram11_checked : box27923_12_gram11.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box27923_12_gram11_run (by decide +kernel)

private def box27923_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram10_right.bind (run row27923Orientation.signs 32 0x926596a465b364b3928363b26352b475947565b3b783b28395739273b753b2536352547143715271b321532121306320321095b852879783b283857321736052b132713250323271))).map Grid.toRows)
private def box27923_12_gram12_run0 : Option (Grid 12) := box27923_12_gram12_run0Rows.map Grid.ofRows
private theorem box27923_12_gram12_run0_eq : (box27923_12_gram10_right.bind (run row27923Orientation.signs 32 0x926596a465b364b3928363b26352b475947565b3b783b28395739273b753b2536352547143715271b321532121306320321095b852879783b283857321736052b132713250323271)) = box27923_12_gram12_run0 := by decide +kernel

private def box27923_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram12_run0.bind (run row27923Orientation.signs 4 0x926596a465b364b3))).map Grid.toRows)
private def box27923_12_gram12_run32 : Option (Grid 12) := box27923_12_gram12_run32Rows.map Grid.ofRows
private theorem box27923_12_gram12_run32_eq : (box27923_12_gram12_run0.bind (run row27923Orientation.signs 4 0x926596a465b364b3)) = box27923_12_gram12_run32 := by decide +kernel

private theorem box27923_12_gram12_run : box27923_12_gram10_right.bind (run row27923Orientation.signs 36 0x926596a465b364b3928363b26352b475947565b3b783b28395739273b753b2536352547143715271b321532121306320321095b852879783b283857321736052b132713250323271) = box27923_12_gram12_run32 :=
  run_from_eq row27923Orientation.signs 32 4 0x926596a465b364b3928363b26352b475947565b3b783b28395739273b753b2536352547143715271b321532121306320321095b852879783b283857321736052b132713250323271 box27923_12_gram12_run0_eq (box27923_12_gram12_run32_eq)

def box27923_12_gram12 : Tree 12 := .close 36 0x926596a465b364b3928363b26352b475947565b3b783b28395739273b753b2536352547143715271b321532121306320321095b852879783b283857321736052b132713250323271
private theorem box27923_12_gram12_checked : box27923_12_gram12.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box27923_12_gram12_run (by decide +kernel)

def box27923_12_gram10 : Tree 12 := .split 34 0xb175b783b283b1327032b32153215021213063203210b175b783b28321303210b398b973b75365b2605252718521532121303210b2832130321082732173547182713271 3 7 (85896132150321) box27923_12_gram11 box27923_12_gram12
private theorem box27923_12_gram10_checked : box27923_12_gram10.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box27923_12_gram10_run box27923_12_gram10_left_eq box27923_12_gram10_right_eq box27923_12_gram11_checked box27923_12_gram12_checked

private def box27923_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram9_right.bind (run row27923Orientation.signs 6 0x95b39183b9738173b7535471))).map Grid.toRows)
private def box27923_12_gram13_run0 : Option (Grid 12) := box27923_12_gram13_run0Rows.map Grid.ofRows
private theorem box27923_12_gram13_run0_eq : (box27923_12_gram9_right.bind (run row27923Orientation.signs 6 0x95b39183b9738173b7535471)) = box27923_12_gram13_run0 := by decide +kernel

private theorem box27923_12_gram13_run : box27923_12_gram9_right.bind (run row27923Orientation.signs 6 0x95b39183b9738173b7535471) = box27923_12_gram13_run0 :=
  box27923_12_gram13_run0_eq

private def box27923_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram13_run0 0 0 3 7 (85896132150321) false).map Grid.toRows)
private def box27923_12_gram13_left : Option (Grid 12) := box27923_12_gram13_leftRows.map Grid.ofRows
private theorem box27923_12_gram13_left_eq : splitChild? row27923Orientation.signs box27923_12_gram13_run0 0 0 3 7 (85896132150321) false = box27923_12_gram13_left := by decide +kernel

private def box27923_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram13_run0 0 0 3 7 (85896132150321) true).map Grid.toRows)
private def box27923_12_gram13_right : Option (Grid 12) := box27923_12_gram13_rightRows.map Grid.ofRows
private theorem box27923_12_gram13_right_eq : splitChild? row27923Orientation.signs box27923_12_gram13_run0 0 0 3 7 (85896132150321) true = box27923_12_gram13_right := by decide +kernel

private def box27923_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram13_left.bind (run row27923Orientation.signs 22 0xb398b981b031b175b084b783b273b398b4759173b981b1984375b175b7839783917381738073b75353717031))).map Grid.toRows)
private def box27923_12_gram14_run0 : Option (Grid 12) := box27923_12_gram14_run0Rows.map Grid.ofRows
private theorem box27923_12_gram14_run0_eq : (box27923_12_gram13_left.bind (run row27923Orientation.signs 22 0xb398b981b031b175b084b783b273b398b4759173b981b1984375b175b7839783917381738073b75353717031)) = box27923_12_gram14_run0 := by decide +kernel

private theorem box27923_12_gram14_run : box27923_12_gram13_left.bind (run row27923Orientation.signs 22 0xb398b981b031b175b084b783b273b398b4759173b981b1984375b175b7839783917381738073b75353717031) = box27923_12_gram14_run0 :=
  box27923_12_gram14_run0_eq

private def box27923_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram14_run0 0 0 1 7 (-80650105873983) false).map Grid.toRows)
private def box27923_12_gram14_left : Option (Grid 12) := box27923_12_gram14_leftRows.map Grid.ofRows
private theorem box27923_12_gram14_left_eq : splitChild? row27923Orientation.signs box27923_12_gram14_run0 0 0 1 7 (-80650105873983) false = box27923_12_gram14_left := by decide +kernel

private def box27923_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram14_run0 0 0 1 7 (-80650105873983) true).map Grid.toRows)
private def box27923_12_gram14_right : Option (Grid 12) := box27923_12_gram14_rightRows.map Grid.ofRows
private theorem box27923_12_gram14_right_eq : splitChild? row27923Orientation.signs box27923_12_gram14_run0 0 0 1 7 (-80650105873983) true = box27923_12_gram14_right := by decide +kernel

private def box27923_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram14_left.bind (run row27923Orientation.signs 32 0x52a995b885b7a2b6ba84a574b783b2739273ba43a891a791a391a2919571847192713271b7312130321095b873b891b8a897b387b475b175a194a784a184b78391738173b75394718471547153714371327121b0))).map Grid.toRows)
private def box27923_12_gram15_run0 : Option (Grid 12) := box27923_12_gram15_run0Rows.map Grid.ofRows
private theorem box27923_12_gram15_run0_eq : (box27923_12_gram14_left.bind (run row27923Orientation.signs 32 0x52a995b885b7a2b6ba84a574b783b2739273ba43a891a791a391a2919571847192713271b7312130321095b873b891b8a897b387b475b175a194a784a184b78391738173b75394718471547153714371327121b0)) = box27923_12_gram15_run0 := by decide +kernel

private def box27923_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram15_run0.bind (run row27923Orientation.signs 10 0x52a995b885b7a2b6ba84a574b783b2739273ba43))).map Grid.toRows)
private def box27923_12_gram15_run32 : Option (Grid 12) := box27923_12_gram15_run32Rows.map Grid.ofRows
private theorem box27923_12_gram15_run32_eq : (box27923_12_gram15_run0.bind (run row27923Orientation.signs 10 0x52a995b885b7a2b6ba84a574b783b2739273ba43)) = box27923_12_gram15_run32 := by decide +kernel

private theorem box27923_12_gram15_run : box27923_12_gram14_left.bind (run row27923Orientation.signs 42 0x52a995b885b7a2b6ba84a574b783b2739273ba43a891a791a391a2919571847192713271b7312130321095b873b891b8a897b387b475b175a194a784a184b78391738173b75394718471547153714371327121b0) = box27923_12_gram15_run32 :=
  run_from_eq row27923Orientation.signs 32 10 0x52a995b885b7a2b6ba84a574b783b2739273ba43a891a791a391a2919571847192713271b7312130321095b873b891b8a897b387b475b175a194a784a184b78391738173b75394718471547153714371327121b0 box27923_12_gram15_run0_eq (box27923_12_gram15_run32_eq)

def box27923_12_gram15 : Tree 12 := .close 42 0x52a995b885b7a2b6ba84a574b783b2739273ba43a891a791a391a2919571847192713271b7312130321095b873b891b8a897b387b475b175a194a784a184b78391738173b75394718471547153714371327121b0
private theorem box27923_12_gram15_checked : box27923_12_gram15.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box27923_12_gram15_run (by decide +kernel)

private def box27923_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram14_right.bind (run row27923Orientation.signs 32 0x21a9a2b692a5a295ba84a574a274a17491b3b2739273a891a7918471b3719271b73142b021b0327095b891b8b19885b7b475b175a194a784a184b783b97391738173b073947184715471b371b7317031))).map Grid.toRows)
private def box27923_12_gram16_run0 : Option (Grid 12) := box27923_12_gram16_run0Rows.map Grid.ofRows
private theorem box27923_12_gram16_run0_eq : (box27923_12_gram14_right.bind (run row27923Orientation.signs 32 0x21a9a2b692a5a295ba84a574a274a17491b3b2739273a891a7918471b3719271b73142b021b0327095b891b8b19885b7b475b175a194a784a184b783b97391738173b073947184715471b371b7317031)) = box27923_12_gram16_run0 := by decide +kernel

private def box27923_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram16_run0.bind (run row27923Orientation.signs 8 0x21a9a2b692a5a295ba84a574a274a174))).map Grid.toRows)
private def box27923_12_gram16_run32 : Option (Grid 12) := box27923_12_gram16_run32Rows.map Grid.ofRows
private theorem box27923_12_gram16_run32_eq : (box27923_12_gram16_run0.bind (run row27923Orientation.signs 8 0x21a9a2b692a5a295ba84a574a274a174)) = box27923_12_gram16_run32 := by decide +kernel

private theorem box27923_12_gram16_run : box27923_12_gram14_right.bind (run row27923Orientation.signs 40 0x21a9a2b692a5a295ba84a574a274a17491b3b2739273a891a7918471b3719271b73142b021b0327095b891b8b19885b7b475b175a194a784a184b783b97391738173b073947184715471b371b7317031) = box27923_12_gram16_run32 :=
  run_from_eq row27923Orientation.signs 32 8 0x21a9a2b692a5a295ba84a574a274a17491b3b2739273a891a7918471b3719271b73142b021b0327095b891b8b19885b7b475b175a194a784a184b783b97391738173b073947184715471b371b7317031 box27923_12_gram16_run0_eq (box27923_12_gram16_run32_eq)

def box27923_12_gram16 : Tree 12 := .close 40 0x21a9a2b692a5a295ba84a574a274a17491b3b2739273a891a7918471b3719271b73142b021b0327095b891b8b19885b7b475b175a194a784a184b783b97391738173b073947184715471b371b7317031
private theorem box27923_12_gram16_checked : box27923_12_gram16.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box27923_12_gram16_run (by decide +kernel)

def box27923_12_gram14 : Tree 12 := .split 22 0xb398b981b031b175b084b783b273b398b4759173b981b1984375b175b7839783917381738073b75353717031 1 7 (-80650105873983) box27923_12_gram15 box27923_12_gram16
private theorem box27923_12_gram14_checked : box27923_12_gram14.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box27923_12_gram14_run box27923_12_gram14_left_eq box27923_12_gram14_right_eq box27923_12_gram15_checked box27923_12_gram16_checked

private def box27923_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram13_right.bind (run row27923Orientation.signs 22 0x827343503210b398b973213032104251502121303210b398917321303210b7839783b9732173b75353713271))).map Grid.toRows)
private def box27923_12_gram17_run0 : Option (Grid 12) := box27923_12_gram17_run0Rows.map Grid.ofRows
private theorem box27923_12_gram17_run0_eq : (box27923_12_gram13_right.bind (run row27923Orientation.signs 22 0x827343503210b398b973213032104251502121303210b398917321303210b7839783b9732173b75353713271)) = box27923_12_gram17_run0 := by decide +kernel

private theorem box27923_12_gram17_run : box27923_12_gram13_right.bind (run row27923Orientation.signs 22 0x827343503210b398b973213032104251502121303210b398917321303210b7839783b9732173b75353713271) = box27923_12_gram17_run0 :=
  box27923_12_gram17_run0_eq

private def box27923_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram17_run0 0 0 1 7 (-80650105873983) false).map Grid.toRows)
private def box27923_12_gram17_left : Option (Grid 12) := box27923_12_gram17_leftRows.map Grid.ofRows
private theorem box27923_12_gram17_left_eq : splitChild? row27923Orientation.signs box27923_12_gram17_run0 0 0 1 7 (-80650105873983) false = box27923_12_gram17_left := by decide +kernel

private def box27923_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram17_run0 0 0 1 7 (-80650105873983) true).map Grid.toRows)
private def box27923_12_gram17_right : Option (Grid 12) := box27923_12_gram17_rightRows.map Grid.ofRows
private theorem box27923_12_gram17_right_eq : splitChild? row27923Orientation.signs box27923_12_gram17_run0 0 0 1 7 (-80650105873983) true = box27923_12_gram17_right := by decide +kernel

private def box27923_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram17_left.bind (run row27923Orientation.signs 32 0x21a9a2b6a1749273b253ba43a352a791527121303210a395a295b475a574a174b783a79121303210b398a174b973a791a394a194a784a184b7839471847192712130957391738173b7535471537143713271))).map Grid.toRows)
private def box27923_12_gram18_run0 : Option (Grid 12) := box27923_12_gram18_run0Rows.map Grid.ofRows
private theorem box27923_12_gram18_run0_eq : (box27923_12_gram17_left.bind (run row27923Orientation.signs 32 0x21a9a2b6a1749273b253ba43a352a791527121303210a395a295b475a574a174b783a79121303210b398a174b973a791a394a194a784a184b7839471847192712130957391738173b7535471537143713271)) = box27923_12_gram18_run0 := by decide +kernel

private def box27923_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram18_run0.bind (run row27923Orientation.signs 9 0x21a9a2b6a1749273b253ba43a352a7915271))).map Grid.toRows)
private def box27923_12_gram18_run32 : Option (Grid 12) := box27923_12_gram18_run32Rows.map Grid.ofRows
private theorem box27923_12_gram18_run32_eq : (box27923_12_gram18_run0.bind (run row27923Orientation.signs 9 0x21a9a2b6a1749273b253ba43a352a7915271)) = box27923_12_gram18_run32 := by decide +kernel

private theorem box27923_12_gram18_run : box27923_12_gram17_left.bind (run row27923Orientation.signs 41 0x21a9a2b6a1749273b253ba43a352a791527121303210a395a295b475a574a174b783a79121303210b398a174b973a791a394a194a784a184b7839471847192712130957391738173b7535471537143713271) = box27923_12_gram18_run32 :=
  run_from_eq row27923Orientation.signs 32 9 0x21a9a2b6a1749273b253ba43a352a791527121303210a395a295b475a574a174b783a79121303210b398a174b973a791a394a194a784a184b7839471847192712130957391738173b7535471537143713271 box27923_12_gram18_run0_eq (box27923_12_gram18_run32_eq)

def box27923_12_gram18 : Tree 12 := .close 41 0x21a9a2b6a1749273b253ba43a352a791527121303210a395a295b475a574a174b783a79121303210b398a174b973a791a394a194a784a184b7839471847192712130957391738173b7535471537143713271
private theorem box27923_12_gram18_checked : box27923_12_gram18.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box27923_12_gram18_run (by decide +kernel)

private def box27923_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram17_right.bind (run row27923Orientation.signs 32 0x321021a932b7a2b6b2a692a5a574b2739273ba43ba62a352a781a281827121303210b39852973297a2b6b2a692a5a395b475a574a174b783b973b273ba43ba62a352a891a791a781a2812130b39852973297a2b6b2a692a5a395b475a574a174b783b973b273ba43a352a891a791b398a395b475a574a274a174b783b973a791b398a194a784a184b783b973957194718471b3989475b783b973957391738173b75354715371437192714271))).map Grid.toRows)
private def box27923_12_gram19_run0 : Option (Grid 12) := box27923_12_gram19_run0Rows.map Grid.ofRows
private theorem box27923_12_gram19_run0_eq : (box27923_12_gram17_right.bind (run row27923Orientation.signs 32 0x321021a932b7a2b6b2a692a5a574b2739273ba43ba62a352a781a281827121303210b39852973297a2b6b2a692a5a395b475a574a174b783b973b273ba43ba62a352a891a791a781a2812130b39852973297a2b6b2a692a5a395b475a574a174b783b973b273ba43a352a891a791b398a395b475a574a274a174b783b973a791b398a194a784a184b783b973957194718471b3989475b783b973957391738173b75354715371437192714271)) = box27923_12_gram19_run0 := by decide +kernel

private def box27923_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram19_run0.bind (run row27923Orientation.signs 32 0x321021a932b7a2b6b2a692a5a574b2739273ba43ba62a352a781a281827121303210b39852973297a2b6b2a692a5a395b475a574a174b783b973b273ba43ba62a352a891a791a781a2812130b39852973297a2b6b2a692a5a395b475a574a174b783b973b273ba43a352a891))).map Grid.toRows)
private def box27923_12_gram19_run32 : Option (Grid 12) := box27923_12_gram19_run32Rows.map Grid.ofRows
private theorem box27923_12_gram19_run32_eq : (box27923_12_gram19_run0.bind (run row27923Orientation.signs 32 0x321021a932b7a2b6b2a692a5a574b2739273ba43ba62a352a781a281827121303210b39852973297a2b6b2a692a5a395b475a574a174b783b973b273ba43ba62a352a891a791a781a2812130b39852973297a2b6b2a692a5a395b475a574a174b783b973b273ba43a352a891)) = box27923_12_gram19_run32 := by decide +kernel

private def box27923_12_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram19_run32.bind (run row27923Orientation.signs 22 0x321021a932b7a2b6b2a692a5a574b2739273ba43ba62a352a781a281827121303210b39852973297a2b6b2a6))).map Grid.toRows)
private def box27923_12_gram19_run64 : Option (Grid 12) := box27923_12_gram19_run64Rows.map Grid.ofRows
private theorem box27923_12_gram19_run64_eq : (box27923_12_gram19_run32.bind (run row27923Orientation.signs 22 0x321021a932b7a2b6b2a692a5a574b2739273ba43ba62a352a781a281827121303210b39852973297a2b6b2a6)) = box27923_12_gram19_run64 := by decide +kernel

private theorem box27923_12_gram19_run : box27923_12_gram17_right.bind (run row27923Orientation.signs 86 0x321021a932b7a2b6b2a692a5a574b2739273ba43ba62a352a781a281827121303210b39852973297a2b6b2a692a5a395b475a574a174b783b973b273ba43ba62a352a891a791a781a2812130b39852973297a2b6b2a692a5a395b475a574a174b783b973b273ba43a352a891a791b398a395b475a574a274a174b783b973a791b398a194a784a184b783b973957194718471b3989475b783b973957391738173b75354715371437192714271) = box27923_12_gram19_run64 :=
  run_from_eq row27923Orientation.signs 32 54 0x321021a932b7a2b6b2a692a5a574b2739273ba43ba62a352a781a281827121303210b39852973297a2b6b2a692a5a395b475a574a174b783b973b273ba43ba62a352a891a791a781a2812130b39852973297a2b6b2a692a5a395b475a574a174b783b973b273ba43a352a891a791b398a395b475a574a274a174b783b973a791b398a194a784a184b783b973957194718471b3989475b783b973957391738173b75354715371437192714271 box27923_12_gram19_run0_eq (run_from_eq row27923Orientation.signs 32 22 0x321021a932b7a2b6b2a692a5a574b2739273ba43ba62a352a781a281827121303210b39852973297a2b6b2a692a5a395b475a574a174b783b973b273ba43ba62a352a891a791a781a2812130b39852973297a2b6b2a692a5a395b475a574a174b783b973b273ba43a352a891 box27923_12_gram19_run32_eq (box27923_12_gram19_run64_eq))

def box27923_12_gram19 : Tree 12 := .close 86 0x321021a932b7a2b6b2a692a5a574b2739273ba43ba62a352a781a281827121303210b39852973297a2b6b2a692a5a395b475a574a174b783b973b273ba43ba62a352a891a791a781a2812130b39852973297a2b6b2a692a5a395b475a574a174b783b973b273ba43a352a891a791b398a395b475a574a274a174b783b973a791b398a194a784a184b783b973957194718471b3989475b783b973957391738173b75354715371437192714271
private theorem box27923_12_gram19_checked : box27923_12_gram19.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box27923_12_gram19_run (by decide +kernel)

def box27923_12_gram17 : Tree 12 := .split 22 0x827343503210b398b973213032104251502121303210b398917321303210b7839783b9732173b75353713271 1 7 (-80650105873983) box27923_12_gram18 box27923_12_gram19
private theorem box27923_12_gram17_checked : box27923_12_gram17.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box27923_12_gram17_run box27923_12_gram17_left_eq box27923_12_gram17_right_eq box27923_12_gram18_checked box27923_12_gram19_checked

def box27923_12_gram13 : Tree 12 := .split 6 0x95b39183b9738173b7535471 3 7 (85896132150321) box27923_12_gram14 box27923_12_gram17
private theorem box27923_12_gram13_checked : box27923_12_gram13.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box27923_12_gram13_run box27923_12_gram13_left_eq box27923_12_gram13_right_eq box27923_12_gram14_checked box27923_12_gram17_checked

def box27923_12_gram9 : Tree 12 := .split 0 0x0 1 7 (-91462494751888) box27923_12_gram10 box27923_12_gram13
private theorem box27923_12_gram9_checked : box27923_12_gram9.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box27923_12_gram9_run box27923_12_gram9_left_eq box27923_12_gram9_right_eq box27923_12_gram10_checked box27923_12_gram13_checked

private def box27923_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram8_right.bind (run row27923Orientation.signs 17 0x32107032425121303210957254712130927332109283502121303210978321733271))).map Grid.toRows)
private def box27923_12_gram20_run0 : Option (Grid 12) := box27923_12_gram20_run0Rows.map Grid.ofRows
private theorem box27923_12_gram20_run0_eq : (box27923_12_gram8_right.bind (run row27923Orientation.signs 17 0x32107032425121303210957254712130927332109283502121303210978321733271)) = box27923_12_gram20_run0 := by decide +kernel

private theorem box27923_12_gram20_run : box27923_12_gram8_right.bind (run row27923Orientation.signs 17 0x32107032425121303210957254712130927332109283502121303210978321733271) = box27923_12_gram20_run0 :=
  box27923_12_gram20_run0_eq

private def box27923_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram20_run0 0 0 1 7 (-89016223272632) false).map Grid.toRows)
private def box27923_12_gram20_left : Option (Grid 12) := box27923_12_gram20_leftRows.map Grid.ofRows
private theorem box27923_12_gram20_left_eq : splitChild? row27923Orientation.signs box27923_12_gram20_run0 0 0 1 7 (-89016223272632) false = box27923_12_gram20_left := by decide +kernel

private def box27923_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram20_run0 0 0 1 7 (-89016223272632) true).map Grid.toRows)
private def box27923_12_gram20_right : Option (Grid 12) := box27923_12_gram20_rightRows.map Grid.ofRows
private theorem box27923_12_gram20_right_eq : splitChild? row27923Orientation.signs box27923_12_gram20_run0 0 0 1 7 (-89016223272632) true = box27923_12_gram20_right := by decide +kernel

private def box27923_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram20_left.bind (run row27923Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27923_12_gram21_run0 : Option (Grid 12) := box27923_12_gram21_run0Rows.map Grid.ofRows
private theorem box27923_12_gram21_run0_eq : (box27923_12_gram20_left.bind (run row27923Orientation.signs 1 0x3271)) = box27923_12_gram21_run0 := by decide +kernel

private theorem box27923_12_gram21_run : box27923_12_gram20_left.bind (run row27923Orientation.signs 1 0x3271) = box27923_12_gram21_run0 :=
  box27923_12_gram21_run0_eq

def box27923_12_gram21 : Tree 12 := .close 1 0x3271
private theorem box27923_12_gram21_checked : box27923_12_gram21.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box27923_12_gram21_run (by decide +kernel)

private def box27923_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram20_right.bind (run row27923Orientation.signs 6 0x605253214350504343715271))).map Grid.toRows)
private def box27923_12_gram22_run0 : Option (Grid 12) := box27923_12_gram22_run0Rows.map Grid.ofRows
private theorem box27923_12_gram22_run0_eq : (box27923_12_gram20_right.bind (run row27923Orientation.signs 6 0x605253214350504343715271)) = box27923_12_gram22_run0 := by decide +kernel

private theorem box27923_12_gram22_run : box27923_12_gram20_right.bind (run row27923Orientation.signs 6 0x605253214350504343715271) = box27923_12_gram22_run0 :=
  box27923_12_gram22_run0_eq

private def box27923_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram22_run0 0 0 3 7 (107993538008143) false).map Grid.toRows)
private def box27923_12_gram22_left : Option (Grid 12) := box27923_12_gram22_leftRows.map Grid.ofRows
private theorem box27923_12_gram22_left_eq : splitChild? row27923Orientation.signs box27923_12_gram22_run0 0 0 3 7 (107993538008143) false = box27923_12_gram22_left := by decide +kernel

private def box27923_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram22_run0 0 0 3 7 (107993538008143) true).map Grid.toRows)
private def box27923_12_gram22_right : Option (Grid 12) := box27923_12_gram22_rightRows.map Grid.ofRows
private theorem box27923_12_gram22_right_eq : splitChild? row27923Orientation.signs box27923_12_gram22_run0 0 0 3 7 (107993538008143) true = box27923_12_gram22_right := by decide +kernel

private def box27923_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram22_left.bind (run row27923Orientation.signs 7 0x6320509795739273978390737031))).map Grid.toRows)
private def box27923_12_gram23_run0 : Option (Grid 12) := box27923_12_gram23_run0Rows.map Grid.ofRows
private theorem box27923_12_gram23_run0_eq : (box27923_12_gram22_left.bind (run row27923Orientation.signs 7 0x6320509795739273978390737031)) = box27923_12_gram23_run0 := by decide +kernel

private theorem box27923_12_gram23_run : box27923_12_gram22_left.bind (run row27923Orientation.signs 7 0x6320509795739273978390737031) = box27923_12_gram23_run0 :=
  box27923_12_gram23_run0_eq

private def box27923_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram23_run0 0 0 1 7 (-79426970134355) false).map Grid.toRows)
private def box27923_12_gram23_left : Option (Grid 12) := box27923_12_gram23_leftRows.map Grid.ofRows
private theorem box27923_12_gram23_left_eq : splitChild? row27923Orientation.signs box27923_12_gram23_run0 0 0 1 7 (-79426970134355) false = box27923_12_gram23_left := by decide +kernel

private def box27923_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram23_run0 0 0 1 7 (-79426970134355) true).map Grid.toRows)
private def box27923_12_gram23_right : Option (Grid 12) := box27923_12_gram23_rightRows.map Grid.ofRows
private theorem box27923_12_gram23_right_eq : splitChild? row27923Orientation.signs box27923_12_gram23_run0 0 0 1 7 (-79426970134355) true = box27923_12_gram23_right := by decide +kernel

private def box27923_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram23_left.bind (run row27923Orientation.signs 32 0xa174a154a793a563a543a362a162635261523210a3956395a394a57465b3957396526352a742a791a291527142715321947021303210b398a194a18465b3b973b75394718471927152714051532194702130632032108193917321739073917263526052653270325471437152713271507140717031))).map Grid.toRows)
private def box27923_12_gram24_run0 : Option (Grid 12) := box27923_12_gram24_run0Rows.map Grid.ofRows
private theorem box27923_12_gram24_run0_eq : (box27923_12_gram23_left.bind (run row27923Orientation.signs 32 0xa174a154a793a563a543a362a162635261523210a3956395a394a57465b3957396526352a742a791a291527142715321947021303210b398a194a18465b3b973b75394718471927152714051532194702130632032108193917321739073917263526052653270325471437152713271507140717031)) = box27923_12_gram24_run0 := by decide +kernel

private def box27923_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram24_run0.bind (run row27923Orientation.signs 27 0xa174a154a793a563a543a362a162635261523210a3956395a394a57465b3957396526352a742a791a291527142715321947021303210))).map Grid.toRows)
private def box27923_12_gram24_run32 : Option (Grid 12) := box27923_12_gram24_run32Rows.map Grid.ofRows
private theorem box27923_12_gram24_run32_eq : (box27923_12_gram24_run0.bind (run row27923Orientation.signs 27 0xa174a154a793a563a543a362a162635261523210a3956395a394a57465b3957396526352a742a791a291527142715321947021303210)) = box27923_12_gram24_run32 := by decide +kernel

private theorem box27923_12_gram24_run : box27923_12_gram23_left.bind (run row27923Orientation.signs 59 0xa174a154a793a563a543a362a162635261523210a3956395a394a57465b3957396526352a742a791a291527142715321947021303210b398a194a18465b3b973b75394718471927152714051532194702130632032108193917321739073917263526052653270325471437152713271507140717031) = box27923_12_gram24_run32 :=
  run_from_eq row27923Orientation.signs 32 27 0xa174a154a793a563a543a362a162635261523210a3956395a394a57465b3957396526352a742a791a291527142715321947021303210b398a194a18465b3b973b75394718471927152714051532194702130632032108193917321739073917263526052653270325471437152713271507140717031 box27923_12_gram24_run0_eq (box27923_12_gram24_run32_eq)

def box27923_12_gram24 : Tree 12 := .close 59 0xa174a154a793a563a543a362a162635261523210a3956395a394a57465b3957396526352a742a791a291527142715321947021303210b398a194a18465b3b973b75394718471927152714051532194702130632032108193917321739073917263526052653270325471437152713271507140717031
private theorem box27923_12_gram24_checked : box27923_12_gram24.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box27923_12_gram24_run (by decide +kernel)

private def box27923_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram23_right.bind (run row27923Orientation.signs 32 0x42a9a2b692a5a295a574ba43a543a352a791b39892a5a395a295b475a574a174a7919475a194a784a184b97394718471957391738173b753b25354715371437152714271))).map Grid.toRows)
private def box27923_12_gram25_run0 : Option (Grid 12) := box27923_12_gram25_run0Rows.map Grid.ofRows
private theorem box27923_12_gram25_run0_eq : (box27923_12_gram23_right.bind (run row27923Orientation.signs 32 0x42a9a2b692a5a295a574ba43a543a352a791b39892a5a395a295b475a574a174a7919475a194a784a184b97394718471957391738173b753b25354715371437152714271)) = box27923_12_gram25_run0 := by decide +kernel

private def box27923_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram25_run0.bind (run row27923Orientation.signs 2 0x42a9a2b6))).map Grid.toRows)
private def box27923_12_gram25_run32 : Option (Grid 12) := box27923_12_gram25_run32Rows.map Grid.ofRows
private theorem box27923_12_gram25_run32_eq : (box27923_12_gram25_run0.bind (run row27923Orientation.signs 2 0x42a9a2b6)) = box27923_12_gram25_run32 := by decide +kernel

private theorem box27923_12_gram25_run : box27923_12_gram23_right.bind (run row27923Orientation.signs 34 0x42a9a2b692a5a295a574ba43a543a352a791b39892a5a395a295b475a574a174a7919475a194a784a184b97394718471957391738173b753b25354715371437152714271) = box27923_12_gram25_run32 :=
  run_from_eq row27923Orientation.signs 32 2 0x42a9a2b692a5a295a574ba43a543a352a791b39892a5a395a295b475a574a174a7919475a194a784a184b97394718471957391738173b753b25354715371437152714271 box27923_12_gram25_run0_eq (box27923_12_gram25_run32_eq)

def box27923_12_gram25 : Tree 12 := .close 34 0x42a9a2b692a5a295a574ba43a543a352a791b39892a5a395a295b475a574a174a7919475a194a784a184b97394718471957391738173b753b25354715371437152714271
private theorem box27923_12_gram25_checked : box27923_12_gram25.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box27923_12_gram25_run (by decide +kernel)

def box27923_12_gram23 : Tree 12 := .split 7 0x6320509795739273978390737031 1 7 (-79426970134355) box27923_12_gram24 box27923_12_gram25
private theorem box27923_12_gram23_checked : box27923_12_gram23.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box27923_12_gram23_run box27923_12_gram23_left_eq box27923_12_gram23_right_eq box27923_12_gram24_checked box27923_12_gram25_checked

private def box27923_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram22_right.bind (run row27923Orientation.signs 32 0x91a4a154a543a592a562a362a162635261526132a291547143715271a54153214350213032106395a394a194a18465b3928395738273527350439172965263526152713243715271532150219470945043502130321065b3928382735273907396535043635271327032437152717031532150212130632032105297928395736573827391736052713252714031435021306320321097832173504343713271))).map Grid.toRows)
private def box27923_12_gram26_run0 : Option (Grid 12) := box27923_12_gram26_run0Rows.map Grid.ofRows
private theorem box27923_12_gram26_run0_eq : (box27923_12_gram22_right.bind (run row27923Orientation.signs 32 0x91a4a154a543a592a562a362a162635261526132a291547143715271a54153214350213032106395a394a194a18465b3928395738273527350439172965263526152713243715271532150219470945043502130321065b3928382735273907396535043635271327032437152717031532150212130632032105297928395736573827391736052713252714031435021306320321097832173504343713271)) = box27923_12_gram26_run0 := by decide +kernel

private def box27923_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram26_run0.bind (run row27923Orientation.signs 32 0x91a4a154a543a592a562a362a162635261526132a291547143715271a54153214350213032106395a394a194a18465b3928395738273527350439172965263526152713243715271532150219470945043502130321065b39283827352739073))).map Grid.toRows)
private def box27923_12_gram26_run32 : Option (Grid 12) := box27923_12_gram26_run32Rows.map Grid.ofRows
private theorem box27923_12_gram26_run32_eq : (box27923_12_gram26_run0.bind (run row27923Orientation.signs 32 0x91a4a154a543a592a562a362a162635261526132a291547143715271a54153214350213032106395a394a194a18465b3928395738273527350439172965263526152713243715271532150219470945043502130321065b39283827352739073)) = box27923_12_gram26_run32 := by decide +kernel

private def box27923_12_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram26_run32.bind (run row27923Orientation.signs 16 0x91a4a154a543a592a562a362a162635261526132a291547143715271a5415321))).map Grid.toRows)
private def box27923_12_gram26_run64 : Option (Grid 12) := box27923_12_gram26_run64Rows.map Grid.ofRows
private theorem box27923_12_gram26_run64_eq : (box27923_12_gram26_run32.bind (run row27923Orientation.signs 16 0x91a4a154a543a592a562a362a162635261526132a291547143715271a5415321)) = box27923_12_gram26_run64 := by decide +kernel

private theorem box27923_12_gram26_run : box27923_12_gram22_right.bind (run row27923Orientation.signs 80 0x91a4a154a543a592a562a362a162635261526132a291547143715271a54153214350213032106395a394a194a18465b3928395738273527350439172965263526152713243715271532150219470945043502130321065b3928382735273907396535043635271327032437152717031532150212130632032105297928395736573827391736052713252714031435021306320321097832173504343713271) = box27923_12_gram26_run64 :=
  run_from_eq row27923Orientation.signs 32 48 0x91a4a154a543a592a562a362a162635261526132a291547143715271a54153214350213032106395a394a194a18465b3928395738273527350439172965263526152713243715271532150219470945043502130321065b3928382735273907396535043635271327032437152717031532150212130632032105297928395736573827391736052713252714031435021306320321097832173504343713271 box27923_12_gram26_run0_eq (run_from_eq row27923Orientation.signs 32 16 0x91a4a154a543a592a562a362a162635261526132a291547143715271a54153214350213032106395a394a194a18465b3928395738273527350439172965263526152713243715271532150219470945043502130321065b39283827352739073 box27923_12_gram26_run32_eq (box27923_12_gram26_run64_eq))

def box27923_12_gram26 : Tree 12 := .close 80 0x91a4a154a543a592a562a362a162635261526132a291547143715271a54153214350213032106395a394a194a18465b3928395738273527350439172965263526152713243715271532150219470945043502130321065b3928382735273907396535043635271327032437152717031532150212130632032105297928395736573827391736052713252714031435021306320321097832173504343713271
private theorem box27923_12_gram26_checked : box27923_12_gram26.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box27923_12_gram26_run (by decide +kernel)

def box27923_12_gram22 : Tree 12 := .split 6 0x605253214350504343715271 3 7 (107993538008143) box27923_12_gram23 box27923_12_gram26
private theorem box27923_12_gram22_checked : box27923_12_gram22.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box27923_12_gram22_run box27923_12_gram22_left_eq box27923_12_gram22_right_eq box27923_12_gram23_checked box27923_12_gram26_checked

def box27923_12_gram20 : Tree 12 := .split 17 0x32107032425121303210957254712130927332109283502121303210978321733271 1 7 (-89016223272632) box27923_12_gram21 box27923_12_gram22
private theorem box27923_12_gram20_checked : box27923_12_gram20.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box27923_12_gram20_run box27923_12_gram20_left_eq box27923_12_gram20_right_eq box27923_12_gram21_checked box27923_12_gram22_checked

def box27923_12_gram8 : Tree 12 := .split 5 0x92833210213032103271 3 7 (96944835079232) box27923_12_gram9 box27923_12_gram20
private theorem box27923_12_gram8_checked : box27923_12_gram8.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box27923_12_gram8_run box27923_12_gram8_left_eq box27923_12_gram8_right_eq box27923_12_gram9_checked box27923_12_gram20_checked

private def box27923_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram7_right.bind (run row27923Orientation.signs 2 0x51745471))).map Grid.toRows)
private def box27923_12_gram27_run0 : Option (Grid 12) := box27923_12_gram27_run0Rows.map Grid.ofRows
private theorem box27923_12_gram27_run0_eq : (box27923_12_gram7_right.bind (run row27923Orientation.signs 2 0x51745471)) = box27923_12_gram27_run0 := by decide +kernel

private theorem box27923_12_gram27_run : box27923_12_gram7_right.bind (run row27923Orientation.signs 2 0x51745471) = box27923_12_gram27_run0 :=
  box27923_12_gram27_run0_eq

def box27923_12_gram27 : Tree 12 := .close 2 0x51745471
private theorem box27923_12_gram27_checked : box27923_12_gram27.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box27923_12_gram27_run (by decide +kernel)

def box27923_12_gram7 : Tree 12 := .split 0 0x0 1 7 (-69837716996078) box27923_12_gram8 box27923_12_gram27
private theorem box27923_12_gram7_checked : box27923_12_gram7.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box27923_12_gram7_run box27923_12_gram7_left_eq box27923_12_gram7_right_eq box27923_12_gram8_checked box27923_12_gram27_checked

def box27923_12_gram3 : Tree 12 := .split 0 0x0 3 7 (74847429221411) box27923_12_gram4 box27923_12_gram7
private theorem box27923_12_gram3_checked : box27923_12_gram3.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27923_12_gram3_run box27923_12_gram3_left_eq box27923_12_gram3_right_eq box27923_12_gram4_checked box27923_12_gram7_checked

def box27923_12_gram1 : Tree 12 := .split 0 0x0 1 7 (-113087272507697) box27923_12_gram2 box27923_12_gram3
private theorem box27923_12_gram1_checked : box27923_12_gram1.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27923_12_gram1_run box27923_12_gram1_left_eq box27923_12_gram1_right_eq box27923_12_gram2_checked box27923_12_gram3_checked

private def box27923_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram0_right.bind (run row27923Orientation.signs 8 0x32107132213032102130321021303275))).map Grid.toRows)
private def box27923_12_gram28_run0 : Option (Grid 12) := box27923_12_gram28_run0Rows.map Grid.ofRows
private theorem box27923_12_gram28_run0_eq : (box27923_12_gram0_right.bind (run row27923Orientation.signs 8 0x32107132213032102130321021303275)) = box27923_12_gram28_run0 := by decide +kernel

private theorem box27923_12_gram28_run : box27923_12_gram0_right.bind (run row27923Orientation.signs 8 0x32107132213032102130321021303275) = box27923_12_gram28_run0 :=
  box27923_12_gram28_run0_eq

private def box27923_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram28_run0 0 0 1 7 (-68175935001684) false).map Grid.toRows)
private def box27923_12_gram28_left : Option (Grid 12) := box27923_12_gram28_leftRows.map Grid.ofRows
private theorem box27923_12_gram28_left_eq : splitChild? row27923Orientation.signs box27923_12_gram28_run0 0 0 1 7 (-68175935001684) false = box27923_12_gram28_left := by decide +kernel

private def box27923_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_12_gram28_run0 0 0 1 7 (-68175935001684) true).map Grid.toRows)
private def box27923_12_gram28_right : Option (Grid 12) := box27923_12_gram28_rightRows.map Grid.ofRows
private theorem box27923_12_gram28_right_eq : splitChild? row27923Orientation.signs box27923_12_gram28_run0 0 0 1 7 (-68175935001684) true = box27923_12_gram28_right := by decide +kernel

private def box27923_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram28_left.bind (run row27923Orientation.signs 4 0x3210217332717321))).map Grid.toRows)
private def box27923_12_gram29_run0 : Option (Grid 12) := box27923_12_gram29_run0Rows.map Grid.ofRows
private theorem box27923_12_gram29_run0_eq : (box27923_12_gram28_left.bind (run row27923Orientation.signs 4 0x3210217332717321)) = box27923_12_gram29_run0 := by decide +kernel

private theorem box27923_12_gram29_run : box27923_12_gram28_left.bind (run row27923Orientation.signs 4 0x3210217332717321) = box27923_12_gram29_run0 :=
  box27923_12_gram29_run0_eq

def box27923_12_gram29 : Tree 12 := .close 4 0x3210217332717321
private theorem box27923_12_gram29_checked : box27923_12_gram29.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box27923_12_gram29_run (by decide +kernel)

private def box27923_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_12_gram28_right.bind (run row27923Orientation.signs 2 0x51745471))).map Grid.toRows)
private def box27923_12_gram30_run0 : Option (Grid 12) := box27923_12_gram30_run0Rows.map Grid.ofRows
private theorem box27923_12_gram30_run0_eq : (box27923_12_gram28_right.bind (run row27923Orientation.signs 2 0x51745471)) = box27923_12_gram30_run0 := by decide +kernel

private theorem box27923_12_gram30_run : box27923_12_gram28_right.bind (run row27923Orientation.signs 2 0x51745471) = box27923_12_gram30_run0 :=
  box27923_12_gram30_run0_eq

def box27923_12_gram30 : Tree 12 := .close 2 0x51745471
private theorem box27923_12_gram30_checked : box27923_12_gram30.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box27923_12_gram30_run (by decide +kernel)

def box27923_12_gram28 : Tree 12 := .split 8 0x32107132213032102130321021303275 1 7 (-68175935001684) box27923_12_gram29 box27923_12_gram30
private theorem box27923_12_gram28_checked : box27923_12_gram28.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27923_12_gram28_run box27923_12_gram28_left_eq box27923_12_gram28_right_eq box27923_12_gram29_checked box27923_12_gram30_checked

def box27923_12_gram0 : Tree 12 := .split 5 0xb4817190b152b0527052 3 7 (119042240937054) box27923_12_gram1 box27923_12_gram28
private theorem box27923_12_gram0_checked : box27923_12_gram0.checkToFrom row27923Orientation.signs (fun _ => false) box27923_12_start = true :=
  Tree.checkToFrom_split_eq box27923_12_gram0_run box27923_12_gram0_left_eq box27923_12_gram0_right_eq box27923_12_gram1_checked box27923_12_gram28_checked

def box27923_12 : CoherenceTree 12 := .box box27923_12_gram0

theorem box27923_12_checked : box27923_12.withAngles row27923Pattern row27923Orientation.signs row27923Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27923Pattern) (s := row27923Orientation.signs) (cuts := row27923Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27923_12_gram0)
    box27923_12_start_eq box27923_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
