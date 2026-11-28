module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12157 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12157_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12157Pattern row12157Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12157_3_start : Option (Grid 12) := box12157_3_startRows.map Grid.ofRows
private theorem box12157_3_start_eq : (some (angleStart row12157Pattern row12157Cuts (204896190859312, 205265626766245))) = box12157_3_start := by decide +kernel

private def box12157_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_3_start.bind (run row12157Orientation.signs 21 0xb6a95062605221303210a9b67296957621303210b6a9a9b697b65062605221303210b697b29640312130))).map Grid.toRows)
private def box12157_3_gram0_run0 : Option (Grid 12) := box12157_3_gram0_run0Rows.map Grid.ofRows
private theorem box12157_3_gram0_run0_eq : (box12157_3_start.bind (run row12157Orientation.signs 21 0xb6a95062605221303210a9b67296957621303210b6a9a9b697b65062605221303210b697b29640312130)) = box12157_3_gram0_run0 := by decide +kernel

private theorem box12157_3_gram0_run : box12157_3_start.bind (run row12157Orientation.signs 21 0xb6a95062605221303210a9b67296957621303210b6a9a9b697b65062605221303210b697b29640312130) = box12157_3_gram0_run0 :=
  box12157_3_gram0_run0_eq

private def box12157_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_3_gram0_run0 0 0 5 11 (-119356451094701) false).map Grid.toRows)
private def box12157_3_gram0_left : Option (Grid 12) := box12157_3_gram0_leftRows.map Grid.ofRows
private theorem box12157_3_gram0_left_eq : splitChild? row12157Orientation.signs box12157_3_gram0_run0 0 0 5 11 (-119356451094701) false = box12157_3_gram0_left := by decide +kernel

private def box12157_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_3_gram0_run0 0 0 5 11 (-119356451094701) true).map Grid.toRows)
private def box12157_3_gram0_right : Option (Grid 12) := box12157_3_gram0_rightRows.map Grid.ofRows
private theorem box12157_3_gram0_right_eq : splitChild? row12157Orientation.signs box12157_3_gram0_run0 0 0 5 11 (-119356451094701) true = box12157_3_gram0_right := by decide +kernel

private theorem box12157_3_gram1_run : box12157_3_gram0_left.bind (run row12157Orientation.signs 0 0x0) = box12157_3_gram0_left :=
  run_from_zero row12157Orientation.signs 0 box12157_3_gram0_left

private def box12157_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_3_gram0_left 0 0 6 11 (67663347097725) false).map Grid.toRows)
private def box12157_3_gram1_left : Option (Grid 12) := box12157_3_gram1_leftRows.map Grid.ofRows
private theorem box12157_3_gram1_left_eq : splitChild? row12157Orientation.signs box12157_3_gram0_left 0 0 6 11 (67663347097725) false = box12157_3_gram1_left := by decide +kernel

private def box12157_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_3_gram0_left 0 0 6 11 (67663347097725) true).map Grid.toRows)
private def box12157_3_gram1_right : Option (Grid 12) := box12157_3_gram1_rightRows.map Grid.ofRows
private theorem box12157_3_gram1_right_eq : splitChild? row12157Orientation.signs box12157_3_gram0_left 0 0 6 11 (67663347097725) true = box12157_3_gram1_right := by decide +kernel

private def box12157_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_3_gram1_left.bind (run row12157Orientation.signs 2 0x729697b6))).map Grid.toRows)
private def box12157_3_gram2_run0 : Option (Grid 12) := box12157_3_gram2_run0Rows.map Grid.ofRows
private theorem box12157_3_gram2_run0_eq : (box12157_3_gram1_left.bind (run row12157Orientation.signs 2 0x729697b6)) = box12157_3_gram2_run0 := by decide +kernel

private theorem box12157_3_gram2_run : box12157_3_gram1_left.bind (run row12157Orientation.signs 2 0x729697b6) = box12157_3_gram2_run0 :=
  box12157_3_gram2_run0_eq

private def box12157_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_3_gram2_run0 0 0 5 11 (-162311038930473) false).map Grid.toRows)
private def box12157_3_gram2_left : Option (Grid 12) := box12157_3_gram2_leftRows.map Grid.ofRows
private theorem box12157_3_gram2_left_eq : splitChild? row12157Orientation.signs box12157_3_gram2_run0 0 0 5 11 (-162311038930473) false = box12157_3_gram2_left := by decide +kernel

private def box12157_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_3_gram2_run0 0 0 5 11 (-162311038930473) true).map Grid.toRows)
private def box12157_3_gram2_right : Option (Grid 12) := box12157_3_gram2_rightRows.map Grid.ofRows
private theorem box12157_3_gram2_right_eq : splitChild? row12157Orientation.signs box12157_3_gram2_run0 0 0 5 11 (-162311038930473) true = box12157_3_gram2_right := by decide +kernel

private def box12157_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_3_gram2_left.bind (run row12157Orientation.signs 24 0x819291329321213032b892b6b29381939382918293626352321091722130321032b8b2a5a285213032b8a8b5b375b265))).map Grid.toRows)
private def box12157_3_gram3_run0 : Option (Grid 12) := box12157_3_gram3_run0Rows.map Grid.ofRows
private theorem box12157_3_gram3_run0_eq : (box12157_3_gram2_left.bind (run row12157Orientation.signs 24 0x819291329321213032b892b6b29381939382918293626352321091722130321032b8b2a5a285213032b8a8b5b375b265)) = box12157_3_gram3_run0 := by decide +kernel

private theorem box12157_3_gram3_run : box12157_3_gram2_left.bind (run row12157Orientation.signs 24 0x819291329321213032b892b6b29381939382918293626352321091722130321032b8b2a5a285213032b8a8b5b375b265) = box12157_3_gram3_run0 :=
  box12157_3_gram3_run0_eq

def box12157_3_gram3 : Tree 12 := .close 24 0x819291329321213032b892b6b29381939382918293626352321091722130321032b8b2a5a285213032b8a8b5b375b265
private theorem box12157_3_gram3_checked : box12157_3_gram3.checkToFrom row12157Orientation.signs (fun _ => false) box12157_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box12157_3_gram3_run (by decide +kernel)

private theorem box12157_3_gram4_run : box12157_3_gram2_right.bind (run row12157Orientation.signs 0 0x0) = box12157_3_gram2_right :=
  run_from_zero row12157Orientation.signs 0 box12157_3_gram2_right

private def box12157_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_3_gram2_right 0 0 6 11 (42245806127183) false).map Grid.toRows)
private def box12157_3_gram4_left : Option (Grid 12) := box12157_3_gram4_leftRows.map Grid.ofRows
private theorem box12157_3_gram4_left_eq : splitChild? row12157Orientation.signs box12157_3_gram2_right 0 0 6 11 (42245806127183) false = box12157_3_gram4_left := by decide +kernel

private def box12157_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_3_gram2_right 0 0 6 11 (42245806127183) true).map Grid.toRows)
private def box12157_3_gram4_right : Option (Grid 12) := box12157_3_gram4_rightRows.map Grid.ofRows
private theorem box12157_3_gram4_right_eq : splitChild? row12157Orientation.signs box12157_3_gram2_right 0 0 6 11 (42245806127183) true = box12157_3_gram4_right := by decide +kernel

private def box12157_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_3_gram4_left.bind (run row12157Orientation.signs 1 0x64a9))).map Grid.toRows)
private def box12157_3_gram5_run0 : Option (Grid 12) := box12157_3_gram5_run0Rows.map Grid.ofRows
private theorem box12157_3_gram5_run0_eq : (box12157_3_gram4_left.bind (run row12157Orientation.signs 1 0x64a9)) = box12157_3_gram5_run0 := by decide +kernel

private theorem box12157_3_gram5_run : box12157_3_gram4_left.bind (run row12157Orientation.signs 1 0x64a9) = box12157_3_gram5_run0 :=
  box12157_3_gram5_run0_eq

private def box12157_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_3_gram5_run0 0 0 5 11 (-140833745012587) false).map Grid.toRows)
private def box12157_3_gram5_left : Option (Grid 12) := box12157_3_gram5_leftRows.map Grid.ofRows
private theorem box12157_3_gram5_left_eq : splitChild? row12157Orientation.signs box12157_3_gram5_run0 0 0 5 11 (-140833745012587) false = box12157_3_gram5_left := by decide +kernel

private def box12157_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_3_gram5_run0 0 0 5 11 (-140833745012587) true).map Grid.toRows)
private def box12157_3_gram5_right : Option (Grid 12) := box12157_3_gram5_rightRows.map Grid.ofRows
private theorem box12157_3_gram5_right_eq : splitChild? row12157Orientation.signs box12157_3_gram5_run0 0 0 5 11 (-140833745012587) true = box12157_3_gram5_right := by decide +kernel

private def box12157_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_3_gram5_left.bind (run row12157Orientation.signs 32 0x321021b9b176326561b26352638061302130321053b8b1763265b18361b26082b36263526380817061302130321053b832b8b176865370536082b3625062635263806130213053b8b2a53285b18386536082b362635263808170321053b8a2b6865370536082b36250626380b2a586536082635221303210a2b6b2a58653635221303210a2b6b2a5638021303210a2b6b2a56082605221303210a2b687a586a5b2a5a28532855083213053b832b8a8b586b5b375b265))).map Grid.toRows)
private def box12157_3_gram6_run0 : Option (Grid 12) := box12157_3_gram6_run0Rows.map Grid.ofRows
private theorem box12157_3_gram6_run0_eq : (box12157_3_gram5_left.bind (run row12157Orientation.signs 32 0x321021b9b176326561b26352638061302130321053b8b1763265b18361b26082b36263526380817061302130321053b832b8b176865370536082b3625062635263806130213053b8b2a53285b18386536082b362635263808170321053b8a2b6865370536082b36250626380b2a586536082635221303210a2b6b2a58653635221303210a2b6b2a5638021303210a2b6b2a56082605221303210a2b687a586a5b2a5a28532855083213053b832b8a8b586b5b375b265)) = box12157_3_gram6_run0 := by decide +kernel

private def box12157_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_3_gram6_run0.bind (run row12157Orientation.signs 32 0x321021b9b176326561b26352638061302130321053b8b1763265b18361b26082b36263526380817061302130321053b832b8b176865370536082b3625062635263806130213053b8b2a53285b18386536082b362635263808170321053b8a2b6865370536082b36250626380b2a58653608263522130))).map Grid.toRows)
private def box12157_3_gram6_run32 : Option (Grid 12) := box12157_3_gram6_run32Rows.map Grid.ofRows
private theorem box12157_3_gram6_run32_eq : (box12157_3_gram6_run0.bind (run row12157Orientation.signs 32 0x321021b9b176326561b26352638061302130321053b8b1763265b18361b26082b36263526380817061302130321053b832b8b176865370536082b3625062635263806130213053b8b2a53285b18386536082b362635263808170321053b8a2b6865370536082b36250626380b2a58653608263522130)) = box12157_3_gram6_run32 := by decide +kernel

private def box12157_3_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_3_gram6_run32.bind (run row12157Orientation.signs 27 0x321021b9b176326561b26352638061302130321053b8b1763265b18361b26082b36263526380817061302130321053b832b8b1768653))).map Grid.toRows)
private def box12157_3_gram6_run64 : Option (Grid 12) := box12157_3_gram6_run64Rows.map Grid.ofRows
private theorem box12157_3_gram6_run64_eq : (box12157_3_gram6_run32.bind (run row12157Orientation.signs 27 0x321021b9b176326561b26352638061302130321053b8b1763265b18361b26082b36263526380817061302130321053b832b8b1768653)) = box12157_3_gram6_run64 := by decide +kernel

private theorem box12157_3_gram6_run : box12157_3_gram5_left.bind (run row12157Orientation.signs 91 0x321021b9b176326561b26352638061302130321053b8b1763265b18361b26082b36263526380817061302130321053b832b8b176865370536082b3625062635263806130213053b8b2a53285b18386536082b362635263808170321053b8a2b6865370536082b36250626380b2a586536082635221303210a2b6b2a58653635221303210a2b6b2a5638021303210a2b6b2a56082605221303210a2b687a586a5b2a5a28532855083213053b832b8a8b586b5b375b265) = box12157_3_gram6_run64 :=
  run_from_eq row12157Orientation.signs 32 59 0x321021b9b176326561b26352638061302130321053b8b1763265b18361b26082b36263526380817061302130321053b832b8b176865370536082b3625062635263806130213053b8b2a53285b18386536082b362635263808170321053b8a2b6865370536082b36250626380b2a586536082635221303210a2b6b2a58653635221303210a2b6b2a5638021303210a2b6b2a56082605221303210a2b687a586a5b2a5a28532855083213053b832b8a8b586b5b375b265 box12157_3_gram6_run0_eq (run_from_eq row12157Orientation.signs 32 27 0x321021b9b176326561b26352638061302130321053b8b1763265b18361b26082b36263526380817061302130321053b832b8b176865370536082b3625062635263806130213053b8b2a53285b18386536082b362635263808170321053b8a2b6865370536082b36250626380b2a58653608263522130 box12157_3_gram6_run32_eq (box12157_3_gram6_run64_eq))

def box12157_3_gram6 : Tree 12 := .close 91 0x321021b9b176326561b26352638061302130321053b8b1763265b18361b26082b36263526380817061302130321053b832b8b176865370536082b3625062635263806130213053b8b2a53285b18386536082b362635263808170321053b8a2b6865370536082b36250626380b2a586536082635221303210a2b6b2a58653635221303210a2b6b2a5638021303210a2b6b2a56082605221303210a2b687a586a5b2a5a28532855083213053b832b8a8b586b5b375b265
private theorem box12157_3_gram6_checked : box12157_3_gram6.checkToFrom row12157Orientation.signs (fun _ => false) box12157_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box12157_3_gram6_run (by decide +kernel)

private def box12157_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_3_gram5_right.bind (run row12157Orientation.signs 21 0x324121304320321042b632b6b4a6a68563854285b265213053b83298b38686b593b5b29586ba95b6a8b5))).map Grid.toRows)
private def box12157_3_gram7_run0 : Option (Grid 12) := box12157_3_gram7_run0Rows.map Grid.ofRows
private theorem box12157_3_gram7_run0_eq : (box12157_3_gram5_right.bind (run row12157Orientation.signs 21 0x324121304320321042b632b6b4a6a68563854285b265213053b83298b38686b593b5b29586ba95b6a8b5)) = box12157_3_gram7_run0 := by decide +kernel

private theorem box12157_3_gram7_run : box12157_3_gram5_right.bind (run row12157Orientation.signs 21 0x324121304320321042b632b6b4a6a68563854285b265213053b83298b38686b593b5b29586ba95b6a8b5) = box12157_3_gram7_run0 :=
  box12157_3_gram7_run0_eq

def box12157_3_gram7 : Tree 12 := .close 21 0x324121304320321042b632b6b4a6a68563854285b265213053b83298b38686b593b5b29586ba95b6a8b5
private theorem box12157_3_gram7_checked : box12157_3_gram7.checkToFrom row12157Orientation.signs (fun _ => false) box12157_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box12157_3_gram7_run (by decide +kernel)

def box12157_3_gram5 : Tree 12 := .split 1 0x64a9 5 11 (-140833745012587) box12157_3_gram6 box12157_3_gram7
private theorem box12157_3_gram5_checked : box12157_3_gram5.checkToFrom row12157Orientation.signs (fun _ => false) box12157_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box12157_3_gram5_run box12157_3_gram5_left_eq box12157_3_gram5_right_eq box12157_3_gram6_checked box12157_3_gram7_checked

private def box12157_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_3_gram4_right.bind (run row12157Orientation.signs 11 0xb97393b2b3929382936263523210219797b6b296b276))).map Grid.toRows)
private def box12157_3_gram8_run0 : Option (Grid 12) := box12157_3_gram8_run0Rows.map Grid.ofRows
private theorem box12157_3_gram8_run0_eq : (box12157_3_gram4_right.bind (run row12157Orientation.signs 11 0xb97393b2b3929382936263523210219797b6b296b276)) = box12157_3_gram8_run0 := by decide +kernel

private theorem box12157_3_gram8_run : box12157_3_gram4_right.bind (run row12157Orientation.signs 11 0xb97393b2b3929382936263523210219797b6b296b276) = box12157_3_gram8_run0 :=
  box12157_3_gram8_run0_eq

def box12157_3_gram8 : Tree 12 := .close 11 0xb97393b2b3929382936263523210219797b6b296b276
private theorem box12157_3_gram8_checked : box12157_3_gram8.checkToFrom row12157Orientation.signs (fun _ => false) box12157_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box12157_3_gram8_run (by decide +kernel)

def box12157_3_gram4 : Tree 12 := .split 0 0x0 6 11 (42245806127183) box12157_3_gram5 box12157_3_gram8
private theorem box12157_3_gram4_checked : box12157_3_gram4.checkToFrom row12157Orientation.signs (fun _ => false) box12157_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box12157_3_gram4_run box12157_3_gram4_left_eq box12157_3_gram4_right_eq box12157_3_gram5_checked box12157_3_gram8_checked

def box12157_3_gram2 : Tree 12 := .split 2 0x729697b6 5 11 (-162311038930473) box12157_3_gram3 box12157_3_gram4
private theorem box12157_3_gram2_checked : box12157_3_gram2.checkToFrom row12157Orientation.signs (fun _ => false) box12157_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box12157_3_gram2_run box12157_3_gram2_left_eq box12157_3_gram2_right_eq box12157_3_gram3_checked box12157_3_gram4_checked

private def box12157_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_3_gram1_right.bind (run row12157Orientation.signs 10 0x93b29382936263523210219797b6b9a6b296b276))).map Grid.toRows)
private def box12157_3_gram9_run0 : Option (Grid 12) := box12157_3_gram9_run0Rows.map Grid.ofRows
private theorem box12157_3_gram9_run0_eq : (box12157_3_gram1_right.bind (run row12157Orientation.signs 10 0x93b29382936263523210219797b6b9a6b296b276)) = box12157_3_gram9_run0 := by decide +kernel

private theorem box12157_3_gram9_run : box12157_3_gram1_right.bind (run row12157Orientation.signs 10 0x93b29382936263523210219797b6b9a6b296b276) = box12157_3_gram9_run0 :=
  box12157_3_gram9_run0_eq

def box12157_3_gram9 : Tree 12 := .close 10 0x93b29382936263523210219797b6b9a6b296b276
private theorem box12157_3_gram9_checked : box12157_3_gram9.checkToFrom row12157Orientation.signs (fun _ => false) box12157_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box12157_3_gram9_run (by decide +kernel)

def box12157_3_gram1 : Tree 12 := .split 0 0x0 6 11 (67663347097725) box12157_3_gram2 box12157_3_gram9
private theorem box12157_3_gram1_checked : box12157_3_gram1.checkToFrom row12157Orientation.signs (fun _ => false) box12157_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box12157_3_gram1_run box12157_3_gram1_left_eq box12157_3_gram1_right_eq box12157_3_gram2_checked box12157_3_gram9_checked

private def box12157_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_3_gram0_right.bind (run row12157Orientation.signs 18 0x9231932121303210936591829172635221303210329893b5213095bab5a995b8329893b5))).map Grid.toRows)
private def box12157_3_gram10_run0 : Option (Grid 12) := box12157_3_gram10_run0Rows.map Grid.ofRows
private theorem box12157_3_gram10_run0_eq : (box12157_3_gram0_right.bind (run row12157Orientation.signs 18 0x9231932121303210936591829172635221303210329893b5213095bab5a995b8329893b5)) = box12157_3_gram10_run0 := by decide +kernel

private theorem box12157_3_gram10_run : box12157_3_gram0_right.bind (run row12157Orientation.signs 18 0x9231932121303210936591829172635221303210329893b5213095bab5a995b8329893b5) = box12157_3_gram10_run0 :=
  box12157_3_gram10_run0_eq

def box12157_3_gram10 : Tree 12 := .close 18 0x9231932121303210936591829172635221303210329893b5213095bab5a995b8329893b5
private theorem box12157_3_gram10_checked : box12157_3_gram10.checkToFrom row12157Orientation.signs (fun _ => false) box12157_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box12157_3_gram10_run (by decide +kernel)

def box12157_3_gram0 : Tree 12 := .split 21 0xb6a95062605221303210a9b67296957621303210b6a9a9b697b65062605221303210b697b29640312130 5 11 (-119356451094701) box12157_3_gram1 box12157_3_gram10
private theorem box12157_3_gram0_checked : box12157_3_gram0.checkToFrom row12157Orientation.signs (fun _ => false) box12157_3_start = true :=
  Tree.checkToFrom_split_eq box12157_3_gram0_run box12157_3_gram0_left_eq box12157_3_gram0_right_eq box12157_3_gram1_checked box12157_3_gram10_checked

def box12157_3 : CoherenceTree 12 := .box box12157_3_gram0

theorem box12157_3_checked : box12157_3.withAngles row12157Pattern row12157Orientation.signs row12157Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12157Pattern) (s := row12157Orientation.signs) (cuts := row12157Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12157_3_gram0)
    box12157_3_start_eq box12157_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
