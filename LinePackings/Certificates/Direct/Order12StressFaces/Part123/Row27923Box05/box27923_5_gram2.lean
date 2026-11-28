module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box05.Bounds

/-! # Gram checks for row 27923 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27923_5_gram2_run : box27923_5_gram0_right.bind (run row27923Orientation.signs 0 0x0) = box27923_5_gram0_right :=
  run_from_zero row27923Orientation.signs 0 box27923_5_gram0_right

private def box27923_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram0_right 0 0 3 7 (114756288986714) false).map Grid.toRows)
private def box27923_5_gram2_left : Option (Grid 12) := box27923_5_gram2_leftRows.map Grid.ofRows
private theorem box27923_5_gram2_left_eq : splitChild? row27923Orientation.signs box27923_5_gram0_right 0 0 3 7 (114756288986714) false = box27923_5_gram2_left := by decide +kernel

private def box27923_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram0_right 0 0 3 7 (114756288986714) true).map Grid.toRows)
private def box27923_5_gram2_right : Option (Grid 12) := box27923_5_gram2_rightRows.map Grid.ofRows
private theorem box27923_5_gram2_right_eq : splitChild? row27923Orientation.signs box27923_5_gram0_right 0 0 3 7 (114756288986714) true = box27923_5_gram2_right := by decide +kernel

private theorem box27923_5_gram3_run : box27923_5_gram2_left.bind (run row27923Orientation.signs 0 0x0) = box27923_5_gram2_left :=
  run_from_zero row27923Orientation.signs 0 box27923_5_gram2_left

private def box27923_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram2_left 0 0 1 7 (-65738790323292) false).map Grid.toRows)
private def box27923_5_gram3_left : Option (Grid 12) := box27923_5_gram3_leftRows.map Grid.ofRows
private theorem box27923_5_gram3_left_eq : splitChild? row27923Orientation.signs box27923_5_gram2_left 0 0 1 7 (-65738790323292) false = box27923_5_gram3_left := by decide +kernel

private def box27923_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram2_left 0 0 1 7 (-65738790323292) true).map Grid.toRows)
private def box27923_5_gram3_right : Option (Grid 12) := box27923_5_gram3_rightRows.map Grid.ofRows
private theorem box27923_5_gram3_right_eq : splitChild? row27923Orientation.signs box27923_5_gram2_left 0 0 1 7 (-65738790323292) true = box27923_5_gram3_right := by decide +kernel

private theorem box27923_5_gram4_run : box27923_5_gram3_left.bind (run row27923Orientation.signs 0 0x0) = box27923_5_gram3_left :=
  run_from_zero row27923Orientation.signs 0 box27923_5_gram3_left

private def box27923_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram3_left 0 0 3 7 (69132184190016) false).map Grid.toRows)
private def box27923_5_gram4_left : Option (Grid 12) := box27923_5_gram4_leftRows.map Grid.ofRows
private theorem box27923_5_gram4_left_eq : splitChild? row27923Orientation.signs box27923_5_gram3_left 0 0 3 7 (69132184190016) false = box27923_5_gram4_left := by decide +kernel

private def box27923_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram3_left 0 0 3 7 (69132184190016) true).map Grid.toRows)
private def box27923_5_gram4_right : Option (Grid 12) := box27923_5_gram4_rightRows.map Grid.ofRows
private theorem box27923_5_gram4_right_eq : splitChild? row27923Orientation.signs box27923_5_gram3_left 0 0 3 7 (69132184190016) true = box27923_5_gram4_right := by decide +kernel

private def box27923_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram4_left.bind (run row27923Orientation.signs 5 0xb73173b8b175b783b753))).map Grid.toRows)
private def box27923_5_gram5_run0 : Option (Grid 12) := box27923_5_gram5_run0Rows.map Grid.ofRows
private theorem box27923_5_gram5_run0_eq : (box27923_5_gram4_left.bind (run row27923Orientation.signs 5 0xb73173b8b175b783b753)) = box27923_5_gram5_run0 := by decide +kernel

private theorem box27923_5_gram5_run : box27923_5_gram4_left.bind (run row27923Orientation.signs 5 0xb73173b8b175b783b753) = box27923_5_gram5_run0 :=
  box27923_5_gram5_run0_eq

def box27923_5_gram5 : Tree 12 := .close 5 0xb73173b8b175b783b753
private theorem box27923_5_gram5_checked : box27923_5_gram5.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27923_5_gram5_run (by decide +kernel)

private theorem box27923_5_gram6_run : box27923_5_gram4_right.bind (run row27923Orientation.signs 0 0x0) = box27923_5_gram4_right :=
  run_from_zero row27923Orientation.signs 0 box27923_5_gram4_right

private def box27923_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram4_right 0 0 1 7 (-89116408366095) false).map Grid.toRows)
private def box27923_5_gram6_left : Option (Grid 12) := box27923_5_gram6_leftRows.map Grid.ofRows
private theorem box27923_5_gram6_left_eq : splitChild? row27923Orientation.signs box27923_5_gram4_right 0 0 1 7 (-89116408366095) false = box27923_5_gram6_left := by decide +kernel

private def box27923_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram4_right 0 0 1 7 (-89116408366095) true).map Grid.toRows)
private def box27923_5_gram6_right : Option (Grid 12) := box27923_5_gram6_rightRows.map Grid.ofRows
private theorem box27923_5_gram6_right_eq : splitChild? row27923Orientation.signs box27923_5_gram4_right 0 0 1 7 (-89116408366095) true = box27923_5_gram6_right := by decide +kernel

private def box27923_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram6_left.bind (run row27923Orientation.signs 12 0x502132109283213032102130321021303210213054713271))).map Grid.toRows)
private def box27923_5_gram7_run0 : Option (Grid 12) := box27923_5_gram7_run0Rows.map Grid.ofRows
private theorem box27923_5_gram7_run0_eq : (box27923_5_gram6_left.bind (run row27923Orientation.signs 12 0x502132109283213032102130321021303210213054713271)) = box27923_5_gram7_run0 := by decide +kernel

private theorem box27923_5_gram7_run : box27923_5_gram6_left.bind (run row27923Orientation.signs 12 0x502132109283213032102130321021303210213054713271) = box27923_5_gram7_run0 :=
  box27923_5_gram7_run0_eq

private def box27923_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram7_run0 0 0 3 7 (91944236588365) false).map Grid.toRows)
private def box27923_5_gram7_left : Option (Grid 12) := box27923_5_gram7_leftRows.map Grid.ofRows
private theorem box27923_5_gram7_left_eq : splitChild? row27923Orientation.signs box27923_5_gram7_run0 0 0 3 7 (91944236588365) false = box27923_5_gram7_left := by decide +kernel

private def box27923_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram7_run0 0 0 3 7 (91944236588365) true).map Grid.toRows)
private def box27923_5_gram7_right : Option (Grid 12) := box27923_5_gram7_rightRows.map Grid.ofRows
private theorem box27923_5_gram7_right_eq : splitChild? row27923Orientation.signs box27923_5_gram7_run0 0 0 3 7 (91944236588365) true = box27923_5_gram7_right := by decide +kernel

private def box27923_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram7_left.bind (run row27923Orientation.signs 27 0x91b8b398b175b783b973b152b231b398b175b783b973b152b231b398b175b973b398b783b973b398b973b7839783b0739073b7537031))).map Grid.toRows)
private def box27923_5_gram8_run0 : Option (Grid 12) := box27923_5_gram8_run0Rows.map Grid.ofRows
private theorem box27923_5_gram8_run0_eq : (box27923_5_gram7_left.bind (run row27923Orientation.signs 27 0x91b8b398b175b783b973b152b231b398b175b783b973b152b231b398b175b973b398b783b973b398b973b7839783b0739073b7537031)) = box27923_5_gram8_run0 := by decide +kernel

private theorem box27923_5_gram8_run : box27923_5_gram7_left.bind (run row27923Orientation.signs 27 0x91b8b398b175b783b973b152b231b398b175b783b973b152b231b398b175b973b398b783b973b398b973b7839783b0739073b7537031) = box27923_5_gram8_run0 :=
  box27923_5_gram8_run0_eq

private def box27923_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram8_run0 0 0 1 7 (-100805217387497) false).map Grid.toRows)
private def box27923_5_gram8_left : Option (Grid 12) := box27923_5_gram8_leftRows.map Grid.ofRows
private theorem box27923_5_gram8_left_eq : splitChild? row27923Orientation.signs box27923_5_gram8_run0 0 0 1 7 (-100805217387497) false = box27923_5_gram8_left := by decide +kernel

private def box27923_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram8_run0 0 0 1 7 (-100805217387497) true).map Grid.toRows)
private def box27923_5_gram8_right : Option (Grid 12) := box27923_5_gram8_rightRows.map Grid.ofRows
private theorem box27923_5_gram8_right_eq : splitChild? row27923Orientation.signs box27923_5_gram8_run0 0 0 1 7 (-100805217387497) true = box27923_5_gram8_right := by decide +kernel

private def box27923_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram8_left.bind (run row27923Orientation.signs 32 0x96a4965365b264b263b252714271b2514251b231b321532164b0945021306320321095b8b475b175b783b9739073b75385b260b26352b15232b170b150b1b0518541b231b031b321532150212130b175b283547182713271))).map Grid.toRows)
private def box27923_5_gram9_run0 : Option (Grid 12) := box27923_5_gram9_run0Rows.map Grid.ofRows
private theorem box27923_5_gram9_run0_eq : (box27923_5_gram8_left.bind (run row27923Orientation.signs 32 0x96a4965365b264b263b252714271b2514251b231b321532164b0945021306320321095b8b475b175b783b9739073b75385b260b26352b15232b170b150b1b0518541b231b031b321532150212130b175b283547182713271)) = box27923_5_gram9_run0 := by decide +kernel

private def box27923_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram9_run0.bind (run row27923Orientation.signs 12 0x96a4965365b264b263b252714271b2514251b231b3215321))).map Grid.toRows)
private def box27923_5_gram9_run32 : Option (Grid 12) := box27923_5_gram9_run32Rows.map Grid.ofRows
private theorem box27923_5_gram9_run32_eq : (box27923_5_gram9_run0.bind (run row27923Orientation.signs 12 0x96a4965365b264b263b252714271b2514251b231b3215321)) = box27923_5_gram9_run32 := by decide +kernel

private theorem box27923_5_gram9_run : box27923_5_gram8_left.bind (run row27923Orientation.signs 44 0x96a4965365b264b263b252714271b2514251b231b321532164b0945021306320321095b8b475b175b783b9739073b75385b260b26352b15232b170b150b1b0518541b231b031b321532150212130b175b283547182713271) = box27923_5_gram9_run32 :=
  run_from_eq row27923Orientation.signs 32 12 0x96a4965365b264b263b252714271b2514251b231b321532164b0945021306320321095b8b475b175b783b9739073b75385b260b26352b15232b170b150b1b0518541b231b031b321532150212130b175b283547182713271 box27923_5_gram9_run0_eq (box27923_5_gram9_run32_eq)

def box27923_5_gram9 : Tree 12 := .close 44 0x96a4965365b264b263b252714271b2514251b231b321532164b0945021306320321095b8b475b175b783b9739073b75385b260b26352b15232b170b150b1b0518541b231b031b321532150212130b175b283547182713271
private theorem box27923_5_gram9_checked : box27923_5_gram9.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box27923_5_gram9_run (by decide +kernel)

private def box27923_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram8_right.bind (run row27923Orientation.signs 32 0x90a49073a0b2ba62a062a2919471b2719271b051a041b231b0317031403150212130321073b843b891b8a2b6b475b175a1948193b78397839273b753ba43605232b150b19471b2715341b231213073b843b891b8b398b475b1758193b783b483b973b1739173b75332b1547153714371b27143509130))).map Grid.toRows)
private def box27923_5_gram10_run0 : Option (Grid 12) := box27923_5_gram10_run0Rows.map Grid.ofRows
private theorem box27923_5_gram10_run0_eq : (box27923_5_gram8_right.bind (run row27923Orientation.signs 32 0x90a49073a0b2ba62a062a2919471b2719271b051a041b231b0317031403150212130321073b843b891b8a2b6b475b175a1948193b78397839273b753ba43605232b150b19471b2715341b231213073b843b891b8b398b475b1758193b783b483b973b1739173b75332b1547153714371b27143509130)) = box27923_5_gram10_run0 := by decide +kernel

private def box27923_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram10_run0.bind (run row27923Orientation.signs 27 0x90a49073a0b2ba62a062a2919471b2719271b051a041b231b0317031403150212130321073b843b891b8a2b6b475b175a1948193b783))).map Grid.toRows)
private def box27923_5_gram10_run32 : Option (Grid 12) := box27923_5_gram10_run32Rows.map Grid.ofRows
private theorem box27923_5_gram10_run32_eq : (box27923_5_gram10_run0.bind (run row27923Orientation.signs 27 0x90a49073a0b2ba62a062a2919471b2719271b051a041b231b0317031403150212130321073b843b891b8a2b6b475b175a1948193b783)) = box27923_5_gram10_run32 := by decide +kernel

private theorem box27923_5_gram10_run : box27923_5_gram8_right.bind (run row27923Orientation.signs 59 0x90a49073a0b2ba62a062a2919471b2719271b051a041b231b0317031403150212130321073b843b891b8a2b6b475b175a1948193b78397839273b753ba43605232b150b19471b2715341b231213073b843b891b8b398b475b1758193b783b483b973b1739173b75332b1547153714371b27143509130) = box27923_5_gram10_run32 :=
  run_from_eq row27923Orientation.signs 32 27 0x90a49073a0b2ba62a062a2919471b2719271b051a041b231b0317031403150212130321073b843b891b8a2b6b475b175a1948193b78397839273b753ba43605232b150b19471b2715341b231213073b843b891b8b398b475b1758193b783b483b973b1739173b75332b1547153714371b27143509130 box27923_5_gram10_run0_eq (box27923_5_gram10_run32_eq)

def box27923_5_gram10 : Tree 12 := .close 59 0x90a49073a0b2ba62a062a2919471b2719271b051a041b231b0317031403150212130321073b843b891b8a2b6b475b175a1948193b78397839273b753ba43605232b150b19471b2715341b231213073b843b891b8b398b475b1758193b783b483b973b1739173b75332b1547153714371b27143509130
private theorem box27923_5_gram10_checked : box27923_5_gram10.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box27923_5_gram10_run (by decide +kernel)

def box27923_5_gram8 : Tree 12 := .split 27 0x91b8b398b175b783b973b152b231b398b175b783b973b152b231b398b175b973b398b783b973b398b973b7839783b0739073b7537031 1 7 (-100805217387497) box27923_5_gram9 box27923_5_gram10
private theorem box27923_5_gram8_checked : box27923_5_gram8.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box27923_5_gram8_run box27923_5_gram8_left_eq box27923_5_gram8_right_eq box27923_5_gram9_checked box27923_5_gram10_checked

private def box27923_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram7_right.bind (run row27923Orientation.signs 32 0x96a464b3b4539453956296526352b481547143715271532194709650435021303210b3985097b475b17565b397839283b973957382739073b75365328132713270325271703140317321532150214350213063203210957263526052503252715321502121303210978392738273217343713271))).map Grid.toRows)
private def box27923_5_gram11_run0 : Option (Grid 12) := box27923_5_gram11_run0Rows.map Grid.ofRows
private theorem box27923_5_gram11_run0_eq : (box27923_5_gram7_right.bind (run row27923Orientation.signs 32 0x96a464b3b4539453956296526352b481547143715271532194709650435021303210b3985097b475b17565b397839283b973957382739073b75365328132713270325271703140317321532150214350213063203210957263526052503252715321502121303210978392738273217343713271)) = box27923_5_gram11_run0 := by decide +kernel

private def box27923_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram11_run0.bind (run row27923Orientation.signs 26 0x96a464b3b4539453956296526352b481547143715271532194709650435021303210b3985097b475b17565b397839283b9739573))).map Grid.toRows)
private def box27923_5_gram11_run32 : Option (Grid 12) := box27923_5_gram11_run32Rows.map Grid.ofRows
private theorem box27923_5_gram11_run32_eq : (box27923_5_gram11_run0.bind (run row27923Orientation.signs 26 0x96a464b3b4539453956296526352b481547143715271532194709650435021303210b3985097b475b17565b397839283b9739573)) = box27923_5_gram11_run32 := by decide +kernel

private theorem box27923_5_gram11_run : box27923_5_gram7_right.bind (run row27923Orientation.signs 58 0x96a464b3b4539453956296526352b481547143715271532194709650435021303210b3985097b475b17565b397839283b973957382739073b75365328132713270325271703140317321532150214350213063203210957263526052503252715321502121303210978392738273217343713271) = box27923_5_gram11_run32 :=
  run_from_eq row27923Orientation.signs 32 26 0x96a464b3b4539453956296526352b481547143715271532194709650435021303210b3985097b475b17565b397839283b973957382739073b75365328132713270325271703140317321532150214350213063203210957263526052503252715321502121303210978392738273217343713271 box27923_5_gram11_run0_eq (box27923_5_gram11_run32_eq)

def box27923_5_gram11 : Tree 12 := .close 58 0x96a464b3b4539453956296526352b481547143715271532194709650435021303210b3985097b475b17565b397839283b973957382739073b75365328132713270325271703140317321532150214350213063203210957263526052503252715321502121303210978392738273217343713271
private theorem box27923_5_gram11_checked : box27923_5_gram11.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box27923_5_gram11_run (by decide +kernel)

def box27923_5_gram7 : Tree 12 := .split 12 0x502132109283213032102130321021303210213054713271 3 7 (91944236588365) box27923_5_gram8 box27923_5_gram11
private theorem box27923_5_gram7_checked : box27923_5_gram7.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box27923_5_gram7_run box27923_5_gram7_left_eq box27923_5_gram7_right_eq box27923_5_gram8_checked box27923_5_gram11_checked

private def box27923_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram6_right.bind (run row27923Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27923_5_gram12_run0 : Option (Grid 12) := box27923_5_gram12_run0Rows.map Grid.ofRows
private theorem box27923_5_gram12_run0_eq : (box27923_5_gram6_right.bind (run row27923Orientation.signs 2 0x85415471)) = box27923_5_gram12_run0 := by decide +kernel

private theorem box27923_5_gram12_run : box27923_5_gram6_right.bind (run row27923Orientation.signs 2 0x85415471) = box27923_5_gram12_run0 :=
  box27923_5_gram12_run0_eq

private def box27923_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram12_run0 0 0 3 7 (91944236588365) false).map Grid.toRows)
private def box27923_5_gram12_left : Option (Grid 12) := box27923_5_gram12_leftRows.map Grid.ofRows
private theorem box27923_5_gram12_left_eq : splitChild? row27923Orientation.signs box27923_5_gram12_run0 0 0 3 7 (91944236588365) false = box27923_5_gram12_left := by decide +kernel

private def box27923_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram12_run0 0 0 3 7 (91944236588365) true).map Grid.toRows)
private def box27923_5_gram12_right : Option (Grid 12) := box27923_5_gram12_rightRows.map Grid.ofRows
private theorem box27923_5_gram12_right_eq : splitChild? row27923Orientation.signs box27923_5_gram12_run0 0 0 3 7 (91944236588365) true = box27923_5_gram12_right := by decide +kernel

private def box27923_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram12_left.bind (run row27923Orientation.signs 15 0x94b8b398b475b175b783b973b398b973b398b9739173b7839783b7535371))).map Grid.toRows)
private def box27923_5_gram13_run0 : Option (Grid 12) := box27923_5_gram13_run0Rows.map Grid.ofRows
private theorem box27923_5_gram13_run0_eq : (box27923_5_gram12_left.bind (run row27923Orientation.signs 15 0x94b8b398b475b175b783b973b398b973b398b9739173b7839783b7535371)) = box27923_5_gram13_run0 := by decide +kernel

private theorem box27923_5_gram13_run : box27923_5_gram12_left.bind (run row27923Orientation.signs 15 0x94b8b398b475b175b783b973b398b973b398b9739173b7839783b7535371) = box27923_5_gram13_run0 :=
  box27923_5_gram13_run0_eq

private def box27923_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram13_run0 0 0 1 7 (-77427599344694) false).map Grid.toRows)
private def box27923_5_gram13_left : Option (Grid 12) := box27923_5_gram13_leftRows.map Grid.ofRows
private theorem box27923_5_gram13_left_eq : splitChild? row27923Orientation.signs box27923_5_gram13_run0 0 0 1 7 (-77427599344694) false = box27923_5_gram13_left := by decide +kernel

private def box27923_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram13_run0 0 0 1 7 (-77427599344694) true).map Grid.toRows)
private def box27923_5_gram13_right : Option (Grid 12) := box27923_5_gram13_rightRows.map Grid.ofRows
private theorem box27923_5_gram13_right_eq : splitChild? row27923Orientation.signs box27923_5_gram13_run0 0 0 1 7 (-77427599344694) true = box27923_5_gram13_right := by decide +kernel

private def box27923_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram13_left.bind (run row27923Orientation.signs 32 0xb2a6a274b273b753ba43a791a3914371427132714251534121b0327073b891b8b387a2b6b475b175a194a184b0848193b783b273b17391738073b753ba4394718471b371537143713271b03170314031327073b843b891b7b4754375b175b084b783b17381738073b753547153717031))).map Grid.toRows)
private def box27923_5_gram14_run0 : Option (Grid 12) := box27923_5_gram14_run0Rows.map Grid.ofRows
private theorem box27923_5_gram14_run0_eq : (box27923_5_gram13_left.bind (run row27923Orientation.signs 32 0xb2a6a274b273b753ba43a791a3914371427132714251534121b0327073b891b8b387a2b6b475b175a194a184b0848193b783b273b17391738073b753ba4394718471b371537143713271b03170314031327073b843b891b7b4754375b175b084b783b17381738073b753547153717031)) = box27923_5_gram14_run0 := by decide +kernel

private def box27923_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram14_run0.bind (run row27923Orientation.signs 24 0xb2a6a274b273b753ba43a791a3914371427132714251534121b0327073b891b8b387a2b6b475b175a194a184b0848193))).map Grid.toRows)
private def box27923_5_gram14_run32 : Option (Grid 12) := box27923_5_gram14_run32Rows.map Grid.ofRows
private theorem box27923_5_gram14_run32_eq : (box27923_5_gram14_run0.bind (run row27923Orientation.signs 24 0xb2a6a274b273b753ba43a791a3914371427132714251534121b0327073b891b8b387a2b6b475b175a194a184b0848193)) = box27923_5_gram14_run32 := by decide +kernel

private theorem box27923_5_gram14_run : box27923_5_gram13_left.bind (run row27923Orientation.signs 56 0xb2a6a274b273b753ba43a791a3914371427132714251534121b0327073b891b8b387a2b6b475b175a194a184b0848193b783b273b17391738073b753ba4394718471b371537143713271b03170314031327073b843b891b7b4754375b175b084b783b17381738073b753547153717031) = box27923_5_gram14_run32 :=
  run_from_eq row27923Orientation.signs 32 24 0xb2a6a274b273b753ba43a791a3914371427132714251534121b0327073b891b8b387a2b6b475b175a194a184b0848193b783b273b17391738073b753ba4394718471b371537143713271b03170314031327073b843b891b7b4754375b175b084b783b17381738073b753547153717031 box27923_5_gram14_run0_eq (box27923_5_gram14_run32_eq)

def box27923_5_gram14 : Tree 12 := .close 56 0xb2a6a274b273b753ba43a791a3914371427132714251534121b0327073b891b8b387a2b6b475b175a194a184b0848193b783b273b17391738073b753ba4394718471b371537143713271b03170314031327073b843b891b7b4754375b175b084b783b17381738073b753547153717031
private theorem box27923_5_gram14_checked : box27923_5_gram14.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box27923_5_gram14_run (by decide +kernel)

private def box27923_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram13_right.bind (run row27923Orientation.signs 32 0xb2a6a274b273b753ba43a352a791a391a28143713271534142b021803270a8b973b891b7b387a2b6b475b17580b4a194a184b084a574b7839783b2738273b1739173b753ba43a7918091b97194718471b371537143713271b03170314031327094b873b891b7b4754375b175a194b084b783b173917381738073b75394715471b37153714371b7317031))).map Grid.toRows)
private def box27923_5_gram15_run0 : Option (Grid 12) := box27923_5_gram15_run0Rows.map Grid.ofRows
private theorem box27923_5_gram15_run0_eq : (box27923_5_gram13_right.bind (run row27923Orientation.signs 32 0xb2a6a274b273b753ba43a352a791a391a28143713271534142b021803270a8b973b891b7b387a2b6b475b17580b4a194a184b084a574b7839783b2738273b1739173b753ba43a7918091b97194718471b371537143713271b03170314031327094b873b891b7b4754375b175a194b084b783b173917381738073b75394715471b37153714371b7317031)) = box27923_5_gram15_run0 := by decide +kernel

private def box27923_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram15_run0.bind (run row27923Orientation.signs 32 0xb2a6a274b273b753ba43a352a791a391a28143713271534142b021803270a8b973b891b7b387a2b6b475b17580b4a194a184b084a574b7839783b2738273b1739173b753ba43a7918091))).map Grid.toRows)
private def box27923_5_gram15_run32 : Option (Grid 12) := box27923_5_gram15_run32Rows.map Grid.ofRows
private theorem box27923_5_gram15_run32_eq : (box27923_5_gram15_run0.bind (run row27923Orientation.signs 32 0xb2a6a274b273b753ba43a352a791a391a28143713271534142b021803270a8b973b891b7b387a2b6b475b17580b4a194a184b084a574b7839783b2738273b1739173b753ba43a7918091)) = box27923_5_gram15_run32 := by decide +kernel

private def box27923_5_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram15_run32.bind (run row27923Orientation.signs 5 0xb2a6a274b273b753ba43))).map Grid.toRows)
private def box27923_5_gram15_run64 : Option (Grid 12) := box27923_5_gram15_run64Rows.map Grid.ofRows
private theorem box27923_5_gram15_run64_eq : (box27923_5_gram15_run32.bind (run row27923Orientation.signs 5 0xb2a6a274b273b753ba43)) = box27923_5_gram15_run64 := by decide +kernel

private theorem box27923_5_gram15_run : box27923_5_gram13_right.bind (run row27923Orientation.signs 69 0xb2a6a274b273b753ba43a352a791a391a28143713271534142b021803270a8b973b891b7b387a2b6b475b17580b4a194a184b084a574b7839783b2738273b1739173b753ba43a7918091b97194718471b371537143713271b03170314031327094b873b891b7b4754375b175a194b084b783b173917381738073b75394715471b37153714371b7317031) = box27923_5_gram15_run64 :=
  run_from_eq row27923Orientation.signs 32 37 0xb2a6a274b273b753ba43a352a791a391a28143713271534142b021803270a8b973b891b7b387a2b6b475b17580b4a194a184b084a574b7839783b2738273b1739173b753ba43a7918091b97194718471b371537143713271b03170314031327094b873b891b7b4754375b175a194b084b783b173917381738073b75394715471b37153714371b7317031 box27923_5_gram15_run0_eq (run_from_eq row27923Orientation.signs 32 5 0xb2a6a274b273b753ba43a352a791a391a28143713271534142b021803270a8b973b891b7b387a2b6b475b17580b4a194a184b084a574b7839783b2738273b1739173b753ba43a7918091 box27923_5_gram15_run32_eq (box27923_5_gram15_run64_eq))

def box27923_5_gram15 : Tree 12 := .close 69 0xb2a6a274b273b753ba43a352a791a391a28143713271534142b021803270a8b973b891b7b387a2b6b475b17580b4a194a184b084a574b7839783b2738273b1739173b753ba43a7918091b97194718471b371537143713271b03170314031327094b873b891b7b4754375b175a194b084b783b173917381738073b75394715471b37153714371b7317031
private theorem box27923_5_gram15_checked : box27923_5_gram15.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box27923_5_gram15_run (by decide +kernel)

def box27923_5_gram13 : Tree 12 := .split 15 0x94b8b398b475b175b783b973b398b973b398b9739173b7839783b7535371 1 7 (-77427599344694) box27923_5_gram14 box27923_5_gram15
private theorem box27923_5_gram13_checked : box27923_5_gram13.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box27923_5_gram13_run box27923_5_gram13_left_eq box27923_5_gram13_right_eq box27923_5_gram14_checked box27923_5_gram15_checked

private def box27923_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram12_right.bind (run row27923Orientation.signs 10 0x4251213032102130321095b89783b973b7533271))).map Grid.toRows)
private def box27923_5_gram16_run0 : Option (Grid 12) := box27923_5_gram16_run0Rows.map Grid.ofRows
private theorem box27923_5_gram16_run0_eq : (box27923_5_gram12_right.bind (run row27923Orientation.signs 10 0x4251213032102130321095b89783b973b7533271)) = box27923_5_gram16_run0 := by decide +kernel

private theorem box27923_5_gram16_run : box27923_5_gram12_right.bind (run row27923Orientation.signs 10 0x4251213032102130321095b89783b973b7533271) = box27923_5_gram16_run0 :=
  box27923_5_gram16_run0_eq

private def box27923_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram16_run0 0 0 1 7 (-77427599344694) false).map Grid.toRows)
private def box27923_5_gram16_left : Option (Grid 12) := box27923_5_gram16_leftRows.map Grid.ofRows
private theorem box27923_5_gram16_left_eq : splitChild? row27923Orientation.signs box27923_5_gram16_run0 0 0 1 7 (-77427599344694) false = box27923_5_gram16_left := by decide +kernel

private def box27923_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram16_run0 0 0 1 7 (-77427599344694) true).map Grid.toRows)
private def box27923_5_gram16_right : Option (Grid 12) := box27923_5_gram16_rightRows.map Grid.ofRows
private theorem box27923_5_gram16_right_eq : splitChild? row27923Orientation.signs box27923_5_gram16_run0 0 0 1 7 (-77427599344694) true = box27923_5_gram16_right := by decide +kernel

private def box27923_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram16_left.bind (run row27923Orientation.signs 13 0x5271427153214350213032105021213032102130928354713271))).map Grid.toRows)
private def box27923_5_gram17_run0 : Option (Grid 12) := box27923_5_gram17_run0Rows.map Grid.ofRows
private theorem box27923_5_gram17_run0_eq : (box27923_5_gram16_left.bind (run row27923Orientation.signs 13 0x5271427153214350213032105021213032102130928354713271)) = box27923_5_gram17_run0 := by decide +kernel

private theorem box27923_5_gram17_run : box27923_5_gram16_left.bind (run row27923Orientation.signs 13 0x5271427153214350213032105021213032102130928354713271) = box27923_5_gram17_run0 :=
  box27923_5_gram17_run0_eq

private def box27923_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram17_run0 0 0 3 7 (103350262787539) false).map Grid.toRows)
private def box27923_5_gram17_left : Option (Grid 12) := box27923_5_gram17_leftRows.map Grid.ofRows
private theorem box27923_5_gram17_left_eq : splitChild? row27923Orientation.signs box27923_5_gram17_run0 0 0 3 7 (103350262787539) false = box27923_5_gram17_left := by decide +kernel

private def box27923_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram17_run0 0 0 3 7 (103350262787539) true).map Grid.toRows)
private def box27923_5_gram17_right : Option (Grid 12) := box27923_5_gram17_rightRows.map Grid.ofRows
private theorem box27923_5_gram17_right_eq : splitChild? row27923Orientation.signs box27923_5_gram17_run0 0 0 3 7 (103350262787539) true = box27923_5_gram17_right := by decide +kernel

private def box27923_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram17_left.bind (run row27923Orientation.signs 32 0x21a9a2b692a5a574a274a174ba43a742a791a391a291a2819271a897a2b6b475a194a184b783957392739173ba4394718471b398b4758193b7839783b97382739173b753b25353714371))).map Grid.toRows)
private def box27923_5_gram18_run0 : Option (Grid 12) := box27923_5_gram18_run0Rows.map Grid.ofRows
private theorem box27923_5_gram18_run0_eq : (box27923_5_gram17_left.bind (run row27923Orientation.signs 32 0x21a9a2b692a5a574a274a174ba43a742a791a391a291a2819271a897a2b6b475a194a184b783957392739173ba4394718471b398b4758193b7839783b97382739173b753b25353714371)) = box27923_5_gram18_run0 := by decide +kernel

private def box27923_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram18_run0.bind (run row27923Orientation.signs 5 0x21a9a2b692a5a574a274))).map Grid.toRows)
private def box27923_5_gram18_run32 : Option (Grid 12) := box27923_5_gram18_run32Rows.map Grid.ofRows
private theorem box27923_5_gram18_run32_eq : (box27923_5_gram18_run0.bind (run row27923Orientation.signs 5 0x21a9a2b692a5a574a274)) = box27923_5_gram18_run32 := by decide +kernel

private theorem box27923_5_gram18_run : box27923_5_gram17_left.bind (run row27923Orientation.signs 37 0x21a9a2b692a5a574a274a174ba43a742a791a391a291a2819271a897a2b6b475a194a184b783957392739173ba4394718471b398b4758193b7839783b97382739173b753b25353714371) = box27923_5_gram18_run32 :=
  run_from_eq row27923Orientation.signs 32 5 0x21a9a2b692a5a574a274a174ba43a742a791a391a291a2819271a897a2b6b475a194a184b783957392739173ba4394718471b398b4758193b7839783b97382739173b753b25353714371 box27923_5_gram18_run0_eq (box27923_5_gram18_run32_eq)

def box27923_5_gram18 : Tree 12 := .close 37 0x21a9a2b692a5a574a274a174ba43a742a791a391a291a2819271a897a2b6b475a194a184b783957392739173ba4394718471b398b4758193b7839783b97382739173b753b25353714371
private theorem box27923_5_gram18_checked : box27923_5_gram18.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box27923_5_gram18_run (by decide +kernel)

private def box27923_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram17_right.bind (run row27923Orientation.signs 32 0x926596a465b364b3928395738273b4536352527153219480965021303210b47565b363526052653252714051532150212130632032102173907380735043605270325032437132717031))).map Grid.toRows)
private def box27923_5_gram19_run0 : Option (Grid 12) := box27923_5_gram19_run0Rows.map Grid.ofRows
private theorem box27923_5_gram19_run0_eq : (box27923_5_gram17_right.bind (run row27923Orientation.signs 32 0x926596a465b364b3928395738273b4536352527153219480965021303210b47565b363526052653252714051532150212130632032102173907380735043605270325032437132717031)) = box27923_5_gram19_run0 := by decide +kernel

private def box27923_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram19_run0.bind (run row27923Orientation.signs 5 0x926596a465b364b39283))).map Grid.toRows)
private def box27923_5_gram19_run32 : Option (Grid 12) := box27923_5_gram19_run32Rows.map Grid.ofRows
private theorem box27923_5_gram19_run32_eq : (box27923_5_gram19_run0.bind (run row27923Orientation.signs 5 0x926596a465b364b39283)) = box27923_5_gram19_run32 := by decide +kernel

private theorem box27923_5_gram19_run : box27923_5_gram17_right.bind (run row27923Orientation.signs 37 0x926596a465b364b3928395738273b4536352527153219480965021303210b47565b363526052653252714051532150212130632032102173907380735043605270325032437132717031) = box27923_5_gram19_run32 :=
  run_from_eq row27923Orientation.signs 32 5 0x926596a465b364b3928395738273b4536352527153219480965021303210b47565b363526052653252714051532150212130632032102173907380735043605270325032437132717031 box27923_5_gram19_run0_eq (box27923_5_gram19_run32_eq)

def box27923_5_gram19 : Tree 12 := .close 37 0x926596a465b364b3928395738273b4536352527153219480965021303210b47565b363526052653252714051532150212130632032102173907380735043605270325032437132717031
private theorem box27923_5_gram19_checked : box27923_5_gram19.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box27923_5_gram19_run (by decide +kernel)

def box27923_5_gram17 : Tree 12 := .split 13 0x5271427153214350213032105021213032102130928354713271 3 7 (103350262787539) box27923_5_gram18 box27923_5_gram19
private theorem box27923_5_gram17_checked : box27923_5_gram17.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box27923_5_gram17_run box27923_5_gram17_left_eq box27923_5_gram17_right_eq box27923_5_gram18_checked box27923_5_gram19_checked

private def box27923_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram16_right.bind (run row27923Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27923_5_gram20_run0 : Option (Grid 12) := box27923_5_gram20_run0Rows.map Grid.ofRows
private theorem box27923_5_gram20_run0_eq : (box27923_5_gram16_right.bind (run row27923Orientation.signs 1 0x5471)) = box27923_5_gram20_run0 := by decide +kernel

private theorem box27923_5_gram20_run : box27923_5_gram16_right.bind (run row27923Orientation.signs 1 0x5471) = box27923_5_gram20_run0 :=
  box27923_5_gram20_run0_eq

private def box27923_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram20_run0 0 0 3 7 (103350262787539) false).map Grid.toRows)
private def box27923_5_gram20_left : Option (Grid 12) := box27923_5_gram20_leftRows.map Grid.ofRows
private theorem box27923_5_gram20_left_eq : splitChild? row27923Orientation.signs box27923_5_gram20_run0 0 0 3 7 (103350262787539) false = box27923_5_gram20_left := by decide +kernel

private def box27923_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram20_run0 0 0 3 7 (103350262787539) true).map Grid.toRows)
private def box27923_5_gram20_right : Option (Grid 12) := box27923_5_gram20_rightRows.map Grid.ofRows
private theorem box27923_5_gram20_right_eq : splitChild? row27923Orientation.signs box27923_5_gram20_run0 0 0 3 7 (103350262787539) true = box27923_5_gram20_right := by decide +kernel

private def box27923_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram20_left.bind (run row27923Orientation.signs 32 0xa2b6ba84a274b273ba43a891a791a3918471427121803210b398a897b475a194a1848193b783b973917394718471437182712180b39843759783b9738273917381738073b75353717031))).map Grid.toRows)
private def box27923_5_gram21_run0 : Option (Grid 12) := box27923_5_gram21_run0Rows.map Grid.ofRows
private theorem box27923_5_gram21_run0_eq : (box27923_5_gram20_left.bind (run row27923Orientation.signs 32 0xa2b6ba84a274b273ba43a891a791a3918471427121803210b398a897b475a194a1848193b783b973917394718471437182712180b39843759783b9738273917381738073b75353717031)) = box27923_5_gram21_run0 := by decide +kernel

private def box27923_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram21_run0.bind (run row27923Orientation.signs 5 0xa2b6ba84a274b273ba43))).map Grid.toRows)
private def box27923_5_gram21_run32 : Option (Grid 12) := box27923_5_gram21_run32Rows.map Grid.ofRows
private theorem box27923_5_gram21_run32_eq : (box27923_5_gram21_run0.bind (run row27923Orientation.signs 5 0xa2b6ba84a274b273ba43)) = box27923_5_gram21_run32 := by decide +kernel

private theorem box27923_5_gram21_run : box27923_5_gram20_left.bind (run row27923Orientation.signs 37 0xa2b6ba84a274b273ba43a891a791a3918471427121803210b398a897b475a194a1848193b783b973917394718471437182712180b39843759783b9738273917381738073b75353717031) = box27923_5_gram21_run32 :=
  run_from_eq row27923Orientation.signs 32 5 0xa2b6ba84a274b273ba43a891a791a3918471427121803210b398a897b475a194a1848193b783b973917394718471437182712180b39843759783b9738273917381738073b75353717031 box27923_5_gram21_run0_eq (box27923_5_gram21_run32_eq)

def box27923_5_gram21 : Tree 12 := .close 37 0xa2b6ba84a274b273ba43a891a791a3918471427121803210b398a897b475a194a1848193b783b973917394718471437182712180b39843759783b9738273917381738073b75353717031
private theorem box27923_5_gram21_checked : box27923_5_gram21.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box27923_5_gram21_run (by decide +kernel)

private def box27923_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram20_right.bind (run row27923Orientation.signs 23 0xa2b6ba53b253a253a543a352527121303210a395a574a7912130a194957391739471437597839173537143713271))).map Grid.toRows)
private def box27923_5_gram22_run0 : Option (Grid 12) := box27923_5_gram22_run0Rows.map Grid.ofRows
private theorem box27923_5_gram22_run0_eq : (box27923_5_gram20_right.bind (run row27923Orientation.signs 23 0xa2b6ba53b253a253a543a352527121303210a395a574a7912130a194957391739471437597839173537143713271)) = box27923_5_gram22_run0 := by decide +kernel

private theorem box27923_5_gram22_run : box27923_5_gram20_right.bind (run row27923Orientation.signs 23 0xa2b6ba53b253a253a543a352527121303210a395a574a7912130a194957391739471437597839173537143713271) = box27923_5_gram22_run0 :=
  box27923_5_gram22_run0_eq

def box27923_5_gram22 : Tree 12 := .close 23 0xa2b6ba53b253a253a543a352527121303210a395a574a7912130a194957391739471437597839173537143713271
private theorem box27923_5_gram22_checked : box27923_5_gram22.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box27923_5_gram22_run (by decide +kernel)

def box27923_5_gram20 : Tree 12 := .split 1 0x5471 3 7 (103350262787539) box27923_5_gram21 box27923_5_gram22
private theorem box27923_5_gram20_checked : box27923_5_gram20.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box27923_5_gram20_run box27923_5_gram20_left_eq box27923_5_gram20_right_eq box27923_5_gram21_checked box27923_5_gram22_checked

def box27923_5_gram16 : Tree 12 := .split 10 0x4251213032102130321095b89783b973b7533271 1 7 (-77427599344694) box27923_5_gram17 box27923_5_gram20
private theorem box27923_5_gram16_checked : box27923_5_gram16.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box27923_5_gram16_run box27923_5_gram16_left_eq box27923_5_gram16_right_eq box27923_5_gram17_checked box27923_5_gram20_checked

def box27923_5_gram12 : Tree 12 := .split 2 0x85415471 3 7 (91944236588365) box27923_5_gram13 box27923_5_gram16
private theorem box27923_5_gram12_checked : box27923_5_gram12.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box27923_5_gram12_run box27923_5_gram12_left_eq box27923_5_gram12_right_eq box27923_5_gram13_checked box27923_5_gram16_checked

def box27923_5_gram6 : Tree 12 := .split 0 0x0 1 7 (-89116408366095) box27923_5_gram7 box27923_5_gram12
private theorem box27923_5_gram6_checked : box27923_5_gram6.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27923_5_gram6_run box27923_5_gram6_left_eq box27923_5_gram6_right_eq box27923_5_gram7_checked box27923_5_gram12_checked

def box27923_5_gram4 : Tree 12 := .split 0 0x0 3 7 (69132184190016) box27923_5_gram5 box27923_5_gram6
private theorem box27923_5_gram4_checked : box27923_5_gram4.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box27923_5_gram4_run box27923_5_gram4_left_eq box27923_5_gram4_right_eq box27923_5_gram5_checked box27923_5_gram6_checked

private def box27923_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram3_right.bind (run row27923Orientation.signs 13 0x7154547171545471715454717154547171545471854171545471))).map Grid.toRows)
private def box27923_5_gram23_run0 : Option (Grid 12) := box27923_5_gram23_run0Rows.map Grid.ofRows
private theorem box27923_5_gram23_run0_eq : (box27923_5_gram3_right.bind (run row27923Orientation.signs 13 0x7154547171545471715454717154547171545471854171545471)) = box27923_5_gram23_run0 := by decide +kernel

private theorem box27923_5_gram23_run : box27923_5_gram3_right.bind (run row27923Orientation.signs 13 0x7154547171545471715454717154547171545471854171545471) = box27923_5_gram23_run0 :=
  box27923_5_gram23_run0_eq

private def box27923_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram23_run0 0 0 3 7 (70218138456671) false).map Grid.toRows)
private def box27923_5_gram23_left : Option (Grid 12) := box27923_5_gram23_leftRows.map Grid.ofRows
private theorem box27923_5_gram23_left_eq : splitChild? row27923Orientation.signs box27923_5_gram23_run0 0 0 3 7 (70218138456671) false = box27923_5_gram23_left := by decide +kernel

private def box27923_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram23_run0 0 0 3 7 (70218138456671) true).map Grid.toRows)
private def box27923_5_gram23_right : Option (Grid 12) := box27923_5_gram23_rightRows.map Grid.ofRows
private theorem box27923_5_gram23_right_eq : splitChild? row27923Orientation.signs box27923_5_gram23_run0 0 0 3 7 (70218138456671) true = box27923_5_gram23_right := by decide +kernel

private def box27923_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram23_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371))).map Grid.toRows)
private def box27923_5_gram24_run0 : Option (Grid 12) := box27923_5_gram24_run0Rows.map Grid.ofRows
private theorem box27923_5_gram24_run0_eq : (box27923_5_gram23_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371)) = box27923_5_gram24_run0 := by decide +kernel

private theorem box27923_5_gram24_run : box27923_5_gram23_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371) = box27923_5_gram24_run0 :=
  box27923_5_gram24_run0_eq

def box27923_5_gram24 : Tree 12 := .close 5 0xb38773b5b783b7535371
private theorem box27923_5_gram24_checked : box27923_5_gram24.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box27923_5_gram24_run (by decide +kernel)

private def box27923_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram23_right.bind (run row27923Orientation.signs 32 0xa3959175a194a574a79195b894b8a194a784857194718471a18481939175321095b894b8b475b781857184718193b175917571545471215095b8b753957185718193917391757154957350715341703195b85043857154714371437571549783b973b75354715371))).map Grid.toRows)
private def box27923_5_gram25_run0 : Option (Grid 12) := box27923_5_gram25_run0Rows.map Grid.ofRows
private theorem box27923_5_gram25_run0_eq : (box27923_5_gram23_right.bind (run row27923Orientation.signs 32 0xa3959175a194a574a79195b894b8a194a784857194718471a18481939175321095b894b8b475b781857184718193b175917571545471215095b8b753957185718193917391757154957350715341703195b85043857154714371437571549783b973b75354715371)) = box27923_5_gram25_run0 := by decide +kernel

private def box27923_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram25_run0.bind (run row27923Orientation.signs 20 0xa3959175a194a574a79195b894b8a194a784857194718471a18481939175321095b894b8b475b781))).map Grid.toRows)
private def box27923_5_gram25_run32 : Option (Grid 12) := box27923_5_gram25_run32Rows.map Grid.ofRows
private theorem box27923_5_gram25_run32_eq : (box27923_5_gram25_run0.bind (run row27923Orientation.signs 20 0xa3959175a194a574a79195b894b8a194a784857194718471a18481939175321095b894b8b475b781)) = box27923_5_gram25_run32 := by decide +kernel

private theorem box27923_5_gram25_run : box27923_5_gram23_right.bind (run row27923Orientation.signs 52 0xa3959175a194a574a79195b894b8a194a784857194718471a18481939175321095b894b8b475b781857184718193b175917571545471215095b8b753957185718193917391757154957350715341703195b85043857154714371437571549783b973b75354715371) = box27923_5_gram25_run32 :=
  run_from_eq row27923Orientation.signs 32 20 0xa3959175a194a574a79195b894b8a194a784857194718471a18481939175321095b894b8b475b781857184718193b175917571545471215095b8b753957185718193917391757154957350715341703195b85043857154714371437571549783b973b75354715371 box27923_5_gram25_run0_eq (box27923_5_gram25_run32_eq)

private def box27923_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram25_run32 0 0 3 7 (92487213721692) false).map Grid.toRows)
private def box27923_5_gram25_left : Option (Grid 12) := box27923_5_gram25_leftRows.map Grid.ofRows
private theorem box27923_5_gram25_left_eq : splitChild? row27923Orientation.signs box27923_5_gram25_run32 0 0 3 7 (92487213721692) false = box27923_5_gram25_left := by decide +kernel

private def box27923_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram25_run32 0 0 3 7 (92487213721692) true).map Grid.toRows)
private def box27923_5_gram25_right : Option (Grid 12) := box27923_5_gram25_rightRows.map Grid.ofRows
private theorem box27923_5_gram25_right_eq : splitChild? row27923Orientation.signs box27923_5_gram25_run32 0 0 3 7 (92487213721692) true = box27923_5_gram25_right := by decide +kernel

private def box27923_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram25_left.bind (run row27923Orientation.signs 14 0x312032b721b7b2a6b375b175b783b753b253a253ba43537143713270))).map Grid.toRows)
private def box27923_5_gram26_run0 : Option (Grid 12) := box27923_5_gram26_run0Rows.map Grid.ofRows
private theorem box27923_5_gram26_run0_eq : (box27923_5_gram25_left.bind (run row27923Orientation.signs 14 0x312032b721b7b2a6b375b175b783b753b253a253ba43537143713270)) = box27923_5_gram26_run0 := by decide +kernel

private theorem box27923_5_gram26_run : box27923_5_gram25_left.bind (run row27923Orientation.signs 14 0x312032b721b7b2a6b375b175b783b753b253a253ba43537143713270) = box27923_5_gram26_run0 :=
  box27923_5_gram26_run0_eq

def box27923_5_gram26 : Tree 12 := .close 14 0x312032b721b7b2a6b375b175b783b753b253a253ba43537143713270
private theorem box27923_5_gram26_checked : box27923_5_gram26.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box27923_5_gram26_run (by decide +kernel)

private def box27923_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram25_right.bind (run row27923Orientation.signs 18 0xa53252715341327021303210a2b632a5a395a5742173ba53b253a543a791537143717031))).map Grid.toRows)
private def box27923_5_gram27_run0 : Option (Grid 12) := box27923_5_gram27_run0Rows.map Grid.ofRows
private theorem box27923_5_gram27_run0_eq : (box27923_5_gram25_right.bind (run row27923Orientation.signs 18 0xa53252715341327021303210a2b632a5a395a5742173ba53b253a543a791537143717031)) = box27923_5_gram27_run0 := by decide +kernel

private theorem box27923_5_gram27_run : box27923_5_gram25_right.bind (run row27923Orientation.signs 18 0xa53252715341327021303210a2b632a5a395a5742173ba53b253a543a791537143717031) = box27923_5_gram27_run0 :=
  box27923_5_gram27_run0_eq

def box27923_5_gram27 : Tree 12 := .close 18 0xa53252715341327021303210a2b632a5a395a5742173ba53b253a543a791537143717031
private theorem box27923_5_gram27_checked : box27923_5_gram27.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box27923_5_gram27_run (by decide +kernel)

def box27923_5_gram25 : Tree 12 := .split 52 0xa3959175a194a574a79195b894b8a194a784857194718471a18481939175321095b894b8b475b781857184718193b175917571545471215095b8b753957185718193917391757154957350715341703195b85043857154714371437571549783b973b75354715371 3 7 (92487213721692) box27923_5_gram26 box27923_5_gram27
private theorem box27923_5_gram25_checked : box27923_5_gram25.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box27923_5_gram25_run box27923_5_gram25_left_eq box27923_5_gram25_right_eq box27923_5_gram26_checked box27923_5_gram27_checked

def box27923_5_gram23 : Tree 12 := .split 13 0x7154547171545471715454717154547171545471854171545471 3 7 (70218138456671) box27923_5_gram24 box27923_5_gram25
private theorem box27923_5_gram23_checked : box27923_5_gram23.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box27923_5_gram23_run box27923_5_gram23_left_eq box27923_5_gram23_right_eq box27923_5_gram24_checked box27923_5_gram25_checked

def box27923_5_gram3 : Tree 12 := .split 0 0x0 1 7 (-65738790323292) box27923_5_gram4 box27923_5_gram23
private theorem box27923_5_gram3_checked : box27923_5_gram3.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box27923_5_gram3_run box27923_5_gram3_left_eq box27923_5_gram3_right_eq box27923_5_gram4_checked box27923_5_gram23_checked

private def box27923_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram2_right.bind (run row27923Orientation.signs 2 0x32102130))).map Grid.toRows)
private def box27923_5_gram28_run0 : Option (Grid 12) := box27923_5_gram28_run0Rows.map Grid.ofRows
private theorem box27923_5_gram28_run0_eq : (box27923_5_gram2_right.bind (run row27923Orientation.signs 2 0x32102130)) = box27923_5_gram28_run0 := by decide +kernel

private theorem box27923_5_gram28_run : box27923_5_gram2_right.bind (run row27923Orientation.signs 2 0x32102130) = box27923_5_gram28_run0 :=
  box27923_5_gram28_run0_eq

private def box27923_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram28_run0 0 0 1 7 (-65738790323292) false).map Grid.toRows)
private def box27923_5_gram28_left : Option (Grid 12) := box27923_5_gram28_leftRows.map Grid.ofRows
private theorem box27923_5_gram28_left_eq : splitChild? row27923Orientation.signs box27923_5_gram28_run0 0 0 1 7 (-65738790323292) false = box27923_5_gram28_left := by decide +kernel

private def box27923_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_5_gram28_run0 0 0 1 7 (-65738790323292) true).map Grid.toRows)
private def box27923_5_gram28_right : Option (Grid 12) := box27923_5_gram28_rightRows.map Grid.ofRows
private theorem box27923_5_gram28_right_eq : splitChild? row27923Orientation.signs box27923_5_gram28_run0 0 0 1 7 (-65738790323292) true = box27923_5_gram28_right := by decide +kernel

private def box27923_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram28_left.bind (run row27923Orientation.signs 32 0x96a464b39653b45394539562635295715471437152715321948064a96395b47565b39652635271328032408194809650435065b3978392839183635265328132527153215021213063203210957382735273917390738073b7539572605271328032703250327321532121303210978392838273732121303210213032102173738182713271))).map Grid.toRows)
private def box27923_5_gram29_run0 : Option (Grid 12) := box27923_5_gram29_run0Rows.map Grid.ofRows
private theorem box27923_5_gram29_run0_eq : (box27923_5_gram28_left.bind (run row27923Orientation.signs 32 0x96a464b39653b45394539562635295715471437152715321948064a96395b47565b39652635271328032408194809650435065b3978392839183635265328132527153215021213063203210957382735273917390738073b7539572605271328032703250327321532121303210978392838273732121303210213032102173738182713271)) = box27923_5_gram29_run0 := by decide +kernel

private def box27923_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram29_run0.bind (run row27923Orientation.signs 32 0x96a464b39653b45394539562635295715471437152715321948064a96395b47565b39652635271328032408194809650435065b3978392839183635265328132527153215021))).map Grid.toRows)
private def box27923_5_gram29_run32 : Option (Grid 12) := box27923_5_gram29_run32Rows.map Grid.ofRows
private theorem box27923_5_gram29_run32_eq : (box27923_5_gram29_run0.bind (run row27923Orientation.signs 32 0x96a464b39653b45394539562635295715471437152715321948064a96395b47565b39652635271328032408194809650435065b3978392839183635265328132527153215021)) = box27923_5_gram29_run32 := by decide +kernel

private def box27923_5_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram29_run32.bind (run row27923Orientation.signs 3 0x96a464b39653))).map Grid.toRows)
private def box27923_5_gram29_run64 : Option (Grid 12) := box27923_5_gram29_run64Rows.map Grid.ofRows
private theorem box27923_5_gram29_run64_eq : (box27923_5_gram29_run32.bind (run row27923Orientation.signs 3 0x96a464b39653)) = box27923_5_gram29_run64 := by decide +kernel

private theorem box27923_5_gram29_run : box27923_5_gram28_left.bind (run row27923Orientation.signs 67 0x96a464b39653b45394539562635295715471437152715321948064a96395b47565b39652635271328032408194809650435065b3978392839183635265328132527153215021213063203210957382735273917390738073b7539572605271328032703250327321532121303210978392838273732121303210213032102173738182713271) = box27923_5_gram29_run64 :=
  run_from_eq row27923Orientation.signs 32 35 0x96a464b39653b45394539562635295715471437152715321948064a96395b47565b39652635271328032408194809650435065b3978392839183635265328132527153215021213063203210957382735273917390738073b7539572605271328032703250327321532121303210978392838273732121303210213032102173738182713271 box27923_5_gram29_run0_eq (run_from_eq row27923Orientation.signs 32 3 0x96a464b39653b45394539562635295715471437152715321948064a96395b47565b39652635271328032408194809650435065b3978392839183635265328132527153215021 box27923_5_gram29_run32_eq (box27923_5_gram29_run64_eq))

def box27923_5_gram29 : Tree 12 := .close 67 0x96a464b39653b45394539562635295715471437152715321948064a96395b47565b39652635271328032408194809650435065b3978392839183635265328132527153215021213063203210957382735273917390738073b7539572605271328032703250327321532121303210978392838273732121303210213032102173738182713271
private theorem box27923_5_gram29_checked : box27923_5_gram29.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box27923_5_gram29_run (by decide +kernel)

private def box27923_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram28_right.bind (run row27923Orientation.signs 32 0x96a49653945395629652645263529571437152714271532143502130321094b8b475715465b364b3928391839173b753b453b982957263528132847154718271527132715321502121303210715465b397839283b2536352653281325471827152713271732153212130632032107154605254715271327121303210715450435471437132714251213071545471327171545471))).map Grid.toRows)
private def box27923_5_gram30_run0 : Option (Grid 12) := box27923_5_gram30_run0Rows.map Grid.ofRows
private theorem box27923_5_gram30_run0_eq : (box27923_5_gram28_right.bind (run row27923Orientation.signs 32 0x96a49653945395629652645263529571437152714271532143502130321094b8b475715465b364b3928391839173b753b453b982957263528132847154718271527132715321502121303210715465b397839283b2536352653281325471827152713271732153212130632032107154605254715271327121303210715450435471437132714251213071545471327171545471)) = box27923_5_gram30_run0 := by decide +kernel

private def box27923_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram30_run0.bind (run row27923Orientation.signs 32 0x96a49653945395629652645263529571437152714271532143502130321094b8b475715465b364b3928391839173b753b453b982957263528132847154718271527132715321502121303210715465b397839283))).map Grid.toRows)
private def box27923_5_gram30_run32 : Option (Grid 12) := box27923_5_gram30_run32Rows.map Grid.ofRows
private theorem box27923_5_gram30_run32_eq : (box27923_5_gram30_run0.bind (run row27923Orientation.signs 32 0x96a49653945395629652645263529571437152714271532143502130321094b8b475715465b364b3928391839173b753b453b982957263528132847154718271527132715321502121303210715465b397839283)) = box27923_5_gram30_run32 := by decide +kernel

private def box27923_5_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_5_gram30_run32.bind (run row27923Orientation.signs 10 0x96a4965394539562965264526352957143715271))).map Grid.toRows)
private def box27923_5_gram30_run64 : Option (Grid 12) := box27923_5_gram30_run64Rows.map Grid.ofRows
private theorem box27923_5_gram30_run64_eq : (box27923_5_gram30_run32.bind (run row27923Orientation.signs 10 0x96a4965394539562965264526352957143715271)) = box27923_5_gram30_run64 := by decide +kernel

private theorem box27923_5_gram30_run : box27923_5_gram28_right.bind (run row27923Orientation.signs 74 0x96a49653945395629652645263529571437152714271532143502130321094b8b475715465b364b3928391839173b753b453b982957263528132847154718271527132715321502121303210715465b397839283b2536352653281325471827152713271732153212130632032107154605254715271327121303210715450435471437132714251213071545471327171545471) = box27923_5_gram30_run64 :=
  run_from_eq row27923Orientation.signs 32 42 0x96a49653945395629652645263529571437152714271532143502130321094b8b475715465b364b3928391839173b753b453b982957263528132847154718271527132715321502121303210715465b397839283b2536352653281325471827152713271732153212130632032107154605254715271327121303210715450435471437132714251213071545471327171545471 box27923_5_gram30_run0_eq (run_from_eq row27923Orientation.signs 32 10 0x96a49653945395629652645263529571437152714271532143502130321094b8b475715465b364b3928391839173b753b453b982957263528132847154718271527132715321502121303210715465b397839283 box27923_5_gram30_run32_eq (box27923_5_gram30_run64_eq))

def box27923_5_gram30 : Tree 12 := .close 74 0x96a49653945395629652645263529571437152714271532143502130321094b8b475715465b364b3928391839173b753b453b982957263528132847154718271527132715321502121303210715465b397839283b2536352653281325471827152713271732153212130632032107154605254715271327121303210715450435471437132714251213071545471327171545471
private theorem box27923_5_gram30_checked : box27923_5_gram30.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box27923_5_gram30_run (by decide +kernel)

def box27923_5_gram28 : Tree 12 := .split 2 0x32102130 1 7 (-65738790323292) box27923_5_gram29 box27923_5_gram30
private theorem box27923_5_gram28_checked : box27923_5_gram28.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27923_5_gram28_run box27923_5_gram28_left_eq box27923_5_gram28_right_eq box27923_5_gram29_checked box27923_5_gram30_checked

def box27923_5_gram2 : Tree 12 := .split 0 0x0 3 7 (114756288986714) box27923_5_gram3 box27923_5_gram28
theorem box27923_5_gram2_checked : box27923_5_gram2.checkToFrom row27923Orientation.signs (fun _ => false) box27923_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27923_5_gram2_run box27923_5_gram2_left_eq box27923_5_gram2_right_eq box27923_5_gram3_checked box27923_5_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
