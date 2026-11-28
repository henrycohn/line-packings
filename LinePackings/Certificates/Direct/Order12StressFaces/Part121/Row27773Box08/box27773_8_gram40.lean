module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box08.Bounds

/-! # Gram checks for row 27773 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27773_8_gram40_run : box27773_8_gram0_right.bind (run row27773Orientation.signs 0 0x0) = box27773_8_gram0_right :=
  run_from_zero row27773Orientation.signs 0 box27773_8_gram0_right

private def box27773_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram0_right 0 0 1 2 (87516924846800) false).map Grid.toRows)
private def box27773_8_gram40_left : Option (Grid 12) := box27773_8_gram40_leftRows.map Grid.ofRows
private theorem box27773_8_gram40_left_eq : splitChild? row27773Orientation.signs box27773_8_gram0_right 0 0 1 2 (87516924846800) false = box27773_8_gram40_left := by decide +kernel

private def box27773_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram0_right 0 0 1 2 (87516924846800) true).map Grid.toRows)
private def box27773_8_gram40_right : Option (Grid 12) := box27773_8_gram40_rightRows.map Grid.ofRows
private theorem box27773_8_gram40_right_eq : splitChild? row27773Orientation.signs box27773_8_gram0_right 0 0 1 2 (87516924846800) true = box27773_8_gram40_right := by decide +kernel

private def box27773_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram40_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
private def box27773_8_gram41_run0 : Option (Grid 12) := box27773_8_gram41_run0Rows.map Grid.ofRows
private theorem box27773_8_gram41_run0_eq : (box27773_8_gram40_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_8_gram41_run0 := by decide +kernel

private theorem box27773_8_gram41_run : box27773_8_gram40_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_8_gram41_run0 :=
  box27773_8_gram41_run0_eq

private def box27773_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram41_run0 0 0 0 5 (161973164625161) false).map Grid.toRows)
private def box27773_8_gram41_left : Option (Grid 12) := box27773_8_gram41_leftRows.map Grid.ofRows
private theorem box27773_8_gram41_left_eq : splitChild? row27773Orientation.signs box27773_8_gram41_run0 0 0 0 5 (161973164625161) false = box27773_8_gram41_left := by decide +kernel

private def box27773_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram41_run0 0 0 0 5 (161973164625161) true).map Grid.toRows)
private def box27773_8_gram41_right : Option (Grid 12) := box27773_8_gram41_rightRows.map Grid.ofRows
private theorem box27773_8_gram41_right_eq : splitChild? row27773Orientation.signs box27773_8_gram41_run0 0 0 0 5 (161973164625161) true = box27773_8_gram41_right := by decide +kernel

private def box27773_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram41_left.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27773_8_gram42_run0 : Option (Grid 12) := box27773_8_gram42_run0Rows.map Grid.ofRows
private theorem box27773_8_gram42_run0_eq : (box27773_8_gram41_left.bind (run row27773Orientation.signs 1 0x4051)) = box27773_8_gram42_run0 := by decide +kernel

private theorem box27773_8_gram42_run : box27773_8_gram41_left.bind (run row27773Orientation.signs 1 0x4051) = box27773_8_gram42_run0 :=
  box27773_8_gram42_run0_eq

private def box27773_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram42_run0 0 0 1 2 (54873979622446) false).map Grid.toRows)
private def box27773_8_gram42_left : Option (Grid 12) := box27773_8_gram42_leftRows.map Grid.ofRows
private theorem box27773_8_gram42_left_eq : splitChild? row27773Orientation.signs box27773_8_gram42_run0 0 0 1 2 (54873979622446) false = box27773_8_gram42_left := by decide +kernel

private def box27773_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram42_run0 0 0 1 2 (54873979622446) true).map Grid.toRows)
private def box27773_8_gram42_right : Option (Grid 12) := box27773_8_gram42_rightRows.map Grid.ofRows
private theorem box27773_8_gram42_right_eq : splitChild? row27773Orientation.signs box27773_8_gram42_run0 0 0 1 2 (54873979622446) true = box27773_8_gram42_right := by decide +kernel

private def box27773_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram42_left.bind (run row27773Orientation.signs 1 0xa271))).map Grid.toRows)
private def box27773_8_gram43_run0 : Option (Grid 12) := box27773_8_gram43_run0Rows.map Grid.ofRows
private theorem box27773_8_gram43_run0_eq : (box27773_8_gram42_left.bind (run row27773Orientation.signs 1 0xa271)) = box27773_8_gram43_run0 := by decide +kernel

private theorem box27773_8_gram43_run : box27773_8_gram42_left.bind (run row27773Orientation.signs 1 0xa271) = box27773_8_gram43_run0 :=
  box27773_8_gram43_run0_eq

private def box27773_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram43_run0 0 0 0 5 (139403343787288) false).map Grid.toRows)
private def box27773_8_gram43_left : Option (Grid 12) := box27773_8_gram43_leftRows.map Grid.ofRows
private theorem box27773_8_gram43_left_eq : splitChild? row27773Orientation.signs box27773_8_gram43_run0 0 0 0 5 (139403343787288) false = box27773_8_gram43_left := by decide +kernel

private def box27773_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram43_run0 0 0 0 5 (139403343787288) true).map Grid.toRows)
private def box27773_8_gram43_right : Option (Grid 12) := box27773_8_gram43_rightRows.map Grid.ofRows
private theorem box27773_8_gram43_right_eq : splitChild? row27773Orientation.signs box27773_8_gram43_run0 0 0 0 5 (139403343787288) true = box27773_8_gram43_right := by decide +kernel

private def box27773_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram43_left.bind (run row27773Orientation.signs 11 0xa495a065954090537642405160214350325053105210))).map Grid.toRows)
private def box27773_8_gram44_run0 : Option (Grid 12) := box27773_8_gram44_run0Rows.map Grid.ofRows
private theorem box27773_8_gram44_run0_eq : (box27773_8_gram43_left.bind (run row27773Orientation.signs 11 0xa495a065954090537642405160214350325053105210)) = box27773_8_gram44_run0 := by decide +kernel

private theorem box27773_8_gram44_run : box27773_8_gram43_left.bind (run row27773Orientation.signs 11 0xa495a065954090537642405160214350325053105210) = box27773_8_gram44_run0 :=
  box27773_8_gram44_run0_eq

private def box27773_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram44_run0 0 0 1 2 (38552507010269) false).map Grid.toRows)
private def box27773_8_gram44_left : Option (Grid 12) := box27773_8_gram44_leftRows.map Grid.ofRows
private theorem box27773_8_gram44_left_eq : splitChild? row27773Orientation.signs box27773_8_gram44_run0 0 0 1 2 (38552507010269) false = box27773_8_gram44_left := by decide +kernel

private def box27773_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram44_run0 0 0 1 2 (38552507010269) true).map Grid.toRows)
private def box27773_8_gram44_right : Option (Grid 12) := box27773_8_gram44_rightRows.map Grid.ofRows
private theorem box27773_8_gram44_right_eq : splitChild? row27773Orientation.signs box27773_8_gram44_run0 0 0 1 2 (38552507010269) true = box27773_8_gram44_right := by decide +kernel

private def box27773_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram44_left.bind (run row27773Orientation.signs 32 0x63a2a3826372763282a1a281827132717321632173a8a2b6a365a165715461a275328132713282a1a28182713271a72175216321a640634073a8a2b6a365a165a065715461a27532813282a1a2818271a72163214321a021a450a640634073a8a2b6427660a5a365a06561a2a152813282a1a2818271a7217621a32163214321a021a450a6406340a2b6427660a5a06561a2a152813282a1a28182717621a021a450a640a2b660a5a06561a2a152813282a1a2818271a6214321a021a450a2b6427660a5a0658132a2818271a6217621a021a6406320a2657564b2646472615260528132a28182714251a021612052103210))).map Grid.toRows)
private def box27773_8_gram45_run0 : Option (Grid 12) := box27773_8_gram45_run0Rows.map Grid.ofRows
private theorem box27773_8_gram45_run0_eq : (box27773_8_gram44_left.bind (run row27773Orientation.signs 32 0x63a2a3826372763282a1a281827132717321632173a8a2b6a365a165715461a275328132713282a1a28182713271a72175216321a640634073a8a2b6a365a165a065715461a27532813282a1a2818271a72163214321a021a450a640634073a8a2b6427660a5a365a06561a2a152813282a1a2818271a7217621a32163214321a021a450a6406340a2b6427660a5a06561a2a152813282a1a28182717621a021a450a640a2b660a5a06561a2a152813282a1a2818271a6214321a021a450a2b6427660a5a0658132a2818271a6217621a021a6406320a2657564b2646472615260528132a28182714251a021612052103210)) = box27773_8_gram45_run0 := by decide +kernel

private def box27773_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram45_run0.bind (run row27773Orientation.signs 32 0x63a2a3826372763282a1a281827132717321632173a8a2b6a365a165715461a275328132713282a1a28182713271a72175216321a640634073a8a2b6a365a165a065715461a27532813282a1a2818271a72163214321a021a450a640634073a8a2b6427660a5a365a06561a2a152813282a1a2818271a7217621a32163214321a021a450a6406340a2b6427660a5a06561a2a152813282a1a28182717621a021a450a640a2b660a5a06561a2a152813282a1))).map Grid.toRows)
private def box27773_8_gram45_run32 : Option (Grid 12) := box27773_8_gram45_run32Rows.map Grid.ofRows
private theorem box27773_8_gram45_run32_eq : (box27773_8_gram45_run0.bind (run row27773Orientation.signs 32 0x63a2a3826372763282a1a281827132717321632173a8a2b6a365a165715461a275328132713282a1a28182713271a72175216321a640634073a8a2b6a365a165a065715461a27532813282a1a2818271a72163214321a021a450a640634073a8a2b6427660a5a365a06561a2a152813282a1a2818271a7217621a32163214321a021a450a6406340a2b6427660a5a06561a2a152813282a1a28182717621a021a450a640a2b660a5a06561a2a152813282a1)) = box27773_8_gram45_run32 := by decide +kernel

private def box27773_8_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram45_run32.bind (run row27773Orientation.signs 32 0x63a2a3826372763282a1a281827132717321632173a8a2b6a365a165715461a275328132713282a1a28182713271a72175216321a640634073a8a2b6a365a165a065715461a27532813282a1a2818271a72163214321a021a450a640634073a8a2b6427660a5a365a06561a2a152813282a1))).map Grid.toRows)
private def box27773_8_gram45_run64 : Option (Grid 12) := box27773_8_gram45_run64Rows.map Grid.ofRows
private theorem box27773_8_gram45_run64_eq : (box27773_8_gram45_run32.bind (run row27773Orientation.signs 32 0x63a2a3826372763282a1a281827132717321632173a8a2b6a365a165715461a275328132713282a1a28182713271a72175216321a640634073a8a2b6a365a165a065715461a27532813282a1a2818271a72163214321a021a450a640634073a8a2b6427660a5a365a06561a2a152813282a1)) = box27773_8_gram45_run64 := by decide +kernel

private def box27773_8_gram45_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram45_run64.bind (run row27773Orientation.signs 25 0x63a2a3826372763282a1a281827132717321632173a8a2b6a365a165715461a275328132713282a1a28182713271a7217521))).map Grid.toRows)
private def box27773_8_gram45_run96 : Option (Grid 12) := box27773_8_gram45_run96Rows.map Grid.ofRows
private theorem box27773_8_gram45_run96_eq : (box27773_8_gram45_run64.bind (run row27773Orientation.signs 25 0x63a2a3826372763282a1a281827132717321632173a8a2b6a365a165715461a275328132713282a1a28182713271a7217521)) = box27773_8_gram45_run96 := by decide +kernel

private theorem box27773_8_gram45_run : box27773_8_gram44_left.bind (run row27773Orientation.signs 121 0x63a2a3826372763282a1a281827132717321632173a8a2b6a365a165715461a275328132713282a1a28182713271a72175216321a640634073a8a2b6a365a165a065715461a27532813282a1a2818271a72163214321a021a450a640634073a8a2b6427660a5a365a06561a2a152813282a1a2818271a7217621a32163214321a021a450a6406340a2b6427660a5a06561a2a152813282a1a28182717621a021a450a640a2b660a5a06561a2a152813282a1a2818271a6214321a021a450a2b6427660a5a0658132a2818271a6217621a021a6406320a2657564b2646472615260528132a28182714251a021612052103210) = box27773_8_gram45_run96 :=
  run_from_eq row27773Orientation.signs 32 89 0x63a2a3826372763282a1a281827132717321632173a8a2b6a365a165715461a275328132713282a1a28182713271a72175216321a640634073a8a2b6a365a165a065715461a27532813282a1a2818271a72163214321a021a450a640634073a8a2b6427660a5a365a06561a2a152813282a1a2818271a7217621a32163214321a021a450a6406340a2b6427660a5a06561a2a152813282a1a28182717621a021a450a640a2b660a5a06561a2a152813282a1a2818271a6214321a021a450a2b6427660a5a0658132a2818271a6217621a021a6406320a2657564b2646472615260528132a28182714251a021612052103210 box27773_8_gram45_run0_eq (run_from_eq row27773Orientation.signs 32 57 0x63a2a3826372763282a1a281827132717321632173a8a2b6a365a165715461a275328132713282a1a28182713271a72175216321a640634073a8a2b6a365a165a065715461a27532813282a1a2818271a72163214321a021a450a640634073a8a2b6427660a5a365a06561a2a152813282a1a2818271a7217621a32163214321a021a450a6406340a2b6427660a5a06561a2a152813282a1a28182717621a021a450a640a2b660a5a06561a2a152813282a1 box27773_8_gram45_run32_eq (run_from_eq row27773Orientation.signs 32 25 0x63a2a3826372763282a1a281827132717321632173a8a2b6a365a165715461a275328132713282a1a28182713271a72175216321a640634073a8a2b6a365a165a065715461a27532813282a1a2818271a72163214321a021a450a640634073a8a2b6427660a5a365a06561a2a152813282a1 box27773_8_gram45_run64_eq (box27773_8_gram45_run96_eq)))

def box27773_8_gram45 : Tree 12 := .close 121 0x63a2a3826372763282a1a281827132717321632173a8a2b6a365a165715461a275328132713282a1a28182713271a72175216321a640634073a8a2b6a365a165a065715461a27532813282a1a2818271a72163214321a021a450a640634073a8a2b6427660a5a365a06561a2a152813282a1a2818271a7217621a32163214321a021a450a6406340a2b6427660a5a06561a2a152813282a1a28182717621a021a450a640a2b660a5a06561a2a152813282a1a2818271a6214321a021a450a2b6427660a5a0658132a2818271a6217621a021a6406320a2657564b2646472615260528132a28182714251a021612052103210
private theorem box27773_8_gram45_checked : box27773_8_gram45.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram45_run (by decide +kernel)

private def box27773_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram44_right.bind (run row27773Orientation.signs 14 0xa265a621a265a640a065a021a64061526052a2818271a02152103210))).map Grid.toRows)
private def box27773_8_gram46_run0 : Option (Grid 12) := box27773_8_gram46_run0Rows.map Grid.ofRows
private theorem box27773_8_gram46_run0_eq : (box27773_8_gram44_right.bind (run row27773Orientation.signs 14 0xa265a621a265a640a065a021a64061526052a2818271a02152103210)) = box27773_8_gram46_run0 := by decide +kernel

private theorem box27773_8_gram46_run : box27773_8_gram44_right.bind (run row27773Orientation.signs 14 0xa265a621a265a640a065a021a64061526052a2818271a02152103210) = box27773_8_gram46_run0 :=
  box27773_8_gram46_run0_eq

private def box27773_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram46_run0 0 0 0 5 (128118433368351) false).map Grid.toRows)
private def box27773_8_gram46_left : Option (Grid 12) := box27773_8_gram46_leftRows.map Grid.ofRows
private theorem box27773_8_gram46_left_eq : splitChild? row27773Orientation.signs box27773_8_gram46_run0 0 0 0 5 (128118433368351) false = box27773_8_gram46_left := by decide +kernel

private def box27773_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram46_run0 0 0 0 5 (128118433368351) true).map Grid.toRows)
private def box27773_8_gram46_right : Option (Grid 12) := box27773_8_gram46_rightRows.map Grid.ofRows
private theorem box27773_8_gram46_right_eq : splitChild? row27773Orientation.signs box27773_8_gram46_run0 0 0 0 5 (128118433368351) true = box27773_8_gram46_right := by decide +kernel

private def box27773_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram46_left.bind (run row27773Orientation.signs 31 0xa753754353a2a382437282a1a28182713271a721732173a871544273754375327132a72173a8a352a152a721a3214350a26542514051a621615053105210))).map Grid.toRows)
private def box27773_8_gram47_run0 : Option (Grid 12) := box27773_8_gram47_run0Rows.map Grid.ofRows
private theorem box27773_8_gram47_run0_eq : (box27773_8_gram46_left.bind (run row27773Orientation.signs 31 0xa753754353a2a382437282a1a28182713271a721732173a871544273754375327132a72173a8a352a152a721a3214350a26542514051a621615053105210)) = box27773_8_gram47_run0 := by decide +kernel

private theorem box27773_8_gram47_run : box27773_8_gram46_left.bind (run row27773Orientation.signs 31 0xa753754353a2a382437282a1a28182713271a721732173a871544273754375327132a72173a8a352a152a721a3214350a26542514051a621615053105210) = box27773_8_gram47_run0 :=
  box27773_8_gram47_run0_eq

def box27773_8_gram47 : Tree 12 := .close 31 0xa753754353a2a382437282a1a28182713271a721732173a871544273754375327132a72173a8a352a152a721a3214350a26542514051a621615053105210
private theorem box27773_8_gram47_checked : box27773_8_gram47.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram46_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram47_run (by decide +kernel)

private def box27773_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram46_right.bind (run row27773Orientation.signs 14 0x715475437532713273a8a352a721a321a265a6214350615053105210))).map Grid.toRows)
private def box27773_8_gram48_run0 : Option (Grid 12) := box27773_8_gram48_run0Rows.map Grid.ofRows
private theorem box27773_8_gram48_run0_eq : (box27773_8_gram46_right.bind (run row27773Orientation.signs 14 0x715475437532713273a8a352a721a321a265a6214350615053105210)) = box27773_8_gram48_run0 := by decide +kernel

private theorem box27773_8_gram48_run : box27773_8_gram46_right.bind (run row27773Orientation.signs 14 0x715475437532713273a8a352a721a321a265a6214350615053105210) = box27773_8_gram48_run0 :=
  box27773_8_gram48_run0_eq

def box27773_8_gram48 : Tree 12 := .close 14 0x715475437532713273a8a352a721a321a265a6214350615053105210
private theorem box27773_8_gram48_checked : box27773_8_gram48.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box27773_8_gram48_run (by decide +kernel)

def box27773_8_gram46 : Tree 12 := .split 14 0xa265a621a265a640a065a021a64061526052a2818271a02152103210 0 5 (128118433368351) box27773_8_gram47 box27773_8_gram48
private theorem box27773_8_gram46_checked : box27773_8_gram46.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box27773_8_gram46_run box27773_8_gram46_left_eq box27773_8_gram46_right_eq box27773_8_gram47_checked box27773_8_gram48_checked

def box27773_8_gram44 : Tree 12 := .split 11 0xa495a065954090537642405160214350325053105210 1 2 (38552507010269) box27773_8_gram45 box27773_8_gram46
private theorem box27773_8_gram44_checked : box27773_8_gram44.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram43_left = true :=
  Tree.checkToFrom_split_eq box27773_8_gram44_run box27773_8_gram44_left_eq box27773_8_gram44_right_eq box27773_8_gram45_checked box27773_8_gram46_checked

private def box27773_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram43_right.bind (run row27773Orientation.signs 32 0x5094905340515341403143909540431050949053405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490535341403143909540431050949053534140314390954043109053534140314390954090434390431090534051435095405310))).map Grid.toRows)
private def box27773_8_gram49_run0 : Option (Grid 12) := box27773_8_gram49_run0Rows.map Grid.ofRows
private theorem box27773_8_gram49_run0_eq : (box27773_8_gram43_right.bind (run row27773Orientation.signs 32 0x5094905340515341403143909540431050949053405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490535341403143909540431050949053534140314390954043109053534140314390954090434390431090534051435095405310)) = box27773_8_gram49_run0 := by decide +kernel

private def box27773_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram49_run0.bind (run row27773Orientation.signs 32 0x50949053405153414031439095404310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540431050949053))).map Grid.toRows)
private def box27773_8_gram49_run32 : Option (Grid 12) := box27773_8_gram49_run32Rows.map Grid.ofRows
private theorem box27773_8_gram49_run32_eq : (box27773_8_gram49_run0.bind (run row27773Orientation.signs 32 0x50949053405153414031439095404310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540431050949053)) = box27773_8_gram49_run32 := by decide +kernel

private def box27773_8_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram49_run32.bind (run row27773Orientation.signs 18 0x509490534051534140314390954043105094905340515341403143909540531043105094))).map Grid.toRows)
private def box27773_8_gram49_run64 : Option (Grid 12) := box27773_8_gram49_run64Rows.map Grid.ofRows
private theorem box27773_8_gram49_run64_eq : (box27773_8_gram49_run32.bind (run row27773Orientation.signs 18 0x509490534051534140314390954043105094905340515341403143909540531043105094)) = box27773_8_gram49_run64 := by decide +kernel

private theorem box27773_8_gram49_run : box27773_8_gram43_right.bind (run row27773Orientation.signs 82 0x5094905340515341403143909540431050949053405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490535341403143909540431050949053534140314390954043109053534140314390954090434390431090534051435095405310) = box27773_8_gram49_run64 :=
  run_from_eq row27773Orientation.signs 32 50 0x5094905340515341403143909540431050949053405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490535341403143909540431050949053534140314390954043109053534140314390954090434390431090534051435095405310 box27773_8_gram49_run0_eq (run_from_eq row27773Orientation.signs 32 18 0x50949053405153414031439095404310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540431050949053 box27773_8_gram49_run32_eq (box27773_8_gram49_run64_eq))

private def box27773_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram49_run64 0 0 1 2 (38552507010269) false).map Grid.toRows)
private def box27773_8_gram49_left : Option (Grid 12) := box27773_8_gram49_leftRows.map Grid.ofRows
private theorem box27773_8_gram49_left_eq : splitChild? row27773Orientation.signs box27773_8_gram49_run64 0 0 1 2 (38552507010269) false = box27773_8_gram49_left := by decide +kernel

private def box27773_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram49_run64 0 0 1 2 (38552507010269) true).map Grid.toRows)
private def box27773_8_gram49_right : Option (Grid 12) := box27773_8_gram49_rightRows.map Grid.ofRows
private theorem box27773_8_gram49_right_eq : splitChild? row27773Orientation.signs box27773_8_gram49_run64 0 0 1 2 (38552507010269) true = box27773_8_gram49_right := by decide +kernel

private def box27773_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram49_left.bind (run row27773Orientation.signs 13 0x5031539095404095509390539051405153415390439095404310))).map Grid.toRows)
private def box27773_8_gram50_run0 : Option (Grid 12) := box27773_8_gram50_run0Rows.map Grid.ofRows
private theorem box27773_8_gram50_run0_eq : (box27773_8_gram49_left.bind (run row27773Orientation.signs 13 0x5031539095404095509390539051405153415390439095404310)) = box27773_8_gram50_run0 := by decide +kernel

private theorem box27773_8_gram50_run : box27773_8_gram49_left.bind (run row27773Orientation.signs 13 0x5031539095404095509390539051405153415390439095404310) = box27773_8_gram50_run0 :=
  box27773_8_gram50_run0_eq

def box27773_8_gram50 : Tree 12 := .close 13 0x5031539095404095509390539051405153415390439095404310
private theorem box27773_8_gram50_checked : box27773_8_gram50.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram50_run (by decide +kernel)

private def box27773_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram49_right.bind (run row27773Orientation.signs 13 0x5031539095404095509390539051405153415390439095404310))).map Grid.toRows)
private def box27773_8_gram51_run0 : Option (Grid 12) := box27773_8_gram51_run0Rows.map Grid.ofRows
private theorem box27773_8_gram51_run0_eq : (box27773_8_gram49_right.bind (run row27773Orientation.signs 13 0x5031539095404095509390539051405153415390439095404310)) = box27773_8_gram51_run0 := by decide +kernel

private theorem box27773_8_gram51_run : box27773_8_gram49_right.bind (run row27773Orientation.signs 13 0x5031539095404095509390539051405153415390439095404310) = box27773_8_gram51_run0 :=
  box27773_8_gram51_run0_eq

def box27773_8_gram51 : Tree 12 := .close 13 0x5031539095404095509390539051405153415390439095404310
private theorem box27773_8_gram51_checked : box27773_8_gram51.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box27773_8_gram51_run (by decide +kernel)

def box27773_8_gram49 : Tree 12 := .split 82 0x5094905340515341403143909540431050949053405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490535341403143909540431050949053534140314390954043109053534140314390954090434390431090534051435095405310 1 2 (38552507010269) box27773_8_gram50 box27773_8_gram51
private theorem box27773_8_gram49_checked : box27773_8_gram49.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram43_right = true :=
  Tree.checkToFrom_split_eq box27773_8_gram49_run box27773_8_gram49_left_eq box27773_8_gram49_right_eq box27773_8_gram50_checked box27773_8_gram51_checked

def box27773_8_gram43 : Tree 12 := .split 1 0xa271 0 5 (139403343787288) box27773_8_gram44 box27773_8_gram49
private theorem box27773_8_gram43_checked : box27773_8_gram43.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box27773_8_gram43_run box27773_8_gram43_left_eq box27773_8_gram43_right_eq box27773_8_gram44_checked box27773_8_gram49_checked

private def box27773_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram42_right.bind (run row27773Orientation.signs 2 0x63203210))).map Grid.toRows)
private def box27773_8_gram52_run0 : Option (Grid 12) := box27773_8_gram52_run0Rows.map Grid.ofRows
private theorem box27773_8_gram52_run0_eq : (box27773_8_gram42_right.bind (run row27773Orientation.signs 2 0x63203210)) = box27773_8_gram52_run0 := by decide +kernel

private theorem box27773_8_gram52_run : box27773_8_gram42_right.bind (run row27773Orientation.signs 2 0x63203210) = box27773_8_gram52_run0 :=
  box27773_8_gram52_run0_eq

private def box27773_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram52_run0 0 0 0 5 (139403343787288) false).map Grid.toRows)
private def box27773_8_gram52_left : Option (Grid 12) := box27773_8_gram52_leftRows.map Grid.ofRows
private theorem box27773_8_gram52_left_eq : splitChild? row27773Orientation.signs box27773_8_gram52_run0 0 0 0 5 (139403343787288) false = box27773_8_gram52_left := by decide +kernel

private def box27773_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram52_run0 0 0 0 5 (139403343787288) true).map Grid.toRows)
private def box27773_8_gram52_right : Option (Grid 12) := box27773_8_gram52_rightRows.map Grid.ofRows
private theorem box27773_8_gram52_right_eq : splitChild? row27773Orientation.signs box27773_8_gram52_run0 0 0 0 5 (139403343787288) true = box27773_8_gram52_right := by decide +kernel

private def box27773_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram52_left.bind (run row27773Orientation.signs 3 0x905340515310))).map Grid.toRows)
private def box27773_8_gram53_run0 : Option (Grid 12) := box27773_8_gram53_run0Rows.map Grid.ofRows
private theorem box27773_8_gram53_run0_eq : (box27773_8_gram52_left.bind (run row27773Orientation.signs 3 0x905340515310)) = box27773_8_gram53_run0 := by decide +kernel

private theorem box27773_8_gram53_run : box27773_8_gram52_left.bind (run row27773Orientation.signs 3 0x905340515310) = box27773_8_gram53_run0 :=
  box27773_8_gram53_run0_eq

private def box27773_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram53_run0 0 0 1 2 (71195452234623) false).map Grid.toRows)
private def box27773_8_gram53_left : Option (Grid 12) := box27773_8_gram53_leftRows.map Grid.ofRows
private theorem box27773_8_gram53_left_eq : splitChild? row27773Orientation.signs box27773_8_gram53_run0 0 0 1 2 (71195452234623) false = box27773_8_gram53_left := by decide +kernel

private def box27773_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram53_run0 0 0 1 2 (71195452234623) true).map Grid.toRows)
private def box27773_8_gram53_right : Option (Grid 12) := box27773_8_gram53_rightRows.map Grid.ofRows
private theorem box27773_8_gram53_right_eq : splitChild? row27773Orientation.signs box27773_8_gram53_run0 0 0 1 2 (71195452234623) true = box27773_8_gram53_right := by decide +kernel

private def box27773_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram53_left.bind (run row27773Orientation.signs 10 0x73a8a721a321a265a621a2656152a27152103210))).map Grid.toRows)
private def box27773_8_gram54_run0 : Option (Grid 12) := box27773_8_gram54_run0Rows.map Grid.ofRows
private theorem box27773_8_gram54_run0_eq : (box27773_8_gram53_left.bind (run row27773Orientation.signs 10 0x73a8a721a321a265a621a2656152a27152103210)) = box27773_8_gram54_run0 := by decide +kernel

private theorem box27773_8_gram54_run : box27773_8_gram53_left.bind (run row27773Orientation.signs 10 0x73a8a721a321a265a621a2656152a27152103210) = box27773_8_gram54_run0 :=
  box27773_8_gram54_run0_eq

private def box27773_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram54_run0 0 0 0 5 (128118433368351) false).map Grid.toRows)
private def box27773_8_gram54_left : Option (Grid 12) := box27773_8_gram54_leftRows.map Grid.ofRows
private theorem box27773_8_gram54_left_eq : splitChild? row27773Orientation.signs box27773_8_gram54_run0 0 0 0 5 (128118433368351) false = box27773_8_gram54_left := by decide +kernel

private def box27773_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram54_run0 0 0 0 5 (128118433368351) true).map Grid.toRows)
private def box27773_8_gram54_right : Option (Grid 12) := box27773_8_gram54_rightRows.map Grid.ofRows
private theorem box27773_8_gram54_right_eq : splitChild? row27773Orientation.signs box27773_8_gram54_run0 0 0 0 5 (128118433368351) true = box27773_8_gram54_right := by decide +kernel

private def box27773_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram54_left.bind (run row27773Orientation.signs 12 0xa283a253a38282a1a2818271a321a2657154753253105210))).map Grid.toRows)
private def box27773_8_gram55_run0 : Option (Grid 12) := box27773_8_gram55_run0Rows.map Grid.ofRows
private theorem box27773_8_gram55_run0_eq : (box27773_8_gram54_left.bind (run row27773Orientation.signs 12 0xa283a253a38282a1a2818271a321a2657154753253105210)) = box27773_8_gram55_run0 := by decide +kernel

private theorem box27773_8_gram55_run : box27773_8_gram54_left.bind (run row27773Orientation.signs 12 0xa283a253a38282a1a2818271a321a2657154753253105210) = box27773_8_gram55_run0 :=
  box27773_8_gram55_run0_eq

def box27773_8_gram55 : Tree 12 := .close 12 0xa283a253a38282a1a2818271a321a2657154753253105210
private theorem box27773_8_gram55_checked : box27773_8_gram55.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram54_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram55_run (by decide +kernel)

private def box27773_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram54_right.bind (run row27773Orientation.signs 32 0x75a3a382753282a1a781a2818271732173a8719497537543813282a18271a721a3217321439043509540a26571949753905375439143753240514350954053105210))).map Grid.toRows)
private def box27773_8_gram56_run0 : Option (Grid 12) := box27773_8_gram56_run0Rows.map Grid.ofRows
private theorem box27773_8_gram56_run0_eq : (box27773_8_gram54_right.bind (run row27773Orientation.signs 32 0x75a3a382753282a1a781a2818271732173a8719497537543813282a18271a721a3217321439043509540a26571949753905375439143753240514350954053105210)) = box27773_8_gram56_run0 := by decide +kernel

private def box27773_8_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram56_run0.bind (run row27773Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27773_8_gram56_run32 : Option (Grid 12) := box27773_8_gram56_run32Rows.map Grid.ofRows
private theorem box27773_8_gram56_run32_eq : (box27773_8_gram56_run0.bind (run row27773Orientation.signs 1 0x75a3)) = box27773_8_gram56_run32 := by decide +kernel

private theorem box27773_8_gram56_run : box27773_8_gram54_right.bind (run row27773Orientation.signs 33 0x75a3a382753282a1a781a2818271732173a8719497537543813282a18271a721a3217321439043509540a26571949753905375439143753240514350954053105210) = box27773_8_gram56_run32 :=
  run_from_eq row27773Orientation.signs 32 1 0x75a3a382753282a1a781a2818271732173a8719497537543813282a18271a721a3217321439043509540a26571949753905375439143753240514350954053105210 box27773_8_gram56_run0_eq (box27773_8_gram56_run32_eq)

def box27773_8_gram56 : Tree 12 := .close 33 0x75a3a382753282a1a781a2818271732173a8719497537543813282a18271a721a3217321439043509540a26571949753905375439143753240514350954053105210
private theorem box27773_8_gram56_checked : box27773_8_gram56.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box27773_8_gram56_run (by decide +kernel)

def box27773_8_gram54 : Tree 12 := .split 10 0x73a8a721a321a265a621a2656152a27152103210 0 5 (128118433368351) box27773_8_gram55 box27773_8_gram56
private theorem box27773_8_gram54_checked : box27773_8_gram54.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram53_left = true :=
  Tree.checkToFrom_split_eq box27773_8_gram54_run box27773_8_gram54_left_eq box27773_8_gram54_right_eq box27773_8_gram55_checked box27773_8_gram56_checked

private def box27773_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram53_right.bind (run row27773Orientation.signs 15 0xa2818132803282a19875a265a621a265975461527532a281823152103210))).map Grid.toRows)
private def box27773_8_gram57_run0 : Option (Grid 12) := box27773_8_gram57_run0Rows.map Grid.ofRows
private theorem box27773_8_gram57_run0_eq : (box27773_8_gram53_right.bind (run row27773Orientation.signs 15 0xa2818132803282a19875a265a621a265975461527532a281823152103210)) = box27773_8_gram57_run0 := by decide +kernel

private theorem box27773_8_gram57_run : box27773_8_gram53_right.bind (run row27773Orientation.signs 15 0xa2818132803282a19875a265a621a265975461527532a281823152103210) = box27773_8_gram57_run0 :=
  box27773_8_gram57_run0_eq

private def box27773_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram57_run0 0 0 0 5 (128118433368351) false).map Grid.toRows)
private def box27773_8_gram57_left : Option (Grid 12) := box27773_8_gram57_leftRows.map Grid.ofRows
private theorem box27773_8_gram57_left_eq : splitChild? row27773Orientation.signs box27773_8_gram57_run0 0 0 0 5 (128118433368351) false = box27773_8_gram57_left := by decide +kernel

private def box27773_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram57_run0 0 0 0 5 (128118433368351) true).map Grid.toRows)
private def box27773_8_gram57_right : Option (Grid 12) := box27773_8_gram57_rightRows.map Grid.ofRows
private theorem box27773_8_gram57_right_eq : splitChild? row27773Orientation.signs box27773_8_gram57_run0 0 0 0 5 (128118433368351) true = box27773_8_gram57_right := by decide +kernel

private def box27773_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram57_left.bind (run row27773Orientation.signs 32 0x50b6b57660b5b7a576a5b065b764b5936453b043b3627632b032a781b49063b975a873a8b5a6b095b265b0657194b59397539053b243b342a721a621b49096509640954073a86098b29686a5b0a5a065719498539753b25392539053a73285327532b03282a1a281b4a09650a4509640954073a86098b5a686a5a065b2a3a0839853905385328132b032803282a1a721a6218621a3216021435091509640954086a5a265b2649053635261526052425140519540853053105210))).map Grid.toRows)
private def box27773_8_gram58_run0 : Option (Grid 12) := box27773_8_gram58_run0Rows.map Grid.ofRows
private theorem box27773_8_gram58_run0_eq : (box27773_8_gram57_left.bind (run row27773Orientation.signs 32 0x50b6b57660b5b7a576a5b065b764b5936453b043b3627632b032a781b49063b975a873a8b5a6b095b265b0657194b59397539053b243b342a721a621b49096509640954073a86098b29686a5b0a5a065719498539753b25392539053a73285327532b03282a1a281b4a09650a4509640954073a86098b5a686a5a065b2a3a0839853905385328132b032803282a1a721a6218621a3216021435091509640954086a5a265b2649053635261526052425140519540853053105210)) = box27773_8_gram58_run0 := by decide +kernel

private def box27773_8_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram58_run0.bind (run row27773Orientation.signs 32 0x50b6b57660b5b7a576a5b065b764b5936453b043b3627632b032a781b49063b975a873a8b5a6b095b265b0657194b59397539053b243b342a721a621b49096509640954073a86098b29686a5b0a5a065719498539753b25392539053a73285327532b03282a1a281b4a09650a4509640954073a86098b5a686a5))).map Grid.toRows)
private def box27773_8_gram58_run32 : Option (Grid 12) := box27773_8_gram58_run32Rows.map Grid.ofRows
private theorem box27773_8_gram58_run32_eq : (box27773_8_gram58_run0.bind (run row27773Orientation.signs 32 0x50b6b57660b5b7a576a5b065b764b5936453b043b3627632b032a781b49063b975a873a8b5a6b095b265b0657194b59397539053b243b342a721a621b49096509640954073a86098b29686a5b0a5a065719498539753b25392539053a73285327532b03282a1a281b4a09650a4509640954073a86098b5a686a5)) = box27773_8_gram58_run32 := by decide +kernel

private def box27773_8_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram58_run32.bind (run row27773Orientation.signs 29 0x50b6b57660b5b7a576a5b065b764b5936453b043b3627632b032a781b49063b975a873a8b5a6b095b265b0657194b59397539053b243b342a721))).map Grid.toRows)
private def box27773_8_gram58_run64 : Option (Grid 12) := box27773_8_gram58_run64Rows.map Grid.ofRows
private theorem box27773_8_gram58_run64_eq : (box27773_8_gram58_run32.bind (run row27773Orientation.signs 29 0x50b6b57660b5b7a576a5b065b764b5936453b043b3627632b032a781b49063b975a873a8b5a6b095b265b0657194b59397539053b243b342a721)) = box27773_8_gram58_run64 := by decide +kernel

private theorem box27773_8_gram58_run : box27773_8_gram57_left.bind (run row27773Orientation.signs 93 0x50b6b57660b5b7a576a5b065b764b5936453b043b3627632b032a781b49063b975a873a8b5a6b095b265b0657194b59397539053b243b342a721a621b49096509640954073a86098b29686a5b0a5a065719498539753b25392539053a73285327532b03282a1a281b4a09650a4509640954073a86098b5a686a5a065b2a3a0839853905385328132b032803282a1a721a6218621a3216021435091509640954086a5a265b2649053635261526052425140519540853053105210) = box27773_8_gram58_run64 :=
  run_from_eq row27773Orientation.signs 32 61 0x50b6b57660b5b7a576a5b065b764b5936453b043b3627632b032a781b49063b975a873a8b5a6b095b265b0657194b59397539053b243b342a721a621b49096509640954073a86098b29686a5b0a5a065719498539753b25392539053a73285327532b03282a1a281b4a09650a4509640954073a86098b5a686a5a065b2a3a0839853905385328132b032803282a1a721a6218621a3216021435091509640954086a5a265b2649053635261526052425140519540853053105210 box27773_8_gram58_run0_eq (run_from_eq row27773Orientation.signs 32 29 0x50b6b57660b5b7a576a5b065b764b5936453b043b3627632b032a781b49063b975a873a8b5a6b095b265b0657194b59397539053b243b342a721a621b49096509640954073a86098b29686a5b0a5a065719498539753b25392539053a73285327532b03282a1a281b4a09650a4509640954073a86098b5a686a5 box27773_8_gram58_run32_eq (box27773_8_gram58_run64_eq))

def box27773_8_gram58 : Tree 12 := .close 93 0x50b6b57660b5b7a576a5b065b764b5936453b043b3627632b032a781b49063b975a873a8b5a6b095b265b0657194b59397539053b243b342a721a621b49096509640954073a86098b29686a5b0a5a065719498539753b25392539053a73285327532b03282a1a281b4a09650a4509640954073a86098b5a686a5a065b2a3a0839853905385328132b032803282a1a721a6218621a3216021435091509640954086a5a265b2649053635261526052425140519540853053105210
private theorem box27773_8_gram58_checked : box27773_8_gram58.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram58_run (by decide +kernel)

private def box27773_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram57_right.bind (run row27773Orientation.signs 32 0x52b6b593b243b342b490b296b06592539053b032b4a09640b5a664a5a495b2a3a083a621a421a321602143509540a265a06590536152605242514051954053105210))).map Grid.toRows)
private def box27773_8_gram59_run0 : Option (Grid 12) := box27773_8_gram59_run0Rows.map Grid.ofRows
private theorem box27773_8_gram59_run0_eq : (box27773_8_gram57_right.bind (run row27773Orientation.signs 32 0x52b6b593b243b342b490b296b06592539053b032b4a09640b5a664a5a495b2a3a083a621a421a321602143509540a265a06590536152605242514051954053105210)) = box27773_8_gram59_run0 := by decide +kernel

private def box27773_8_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram59_run0.bind (run row27773Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27773_8_gram59_run32 : Option (Grid 12) := box27773_8_gram59_run32Rows.map Grid.ofRows
private theorem box27773_8_gram59_run32_eq : (box27773_8_gram59_run0.bind (run row27773Orientation.signs 1 0x52b6)) = box27773_8_gram59_run32 := by decide +kernel

private theorem box27773_8_gram59_run : box27773_8_gram57_right.bind (run row27773Orientation.signs 33 0x52b6b593b243b342b490b296b06592539053b032b4a09640b5a664a5a495b2a3a083a621a421a321602143509540a265a06590536152605242514051954053105210) = box27773_8_gram59_run32 :=
  run_from_eq row27773Orientation.signs 32 1 0x52b6b593b243b342b490b296b06592539053b032b4a09640b5a664a5a495b2a3a083a621a421a321602143509540a265a06590536152605242514051954053105210 box27773_8_gram59_run0_eq (box27773_8_gram59_run32_eq)

def box27773_8_gram59 : Tree 12 := .close 33 0x52b6b593b243b342b490b296b06592539053b032b4a09640b5a664a5a495b2a3a083a621a421a321602143509540a265a06590536152605242514051954053105210
private theorem box27773_8_gram59_checked : box27773_8_gram59.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box27773_8_gram59_run (by decide +kernel)

def box27773_8_gram57 : Tree 12 := .split 15 0xa2818132803282a19875a265a621a265975461527532a281823152103210 0 5 (128118433368351) box27773_8_gram58 box27773_8_gram59
private theorem box27773_8_gram57_checked : box27773_8_gram57.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram53_right = true :=
  Tree.checkToFrom_split_eq box27773_8_gram57_run box27773_8_gram57_left_eq box27773_8_gram57_right_eq box27773_8_gram58_checked box27773_8_gram59_checked

def box27773_8_gram53 : Tree 12 := .split 3 0x905340515310 1 2 (71195452234623) box27773_8_gram54 box27773_8_gram57
private theorem box27773_8_gram53_checked : box27773_8_gram53.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram52_left = true :=
  Tree.checkToFrom_split_eq box27773_8_gram53_run box27773_8_gram53_left_eq box27773_8_gram53_right_eq box27773_8_gram54_checked box27773_8_gram57_checked

private def box27773_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram52_right.bind (run row27773Orientation.signs 32 0xb296b095a0655094b264a054b59392539053914360524051534142314031a62143909650a450954053104310a495a265a06550949053524360524051534142314031a62143906150954053104310a2655094905352436052a271405153414231403143909540531043105094905353414031439095405310431050949053524353414231403143909540531043105094905353414031439095405310431050949053534140314390954043109053534140314390954043105094905353414031439095404310905353414031439095409043439043109053605140514350954053105210))).map Grid.toRows)
private def box27773_8_gram60_run0 : Option (Grid 12) := box27773_8_gram60_run0Rows.map Grid.ofRows
private theorem box27773_8_gram60_run0_eq : (box27773_8_gram52_right.bind (run row27773Orientation.signs 32 0xb296b095a0655094b264a054b59392539053914360524051534142314031a62143909650a450954053104310a495a265a06550949053524360524051534142314031a62143906150954053104310a2655094905352436052a271405153414231403143909540531043105094905353414031439095405310431050949053524353414231403143909540531043105094905353414031439095405310431050949053534140314390954043109053534140314390954043105094905353414031439095404310905353414031439095409043439043109053605140514350954053105210)) = box27773_8_gram60_run0 := by decide +kernel

private def box27773_8_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram60_run0.bind (run row27773Orientation.signs 32 0xb296b095a0655094b264a054b59392539053914360524051534142314031a62143909650a450954053104310a495a265a06550949053524360524051534142314031a62143906150954053104310a2655094905352436052a2714051534142314031439095405310431050949053534140314390954053104310509490535243534142314031439095405310431050949053534140314390954053104310509490535341))).map Grid.toRows)
private def box27773_8_gram60_run32 : Option (Grid 12) := box27773_8_gram60_run32Rows.map Grid.ofRows
private theorem box27773_8_gram60_run32_eq : (box27773_8_gram60_run0.bind (run row27773Orientation.signs 32 0xb296b095a0655094b264a054b59392539053914360524051534142314031a62143909650a450954053104310a495a265a06550949053524360524051534142314031a62143906150954053104310a2655094905352436052a2714051534142314031439095405310431050949053534140314390954053104310509490535243534142314031439095405310431050949053534140314390954053104310509490535341)) = box27773_8_gram60_run32 := by decide +kernel

private def box27773_8_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram60_run32.bind (run row27773Orientation.signs 32 0xb296b095a0655094b264a054b59392539053914360524051534142314031a62143909650a450954053104310a495a265a06550949053524360524051534142314031a62143906150954053104310a2655094905352436052a27140515341423140314390))).map Grid.toRows)
private def box27773_8_gram60_run64 : Option (Grid 12) := box27773_8_gram60_run64Rows.map Grid.ofRows
private theorem box27773_8_gram60_run64_eq : (box27773_8_gram60_run32.bind (run row27773Orientation.signs 32 0xb296b095a0655094b264a054b59392539053914360524051534142314031a62143909650a450954053104310a495a265a06550949053524360524051534142314031a62143906150954053104310a2655094905352436052a27140515341423140314390)) = box27773_8_gram60_run64 := by decide +kernel

private def box27773_8_gram60_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram60_run64.bind (run row27773Orientation.signs 18 0xb296b095a0655094b264a054b59392539053914360524051534142314031a62143909650))).map Grid.toRows)
private def box27773_8_gram60_run96 : Option (Grid 12) := box27773_8_gram60_run96Rows.map Grid.ofRows
private theorem box27773_8_gram60_run96_eq : (box27773_8_gram60_run64.bind (run row27773Orientation.signs 18 0xb296b095a0655094b264a054b59392539053914360524051534142314031a62143909650)) = box27773_8_gram60_run96 := by decide +kernel

private theorem box27773_8_gram60_run : box27773_8_gram52_right.bind (run row27773Orientation.signs 114 0xb296b095a0655094b264a054b59392539053914360524051534142314031a62143909650a450954053104310a495a265a06550949053524360524051534142314031a62143906150954053104310a2655094905352436052a271405153414231403143909540531043105094905353414031439095405310431050949053524353414231403143909540531043105094905353414031439095405310431050949053534140314390954043109053534140314390954043105094905353414031439095404310905353414031439095409043439043109053605140514350954053105210) = box27773_8_gram60_run96 :=
  run_from_eq row27773Orientation.signs 32 82 0xb296b095a0655094b264a054b59392539053914360524051534142314031a62143909650a450954053104310a495a265a06550949053524360524051534142314031a62143906150954053104310a2655094905352436052a271405153414231403143909540531043105094905353414031439095405310431050949053524353414231403143909540531043105094905353414031439095405310431050949053534140314390954043109053534140314390954043105094905353414031439095404310905353414031439095409043439043109053605140514350954053105210 box27773_8_gram60_run0_eq (run_from_eq row27773Orientation.signs 32 50 0xb296b095a0655094b264a054b59392539053914360524051534142314031a62143909650a450954053104310a495a265a06550949053524360524051534142314031a62143906150954053104310a2655094905352436052a2714051534142314031439095405310431050949053534140314390954053104310509490535243534142314031439095405310431050949053534140314390954053104310509490535341 box27773_8_gram60_run32_eq (run_from_eq row27773Orientation.signs 32 18 0xb296b095a0655094b264a054b59392539053914360524051534142314031a62143909650a450954053104310a495a265a06550949053524360524051534142314031a62143906150954053104310a2655094905352436052a27140515341423140314390 box27773_8_gram60_run64_eq (box27773_8_gram60_run96_eq)))

private def box27773_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram60_run96 0 0 1 2 (71195452234623) false).map Grid.toRows)
private def box27773_8_gram60_left : Option (Grid 12) := box27773_8_gram60_leftRows.map Grid.ofRows
private theorem box27773_8_gram60_left_eq : splitChild? row27773Orientation.signs box27773_8_gram60_run96 0 0 1 2 (71195452234623) false = box27773_8_gram60_left := by decide +kernel

private def box27773_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram60_run96 0 0 1 2 (71195452234623) true).map Grid.toRows)
private def box27773_8_gram60_right : Option (Grid 12) := box27773_8_gram60_rightRows.map Grid.ofRows
private theorem box27773_8_gram60_right_eq : splitChild? row27773Orientation.signs box27773_8_gram60_run96 0 0 1 2 (71195452234623) true = box27773_8_gram60_right := by decide +kernel

private def box27773_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram60_left.bind (run row27773Orientation.signs 12 0x503153909540509390539051405153415390439095404310))).map Grid.toRows)
private def box27773_8_gram61_run0 : Option (Grid 12) := box27773_8_gram61_run0Rows.map Grid.ofRows
private theorem box27773_8_gram61_run0_eq : (box27773_8_gram60_left.bind (run row27773Orientation.signs 12 0x503153909540509390539051405153415390439095404310)) = box27773_8_gram61_run0 := by decide +kernel

private theorem box27773_8_gram61_run : box27773_8_gram60_left.bind (run row27773Orientation.signs 12 0x503153909540509390539051405153415390439095404310) = box27773_8_gram61_run0 :=
  box27773_8_gram61_run0_eq

def box27773_8_gram61 : Tree 12 := .close 12 0x503153909540509390539051405153415390439095404310
private theorem box27773_8_gram61_checked : box27773_8_gram61.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram60_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram61_run (by decide +kernel)

private def box27773_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram60_right.bind (run row27773Orientation.signs 18 0x52b6b593b243b492b3424251534192314231b4a053904390a45092509540431052103210))).map Grid.toRows)
private def box27773_8_gram62_run0 : Option (Grid 12) := box27773_8_gram62_run0Rows.map Grid.ofRows
private theorem box27773_8_gram62_run0_eq : (box27773_8_gram60_right.bind (run row27773Orientation.signs 18 0x52b6b593b243b492b3424251534192314231b4a053904390a45092509540431052103210)) = box27773_8_gram62_run0 := by decide +kernel

private theorem box27773_8_gram62_run : box27773_8_gram60_right.bind (run row27773Orientation.signs 18 0x52b6b593b243b492b3424251534192314231b4a053904390a45092509540431052103210) = box27773_8_gram62_run0 :=
  box27773_8_gram62_run0_eq

def box27773_8_gram62 : Tree 12 := .close 18 0x52b6b593b243b492b3424251534192314231b4a053904390a45092509540431052103210
private theorem box27773_8_gram62_checked : box27773_8_gram62.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram60_right = true :=
  Tree.checkToFrom_close_eq box27773_8_gram62_run (by decide +kernel)

def box27773_8_gram60 : Tree 12 := .split 114 0xb296b095a0655094b264a054b59392539053914360524051534142314031a62143909650a450954053104310a495a265a06550949053524360524051534142314031a62143906150954053104310a2655094905352436052a271405153414231403143909540531043105094905353414031439095405310431050949053524353414231403143909540531043105094905353414031439095405310431050949053534140314390954043109053534140314390954043105094905353414031439095404310905353414031439095409043439043109053605140514350954053105210 1 2 (71195452234623) box27773_8_gram61 box27773_8_gram62
private theorem box27773_8_gram60_checked : box27773_8_gram60.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram52_right = true :=
  Tree.checkToFrom_split_eq box27773_8_gram60_run box27773_8_gram60_left_eq box27773_8_gram60_right_eq box27773_8_gram61_checked box27773_8_gram62_checked

def box27773_8_gram52 : Tree 12 := .split 2 0x63203210 0 5 (139403343787288) box27773_8_gram53 box27773_8_gram60
private theorem box27773_8_gram52_checked : box27773_8_gram52.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram42_right = true :=
  Tree.checkToFrom_split_eq box27773_8_gram52_run box27773_8_gram52_left_eq box27773_8_gram52_right_eq box27773_8_gram53_checked box27773_8_gram60_checked

def box27773_8_gram42 : Tree 12 := .split 1 0x4051 1 2 (54873979622446) box27773_8_gram43 box27773_8_gram52
private theorem box27773_8_gram42_checked : box27773_8_gram42.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box27773_8_gram42_run box27773_8_gram42_left_eq box27773_8_gram42_right_eq box27773_8_gram43_checked box27773_8_gram52_checked

private def box27773_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram41_right.bind (run row27773Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27773_8_gram63_run0 : Option (Grid 12) := box27773_8_gram63_run0Rows.map Grid.ofRows
private theorem box27773_8_gram63_run0_eq : (box27773_8_gram41_right.bind (run row27773Orientation.signs 2 0x43904051)) = box27773_8_gram63_run0 := by decide +kernel

private theorem box27773_8_gram63_run : box27773_8_gram41_right.bind (run row27773Orientation.signs 2 0x43904051) = box27773_8_gram63_run0 :=
  box27773_8_gram63_run0_eq

private def box27773_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram63_run0 0 0 1 2 (54873979622446) false).map Grid.toRows)
private def box27773_8_gram63_left : Option (Grid 12) := box27773_8_gram63_leftRows.map Grid.ofRows
private theorem box27773_8_gram63_left_eq : splitChild? row27773Orientation.signs box27773_8_gram63_run0 0 0 1 2 (54873979622446) false = box27773_8_gram63_left := by decide +kernel

private def box27773_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram63_run0 0 0 1 2 (54873979622446) true).map Grid.toRows)
private def box27773_8_gram63_right : Option (Grid 12) := box27773_8_gram63_rightRows.map Grid.ofRows
private theorem box27773_8_gram63_right_eq : splitChild? row27773Orientation.signs box27773_8_gram63_run0 0 0 1 2 (54873979622446) true = box27773_8_gram63_right := by decide +kernel

private theorem box27773_8_gram64_run : box27773_8_gram63_left.bind (run row27773Orientation.signs 0 0x0) = box27773_8_gram63_left :=
  run_from_zero row27773Orientation.signs 0 box27773_8_gram63_left

private def box27773_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram63_left 0 0 0 5 (184542985463034) false).map Grid.toRows)
private def box27773_8_gram64_left : Option (Grid 12) := box27773_8_gram64_leftRows.map Grid.ofRows
private theorem box27773_8_gram64_left_eq : splitChild? row27773Orientation.signs box27773_8_gram63_left 0 0 0 5 (184542985463034) false = box27773_8_gram64_left := by decide +kernel

private def box27773_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_8_gram63_left 0 0 0 5 (184542985463034) true).map Grid.toRows)
private def box27773_8_gram64_right : Option (Grid 12) := box27773_8_gram64_rightRows.map Grid.ofRows
private theorem box27773_8_gram64_right_eq : splitChild? row27773Orientation.signs box27773_8_gram63_left 0 0 0 5 (184542985463034) true = box27773_8_gram64_right := by decide +kernel

private def box27773_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram64_left.bind (run row27773Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27773_8_gram65_run0 : Option (Grid 12) := box27773_8_gram65_run0Rows.map Grid.ofRows
private theorem box27773_8_gram65_run0_eq : (box27773_8_gram64_left.bind (run row27773Orientation.signs 3 0x304143505310)) = box27773_8_gram65_run0 := by decide +kernel

private theorem box27773_8_gram65_run : box27773_8_gram64_left.bind (run row27773Orientation.signs 3 0x304143505310) = box27773_8_gram65_run0 :=
  box27773_8_gram65_run0_eq

def box27773_8_gram65 : Tree 12 := .close 3 0x304143505310
private theorem box27773_8_gram65_checked : box27773_8_gram65.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram64_left = true :=
  Tree.checkToFrom_close_eq box27773_8_gram65_run (by decide +kernel)

private def box27773_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram64_right.bind (run row27773Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27773_8_gram66_run0 : Option (Grid 12) := box27773_8_gram66_run0Rows.map Grid.ofRows
private theorem box27773_8_gram66_run0_eq : (box27773_8_gram64_right.bind (run row27773Orientation.signs 3 0x543143505310)) = box27773_8_gram66_run0 := by decide +kernel

private theorem box27773_8_gram66_run : box27773_8_gram64_right.bind (run row27773Orientation.signs 3 0x543143505310) = box27773_8_gram66_run0 :=
  box27773_8_gram66_run0_eq

def box27773_8_gram66 : Tree 12 := .close 3 0x543143505310
private theorem box27773_8_gram66_checked : box27773_8_gram66.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram64_right = true :=
  Tree.checkToFrom_close_eq box27773_8_gram66_run (by decide +kernel)

def box27773_8_gram64 : Tree 12 := .split 0 0x0 0 5 (184542985463034) box27773_8_gram65 box27773_8_gram66
private theorem box27773_8_gram64_checked : box27773_8_gram64.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram63_left = true :=
  Tree.checkToFrom_split_eq box27773_8_gram64_run box27773_8_gram64_left_eq box27773_8_gram64_right_eq box27773_8_gram65_checked box27773_8_gram66_checked

private def box27773_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram63_right.bind (run row27773Orientation.signs 5 0x30414321425152103210))).map Grid.toRows)
private def box27773_8_gram67_run0 : Option (Grid 12) := box27773_8_gram67_run0Rows.map Grid.ofRows
private theorem box27773_8_gram67_run0_eq : (box27773_8_gram63_right.bind (run row27773Orientation.signs 5 0x30414321425152103210)) = box27773_8_gram67_run0 := by decide +kernel

private theorem box27773_8_gram67_run : box27773_8_gram63_right.bind (run row27773Orientation.signs 5 0x30414321425152103210) = box27773_8_gram67_run0 :=
  box27773_8_gram67_run0_eq

def box27773_8_gram67 : Tree 12 := .close 5 0x30414321425152103210
private theorem box27773_8_gram67_checked : box27773_8_gram67.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram63_right = true :=
  Tree.checkToFrom_close_eq box27773_8_gram67_run (by decide +kernel)

def box27773_8_gram63 : Tree 12 := .split 2 0x43904051 1 2 (54873979622446) box27773_8_gram64 box27773_8_gram67
private theorem box27773_8_gram63_checked : box27773_8_gram63.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box27773_8_gram63_run box27773_8_gram63_left_eq box27773_8_gram63_right_eq box27773_8_gram64_checked box27773_8_gram67_checked

def box27773_8_gram41 : Tree 12 := .split 2 0xa2878271 0 5 (161973164625161) box27773_8_gram42 box27773_8_gram63
private theorem box27773_8_gram41_checked : box27773_8_gram41.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box27773_8_gram41_run box27773_8_gram41_left_eq box27773_8_gram41_right_eq box27773_8_gram42_checked box27773_8_gram63_checked

private def box27773_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram40_right.bind (run row27773Orientation.signs 32 0x32a8a3b6b3a6b376b7a5a675a765a26552636372b7627632a781321063bab2a3a382713282a1a2818231a621a321732153212130321076a5a26561527532813282a1a781a28152418231213052103210a2658132713252418231a62150212130632052103210a265615276426042a2818271a2514251524182315021213052103210))).map Grid.toRows)
private def box27773_8_gram68_run0 : Option (Grid 12) := box27773_8_gram68_run0Rows.map Grid.ofRows
private theorem box27773_8_gram68_run0_eq : (box27773_8_gram40_right.bind (run row27773Orientation.signs 32 0x32a8a3b6b3a6b376b7a5a675a765a26552636372b7627632a781321063bab2a3a382713282a1a2818231a621a321732153212130321076a5a26561527532813282a1a781a28152418231213052103210a2658132713252418231a62150212130632052103210a265615276426042a2818271a2514251524182315021213052103210)) = box27773_8_gram68_run0 := by decide +kernel

private def box27773_8_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram68_run0.bind (run row27773Orientation.signs 32 0x32a8a3b6b3a6b376b7a5a675a765a26552636372b7627632a781321063bab2a3a382713282a1a2818231a621a321732153212130321076a5a26561527532813282a1))).map Grid.toRows)
private def box27773_8_gram68_run32 : Option (Grid 12) := box27773_8_gram68_run32Rows.map Grid.ofRows
private theorem box27773_8_gram68_run32_eq : (box27773_8_gram68_run0.bind (run row27773Orientation.signs 32 0x32a8a3b6b3a6b376b7a5a675a765a26552636372b7627632a781321063bab2a3a382713282a1a2818231a621a321732153212130321076a5a26561527532813282a1)) = box27773_8_gram68_run32 := by decide +kernel

private def box27773_8_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_8_gram68_run32.bind (run row27773Orientation.signs 1 0x32a8))).map Grid.toRows)
private def box27773_8_gram68_run64 : Option (Grid 12) := box27773_8_gram68_run64Rows.map Grid.ofRows
private theorem box27773_8_gram68_run64_eq : (box27773_8_gram68_run32.bind (run row27773Orientation.signs 1 0x32a8)) = box27773_8_gram68_run64 := by decide +kernel

private theorem box27773_8_gram68_run : box27773_8_gram40_right.bind (run row27773Orientation.signs 65 0x32a8a3b6b3a6b376b7a5a675a765a26552636372b7627632a781321063bab2a3a382713282a1a2818231a621a321732153212130321076a5a26561527532813282a1a781a28152418231213052103210a2658132713252418231a62150212130632052103210a265615276426042a2818271a2514251524182315021213052103210) = box27773_8_gram68_run64 :=
  run_from_eq row27773Orientation.signs 32 33 0x32a8a3b6b3a6b376b7a5a675a765a26552636372b7627632a781321063bab2a3a382713282a1a2818231a621a321732153212130321076a5a26561527532813282a1a781a28152418231213052103210a2658132713252418231a62150212130632052103210a265615276426042a2818271a2514251524182315021213052103210 box27773_8_gram68_run0_eq (run_from_eq row27773Orientation.signs 32 1 0x32a8a3b6b3a6b376b7a5a675a765a26552636372b7627632a781321063bab2a3a382713282a1a2818231a621a321732153212130321076a5a26561527532813282a1 box27773_8_gram68_run32_eq (box27773_8_gram68_run64_eq))

def box27773_8_gram68 : Tree 12 := .close 65 0x32a8a3b6b3a6b376b7a5a675a765a26552636372b7627632a781321063bab2a3a382713282a1a2818231a621a321732153212130321076a5a26561527532813282a1a781a28152418231213052103210a2658132713252418231a62150212130632052103210a265615276426042a2818271a2514251524182315021213052103210
private theorem box27773_8_gram68_checked : box27773_8_gram68.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box27773_8_gram68_run (by decide +kernel)

def box27773_8_gram40 : Tree 12 := .split 0 0x0 1 2 (87516924846800) box27773_8_gram41 box27773_8_gram68
theorem box27773_8_gram40_checked : box27773_8_gram40.checkToFrom row27773Orientation.signs (fun _ => false) box27773_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27773_8_gram40_run box27773_8_gram40_left_eq box27773_8_gram40_right_eq box27773_8_gram41_checked box27773_8_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
