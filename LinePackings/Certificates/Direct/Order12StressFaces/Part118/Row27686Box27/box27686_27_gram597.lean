module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram597_run : box27686_27_gram596_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram596_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram596_left

private def box27686_27_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram596_left 0 0 1 7 (-107299416468304) false).map Grid.toRows)
private def box27686_27_gram597_left : Option (Grid 12) := box27686_27_gram597_leftRows.map Grid.ofRows
private theorem box27686_27_gram597_left_eq : splitChild? row27686Orientation.signs box27686_27_gram596_left 0 0 1 7 (-107299416468304) false = box27686_27_gram597_left := by decide +kernel

private def box27686_27_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram596_left 0 0 1 7 (-107299416468304) true).map Grid.toRows)
private def box27686_27_gram597_right : Option (Grid 12) := box27686_27_gram597_rightRows.map Grid.ofRows
private theorem box27686_27_gram597_right_eq : splitChild? row27686Orientation.signs box27686_27_gram596_left 0 0 1 7 (-107299416468304) true = box27686_27_gram597_right := by decide +kernel

private def box27686_27_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram597_left.bind (run row27686Orientation.signs 13 0x84939871847184314031974087a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_27_gram598_run0 : Option (Grid 12) := box27686_27_gram598_run0Rows.map Grid.ofRows
private theorem box27686_27_gram598_run0_eq : (box27686_27_gram597_left.bind (run row27686Orientation.signs 13 0x84939871847184314031974087a3a073a471a371437197417031)) = box27686_27_gram598_run0 := by decide +kernel

private theorem box27686_27_gram598_run : box27686_27_gram597_left.bind (run row27686Orientation.signs 13 0x84939871847184314031974087a3a073a471a371437197417031) = box27686_27_gram598_run0 :=
  box27686_27_gram598_run0_eq

private def box27686_27_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram598_run0 0 0 1 10 (129705310144092) false).map Grid.toRows)
private def box27686_27_gram598_left : Option (Grid 12) := box27686_27_gram598_leftRows.map Grid.ofRows
private theorem box27686_27_gram598_left_eq : splitChild? row27686Orientation.signs box27686_27_gram598_run0 0 0 1 10 (129705310144092) false = box27686_27_gram598_left := by decide +kernel

private def box27686_27_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram598_run0 0 0 1 10 (129705310144092) true).map Grid.toRows)
private def box27686_27_gram598_right : Option (Grid 12) := box27686_27_gram598_rightRows.map Grid.ofRows
private theorem box27686_27_gram598_right_eq : splitChild? row27686Orientation.signs box27686_27_gram598_run0 0 0 1 10 (129705310144092) true = box27686_27_gram598_right := by decide +kernel

private def box27686_27_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram598_left.bind (run row27686Orientation.signs 21 0x93a898a3a983a341a490a940a094a9839873a341a49090a3a983a341a041a940984087a380a3a471a371))).map Grid.toRows)
private def box27686_27_gram599_run0 : Option (Grid 12) := box27686_27_gram599_run0Rows.map Grid.ofRows
private theorem box27686_27_gram599_run0_eq : (box27686_27_gram598_left.bind (run row27686Orientation.signs 21 0x93a898a3a983a341a490a940a094a9839873a341a49090a3a983a341a041a940984087a380a3a471a371)) = box27686_27_gram599_run0 := by decide +kernel

private theorem box27686_27_gram599_run : box27686_27_gram598_left.bind (run row27686Orientation.signs 21 0x93a898a3a983a341a490a940a094a9839873a341a49090a3a983a341a041a940984087a380a3a471a371) = box27686_27_gram599_run0 :=
  box27686_27_gram599_run0_eq

def box27686_27_gram599 : Tree 12 := .close 21 0x93a898a3a983a341a490a940a094a9839873a341a49090a3a983a341a041a940984087a380a3a471a371
private theorem box27686_27_gram599_checked : box27686_27_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram598_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram599_run (by decide +kernel)

private def box27686_27_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram598_right.bind (run row27686Orientation.signs 13 0x879397a3a983a341a041a940984087a380a375a1a471a371a041))).map Grid.toRows)
private def box27686_27_gram600_run0 : Option (Grid 12) := box27686_27_gram600_run0Rows.map Grid.ofRows
private theorem box27686_27_gram600_run0_eq : (box27686_27_gram598_right.bind (run row27686Orientation.signs 13 0x879397a3a983a341a041a940984087a380a375a1a471a371a041)) = box27686_27_gram600_run0 := by decide +kernel

private theorem box27686_27_gram600_run : box27686_27_gram598_right.bind (run row27686Orientation.signs 13 0x879397a3a983a341a041a940984087a380a375a1a471a371a041) = box27686_27_gram600_run0 :=
  box27686_27_gram600_run0_eq

private def box27686_27_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram600_run0 0 0 3 7 (-20688045019044) false).map Grid.toRows)
private def box27686_27_gram600_left : Option (Grid 12) := box27686_27_gram600_leftRows.map Grid.ofRows
private theorem box27686_27_gram600_left_eq : splitChild? row27686Orientation.signs box27686_27_gram600_run0 0 0 3 7 (-20688045019044) false = box27686_27_gram600_left := by decide +kernel

private def box27686_27_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram600_run0 0 0 3 7 (-20688045019044) true).map Grid.toRows)
private def box27686_27_gram600_right : Option (Grid 12) := box27686_27_gram600_rightRows.map Grid.ofRows
private theorem box27686_27_gram600_right_eq : splitChild? row27686Orientation.signs box27686_27_gram600_run0 0 0 3 7 (-20688045019044) true = box27686_27_gram600_right := by decide +kernel

private def box27686_27_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram600_left.bind (run row27686Orientation.signs 32 0xb973b753b562b352b7327532b3a9a9b852b6b265b573b273ba32b732b3a9a9b8b7a8b26587939873b573ba81b781a9409740b3a9b398b1988793b1939873a2735273917381739073a04140313270a9409740b398b79497a387a390a38793a9839873a073a371537143717031))).map Grid.toRows)
private def box27686_27_gram601_run0 : Option (Grid 12) := box27686_27_gram601_run0Rows.map Grid.ofRows
private theorem box27686_27_gram601_run0_eq : (box27686_27_gram600_left.bind (run row27686Orientation.signs 32 0xb973b753b562b352b7327532b3a9a9b852b6b265b573b273ba32b732b3a9a9b8b7a8b26587939873b573ba81b781a9409740b3a9b398b1988793b1939873a2735273917381739073a04140313270a9409740b398b79497a387a390a38793a9839873a073a371537143717031)) = box27686_27_gram601_run0 := by decide +kernel

private def box27686_27_gram601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram601_run0.bind (run row27686Orientation.signs 22 0xb973b753b562b352b7327532b3a9a9b852b6b265b573b273ba32b732b3a9a9b8b7a8b26587939873b573ba81))).map Grid.toRows)
private def box27686_27_gram601_run32 : Option (Grid 12) := box27686_27_gram601_run32Rows.map Grid.ofRows
private theorem box27686_27_gram601_run32_eq : (box27686_27_gram601_run0.bind (run row27686Orientation.signs 22 0xb973b753b562b352b7327532b3a9a9b852b6b265b573b273ba32b732b3a9a9b8b7a8b26587939873b573ba81)) = box27686_27_gram601_run32 := by decide +kernel

private theorem box27686_27_gram601_run : box27686_27_gram600_left.bind (run row27686Orientation.signs 54 0xb973b753b562b352b7327532b3a9a9b852b6b265b573b273ba32b732b3a9a9b8b7a8b26587939873b573ba81b781a9409740b3a9b398b1988793b1939873a2735273917381739073a04140313270a9409740b398b79497a387a390a38793a9839873a073a371537143717031) = box27686_27_gram601_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xb973b753b562b352b7327532b3a9a9b852b6b265b573b273ba32b732b3a9a9b8b7a8b26587939873b573ba81b781a9409740b3a9b398b1988793b1939873a2735273917381739073a04140313270a9409740b398b79497a387a390a38793a9839873a073a371537143717031 box27686_27_gram601_run0_eq (box27686_27_gram601_run32_eq)

def box27686_27_gram601 : Tree 12 := .close 54 0xb973b753b562b352b7327532b3a9a9b852b6b265b573b273ba32b732b3a9a9b8b7a8b26587939873b573ba81b781a9409740b3a9b398b1988793b1939873a2735273917381739073a04140313270a9409740b398b79497a387a390a38793a9839873a073a371537143717031
private theorem box27686_27_gram601_checked : box27686_27_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram600_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram601_run (by decide +kernel)

private def box27686_27_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram600_right.bind (run row27686Orientation.signs 32 0xa3b9a3b8b375ba93b793b375b732b7a8b265b573ba81b781a940b3a9b398b1988793b193987352739173817390733270a94097409140b398b79497a387a390a3a9839873a073a37153717031))).map Grid.toRows)
private def box27686_27_gram602_run0 : Option (Grid 12) := box27686_27_gram602_run0Rows.map Grid.ofRows
private theorem box27686_27_gram602_run0_eq : (box27686_27_gram600_right.bind (run row27686Orientation.signs 32 0xa3b9a3b8b375ba93b793b375b732b7a8b265b573ba81b781a940b3a9b398b1988793b193987352739173817390733270a94097409140b398b79497a387a390a3a9839873a073a37153717031)) = box27686_27_gram602_run0 := by decide +kernel

private def box27686_27_gram602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram602_run0.bind (run row27686Orientation.signs 6 0xa3b9a3b8b375ba93b793b375))).map Grid.toRows)
private def box27686_27_gram602_run32 : Option (Grid 12) := box27686_27_gram602_run32Rows.map Grid.ofRows
private theorem box27686_27_gram602_run32_eq : (box27686_27_gram602_run0.bind (run row27686Orientation.signs 6 0xa3b9a3b8b375ba93b793b375)) = box27686_27_gram602_run32 := by decide +kernel

private theorem box27686_27_gram602_run : box27686_27_gram600_right.bind (run row27686Orientation.signs 38 0xa3b9a3b8b375ba93b793b375b732b7a8b265b573ba81b781a940b3a9b398b1988793b193987352739173817390733270a94097409140b398b79497a387a390a3a9839873a073a37153717031) = box27686_27_gram602_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa3b9a3b8b375ba93b793b375b732b7a8b265b573ba81b781a940b3a9b398b1988793b193987352739173817390733270a94097409140b398b79497a387a390a3a9839873a073a37153717031 box27686_27_gram602_run0_eq (box27686_27_gram602_run32_eq)

def box27686_27_gram602 : Tree 12 := .close 38 0xa3b9a3b8b375ba93b793b375b732b7a8b265b573ba81b781a940b3a9b398b1988793b193987352739173817390733270a94097409140b398b79497a387a390a3a9839873a073a37153717031
private theorem box27686_27_gram602_checked : box27686_27_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram600_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram602_run (by decide +kernel)

def box27686_27_gram600 : Tree 12 := .split 13 0x879397a3a983a341a041a940984087a380a375a1a471a371a041 3 7 (-20688045019044) box27686_27_gram601 box27686_27_gram602
private theorem box27686_27_gram600_checked : box27686_27_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram598_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram600_run box27686_27_gram600_left_eq box27686_27_gram600_right_eq box27686_27_gram601_checked box27686_27_gram602_checked

def box27686_27_gram598 : Tree 12 := .split 13 0x84939871847184314031974087a3a073a471a371437197417031 1 10 (129705310144092) box27686_27_gram599 box27686_27_gram600
private theorem box27686_27_gram598_checked : box27686_27_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram597_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram598_run box27686_27_gram598_left_eq box27686_27_gram598_right_eq box27686_27_gram599_checked box27686_27_gram600_checked

private def box27686_27_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram597_right.bind (run row27686Orientation.signs 12 0x8471974198318431403187a39143a072a471a37143717031))).map Grid.toRows)
private def box27686_27_gram603_run0 : Option (Grid 12) := box27686_27_gram603_run0Rows.map Grid.ofRows
private theorem box27686_27_gram603_run0_eq : (box27686_27_gram597_right.bind (run row27686Orientation.signs 12 0x8471974198318431403187a39143a072a471a37143717031)) = box27686_27_gram603_run0 := by decide +kernel

private theorem box27686_27_gram603_run : box27686_27_gram597_right.bind (run row27686Orientation.signs 12 0x8471974198318431403187a39143a072a471a37143717031) = box27686_27_gram603_run0 :=
  box27686_27_gram603_run0_eq

private def box27686_27_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram603_run0 0 0 1 10 (129705310144092) false).map Grid.toRows)
private def box27686_27_gram603_left : Option (Grid 12) := box27686_27_gram603_leftRows.map Grid.ofRows
private theorem box27686_27_gram603_left_eq : splitChild? row27686Orientation.signs box27686_27_gram603_run0 0 0 1 10 (129705310144092) false = box27686_27_gram603_left := by decide +kernel

private def box27686_27_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram603_run0 0 0 1 10 (129705310144092) true).map Grid.toRows)
private def box27686_27_gram603_right : Option (Grid 12) := box27686_27_gram603_rightRows.map Grid.ofRows
private theorem box27686_27_gram603_right_eq : splitChild? row27686Orientation.signs box27686_27_gram603_run0 0 0 1 10 (129705310144092) true = box27686_27_gram603_right := by decide +kernel

private def box27686_27_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram603_left.bind (run row27686Orientation.signs 23 0xb398879398739740705150415031914090a3879354715371a9409840974087a380a38493a98375a1a471a371a041))).map Grid.toRows)
private def box27686_27_gram604_run0 : Option (Grid 12) := box27686_27_gram604_run0Rows.map Grid.ofRows
private theorem box27686_27_gram604_run0_eq : (box27686_27_gram603_left.bind (run row27686Orientation.signs 23 0xb398879398739740705150415031914090a3879354715371a9409840974087a380a38493a98375a1a471a371a041)) = box27686_27_gram604_run0 := by decide +kernel

private theorem box27686_27_gram604_run : box27686_27_gram603_left.bind (run row27686Orientation.signs 23 0xb398879398739740705150415031914090a3879354715371a9409840974087a380a38493a98375a1a471a371a041) = box27686_27_gram604_run0 :=
  box27686_27_gram604_run0_eq

private def box27686_27_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram604_run0 0 0 3 7 (-20688045019044) false).map Grid.toRows)
private def box27686_27_gram604_left : Option (Grid 12) := box27686_27_gram604_leftRows.map Grid.ofRows
private theorem box27686_27_gram604_left_eq : splitChild? row27686Orientation.signs box27686_27_gram604_run0 0 0 3 7 (-20688045019044) false = box27686_27_gram604_left := by decide +kernel

private def box27686_27_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram604_run0 0 0 3 7 (-20688045019044) true).map Grid.toRows)
private def box27686_27_gram604_right : Option (Grid 12) := box27686_27_gram604_rightRows.map Grid.ofRows
private theorem box27686_27_gram604_right_eq : splitChild? row27686Orientation.signs box27686_27_gram604_run0 0 0 3 7 (-20688045019044) true = box27686_27_gram604_right := by decide +kernel

private def box27686_27_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram604_left.bind (run row27686Orientation.signs 32 0xa9b5ba85ba65b5739573a653b3526352b732a9409740632085b995b8b7a8b598b398b26587939873b5739573857352736052ba81b7818571a041403132709740b398b198b79497a387a38793b193a9839873527391738173a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram605_run0 : Option (Grid 12) := box27686_27_gram605_run0Rows.map Grid.ofRows
private theorem box27686_27_gram605_run0_eq : (box27686_27_gram604_left.bind (run row27686Orientation.signs 32 0xa9b5ba85ba65b5739573a653b3526352b732a9409740632085b995b8b7a8b598b398b26587939873b5739573857352736052ba81b7818571a041403132709740b398b198b79497a387a38793b193a9839873527391738173a3715371437170313270)) = box27686_27_gram605_run0 := by decide +kernel

private def box27686_27_gram605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram605_run0.bind (run row27686Orientation.signs 17 0xa9b5ba85ba65b5739573a653b3526352b732a9409740632085b995b8b7a8b598b398))).map Grid.toRows)
private def box27686_27_gram605_run32 : Option (Grid 12) := box27686_27_gram605_run32Rows.map Grid.ofRows
private theorem box27686_27_gram605_run32_eq : (box27686_27_gram605_run0.bind (run row27686Orientation.signs 17 0xa9b5ba85ba65b5739573a653b3526352b732a9409740632085b995b8b7a8b598b398)) = box27686_27_gram605_run32 := by decide +kernel

private theorem box27686_27_gram605_run : box27686_27_gram604_left.bind (run row27686Orientation.signs 49 0xa9b5ba85ba65b5739573a653b3526352b732a9409740632085b995b8b7a8b598b398b26587939873b5739573857352736052ba81b7818571a041403132709740b398b198b79497a387a38793b193a9839873527391738173a3715371437170313270) = box27686_27_gram605_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa9b5ba85ba65b5739573a653b3526352b732a9409740632085b995b8b7a8b598b398b26587939873b5739573857352736052ba81b7818571a041403132709740b398b198b79497a387a38793b193a9839873527391738173a3715371437170313270 box27686_27_gram605_run0_eq (box27686_27_gram605_run32_eq)

def box27686_27_gram605 : Tree 12 := .close 49 0xa9b5ba85ba65b5739573a653b3526352b732a9409740632085b995b8b7a8b598b398b26587939873b5739573857352736052ba81b7818571a041403132709740b398b198b79497a387a38793b193a9839873527391738173a3715371437170313270
private theorem box27686_27_gram605_checked : box27686_27_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram604_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram605_run (by decide +kernel)

private def box27686_27_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram604_right.bind (run row27686Orientation.signs 32 0x21b8b1a5b265b57382738173b732ba81b781b398b198b265b79491748793b19397839873b57332709740b398b79497a387a3a983b7839873527381732173a37170313270))).map Grid.toRows)
private def box27686_27_gram606_run0 : Option (Grid 12) := box27686_27_gram606_run0Rows.map Grid.ofRows
private theorem box27686_27_gram606_run0_eq : (box27686_27_gram604_right.bind (run row27686Orientation.signs 32 0x21b8b1a5b265b57382738173b732ba81b781b398b198b265b79491748793b19397839873b57332709740b398b79497a387a3a983b7839873527381732173a37170313270)) = box27686_27_gram606_run0 := by decide +kernel

private def box27686_27_gram606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram606_run0.bind (run row27686Orientation.signs 2 0x21b8b1a5))).map Grid.toRows)
private def box27686_27_gram606_run32 : Option (Grid 12) := box27686_27_gram606_run32Rows.map Grid.ofRows
private theorem box27686_27_gram606_run32_eq : (box27686_27_gram606_run0.bind (run row27686Orientation.signs 2 0x21b8b1a5)) = box27686_27_gram606_run32 := by decide +kernel

private theorem box27686_27_gram606_run : box27686_27_gram604_right.bind (run row27686Orientation.signs 34 0x21b8b1a5b265b57382738173b732ba81b781b398b198b265b79491748793b19397839873b57332709740b398b79497a387a3a983b7839873527381732173a37170313270) = box27686_27_gram606_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x21b8b1a5b265b57382738173b732ba81b781b398b198b265b79491748793b19397839873b57332709740b398b79497a387a3a983b7839873527381732173a37170313270 box27686_27_gram606_run0_eq (box27686_27_gram606_run32_eq)

def box27686_27_gram606 : Tree 12 := .close 34 0x21b8b1a5b265b57382738173b732ba81b781b398b198b265b79491748793b19397839873b57332709740b398b79497a387a3a983b7839873527381732173a37170313270
private theorem box27686_27_gram606_checked : box27686_27_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram604_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram606_run (by decide +kernel)

def box27686_27_gram604 : Tree 12 := .split 23 0xb398879398739740705150415031914090a3879354715371a9409840974087a380a38493a98375a1a471a371a041 3 7 (-20688045019044) box27686_27_gram605 box27686_27_gram606
private theorem box27686_27_gram604_checked : box27686_27_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram603_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram604_run box27686_27_gram604_left_eq box27686_27_gram604_right_eq box27686_27_gram605_checked box27686_27_gram606_checked

private def box27686_27_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram603_right.bind (run row27686Orientation.signs 10 0x984084715371804187a380a3849375a1a371a041))).map Grid.toRows)
private def box27686_27_gram607_run0 : Option (Grid 12) := box27686_27_gram607_run0Rows.map Grid.ofRows
private theorem box27686_27_gram607_run0_eq : (box27686_27_gram603_right.bind (run row27686Orientation.signs 10 0x984084715371804187a380a3849375a1a371a041)) = box27686_27_gram607_run0 := by decide +kernel

private theorem box27686_27_gram607_run : box27686_27_gram603_right.bind (run row27686Orientation.signs 10 0x984084715371804187a380a3849375a1a371a041) = box27686_27_gram607_run0 :=
  box27686_27_gram607_run0_eq

private def box27686_27_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram607_run0 0 0 3 7 (-20688045019044) false).map Grid.toRows)
private def box27686_27_gram607_left : Option (Grid 12) := box27686_27_gram607_leftRows.map Grid.ofRows
private theorem box27686_27_gram607_left_eq : splitChild? row27686Orientation.signs box27686_27_gram607_run0 0 0 3 7 (-20688045019044) false = box27686_27_gram607_left := by decide +kernel

private def box27686_27_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram607_run0 0 0 3 7 (-20688045019044) true).map Grid.toRows)
private def box27686_27_gram607_right : Option (Grid 12) := box27686_27_gram607_rightRows.map Grid.ofRows
private theorem box27686_27_gram607_right_eq : splitChild? row27686Orientation.signs box27686_27_gram607_run0 0 0 3 7 (-20688045019044) true = box27686_27_gram607_right := by decide +kernel

private def box27686_27_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram607_left.bind (run row27686Orientation.signs 15 0xb7836320b3988793987360525031a940974087a35273a371537170313270))).map Grid.toRows)
private def box27686_27_gram608_run0 : Option (Grid 12) := box27686_27_gram608_run0Rows.map Grid.ofRows
private theorem box27686_27_gram608_run0_eq : (box27686_27_gram607_left.bind (run row27686Orientation.signs 15 0xb7836320b3988793987360525031a940974087a35273a371537170313270)) = box27686_27_gram608_run0 := by decide +kernel

private theorem box27686_27_gram608_run : box27686_27_gram607_left.bind (run row27686Orientation.signs 15 0xb7836320b3988793987360525031a940974087a35273a371537170313270) = box27686_27_gram608_run0 :=
  box27686_27_gram608_run0_eq

private def box27686_27_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram608_run0 0 0 1 7 (-101651607059011) false).map Grid.toRows)
private def box27686_27_gram608_left : Option (Grid 12) := box27686_27_gram608_leftRows.map Grid.ofRows
private theorem box27686_27_gram608_left_eq : splitChild? row27686Orientation.signs box27686_27_gram608_run0 0 0 1 7 (-101651607059011) false = box27686_27_gram608_left := by decide +kernel

private def box27686_27_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram608_run0 0 0 1 7 (-101651607059011) true).map Grid.toRows)
private def box27686_27_gram608_right : Option (Grid 12) := box27686_27_gram608_rightRows.map Grid.ofRows
private theorem box27686_27_gram608_right_eq : splitChild? row27686Orientation.signs box27686_27_gram608_run0 0 0 1 7 (-101651607059011) true = box27686_27_gram608_right := by decide +kernel

private def box27686_27_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram608_left.bind (run row27686Orientation.signs 32 0x85b9b59895b698739673b5737692635296a19571857192a03270a9409740a62061a5b79497a387a392a3a9838573a273a073a65391436352a471a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram609_run0 : Option (Grid 12) := box27686_27_gram609_run0Rows.map Grid.ofRows
private theorem box27686_27_gram609_run0_eq : (box27686_27_gram608_left.bind (run row27686Orientation.signs 32 0x85b9b59895b698739673b5737692635296a19571857192a03270a9409740a62061a5b79497a387a392a3a9838573a273a073a65391436352a471a3716371537143717031)) = box27686_27_gram609_run0 := by decide +kernel

private def box27686_27_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram609_run0.bind (run row27686Orientation.signs 2 0x85b9b598))).map Grid.toRows)
private def box27686_27_gram609_run32 : Option (Grid 12) := box27686_27_gram609_run32Rows.map Grid.ofRows
private theorem box27686_27_gram609_run32_eq : (box27686_27_gram609_run0.bind (run row27686Orientation.signs 2 0x85b9b598)) = box27686_27_gram609_run32 := by decide +kernel

private theorem box27686_27_gram609_run : box27686_27_gram608_left.bind (run row27686Orientation.signs 34 0x85b9b59895b698739673b5737692635296a19571857192a03270a9409740a62061a5b79497a387a392a3a9838573a273a073a65391436352a471a3716371537143717031) = box27686_27_gram609_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x85b9b59895b698739673b5737692635296a19571857192a03270a9409740a62061a5b79497a387a392a3a9838573a273a073a65391436352a471a3716371537143717031 box27686_27_gram609_run0_eq (box27686_27_gram609_run32_eq)

def box27686_27_gram609 : Tree 12 := .close 34 0x85b9b59895b698739673b5737692635296a19571857192a03270a9409740a62061a5b79497a387a392a3a9838573a273a073a65391436352a471a3716371537143717031
private theorem box27686_27_gram609_checked : box27686_27_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram608_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram609_run (by decide +kernel)

private def box27686_27_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram608_right.bind (run row27686Orientation.signs 32 0x5296926592a3957352739562965253719621a940961095b861a575a392a390a39873b57395738573a273527391732173a6536352605285715371a04150313270a9409740b79497a387a3a983a073904375a1a471a371537143717031))).map Grid.toRows)
private def box27686_27_gram610_run0 : Option (Grid 12) := box27686_27_gram610_run0Rows.map Grid.ofRows
private theorem box27686_27_gram610_run0_eq : (box27686_27_gram608_right.bind (run row27686Orientation.signs 32 0x5296926592a3957352739562965253719621a940961095b861a575a392a390a39873b57395738573a273527391732173a6536352605285715371a04150313270a9409740b79497a387a3a983a073904375a1a471a371537143717031)) = box27686_27_gram610_run0 := by decide +kernel

private def box27686_27_gram610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram610_run0.bind (run row27686Orientation.signs 14 0x5296926592a3957352739562965253719621a940961095b861a575a3))).map Grid.toRows)
private def box27686_27_gram610_run32 : Option (Grid 12) := box27686_27_gram610_run32Rows.map Grid.ofRows
private theorem box27686_27_gram610_run32_eq : (box27686_27_gram610_run0.bind (run row27686Orientation.signs 14 0x5296926592a3957352739562965253719621a940961095b861a575a3)) = box27686_27_gram610_run32 := by decide +kernel

private theorem box27686_27_gram610_run : box27686_27_gram608_right.bind (run row27686Orientation.signs 46 0x5296926592a3957352739562965253719621a940961095b861a575a392a390a39873b57395738573a273527391732173a6536352605285715371a04150313270a9409740b79497a387a3a983a073904375a1a471a371537143717031) = box27686_27_gram610_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x5296926592a3957352739562965253719621a940961095b861a575a392a390a39873b57395738573a273527391732173a6536352605285715371a04150313270a9409740b79497a387a3a983a073904375a1a471a371537143717031 box27686_27_gram610_run0_eq (box27686_27_gram610_run32_eq)

def box27686_27_gram610 : Tree 12 := .close 46 0x5296926592a3957352739562965253719621a940961095b861a575a392a390a39873b57395738573a273527391732173a6536352605285715371a04150313270a9409740b79497a387a3a983a073904375a1a471a371537143717031
private theorem box27686_27_gram610_checked : box27686_27_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram608_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram610_run (by decide +kernel)

def box27686_27_gram608 : Tree 12 := .split 15 0xb7836320b3988793987360525031a940974087a35273a371537170313270 1 7 (-101651607059011) box27686_27_gram609 box27686_27_gram610
private theorem box27686_27_gram608_checked : box27686_27_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram607_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram608_run box27686_27_gram608_left_eq box27686_27_gram608_right_eq box27686_27_gram609_checked box27686_27_gram610_checked

private def box27686_27_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram607_right.bind (run row27686Orientation.signs 14 0xb7836320b398879398736052a940974087a352735073a37170313270))).map Grid.toRows)
private def box27686_27_gram611_run0 : Option (Grid 12) := box27686_27_gram611_run0Rows.map Grid.ofRows
private theorem box27686_27_gram611_run0_eq : (box27686_27_gram607_right.bind (run row27686Orientation.signs 14 0xb7836320b398879398736052a940974087a352735073a37170313270)) = box27686_27_gram611_run0 := by decide +kernel

private theorem box27686_27_gram611_run : box27686_27_gram607_right.bind (run row27686Orientation.signs 14 0xb7836320b398879398736052a940974087a352735073a37170313270) = box27686_27_gram611_run0 :=
  box27686_27_gram611_run0_eq

private def box27686_27_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram611_run0 0 0 1 7 (-101651607059011) false).map Grid.toRows)
private def box27686_27_gram611_left : Option (Grid 12) := box27686_27_gram611_leftRows.map Grid.ofRows
private theorem box27686_27_gram611_left_eq : splitChild? row27686Orientation.signs box27686_27_gram611_run0 0 0 1 7 (-101651607059011) false = box27686_27_gram611_left := by decide +kernel

private def box27686_27_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram611_run0 0 0 1 7 (-101651607059011) true).map Grid.toRows)
private def box27686_27_gram611_right : Option (Grid 12) := box27686_27_gram611_rightRows.map Grid.ofRows
private theorem box27686_27_gram611_right_eq : splitChild? row27686Orientation.signs box27686_27_gram611_run0 0 0 1 7 (-101651607059011) true = box27686_27_gram611_right := by decide +kernel

private def box27686_27_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram611_left.bind (run row27686Orientation.signs 16 0x85b995b8b5989873b5739573857353719740b79497a387a3a9838571a3717031))).map Grid.toRows)
private def box27686_27_gram612_run0 : Option (Grid 12) := box27686_27_gram612_run0Rows.map Grid.ofRows
private theorem box27686_27_gram612_run0_eq : (box27686_27_gram611_left.bind (run row27686Orientation.signs 16 0x85b995b8b5989873b5739573857353719740b79497a387a3a9838571a3717031)) = box27686_27_gram612_run0 := by decide +kernel

private theorem box27686_27_gram612_run : box27686_27_gram611_left.bind (run row27686Orientation.signs 16 0x85b995b8b5989873b5739573857353719740b79497a387a3a9838571a3717031) = box27686_27_gram612_run0 :=
  box27686_27_gram612_run0_eq

def box27686_27_gram612 : Tree 12 := .close 16 0x85b995b8b5989873b5739573857353719740b79497a387a3a9838571a3717031
private theorem box27686_27_gram612_checked : box27686_27_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram611_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram612_run (by decide +kernel)

private def box27686_27_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram611_right.bind (run row27686Orientation.signs 32 0x529696b5b5739573b763769295629652b3526352b732b532b78153719621632197409610b398b19861a5b26575a392a38793b1939873b5739573a273527391732173a653635260525371503140313270a9409740b79497a387a390a3a9835273a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_27_gram613_run0 : Option (Grid 12) := box27686_27_gram613_run0Rows.map Grid.ofRows
private theorem box27686_27_gram613_run0_eq : (box27686_27_gram611_right.bind (run row27686Orientation.signs 32 0x529696b5b5739573b763769295629652b3526352b732b532b78153719621632197409610b398b19861a5b26575a392a38793b1939873b5739573a273527391732173a653635260525371503140313270a9409740b79497a387a390a3a9835273a07375a1a471a371537143717031)) = box27686_27_gram613_run0 := by decide +kernel

private def box27686_27_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram613_run0.bind (run row27686Orientation.signs 23 0x529696b5b5739573b763769295629652b3526352b732b532b78153719621632197409610b398b19861a5b26575a3))).map Grid.toRows)
private def box27686_27_gram613_run32 : Option (Grid 12) := box27686_27_gram613_run32Rows.map Grid.ofRows
private theorem box27686_27_gram613_run32_eq : (box27686_27_gram613_run0.bind (run row27686Orientation.signs 23 0x529696b5b5739573b763769295629652b3526352b732b532b78153719621632197409610b398b19861a5b26575a3)) = box27686_27_gram613_run32 := by decide +kernel

private theorem box27686_27_gram613_run : box27686_27_gram611_right.bind (run row27686Orientation.signs 55 0x529696b5b5739573b763769295629652b3526352b732b532b78153719621632197409610b398b19861a5b26575a392a38793b1939873b5739573a273527391732173a653635260525371503140313270a9409740b79497a387a390a3a9835273a07375a1a471a371537143717031) = box27686_27_gram613_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x529696b5b5739573b763769295629652b3526352b732b532b78153719621632197409610b398b19861a5b26575a392a38793b1939873b5739573a273527391732173a653635260525371503140313270a9409740b79497a387a390a3a9835273a07375a1a471a371537143717031 box27686_27_gram613_run0_eq (box27686_27_gram613_run32_eq)

def box27686_27_gram613 : Tree 12 := .close 55 0x529696b5b5739573b763769295629652b3526352b732b532b78153719621632197409610b398b19861a5b26575a392a38793b1939873b5739573a273527391732173a653635260525371503140313270a9409740b79497a387a390a3a9835273a07375a1a471a371537143717031
private theorem box27686_27_gram613_checked : box27686_27_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram611_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram613_run (by decide +kernel)

def box27686_27_gram611 : Tree 12 := .split 14 0xb7836320b398879398736052a940974087a352735073a37170313270 1 7 (-101651607059011) box27686_27_gram612 box27686_27_gram613
private theorem box27686_27_gram611_checked : box27686_27_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram607_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram611_run box27686_27_gram611_left_eq box27686_27_gram611_right_eq box27686_27_gram612_checked box27686_27_gram613_checked

def box27686_27_gram607 : Tree 12 := .split 10 0x984084715371804187a380a3849375a1a371a041 3 7 (-20688045019044) box27686_27_gram608 box27686_27_gram611
private theorem box27686_27_gram607_checked : box27686_27_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram603_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram607_run box27686_27_gram607_left_eq box27686_27_gram607_right_eq box27686_27_gram608_checked box27686_27_gram611_checked

def box27686_27_gram603 : Tree 12 := .split 12 0x8471974198318431403187a39143a072a471a37143717031 1 10 (129705310144092) box27686_27_gram604 box27686_27_gram607
private theorem box27686_27_gram603_checked : box27686_27_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram597_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram603_run box27686_27_gram603_left_eq box27686_27_gram603_right_eq box27686_27_gram604_checked box27686_27_gram607_checked

def box27686_27_gram597 : Tree 12 := .split 0 0x0 1 7 (-107299416468304) box27686_27_gram598 box27686_27_gram603
theorem box27686_27_gram597_checked : box27686_27_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram596_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram597_run box27686_27_gram597_left_eq box27686_27_gram597_right_eq box27686_27_gram598_checked box27686_27_gram603_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
