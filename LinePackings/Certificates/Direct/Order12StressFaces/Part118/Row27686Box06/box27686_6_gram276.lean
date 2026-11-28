module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram218_right.bind (run row27686Orientation.signs 4 0x4375547175a3a351))).map Grid.toRows)
private def box27686_6_gram276_run0 : Option (Grid 12) := box27686_6_gram276_run0Rows.map Grid.ofRows
private theorem box27686_6_gram276_run0_eq : (box27686_6_gram218_right.bind (run row27686Orientation.signs 4 0x4375547175a3a351)) = box27686_6_gram276_run0 := by decide +kernel

private theorem box27686_6_gram276_run : box27686_6_gram218_right.bind (run row27686Orientation.signs 4 0x4375547175a3a351) = box27686_6_gram276_run0 :=
  box27686_6_gram276_run0_eq

private def box27686_6_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram276_run0 0 0 3 7 (-12295930791605) false).map Grid.toRows)
private def box27686_6_gram276_left : Option (Grid 12) := box27686_6_gram276_leftRows.map Grid.ofRows
private theorem box27686_6_gram276_left_eq : splitChild? row27686Orientation.signs box27686_6_gram276_run0 0 0 3 7 (-12295930791605) false = box27686_6_gram276_left := by decide +kernel

private def box27686_6_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram276_run0 0 0 3 7 (-12295930791605) true).map Grid.toRows)
private def box27686_6_gram276_right : Option (Grid 12) := box27686_6_gram276_rightRows.map Grid.ofRows
private theorem box27686_6_gram276_right_eq : splitChild? row27686Orientation.signs box27686_6_gram276_run0 0 0 3 7 (-12295930791605) true = box27686_6_gram276_right := by decide +kernel

private def box27686_6_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram276_left.bind (run row27686Orientation.signs 11 0x91434371a0313270923075a371a3a1737032a3717031))).map Grid.toRows)
private def box27686_6_gram277_run0 : Option (Grid 12) := box27686_6_gram277_run0Rows.map Grid.ofRows
private theorem box27686_6_gram277_run0_eq : (box27686_6_gram276_left.bind (run row27686Orientation.signs 11 0x91434371a0313270923075a371a3a1737032a3717031)) = box27686_6_gram277_run0 := by decide +kernel

private theorem box27686_6_gram277_run : box27686_6_gram276_left.bind (run row27686Orientation.signs 11 0x91434371a0313270923075a371a3a1737032a3717031) = box27686_6_gram277_run0 :=
  box27686_6_gram277_run0_eq

private def box27686_6_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram277_run0 0 0 1 7 (-91672195838949) false).map Grid.toRows)
private def box27686_6_gram277_left : Option (Grid 12) := box27686_6_gram277_leftRows.map Grid.ofRows
private theorem box27686_6_gram277_left_eq : splitChild? row27686Orientation.signs box27686_6_gram277_run0 0 0 1 7 (-91672195838949) false = box27686_6_gram277_left := by decide +kernel

private def box27686_6_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram277_run0 0 0 1 7 (-91672195838949) true).map Grid.toRows)
private def box27686_6_gram277_right : Option (Grid 12) := box27686_6_gram277_rightRows.map Grid.ofRows
private theorem box27686_6_gram277_right_eq : splitChild? row27686Orientation.signs box27686_6_gram277_run0 0 0 1 7 (-91672195838949) true = box27686_6_gram277_right := by decide +kernel

private def box27686_6_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram277_left.bind (run row27686Orientation.signs 21 0xb3989873973198409740914080a38493847198318431a0317031403187a3a173a3715371437197417341))).map Grid.toRows)
private def box27686_6_gram278_run0 : Option (Grid 12) := box27686_6_gram278_run0Rows.map Grid.ofRows
private theorem box27686_6_gram278_run0_eq : (box27686_6_gram277_left.bind (run row27686Orientation.signs 21 0xb3989873973198409740914080a38493847198318431a0317031403187a3a173a3715371437197417341)) = box27686_6_gram278_run0 := by decide +kernel

private theorem box27686_6_gram278_run : box27686_6_gram277_left.bind (run row27686Orientation.signs 21 0xb3989873973198409740914080a38493847198318431a0317031403187a3a173a3715371437197417341) = box27686_6_gram278_run0 :=
  box27686_6_gram278_run0_eq

private def box27686_6_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram278_run0 0 0 1 10 (173637104212505) false).map Grid.toRows)
private def box27686_6_gram278_left : Option (Grid 12) := box27686_6_gram278_leftRows.map Grid.ofRows
private theorem box27686_6_gram278_left_eq : splitChild? row27686Orientation.signs box27686_6_gram278_run0 0 0 1 10 (173637104212505) false = box27686_6_gram278_left := by decide +kernel

private def box27686_6_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram278_run0 0 0 1 10 (173637104212505) true).map Grid.toRows)
private def box27686_6_gram278_right : Option (Grid 12) := box27686_6_gram278_rightRows.map Grid.ofRows
private theorem box27686_6_gram278_right_eq : splitChild? row27686Orientation.signs box27686_6_gram278_run0 0 0 1 10 (173637104212505) true = box27686_6_gram278_right := by decide +kernel

private def box27686_6_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram278_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_6_gram279_run0 : Option (Grid 12) := box27686_6_gram279_run0Rows.map Grid.ofRows
private theorem box27686_6_gram279_run0_eq : (box27686_6_gram278_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_6_gram279_run0 := by decide +kernel

private theorem box27686_6_gram279_run : box27686_6_gram278_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_6_gram279_run0 :=
  box27686_6_gram279_run0_eq

private def box27686_6_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram279_run0 0 0 3 7 (-22125593395632) false).map Grid.toRows)
private def box27686_6_gram279_left : Option (Grid 12) := box27686_6_gram279_leftRows.map Grid.ofRows
private theorem box27686_6_gram279_left_eq : splitChild? row27686Orientation.signs box27686_6_gram279_run0 0 0 3 7 (-22125593395632) false = box27686_6_gram279_left := by decide +kernel

private def box27686_6_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram279_run0 0 0 3 7 (-22125593395632) true).map Grid.toRows)
private def box27686_6_gram279_right : Option (Grid 12) := box27686_6_gram279_rightRows.map Grid.ofRows
private theorem box27686_6_gram279_right_eq : splitChild? row27686Orientation.signs box27686_6_gram279_run0 0 0 3 7 (-22125593395632) true = box27686_6_gram279_right := by decide +kernel

private def box27686_6_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram279_left.bind (run row27686Orientation.signs 3 0x417371434371))).map Grid.toRows)
private def box27686_6_gram280_run0 : Option (Grid 12) := box27686_6_gram280_run0Rows.map Grid.ofRows
private theorem box27686_6_gram280_run0_eq : (box27686_6_gram279_left.bind (run row27686Orientation.signs 3 0x417371434371)) = box27686_6_gram280_run0 := by decide +kernel

private theorem box27686_6_gram280_run : box27686_6_gram279_left.bind (run row27686Orientation.signs 3 0x417371434371) = box27686_6_gram280_run0 :=
  box27686_6_gram280_run0_eq

def box27686_6_gram280 : Tree 12 := .close 3 0x417371434371
private theorem box27686_6_gram280_checked : box27686_6_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram279_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram280_run (by decide +kernel)

private def box27686_6_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram279_right.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273b398b794b783978398733270974087a38793a3717031))).map Grid.toRows)
private def box27686_6_gram281_run0 : Option (Grid 12) := box27686_6_gram281_run0Rows.map Grid.ofRows
private theorem box27686_6_gram281_run0_eq : (box27686_6_gram279_right.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273b398b794b783978398733270974087a38793a3717031)) = box27686_6_gram281_run0 := by decide +kernel

private theorem box27686_6_gram281_run : box27686_6_gram279_right.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273b398b794b783978398733270974087a38793a3717031) = box27686_6_gram281_run0 :=
  box27686_6_gram281_run0_eq

def box27686_6_gram281 : Tree 12 := .close 16 0x52b6b2a3b573a2735273b398b794b783978398733270974087a38793a3717031
private theorem box27686_6_gram281_checked : box27686_6_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram279_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram281_run (by decide +kernel)

def box27686_6_gram279 : Tree 12 := .split 1 0x75a1 3 7 (-22125593395632) box27686_6_gram280 box27686_6_gram281
private theorem box27686_6_gram279_checked : box27686_6_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram278_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram279_run box27686_6_gram279_left_eq box27686_6_gram279_right_eq box27686_6_gram280_checked box27686_6_gram281_checked

private def box27686_6_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram278_right.bind (run row27686Orientation.signs 23 0x85b4b58485a3b49384715471a37153714371b39881a7b375b79497a387a375a371a3a983b783987387a173a1a371))).map Grid.toRows)
private def box27686_6_gram282_run0 : Option (Grid 12) := box27686_6_gram282_run0Rows.map Grid.ofRows
private theorem box27686_6_gram282_run0_eq : (box27686_6_gram278_right.bind (run row27686Orientation.signs 23 0x85b4b58485a3b49384715471a37153714371b39881a7b375b79497a387a375a371a3a983b783987387a173a1a371)) = box27686_6_gram282_run0 := by decide +kernel

private theorem box27686_6_gram282_run : box27686_6_gram278_right.bind (run row27686Orientation.signs 23 0x85b4b58485a3b49384715471a37153714371b39881a7b375b79497a387a375a371a3a983b783987387a173a1a371) = box27686_6_gram282_run0 :=
  box27686_6_gram282_run0_eq

def box27686_6_gram282 : Tree 12 := .close 23 0x85b4b58485a3b49384715471a37153714371b39881a7b375b79497a387a375a371a3a983b783987387a173a1a371
private theorem box27686_6_gram282_checked : box27686_6_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram278_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram282_run (by decide +kernel)

def box27686_6_gram278 : Tree 12 := .split 21 0xb3989873973198409740914080a38493847198318431a0317031403187a3a173a3715371437197417341 1 10 (173637104212505) box27686_6_gram279 box27686_6_gram282
private theorem box27686_6_gram278_checked : box27686_6_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram277_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram278_run box27686_6_gram278_left_eq box27686_6_gram278_right_eq box27686_6_gram279_checked box27686_6_gram282_checked

private def box27686_6_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram277_right.bind (run row27686Orientation.signs 32 0x76a3a6937693a973a6739672637297627691967197319740321061a5a67592a3a2739173217376927632703292a0a690a9409740914021309610321061a592a390a3a973a2732173a65363526052703232a0a940974021306320321090a3a27352732173605270329741973132a0a94091402130321090a350a3a27352732173a073a471a931a03170315031403132a02130321075a3a983a273a1732173a0739143a3715371437173417031))).map Grid.toRows)
private def box27686_6_gram283_run0 : Option (Grid 12) := box27686_6_gram283_run0Rows.map Grid.ofRows
private theorem box27686_6_gram283_run0_eq : (box27686_6_gram277_right.bind (run row27686Orientation.signs 32 0x76a3a6937693a973a6739672637297627691967197319740321061a5a67592a3a2739173217376927632703292a0a690a9409740914021309610321061a592a390a3a973a2732173a65363526052703232a0a940974021306320321090a3a27352732173605270329741973132a0a94091402130321090a350a3a27352732173a073a471a931a03170315031403132a02130321075a3a983a273a1732173a0739143a3715371437173417031)) = box27686_6_gram283_run0 := by decide +kernel

private def box27686_6_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram283_run0.bind (run row27686Orientation.signs 32 0x76a3a6937693a973a6739672637297627691967197319740321061a5a67592a3a2739173217376927632703292a0a690a9409740914021309610321061a592a390a3a973a2732173a65363526052703232a0a940974021306320321090a3a273527321736052703297419731))).map Grid.toRows)
private def box27686_6_gram283_run32 : Option (Grid 12) := box27686_6_gram283_run32Rows.map Grid.ofRows
private theorem box27686_6_gram283_run32_eq : (box27686_6_gram283_run0.bind (run row27686Orientation.signs 32 0x76a3a6937693a973a6739672637297627691967197319740321061a5a67592a3a2739173217376927632703292a0a690a9409740914021309610321061a592a390a3a973a2732173a65363526052703232a0a940974021306320321090a3a273527321736052703297419731)) = box27686_6_gram283_run32 := by decide +kernel

private def box27686_6_gram283_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram283_run32.bind (run row27686Orientation.signs 22 0x76a3a6937693a973a6739672637297627691967197319740321061a5a67592a3a27391732173769276327032))).map Grid.toRows)
private def box27686_6_gram283_run64 : Option (Grid 12) := box27686_6_gram283_run64Rows.map Grid.ofRows
private theorem box27686_6_gram283_run64_eq : (box27686_6_gram283_run32.bind (run row27686Orientation.signs 22 0x76a3a6937693a973a6739672637297627691967197319740321061a5a67592a3a27391732173769276327032)) = box27686_6_gram283_run64 := by decide +kernel

private theorem box27686_6_gram283_run : box27686_6_gram277_right.bind (run row27686Orientation.signs 86 0x76a3a6937693a973a6739672637297627691967197319740321061a5a67592a3a2739173217376927632703292a0a690a9409740914021309610321061a592a390a3a973a2732173a65363526052703232a0a940974021306320321090a3a27352732173605270329741973132a0a94091402130321090a350a3a27352732173a073a471a931a03170315031403132a02130321075a3a983a273a1732173a0739143a3715371437173417031) = box27686_6_gram283_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x76a3a6937693a973a6739672637297627691967197319740321061a5a67592a3a2739173217376927632703292a0a690a9409740914021309610321061a592a390a3a973a2732173a65363526052703232a0a940974021306320321090a3a27352732173605270329741973132a0a94091402130321090a350a3a27352732173a073a471a931a03170315031403132a02130321075a3a983a273a1732173a0739143a3715371437173417031 box27686_6_gram283_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x76a3a6937693a973a6739672637297627691967197319740321061a5a67592a3a2739173217376927632703292a0a690a9409740914021309610321061a592a390a3a973a2732173a65363526052703232a0a940974021306320321090a3a273527321736052703297419731 box27686_6_gram283_run32_eq (box27686_6_gram283_run64_eq))

def box27686_6_gram283 : Tree 12 := .close 86 0x76a3a6937693a973a6739672637297627691967197319740321061a5a67592a3a2739173217376927632703292a0a690a9409740914021309610321061a592a390a3a973a2732173a65363526052703232a0a940974021306320321090a3a27352732173605270329741973132a0a94091402130321090a350a3a27352732173a073a471a931a03170315031403132a02130321075a3a983a273a1732173a0739143a3715371437173417031
private theorem box27686_6_gram283_checked : box27686_6_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram277_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram283_run (by decide +kernel)

def box27686_6_gram277 : Tree 12 := .split 11 0x91434371a0313270923075a371a3a1737032a3717031 1 7 (-91672195838949) box27686_6_gram278 box27686_6_gram283
private theorem box27686_6_gram277_checked : box27686_6_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram276_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram277_run box27686_6_gram277_left_eq box27686_6_gram277_right_eq box27686_6_gram278_checked box27686_6_gram283_checked

private def box27686_6_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram276_right.bind (run row27686Orientation.signs 4 0x95415471a93175a3))).map Grid.toRows)
private def box27686_6_gram284_run0 : Option (Grid 12) := box27686_6_gram284_run0Rows.map Grid.ofRows
private theorem box27686_6_gram284_run0_eq : (box27686_6_gram276_right.bind (run row27686Orientation.signs 4 0x95415471a93175a3)) = box27686_6_gram284_run0 := by decide +kernel

private theorem box27686_6_gram284_run : box27686_6_gram276_right.bind (run row27686Orientation.signs 4 0x95415471a93175a3) = box27686_6_gram284_run0 :=
  box27686_6_gram284_run0_eq

private def box27686_6_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram284_run0 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram284_left : Option (Grid 12) := box27686_6_gram284_leftRows.map Grid.ofRows
private theorem box27686_6_gram284_left_eq : splitChild? row27686Orientation.signs box27686_6_gram284_run0 0 0 1 7 (-87423006527693) false = box27686_6_gram284_left := by decide +kernel

private def box27686_6_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram284_run0 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram284_right : Option (Grid 12) := box27686_6_gram284_rightRows.map Grid.ofRows
private theorem box27686_6_gram284_right_eq : splitChild? row27686Orientation.signs box27686_6_gram284_run0 0 0 1 7 (-87423006527693) true = box27686_6_gram284_right := by decide +kernel

private def box27686_6_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram284_left.bind (run row27686Orientation.signs 6 0x5041a93140319143a4714371))).map Grid.toRows)
private def box27686_6_gram285_run0 : Option (Grid 12) := box27686_6_gram285_run0Rows.map Grid.ofRows
private theorem box27686_6_gram285_run0_eq : (box27686_6_gram284_left.bind (run row27686Orientation.signs 6 0x5041a93140319143a4714371)) = box27686_6_gram285_run0 := by decide +kernel

private theorem box27686_6_gram285_run : box27686_6_gram284_left.bind (run row27686Orientation.signs 6 0x5041a93140319143a4714371) = box27686_6_gram285_run0 :=
  box27686_6_gram285_run0_eq

private def box27686_6_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram285_run0 0 0 1 10 (177679852038149) false).map Grid.toRows)
private def box27686_6_gram285_left : Option (Grid 12) := box27686_6_gram285_leftRows.map Grid.ofRows
private theorem box27686_6_gram285_left_eq : splitChild? row27686Orientation.signs box27686_6_gram285_run0 0 0 1 10 (177679852038149) false = box27686_6_gram285_left := by decide +kernel

private def box27686_6_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram285_run0 0 0 1 10 (177679852038149) true).map Grid.toRows)
private def box27686_6_gram285_right : Option (Grid 12) := box27686_6_gram285_rightRows.map Grid.ofRows
private theorem box27686_6_gram285_right_eq : splitChild? row27686Orientation.signs box27686_6_gram285_run0 0 0 1 10 (177679852038149) true = box27686_6_gram285_right := by decide +kernel

private def box27686_6_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram285_left.bind (run row27686Orientation.signs 7 0x98a3a94087a1a471a051a341a031))).map Grid.toRows)
private def box27686_6_gram286_run0 : Option (Grid 12) := box27686_6_gram286_run0Rows.map Grid.ofRows
private theorem box27686_6_gram286_run0_eq : (box27686_6_gram285_left.bind (run row27686Orientation.signs 7 0x98a3a94087a1a471a051a341a031)) = box27686_6_gram286_run0 := by decide +kernel

private theorem box27686_6_gram286_run : box27686_6_gram285_left.bind (run row27686Orientation.signs 7 0x98a3a94087a1a471a051a341a031) = box27686_6_gram286_run0 :=
  box27686_6_gram286_run0_eq

private def box27686_6_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram286_run0 0 0 3 7 (-219439702473) false).map Grid.toRows)
private def box27686_6_gram286_left : Option (Grid 12) := box27686_6_gram286_leftRows.map Grid.ofRows
private theorem box27686_6_gram286_left_eq : splitChild? row27686Orientation.signs box27686_6_gram286_run0 0 0 3 7 (-219439702473) false = box27686_6_gram286_left := by decide +kernel

private def box27686_6_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram286_run0 0 0 3 7 (-219439702473) true).map Grid.toRows)
private def box27686_6_gram286_right : Option (Grid 12) := box27686_6_gram286_rightRows.map Grid.ofRows
private theorem box27686_6_gram286_right_eq : splitChild? row27686Orientation.signs box27686_6_gram286_run0 0 0 3 7 (-219439702473) true = box27686_6_gram286_right := by decide +kernel

private def box27686_6_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram286_left.bind (run row27686Orientation.signs 13 0x9840849384719741984080a3849384a787a38073914343717031))).map Grid.toRows)
private def box27686_6_gram287_run0 : Option (Grid 12) := box27686_6_gram287_run0Rows.map Grid.ofRows
private theorem box27686_6_gram287_run0_eq : (box27686_6_gram286_left.bind (run row27686Orientation.signs 13 0x9840849384719741984080a3849384a787a38073914343717031)) = box27686_6_gram287_run0 := by decide +kernel

private theorem box27686_6_gram287_run : box27686_6_gram286_left.bind (run row27686Orientation.signs 13 0x9840849384719741984080a3849384a787a38073914343717031) = box27686_6_gram287_run0 :=
  box27686_6_gram287_run0_eq

private def box27686_6_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram287_run0 0 0 1 7 (-99188796756202) false).map Grid.toRows)
private def box27686_6_gram287_left : Option (Grid 12) := box27686_6_gram287_leftRows.map Grid.ofRows
private theorem box27686_6_gram287_left_eq : splitChild? row27686Orientation.signs box27686_6_gram287_run0 0 0 1 7 (-99188796756202) false = box27686_6_gram287_left := by decide +kernel

private def box27686_6_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram287_run0 0 0 1 7 (-99188796756202) true).map Grid.toRows)
private def box27686_6_gram287_right : Option (Grid 12) := box27686_6_gram287_rightRows.map Grid.ofRows
private theorem box27686_6_gram287_right_eq : splitChild? row27686Orientation.signs box27686_6_gram287_run0 0 0 1 7 (-99188796756202) true = box27686_6_gram287_right := by decide +kernel

private def box27686_6_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram287_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b5735273b398b79475a3b78397839873a27387413270974087a38493a3717031))).map Grid.toRows)
private def box27686_6_gram288_run0 : Option (Grid 12) := box27686_6_gram288_run0Rows.map Grid.ofRows
private theorem box27686_6_gram288_run0_eq : (box27686_6_gram287_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b5735273b398b79475a3b78397839873a27387413270974087a38493a3717031)) = box27686_6_gram288_run0 := by decide +kernel

private theorem box27686_6_gram288_run : box27686_6_gram287_left.bind (run row27686Orientation.signs 18 0x52b6b2a3b5735273b398b79475a3b78397839873a27387413270974087a38493a3717031) = box27686_6_gram288_run0 :=
  box27686_6_gram288_run0_eq

def box27686_6_gram288 : Tree 12 := .close 18 0x52b6b2a3b5735273b398b79475a3b78397839873a27387413270974087a38493a3717031
private theorem box27686_6_gram288_checked : box27686_6_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram287_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram288_run (by decide +kernel)

private def box27686_6_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram287_right.bind (run row27686Orientation.signs 32 0x52b6b584b493b28385738273b3a2ba328571847132a0b265b573a273527354715371a05132a0b398b79475a38793b78397839873a273507353718741a0313270974087a375a390a38493a983a073a371537143717031))).map Grid.toRows)
private def box27686_6_gram289_run0 : Option (Grid 12) := box27686_6_gram289_run0Rows.map Grid.ofRows
private theorem box27686_6_gram289_run0_eq : (box27686_6_gram287_right.bind (run row27686Orientation.signs 32 0x52b6b584b493b28385738273b3a2ba328571847132a0b265b573a273527354715371a05132a0b398b79475a38793b78397839873a273507353718741a0313270974087a375a390a38493a983a073a371537143717031)) = box27686_6_gram289_run0 := by decide +kernel

private def box27686_6_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram289_run0.bind (run row27686Orientation.signs 11 0x52b6b584b493b28385738273b3a2ba328571847132a0))).map Grid.toRows)
private def box27686_6_gram289_run32 : Option (Grid 12) := box27686_6_gram289_run32Rows.map Grid.ofRows
private theorem box27686_6_gram289_run32_eq : (box27686_6_gram289_run0.bind (run row27686Orientation.signs 11 0x52b6b584b493b28385738273b3a2ba328571847132a0)) = box27686_6_gram289_run32 := by decide +kernel

private theorem box27686_6_gram289_run : box27686_6_gram287_right.bind (run row27686Orientation.signs 43 0x52b6b584b493b28385738273b3a2ba328571847132a0b265b573a273527354715371a05132a0b398b79475a38793b78397839873a273507353718741a0313270974087a375a390a38493a983a073a371537143717031) = box27686_6_gram289_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x52b6b584b493b28385738273b3a2ba328571847132a0b265b573a273527354715371a05132a0b398b79475a38793b78397839873a273507353718741a0313270974087a375a390a38493a983a073a371537143717031 box27686_6_gram289_run0_eq (box27686_6_gram289_run32_eq)

def box27686_6_gram289 : Tree 12 := .close 43 0x52b6b584b493b28385738273b3a2ba328571847132a0b265b573a273527354715371a05132a0b398b79475a38793b78397839873a273507353718741a0313270974087a375a390a38493a983a073a371537143717031
private theorem box27686_6_gram289_checked : box27686_6_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram287_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram289_run (by decide +kernel)

def box27686_6_gram287 : Tree 12 := .split 13 0x9840849384719741984080a3849384a787a38073914343717031 1 7 (-99188796756202) box27686_6_gram288 box27686_6_gram289
private theorem box27686_6_gram287_checked : box27686_6_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram286_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram287_run box27686_6_gram287_left_eq box27686_6_gram287_right_eq box27686_6_gram288_checked box27686_6_gram289_checked

private def box27686_6_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram286_right.bind (run row27686Orientation.signs 10 0x984084939783984084938073847184a787a37031))).map Grid.toRows)
private def box27686_6_gram290_run0 : Option (Grid 12) := box27686_6_gram290_run0Rows.map Grid.ofRows
private theorem box27686_6_gram290_run0_eq : (box27686_6_gram286_right.bind (run row27686Orientation.signs 10 0x984084939783984084938073847184a787a37031)) = box27686_6_gram290_run0 := by decide +kernel

private theorem box27686_6_gram290_run : box27686_6_gram286_right.bind (run row27686Orientation.signs 10 0x984084939783984084938073847184a787a37031) = box27686_6_gram290_run0 :=
  box27686_6_gram290_run0_eq

private def box27686_6_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram290_run0 0 0 1 7 (-99188796756202) false).map Grid.toRows)
private def box27686_6_gram290_left : Option (Grid 12) := box27686_6_gram290_leftRows.map Grid.ofRows
private theorem box27686_6_gram290_left_eq : splitChild? row27686Orientation.signs box27686_6_gram290_run0 0 0 1 7 (-99188796756202) false = box27686_6_gram290_left := by decide +kernel

private def box27686_6_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram290_run0 0 0 1 7 (-99188796756202) true).map Grid.toRows)
private def box27686_6_gram290_right : Option (Grid 12) := box27686_6_gram290_rightRows.map Grid.ofRows
private theorem box27686_6_gram290_right_eq : splitChild? row27686Orientation.signs box27686_6_gram290_run0 0 0 1 7 (-99188796756202) true = box27686_6_gram290_right := by decide +kernel

private def box27686_6_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram290_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b5627532b7a8b2a852b6b265b2a3b5738273ba32b398b2658793b7839873b57352739740b398b79487a375a38793b78397839873a273907353718741a34140313270974087a375a38493a4718471a371437197417031))).map Grid.toRows)
private def box27686_6_gram291_run0 : Option (Grid 12) := box27686_6_gram291_run0Rows.map Grid.ofRows
private theorem box27686_6_gram291_run0_eq : (box27686_6_gram290_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b5627532b7a8b2a852b6b265b2a3b5738273ba32b398b2658793b7839873b57352739740b398b79487a375a38793b78397839873a273907353718741a34140313270974087a375a38493a4718471a371437197417031)) = box27686_6_gram291_run0 := by decide +kernel

private def box27686_6_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram291_run0.bind (run row27686Orientation.signs 15 0xb265b573b273b753b5627532b7a8b2a852b6b265b2a3b5738273ba32b398))).map Grid.toRows)
private def box27686_6_gram291_run32 : Option (Grid 12) := box27686_6_gram291_run32Rows.map Grid.ofRows
private theorem box27686_6_gram291_run32_eq : (box27686_6_gram291_run0.bind (run row27686Orientation.signs 15 0xb265b573b273b753b5627532b7a8b2a852b6b265b2a3b5738273ba32b398)) = box27686_6_gram291_run32 := by decide +kernel

private theorem box27686_6_gram291_run : box27686_6_gram290_left.bind (run row27686Orientation.signs 47 0xb265b573b273b753b5627532b7a8b2a852b6b265b2a3b5738273ba32b398b2658793b7839873b57352739740b398b79487a375a38793b78397839873a273907353718741a34140313270974087a375a38493a4718471a371437197417031) = box27686_6_gram291_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb265b573b273b753b5627532b7a8b2a852b6b265b2a3b5738273ba32b398b2658793b7839873b57352739740b398b79487a375a38793b78397839873a273907353718741a34140313270974087a375a38493a4718471a371437197417031 box27686_6_gram291_run0_eq (box27686_6_gram291_run32_eq)

def box27686_6_gram291 : Tree 12 := .close 47 0xb265b573b273b753b5627532b7a8b2a852b6b265b2a3b5738273ba32b398b2658793b7839873b57352739740b398b79487a375a38793b78397839873a273907353718741a34140313270974087a375a38493a4718471a371437197417031
private theorem box27686_6_gram291_checked : box27686_6_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram290_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram291_run (by decide +kernel)

private def box27686_6_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram290_right.bind (run row27686Orientation.signs 32 0x619060a996b898b661a590a3607276919681a651a6218621a940914086b996b861a590a3a273827321739671a651a621862132a0a940914061a590a387939873a273827376a2a0515031a621974061a590a32173a6536352a05132a0a9409783a2735273a0735073637253718741a34140313270a67587a375a38493a9839143a4718471a3715371437197417031))).map Grid.toRows)
private def box27686_6_gram292_run0 : Option (Grid 12) := box27686_6_gram292_run0Rows.map Grid.ofRows
private theorem box27686_6_gram292_run0_eq : (box27686_6_gram290_right.bind (run row27686Orientation.signs 32 0x619060a996b898b661a590a3607276919681a651a6218621a940914086b996b861a590a3a273827321739671a651a621862132a0a940914061a590a387939873a273827376a2a0515031a621974061a590a32173a6536352a05132a0a9409783a2735273a0735073637253718741a34140313270a67587a375a38493a9839143a4718471a3715371437197417031)) = box27686_6_gram292_run0 := by decide +kernel

private def box27686_6_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram292_run0.bind (run row27686Orientation.signs 32 0x619060a996b898b661a590a3607276919681a651a6218621a940914086b996b861a590a3a273827321739671a651a621862132a0a940914061a590a387939873a273827376a2a0515031a6219740))).map Grid.toRows)
private def box27686_6_gram292_run32 : Option (Grid 12) := box27686_6_gram292_run32Rows.map Grid.ofRows
private theorem box27686_6_gram292_run32_eq : (box27686_6_gram292_run0.bind (run row27686Orientation.signs 32 0x619060a996b898b661a590a3607276919681a651a6218621a940914086b996b861a590a3a273827321739671a651a621862132a0a940914061a590a387939873a273827376a2a0515031a6219740)) = box27686_6_gram292_run32 := by decide +kernel

private def box27686_6_gram292_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram292_run32.bind (run row27686Orientation.signs 7 0x619060a996b898b661a590a36072))).map Grid.toRows)
private def box27686_6_gram292_run64 : Option (Grid 12) := box27686_6_gram292_run64Rows.map Grid.ofRows
private theorem box27686_6_gram292_run64_eq : (box27686_6_gram292_run32.bind (run row27686Orientation.signs 7 0x619060a996b898b661a590a36072)) = box27686_6_gram292_run64 := by decide +kernel

private theorem box27686_6_gram292_run : box27686_6_gram290_right.bind (run row27686Orientation.signs 71 0x619060a996b898b661a590a3607276919681a651a6218621a940914086b996b861a590a3a273827321739671a651a621862132a0a940914061a590a387939873a273827376a2a0515031a621974061a590a32173a6536352a05132a0a9409783a2735273a0735073637253718741a34140313270a67587a375a38493a9839143a4718471a3715371437197417031) = box27686_6_gram292_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x619060a996b898b661a590a3607276919681a651a6218621a940914086b996b861a590a3a273827321739671a651a621862132a0a940914061a590a387939873a273827376a2a0515031a621974061a590a32173a6536352a05132a0a9409783a2735273a0735073637253718741a34140313270a67587a375a38493a9839143a4718471a3715371437197417031 box27686_6_gram292_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x619060a996b898b661a590a3607276919681a651a6218621a940914086b996b861a590a3a273827321739671a651a621862132a0a940914061a590a387939873a273827376a2a0515031a6219740 box27686_6_gram292_run32_eq (box27686_6_gram292_run64_eq))

def box27686_6_gram292 : Tree 12 := .close 71 0x619060a996b898b661a590a3607276919681a651a6218621a940914086b996b861a590a3a273827321739671a651a621862132a0a940914061a590a387939873a273827376a2a0515031a621974061a590a32173a6536352a05132a0a9409783a2735273a0735073637253718741a34140313270a67587a375a38493a9839143a4718471a3715371437197417031
private theorem box27686_6_gram292_checked : box27686_6_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram290_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram292_run (by decide +kernel)

def box27686_6_gram290 : Tree 12 := .split 10 0x984084939783984084938073847184a787a37031 1 7 (-99188796756202) box27686_6_gram291 box27686_6_gram292
private theorem box27686_6_gram290_checked : box27686_6_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram286_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram290_run box27686_6_gram290_left_eq box27686_6_gram290_right_eq box27686_6_gram291_checked box27686_6_gram292_checked

def box27686_6_gram286 : Tree 12 := .split 7 0x98a3a94087a1a471a051a341a031 3 7 (-219439702473) box27686_6_gram287 box27686_6_gram290
private theorem box27686_6_gram286_checked : box27686_6_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram285_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram286_run box27686_6_gram286_left_eq box27686_6_gram286_right_eq box27686_6_gram287_checked box27686_6_gram290_checked

private def box27686_6_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram285_right.bind (run row27686Orientation.signs 32 0x43b9b485b375b79497a375a38493a983b7838573a94387a185a175a173a1a47184715471a37153714371981087a375a384a381a371a380a3a173807387a173a1a341a031))).map Grid.toRows)
private def box27686_6_gram293_run0 : Option (Grid 12) := box27686_6_gram293_run0Rows.map Grid.ofRows
private theorem box27686_6_gram293_run0_eq : (box27686_6_gram285_right.bind (run row27686Orientation.signs 32 0x43b9b485b375b79497a375a38493a983b7838573a94387a185a175a173a1a47184715471a37153714371981087a375a384a381a371a380a3a173807387a173a1a341a031)) = box27686_6_gram293_run0 := by decide +kernel

private def box27686_6_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram293_run0.bind (run row27686Orientation.signs 2 0x43b9b485))).map Grid.toRows)
private def box27686_6_gram293_run32 : Option (Grid 12) := box27686_6_gram293_run32Rows.map Grid.ofRows
private theorem box27686_6_gram293_run32_eq : (box27686_6_gram293_run0.bind (run row27686Orientation.signs 2 0x43b9b485)) = box27686_6_gram293_run32 := by decide +kernel

private theorem box27686_6_gram293_run : box27686_6_gram285_right.bind (run row27686Orientation.signs 34 0x43b9b485b375b79497a375a38493a983b7838573a94387a185a175a173a1a47184715471a37153714371981087a375a384a381a371a380a3a173807387a173a1a341a031) = box27686_6_gram293_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x43b9b485b375b79497a375a38493a983b7838573a94387a185a175a173a1a47184715471a37153714371981087a375a384a381a371a380a3a173807387a173a1a341a031 box27686_6_gram293_run0_eq (box27686_6_gram293_run32_eq)

def box27686_6_gram293 : Tree 12 := .close 34 0x43b9b485b375b79497a375a38493a983b7838573a94387a185a175a173a1a47184715471a37153714371981087a375a384a381a371a380a3a173807387a173a1a341a031
private theorem box27686_6_gram293_checked : box27686_6_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram285_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram293_run (by decide +kernel)

def box27686_6_gram285 : Tree 12 := .split 6 0x5041a93140319143a4714371 1 10 (177679852038149) box27686_6_gram286 box27686_6_gram293
private theorem box27686_6_gram285_checked : box27686_6_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram284_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram285_run box27686_6_gram285_left_eq box27686_6_gram285_right_eq box27686_6_gram286_checked box27686_6_gram293_checked

private def box27686_6_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram284_right.bind (run row27686Orientation.signs 26 0x21306320321021736052213032105273a17332a0213075a350a3a2732173a073a0315031403132709230a471a371537143717031))).map Grid.toRows)
private def box27686_6_gram294_run0 : Option (Grid 12) := box27686_6_gram294_run0Rows.map Grid.ofRows
private theorem box27686_6_gram294_run0_eq : (box27686_6_gram284_right.bind (run row27686Orientation.signs 26 0x21306320321021736052213032105273a17332a0213075a350a3a2732173a073a0315031403132709230a471a371537143717031)) = box27686_6_gram294_run0 := by decide +kernel

private theorem box27686_6_gram294_run : box27686_6_gram284_right.bind (run row27686Orientation.signs 26 0x21306320321021736052213032105273a17332a0213075a350a3a2732173a073a0315031403132709230a471a371537143717031) = box27686_6_gram294_run0 :=
  box27686_6_gram294_run0_eq

private def box27686_6_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram294_run0 0 0 1 10 (171822375279200) false).map Grid.toRows)
private def box27686_6_gram294_left : Option (Grid 12) := box27686_6_gram294_leftRows.map Grid.ofRows
private theorem box27686_6_gram294_left_eq : splitChild? row27686Orientation.signs box27686_6_gram294_run0 0 0 1 10 (171822375279200) false = box27686_6_gram294_left := by decide +kernel

private def box27686_6_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram294_run0 0 0 1 10 (171822375279200) true).map Grid.toRows)
private def box27686_6_gram294_right : Option (Grid 12) := box27686_6_gram294_rightRows.map Grid.ofRows
private theorem box27686_6_gram294_right_eq : splitChild? row27686Orientation.signs box27686_6_gram294_run0 0 0 1 10 (171822375279200) true = box27686_6_gram294_right := by decide +kernel

private def box27686_6_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram294_left.bind (run row27686Orientation.signs 32 0x61a5a62132a0a940213061a590a3a2732173a051a62132a0a940213061a590a350a38493a2732173a051a62132a0a9409840213080a350a38471a051a03187a375a350a3a2732173a341a031321084a761a5a67587a375a321738073a653635287a1a471a34121303210))).map Grid.toRows)
private def box27686_6_gram295_run0 : Option (Grid 12) := box27686_6_gram295_run0Rows.map Grid.ofRows
private theorem box27686_6_gram295_run0_eq : (box27686_6_gram294_left.bind (run row27686Orientation.signs 32 0x61a5a62132a0a940213061a590a3a2732173a051a62132a0a940213061a590a350a38493a2732173a051a62132a0a9409840213080a350a38471a051a03187a375a350a3a2732173a341a031321084a761a5a67587a375a321738073a653635287a1a471a34121303210)) = box27686_6_gram295_run0 := by decide +kernel

private def box27686_6_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram295_run0.bind (run row27686Orientation.signs 21 0x61a5a62132a0a940213061a590a3a2732173a051a62132a0a940213061a590a350a38493a2732173a051))).map Grid.toRows)
private def box27686_6_gram295_run32 : Option (Grid 12) := box27686_6_gram295_run32Rows.map Grid.ofRows
private theorem box27686_6_gram295_run32_eq : (box27686_6_gram295_run0.bind (run row27686Orientation.signs 21 0x61a5a62132a0a940213061a590a3a2732173a051a62132a0a940213061a590a350a38493a2732173a051)) = box27686_6_gram295_run32 := by decide +kernel

private theorem box27686_6_gram295_run : box27686_6_gram294_left.bind (run row27686Orientation.signs 53 0x61a5a62132a0a940213061a590a3a2732173a051a62132a0a940213061a590a350a38493a2732173a051a62132a0a9409840213080a350a38471a051a03187a375a350a3a2732173a341a031321084a761a5a67587a375a321738073a653635287a1a471a34121303210) = box27686_6_gram295_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x61a5a62132a0a940213061a590a3a2732173a051a62132a0a940213061a590a350a38493a2732173a051a62132a0a9409840213080a350a38471a051a03187a375a350a3a2732173a341a031321084a761a5a67587a375a321738073a653635287a1a471a34121303210 box27686_6_gram295_run0_eq (box27686_6_gram295_run32_eq)

private def box27686_6_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram295_run32 0 0 3 7 (-219439702473) false).map Grid.toRows)
private def box27686_6_gram295_left : Option (Grid 12) := box27686_6_gram295_leftRows.map Grid.ofRows
private theorem box27686_6_gram295_left_eq : splitChild? row27686Orientation.signs box27686_6_gram295_run32 0 0 3 7 (-219439702473) false = box27686_6_gram295_left := by decide +kernel

private def box27686_6_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram295_run32 0 0 3 7 (-219439702473) true).map Grid.toRows)
private def box27686_6_gram295_right : Option (Grid 12) := box27686_6_gram295_rightRows.map Grid.ofRows
private theorem box27686_6_gram295_right_eq : splitChild? row27686Orientation.signs box27686_6_gram295_run32 0 0 3 7 (-219439702473) true = box27686_6_gram295_right := by decide +kernel

private def box27686_6_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram295_left.bind (run row27686Orientation.signs 32 0x986363a263728691769196817681986197419731a6909160a94086b996b898b661a56052a6515031a6218621984021309610321061a5a67575a390a380a3a2738273527321736052763282a184715371a341a03150314031a621632132a0a9402130321061a587a375a390a38493a27352732173a07380739143a37153714371a6517031))).map Grid.toRows)
private def box27686_6_gram296_run0 : Option (Grid 12) := box27686_6_gram296_run0Rows.map Grid.ofRows
private theorem box27686_6_gram296_run0_eq : (box27686_6_gram295_left.bind (run row27686Orientation.signs 32 0x986363a263728691769196817681986197419731a6909160a94086b996b898b661a56052a6515031a6218621984021309610321061a5a67575a390a380a3a2738273527321736052763282a184715371a341a03150314031a621632132a0a9402130321061a587a375a390a38493a27352732173a07380739143a37153714371a6517031)) = box27686_6_gram296_run0 := by decide +kernel

private def box27686_6_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram296_run0.bind (run row27686Orientation.signs 32 0x986363a263728691769196817681986197419731a6909160a94086b996b898b661a56052a6515031a6218621984021309610321061a5a67575a390a380a3a27382735273))).map Grid.toRows)
private def box27686_6_gram296_run32 : Option (Grid 12) := box27686_6_gram296_run32Rows.map Grid.ofRows
private theorem box27686_6_gram296_run32_eq : (box27686_6_gram296_run0.bind (run row27686Orientation.signs 32 0x986363a263728691769196817681986197419731a6909160a94086b996b898b661a56052a6515031a6218621984021309610321061a5a67575a390a380a3a27382735273)) = box27686_6_gram296_run32 := by decide +kernel

private def box27686_6_gram296_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram296_run32.bind (run row27686Orientation.signs 2 0x986363a2))).map Grid.toRows)
private def box27686_6_gram296_run64 : Option (Grid 12) := box27686_6_gram296_run64Rows.map Grid.ofRows
private theorem box27686_6_gram296_run64_eq : (box27686_6_gram296_run32.bind (run row27686Orientation.signs 2 0x986363a2)) = box27686_6_gram296_run64 := by decide +kernel

private theorem box27686_6_gram296_run : box27686_6_gram295_left.bind (run row27686Orientation.signs 66 0x986363a263728691769196817681986197419731a6909160a94086b996b898b661a56052a6515031a6218621984021309610321061a5a67575a390a380a3a2738273527321736052763282a184715371a341a03150314031a621632132a0a9402130321061a587a375a390a38493a27352732173a07380739143a37153714371a6517031) = box27686_6_gram296_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x986363a263728691769196817681986197419731a6909160a94086b996b898b661a56052a6515031a6218621984021309610321061a5a67575a390a380a3a2738273527321736052763282a184715371a341a03150314031a621632132a0a9402130321061a587a375a390a38493a27352732173a07380739143a37153714371a6517031 box27686_6_gram296_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x986363a263728691769196817681986197419731a6909160a94086b996b898b661a56052a6515031a6218621984021309610321061a5a67575a390a380a3a27382735273 box27686_6_gram296_run32_eq (box27686_6_gram296_run64_eq))

def box27686_6_gram296 : Tree 12 := .close 66 0x986363a263728691769196817681986197419731a6909160a94086b996b898b661a56052a6515031a6218621984021309610321061a5a67575a390a380a3a2738273527321736052763282a184715371a341a03150314031a621632132a0a9402130321061a587a375a390a38493a27352732173a07380739143a37153714371a6517031
private theorem box27686_6_gram296_checked : box27686_6_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram295_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram296_run (by decide +kernel)

private def box27686_6_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram295_right.bind (run row27686Orientation.signs 32 0x961060a996b898b696a561a59574917490a3a95397539562605292a0a690a940954086b996b898b692a390a3a27352735471a651a051a0314031862132a0a94098402130961096b843a761a575a390a380a38493a27382732173507391436052703282a18471a651a051a341a0314031a621862132a0a9409840213043a761a587a375a390a380a38493a273827352732173a0735073703282a18471a651a3414031a62132a0a94098402130321043a761a587a375a390a3a2732173a0738073a6517031a6212130))).map Grid.toRows)
private def box27686_6_gram297_run0 : Option (Grid 12) := box27686_6_gram297_run0Rows.map Grid.ofRows
private theorem box27686_6_gram297_run0_eq : (box27686_6_gram295_right.bind (run row27686Orientation.signs 32 0x961060a996b898b696a561a59574917490a3a95397539562605292a0a690a940954086b996b898b692a390a3a27352735471a651a051a0314031862132a0a94098402130961096b843a761a575a390a380a38493a27382732173507391436052703282a18471a651a051a341a0314031a621862132a0a9409840213043a761a587a375a390a380a38493a273827352732173a0735073703282a18471a651a3414031a62132a0a94098402130321043a761a587a375a390a3a2732173a0738073a6517031a6212130)) = box27686_6_gram297_run0 := by decide +kernel

private def box27686_6_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram297_run0.bind (run row27686Orientation.signs 32 0x961060a996b898b696a561a59574917490a3a95397539562605292a0a690a940954086b996b898b692a390a3a27352735471a651a051a0314031862132a0a94098402130961096b843a761a575a390a380a38493a27382732173507391436052703282a18471a651a051a341a0314031a621862132a0a9409840213043a761a587a375a390a380a3))).map Grid.toRows)
private def box27686_6_gram297_run32 : Option (Grid 12) := box27686_6_gram297_run32Rows.map Grid.ofRows
private theorem box27686_6_gram297_run32_eq : (box27686_6_gram297_run0.bind (run row27686Orientation.signs 32 0x961060a996b898b696a561a59574917490a3a95397539562605292a0a690a940954086b996b898b692a390a3a27352735471a651a051a0314031862132a0a94098402130961096b843a761a575a390a380a38493a27382732173507391436052703282a18471a651a051a341a0314031a621862132a0a9409840213043a761a587a375a390a380a3)) = box27686_6_gram297_run32 := by decide +kernel

private def box27686_6_gram297_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram297_run32.bind (run row27686Orientation.signs 32 0x961060a996b898b696a561a59574917490a3a95397539562605292a0a690a940954086b996b898b692a390a3a27352735471a651a051a0314031862132a0a94098402130961096b8))).map Grid.toRows)
private def box27686_6_gram297_run64 : Option (Grid 12) := box27686_6_gram297_run64Rows.map Grid.ofRows
private theorem box27686_6_gram297_run64_eq : (box27686_6_gram297_run32.bind (run row27686Orientation.signs 32 0x961060a996b898b696a561a59574917490a3a95397539562605292a0a690a940954086b996b898b692a390a3a27352735471a651a051a0314031862132a0a94098402130961096b8)) = box27686_6_gram297_run64 := by decide +kernel

private def box27686_6_gram297_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram297_run64.bind (run row27686Orientation.signs 4 0x961060a996b898b6))).map Grid.toRows)
private def box27686_6_gram297_run96 : Option (Grid 12) := box27686_6_gram297_run96Rows.map Grid.ofRows
private theorem box27686_6_gram297_run96_eq : (box27686_6_gram297_run64.bind (run row27686Orientation.signs 4 0x961060a996b898b6)) = box27686_6_gram297_run96 := by decide +kernel

private theorem box27686_6_gram297_run : box27686_6_gram295_right.bind (run row27686Orientation.signs 100 0x961060a996b898b696a561a59574917490a3a95397539562605292a0a690a940954086b996b898b692a390a3a27352735471a651a051a0314031862132a0a94098402130961096b843a761a575a390a380a38493a27382732173507391436052703282a18471a651a051a341a0314031a621862132a0a9409840213043a761a587a375a390a380a38493a273827352732173a0735073703282a18471a651a3414031a62132a0a94098402130321043a761a587a375a390a3a2732173a0738073a6517031a6212130) = box27686_6_gram297_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0x961060a996b898b696a561a59574917490a3a95397539562605292a0a690a940954086b996b898b692a390a3a27352735471a651a051a0314031862132a0a94098402130961096b843a761a575a390a380a38493a27382732173507391436052703282a18471a651a051a341a0314031a621862132a0a9409840213043a761a587a375a390a380a38493a273827352732173a0735073703282a18471a651a3414031a62132a0a94098402130321043a761a587a375a390a3a2732173a0738073a6517031a6212130 box27686_6_gram297_run0_eq (run_from_eq row27686Orientation.signs 32 36 0x961060a996b898b696a561a59574917490a3a95397539562605292a0a690a940954086b996b898b692a390a3a27352735471a651a051a0314031862132a0a94098402130961096b843a761a575a390a380a38493a27382732173507391436052703282a18471a651a051a341a0314031a621862132a0a9409840213043a761a587a375a390a380a3 box27686_6_gram297_run32_eq (run_from_eq row27686Orientation.signs 32 4 0x961060a996b898b696a561a59574917490a3a95397539562605292a0a690a940954086b996b898b692a390a3a27352735471a651a051a0314031862132a0a94098402130961096b8 box27686_6_gram297_run64_eq (box27686_6_gram297_run96_eq)))

def box27686_6_gram297 : Tree 12 := .close 100 0x961060a996b898b696a561a59574917490a3a95397539562605292a0a690a940954086b996b898b692a390a3a27352735471a651a051a0314031862132a0a94098402130961096b843a761a575a390a380a38493a27382732173507391436052703282a18471a651a051a341a0314031a621862132a0a9409840213043a761a587a375a390a380a38493a273827352732173a0735073703282a18471a651a3414031a62132a0a94098402130321043a761a587a375a390a3a2732173a0738073a6517031a6212130
private theorem box27686_6_gram297_checked : box27686_6_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram295_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram297_run (by decide +kernel)

def box27686_6_gram295 : Tree 12 := .split 53 0x61a5a62132a0a940213061a590a3a2732173a051a62132a0a940213061a590a350a38493a2732173a051a62132a0a9409840213080a350a38471a051a03187a375a350a3a2732173a341a031321084a761a5a67587a375a321738073a653635287a1a471a34121303210 3 7 (-219439702473) box27686_6_gram296 box27686_6_gram297
private theorem box27686_6_gram295_checked : box27686_6_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram294_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram295_run box27686_6_gram295_left_eq box27686_6_gram295_right_eq box27686_6_gram296_checked box27686_6_gram297_checked

private def box27686_6_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram294_right.bind (run row27686Orientation.signs 30 0x926596a392a352a3a693a273a94395436352a4715471a37163715371437196a0a9403210a67575a352a371a3a2735273a173217373a1a341a431a031))).map Grid.toRows)
private def box27686_6_gram298_run0 : Option (Grid 12) := box27686_6_gram298_run0Rows.map Grid.ofRows
private theorem box27686_6_gram298_run0_eq : (box27686_6_gram294_right.bind (run row27686Orientation.signs 30 0x926596a392a352a3a693a273a94395436352a4715471a37163715371437196a0a9403210a67575a352a371a3a2735273a173217373a1a341a431a031)) = box27686_6_gram298_run0 := by decide +kernel

private theorem box27686_6_gram298_run : box27686_6_gram294_right.bind (run row27686Orientation.signs 30 0x926596a392a352a3a693a273a94395436352a4715471a37163715371437196a0a9403210a67575a352a371a3a2735273a173217373a1a341a431a031) = box27686_6_gram298_run0 :=
  box27686_6_gram298_run0_eq

def box27686_6_gram298 : Tree 12 := .close 30 0x926596a392a352a3a693a273a94395436352a4715471a37163715371437196a0a9403210a67575a352a371a3a2735273a173217373a1a341a431a031
private theorem box27686_6_gram298_checked : box27686_6_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram294_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram298_run (by decide +kernel)

def box27686_6_gram294 : Tree 12 := .split 26 0x21306320321021736052213032105273a17332a0213075a350a3a2732173a073a0315031403132709230a471a371537143717031 1 10 (171822375279200) box27686_6_gram295 box27686_6_gram298
private theorem box27686_6_gram294_checked : box27686_6_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram284_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram294_run box27686_6_gram294_left_eq box27686_6_gram294_right_eq box27686_6_gram295_checked box27686_6_gram298_checked

def box27686_6_gram284 : Tree 12 := .split 4 0x95415471a93175a3 1 7 (-87423006527693) box27686_6_gram285 box27686_6_gram294
private theorem box27686_6_gram284_checked : box27686_6_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram276_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram284_run box27686_6_gram284_left_eq box27686_6_gram284_right_eq box27686_6_gram285_checked box27686_6_gram294_checked

def box27686_6_gram276 : Tree 12 := .split 4 0x4375547175a3a351 3 7 (-12295930791605) box27686_6_gram277 box27686_6_gram284
theorem box27686_6_gram276_checked : box27686_6_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram218_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram276_run box27686_6_gram276_left_eq box27686_6_gram276_right_eq box27686_6_gram277_checked box27686_6_gram284_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
