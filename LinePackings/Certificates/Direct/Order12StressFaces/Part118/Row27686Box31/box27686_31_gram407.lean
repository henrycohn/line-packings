module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram407_run : box27686_31_gram406_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram406_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram406_left

private def box27686_31_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram406_left 0 0 1 10 (97653386698533) false).map Grid.toRows)
private def box27686_31_gram407_left : Option (Grid 12) := box27686_31_gram407_leftRows.map Grid.ofRows
private theorem box27686_31_gram407_left_eq : splitChild? row27686Orientation.signs box27686_31_gram406_left 0 0 1 10 (97653386698533) false = box27686_31_gram407_left := by decide +kernel

private def box27686_31_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram406_left 0 0 1 10 (97653386698533) true).map Grid.toRows)
private def box27686_31_gram407_right : Option (Grid 12) := box27686_31_gram407_rightRows.map Grid.ofRows
private theorem box27686_31_gram407_right_eq : splitChild? row27686Orientation.signs box27686_31_gram406_left 0 0 1 10 (97653386698533) true = box27686_31_gram407_right := by decide +kernel

private def box27686_31_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram407_left.bind (run row27686Orientation.signs 6 0x91434371437575a154a1a471))).map Grid.toRows)
private def box27686_31_gram408_run0 : Option (Grid 12) := box27686_31_gram408_run0Rows.map Grid.ofRows
private theorem box27686_31_gram408_run0_eq : (box27686_31_gram407_left.bind (run row27686Orientation.signs 6 0x91434371437575a154a1a471)) = box27686_31_gram408_run0 := by decide +kernel

private theorem box27686_31_gram408_run : box27686_31_gram407_left.bind (run row27686Orientation.signs 6 0x91434371437575a154a1a471) = box27686_31_gram408_run0 :=
  box27686_31_gram408_run0_eq

private def box27686_31_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram408_run0 0 0 3 7 (-12912544200996) false).map Grid.toRows)
private def box27686_31_gram408_left : Option (Grid 12) := box27686_31_gram408_leftRows.map Grid.ofRows
private theorem box27686_31_gram408_left_eq : splitChild? row27686Orientation.signs box27686_31_gram408_run0 0 0 3 7 (-12912544200996) false = box27686_31_gram408_left := by decide +kernel

private def box27686_31_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram408_run0 0 0 3 7 (-12912544200996) true).map Grid.toRows)
private def box27686_31_gram408_right : Option (Grid 12) := box27686_31_gram408_rightRows.map Grid.ofRows
private theorem box27686_31_gram408_right_eq : splitChild? row27686Orientation.signs box27686_31_gram408_run0 0 0 3 7 (-12912544200996) true = box27686_31_gram408_right := by decide +kernel

private def box27686_31_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram408_left.bind (run row27686Orientation.signs 23 0x71a88793817387a1874197319810917484939783817387a18471981084738173807387a187a39143a37143717031))).map Grid.toRows)
private def box27686_31_gram409_run0 : Option (Grid 12) := box27686_31_gram409_run0Rows.map Grid.ofRows
private theorem box27686_31_gram409_run0_eq : (box27686_31_gram408_left.bind (run row27686Orientation.signs 23 0x71a88793817387a1874197319810917484939783817387a18471981084738173807387a187a39143a37143717031)) = box27686_31_gram409_run0 := by decide +kernel

private theorem box27686_31_gram409_run : box27686_31_gram408_left.bind (run row27686Orientation.signs 23 0x71a88793817387a1874197319810917484939783817387a18471981084738173807387a187a39143a37143717031) = box27686_31_gram409_run0 :=
  box27686_31_gram409_run0_eq

def box27686_31_gram409 : Tree 12 := .close 23 0x71a88793817387a1874197319810917484939783817387a18471981084738173807387a187a39143a37143717031
private theorem box27686_31_gram409_checked : box27686_31_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram408_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram409_run (by decide +kernel)

private def box27686_31_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram408_right.bind (run row27686Orientation.signs 15 0x987387a19731819091749783807387a198108173807387a187a3a3717031))).map Grid.toRows)
private def box27686_31_gram410_run0 : Option (Grid 12) := box27686_31_gram410_run0Rows.map Grid.ofRows
private theorem box27686_31_gram410_run0_eq : (box27686_31_gram408_right.bind (run row27686Orientation.signs 15 0x987387a19731819091749783807387a198108173807387a187a3a3717031)) = box27686_31_gram410_run0 := by decide +kernel

private theorem box27686_31_gram410_run : box27686_31_gram408_right.bind (run row27686Orientation.signs 15 0x987387a19731819091749783807387a198108173807387a187a3a3717031) = box27686_31_gram410_run0 :=
  box27686_31_gram410_run0_eq

def box27686_31_gram410 : Tree 12 := .close 15 0x987387a19731819091749783807387a198108173807387a187a3a3717031
private theorem box27686_31_gram410_checked : box27686_31_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram408_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram410_run (by decide +kernel)

def box27686_31_gram408 : Tree 12 := .split 6 0x91434371437575a154a1a471 3 7 (-12912544200996) box27686_31_gram409 box27686_31_gram410
private theorem box27686_31_gram408_checked : box27686_31_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram407_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram408_run box27686_31_gram408_left_eq box27686_31_gram408_right_eq box27686_31_gram409_checked box27686_31_gram410_checked

private def box27686_31_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram407_right.bind (run row27686Orientation.signs 7 0x403191434371437575a154a1a471))).map Grid.toRows)
private def box27686_31_gram411_run0 : Option (Grid 12) := box27686_31_gram411_run0Rows.map Grid.ofRows
private theorem box27686_31_gram411_run0_eq : (box27686_31_gram407_right.bind (run row27686Orientation.signs 7 0x403191434371437575a154a1a471)) = box27686_31_gram411_run0 := by decide +kernel

private theorem box27686_31_gram411_run : box27686_31_gram407_right.bind (run row27686Orientation.signs 7 0x403191434371437575a154a1a471) = box27686_31_gram411_run0 :=
  box27686_31_gram411_run0_eq

private def box27686_31_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram411_run0 0 0 3 7 (-12912544200996) false).map Grid.toRows)
private def box27686_31_gram411_left : Option (Grid 12) := box27686_31_gram411_leftRows.map Grid.ofRows
private theorem box27686_31_gram411_left_eq : splitChild? row27686Orientation.signs box27686_31_gram411_run0 0 0 3 7 (-12912544200996) false = box27686_31_gram411_left := by decide +kernel

private def box27686_31_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram411_run0 0 0 3 7 (-12912544200996) true).map Grid.toRows)
private def box27686_31_gram411_right : Option (Grid 12) := box27686_31_gram411_rightRows.map Grid.ofRows
private theorem box27686_31_gram411_right_eq : splitChild? row27686Orientation.signs box27686_31_gram411_run0 0 0 3 7 (-12912544200996) true = box27686_31_gram411_right := by decide +kernel

private def box27686_31_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram411_left.bind (run row27686Orientation.signs 4 0x9140403191434371))).map Grid.toRows)
private def box27686_31_gram412_run0 : Option (Grid 12) := box27686_31_gram412_run0Rows.map Grid.ofRows
private theorem box27686_31_gram412_run0_eq : (box27686_31_gram411_left.bind (run row27686Orientation.signs 4 0x9140403191434371)) = box27686_31_gram412_run0 := by decide +kernel

private theorem box27686_31_gram412_run : box27686_31_gram411_left.bind (run row27686Orientation.signs 4 0x9140403191434371) = box27686_31_gram412_run0 :=
  box27686_31_gram412_run0_eq

private def box27686_31_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram412_run0 0 0 1 7 (-108857933793625) false).map Grid.toRows)
private def box27686_31_gram412_left : Option (Grid 12) := box27686_31_gram412_leftRows.map Grid.ofRows
private theorem box27686_31_gram412_left_eq : splitChild? row27686Orientation.signs box27686_31_gram412_run0 0 0 1 7 (-108857933793625) false = box27686_31_gram412_left := by decide +kernel

private def box27686_31_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram412_run0 0 0 1 7 (-108857933793625) true).map Grid.toRows)
private def box27686_31_gram412_right : Option (Grid 12) := box27686_31_gram412_rightRows.map Grid.ofRows
private theorem box27686_31_gram412_right_eq : splitChild? row27686Orientation.signs box27686_31_gram412_run0 0 0 1 7 (-108857933793625) true = box27686_31_gram412_right := by decide +kernel

private def box27686_31_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram412_left.bind (run row27686Orientation.signs 15 0x73a88793a371974073a88793987398714031974087a3a371437197417031))).map Grid.toRows)
private def box27686_31_gram413_run0 : Option (Grid 12) := box27686_31_gram413_run0Rows.map Grid.ofRows
private theorem box27686_31_gram413_run0_eq : (box27686_31_gram412_left.bind (run row27686Orientation.signs 15 0x73a88793a371974073a88793987398714031974087a3a371437197417031)) = box27686_31_gram413_run0 := by decide +kernel

private theorem box27686_31_gram413_run : box27686_31_gram412_left.bind (run row27686Orientation.signs 15 0x73a88793a371974073a88793987398714031974087a3a371437197417031) = box27686_31_gram413_run0 :=
  box27686_31_gram413_run0_eq

def box27686_31_gram413 : Tree 12 := .close 15 0x73a88793a371974073a88793987398714031974087a3a371437197417031
private theorem box27686_31_gram413_checked : box27686_31_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram412_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram413_run (by decide +kernel)

private def box27686_31_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram412_right.bind (run row27686Orientation.signs 21 0xa94087938493a983987398409740849398718471843140313270974087a380a3a073a371437197417031))).map Grid.toRows)
private def box27686_31_gram414_run0 : Option (Grid 12) := box27686_31_gram414_run0Rows.map Grid.ofRows
private theorem box27686_31_gram414_run0_eq : (box27686_31_gram412_right.bind (run row27686Orientation.signs 21 0xa94087938493a983987398409740849398718471843140313270974087a380a3a073a371437197417031)) = box27686_31_gram414_run0 := by decide +kernel

private theorem box27686_31_gram414_run : box27686_31_gram412_right.bind (run row27686Orientation.signs 21 0xa94087938493a983987398409740849398718471843140313270974087a380a3a073a371437197417031) = box27686_31_gram414_run0 :=
  box27686_31_gram414_run0_eq

private def box27686_31_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram414_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram414_left : Option (Grid 12) := box27686_31_gram414_leftRows.map Grid.ofRows
private theorem box27686_31_gram414_left_eq : splitChild? row27686Orientation.signs box27686_31_gram414_run0 0 0 1 10 (108857933793623) false = box27686_31_gram414_left := by decide +kernel

private def box27686_31_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram414_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram414_right : Option (Grid 12) := box27686_31_gram414_rightRows.map Grid.ofRows
private theorem box27686_31_gram414_right_eq : splitChild? row27686Orientation.signs box27686_31_gram414_run0 0 0 1 10 (108857933793623) true = box27686_31_gram414_right := by decide +kernel

private def box27686_31_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram414_left.bind (run row27686Orientation.signs 14 0x80a4a084807387a184a18091a04191a4a094a983817387a1a471a371))).map Grid.toRows)
private def box27686_31_gram415_run0 : Option (Grid 12) := box27686_31_gram415_run0Rows.map Grid.ofRows
private theorem box27686_31_gram415_run0_eq : (box27686_31_gram414_left.bind (run row27686Orientation.signs 14 0x80a4a084807387a184a18091a04191a4a094a983817387a1a471a371)) = box27686_31_gram415_run0 := by decide +kernel

private theorem box27686_31_gram415_run : box27686_31_gram414_left.bind (run row27686Orientation.signs 14 0x80a4a084807387a184a18091a04191a4a094a983817387a1a471a371) = box27686_31_gram415_run0 :=
  box27686_31_gram415_run0_eq

def box27686_31_gram415 : Tree 12 := .close 14 0x80a4a084807387a184a18091a04191a4a094a983817387a1a471a371
private theorem box27686_31_gram415_checked : box27686_31_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram414_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram415_run (by decide +kernel)

private def box27686_31_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram414_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b732b781b398b198b785b265b79497839873b573857387a1b78185718741b398b198b794917497839873817387a18741b193817387a184a18741b39898735273817384715371974087a390a375a1a471a371))).map Grid.toRows)
private def box27686_31_gram416_run0 : Option (Grid 12) := box27686_31_gram416_run0Rows.map Grid.ofRows
private theorem box27686_31_gram416_run0_eq : (box27686_31_gram414_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b732b781b398b198b785b265b79497839873b573857387a1b78185718741b398b198b794917497839873817387a18741b193817387a184a18741b39898735273817384715371974087a390a375a1a471a371)) = box27686_31_gram416_run0 := by decide +kernel

private def box27686_31_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram416_run0.bind (run row27686Orientation.signs 13 0x52b6b573b273b753b732b781b398b198b785b265b79497839873))).map Grid.toRows)
private def box27686_31_gram416_run32 : Option (Grid 12) := box27686_31_gram416_run32Rows.map Grid.ofRows
private theorem box27686_31_gram416_run32_eq : (box27686_31_gram416_run0.bind (run row27686Orientation.signs 13 0x52b6b573b273b753b732b781b398b198b785b265b79497839873)) = box27686_31_gram416_run32 := by decide +kernel

private theorem box27686_31_gram416_run : box27686_31_gram414_right.bind (run row27686Orientation.signs 45 0x52b6b573b273b753b732b781b398b198b785b265b79497839873b573857387a1b78185718741b398b198b794917497839873817387a18741b193817387a184a18741b39898735273817384715371974087a390a375a1a471a371) = box27686_31_gram416_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b573b273b753b732b781b398b198b785b265b79497839873b573857387a1b78185718741b398b198b794917497839873817387a18741b193817387a184a18741b39898735273817384715371974087a390a375a1a471a371 box27686_31_gram416_run0_eq (box27686_31_gram416_run32_eq)

def box27686_31_gram416 : Tree 12 := .close 45 0x52b6b573b273b753b732b781b398b198b785b265b79497839873b573857387a1b78185718741b398b198b794917497839873817387a18741b193817387a184a18741b39898735273817384715371974087a390a375a1a471a371
private theorem box27686_31_gram416_checked : box27686_31_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram414_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram416_run (by decide +kernel)

def box27686_31_gram414 : Tree 12 := .split 21 0xa94087938493a983987398409740849398718471843140313270974087a380a3a073a371437197417031 1 10 (108857933793623) box27686_31_gram415 box27686_31_gram416
private theorem box27686_31_gram414_checked : box27686_31_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram412_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram414_run box27686_31_gram414_left_eq box27686_31_gram414_right_eq box27686_31_gram415_checked box27686_31_gram416_checked

def box27686_31_gram412 : Tree 12 := .split 4 0x9140403191434371 1 7 (-108857933793625) box27686_31_gram413 box27686_31_gram414
private theorem box27686_31_gram412_checked : box27686_31_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram411_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram412_run box27686_31_gram412_left_eq box27686_31_gram412_right_eq box27686_31_gram413_checked box27686_31_gram414_checked

private theorem box27686_31_gram417_run : box27686_31_gram411_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram411_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram411_right

private def box27686_31_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram411_right 0 0 1 7 (-108857933793625) false).map Grid.toRows)
private def box27686_31_gram417_left : Option (Grid 12) := box27686_31_gram417_leftRows.map Grid.ofRows
private theorem box27686_31_gram417_left_eq : splitChild? row27686Orientation.signs box27686_31_gram411_right 0 0 1 7 (-108857933793625) false = box27686_31_gram417_left := by decide +kernel

private def box27686_31_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram411_right 0 0 1 7 (-108857933793625) true).map Grid.toRows)
private def box27686_31_gram417_right : Option (Grid 12) := box27686_31_gram417_rightRows.map Grid.ofRows
private theorem box27686_31_gram417_right_eq : splitChild? row27686Orientation.signs box27686_31_gram411_right 0 0 1 7 (-108857933793625) true = box27686_31_gram417_right := by decide +kernel

private def box27686_31_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram417_left.bind (run row27686Orientation.signs 29 0x40a880a7a0948493a9839873a0738073a37173a8a387879387a197408173907387939783987398714031974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_31_gram418_run0 : Option (Grid 12) := box27686_31_gram418_run0Rows.map Grid.ofRows
private theorem box27686_31_gram418_run0_eq : (box27686_31_gram417_left.bind (run row27686Orientation.signs 29 0x40a880a7a0948493a9839873a0738073a37173a8a387879387a197408173907387939783987398714031974087a39143a471a371437197417031)) = box27686_31_gram418_run0 := by decide +kernel

private theorem box27686_31_gram418_run : box27686_31_gram417_left.bind (run row27686Orientation.signs 29 0x40a880a7a0948493a9839873a0738073a37173a8a387879387a197408173907387939783987398714031974087a39143a471a371437197417031) = box27686_31_gram418_run0 :=
  box27686_31_gram418_run0_eq

def box27686_31_gram418 : Tree 12 := .close 29 0x40a880a7a0948493a9839873a0738073a37173a8a387879387a197408173907387939783987398714031974087a39143a471a371437197417031
private theorem box27686_31_gram418_checked : box27686_31_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram417_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram418_run (by decide +kernel)

private def box27686_31_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram417_right.bind (run row27686Orientation.signs 20 0x8173874181738741849398408493847184738073983197314031327087a3a0739143a37143717031))).map Grid.toRows)
private def box27686_31_gram419_run0 : Option (Grid 12) := box27686_31_gram419_run0Rows.map Grid.ofRows
private theorem box27686_31_gram419_run0_eq : (box27686_31_gram417_right.bind (run row27686Orientation.signs 20 0x8173874181738741849398408493847184738073983197314031327087a3a0739143a37143717031)) = box27686_31_gram419_run0 := by decide +kernel

private theorem box27686_31_gram419_run : box27686_31_gram417_right.bind (run row27686Orientation.signs 20 0x8173874181738741849398408493847184738073983197314031327087a3a0739143a37143717031) = box27686_31_gram419_run0 :=
  box27686_31_gram419_run0_eq

private def box27686_31_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram419_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram419_left : Option (Grid 12) := box27686_31_gram419_leftRows.map Grid.ofRows
private theorem box27686_31_gram419_left_eq : splitChild? row27686Orientation.signs box27686_31_gram419_run0 0 0 1 10 (108857933793623) false = box27686_31_gram419_left := by decide +kernel

private def box27686_31_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram419_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram419_right : Option (Grid 12) := box27686_31_gram419_rightRows.map Grid.ofRows
private theorem box27686_31_gram419_right_eq : splitChild? row27686Orientation.signs box27686_31_gram419_run0 0 0 1 10 (108857933793623) true = box27686_31_gram419_right := by decide +kernel

private def box27686_31_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram419_left.bind (run row27686Orientation.signs 12 0x91749783917397a187a19174a9839783817387a1a3718741))).map Grid.toRows)
private def box27686_31_gram420_run0 : Option (Grid 12) := box27686_31_gram420_run0Rows.map Grid.ofRows
private theorem box27686_31_gram420_run0_eq : (box27686_31_gram419_left.bind (run row27686Orientation.signs 12 0x91749783917397a187a19174a9839783817387a1a3718741)) = box27686_31_gram420_run0 := by decide +kernel

private theorem box27686_31_gram420_run : box27686_31_gram419_left.bind (run row27686Orientation.signs 12 0x91749783917397a187a19174a9839783817387a1a3718741) = box27686_31_gram420_run0 :=
  box27686_31_gram420_run0_eq

def box27686_31_gram420 : Tree 12 := .close 12 0x91749783917397a187a19174a9839783817387a1a3718741
private theorem box27686_31_gram420_checked : box27686_31_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram419_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram420_run (by decide +kernel)

private def box27686_31_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram419_right.bind (run row27686Orientation.signs 32 0x805185b995b89873b573b73287a1b781957185718741973195b8b398b198b265b794917497839873b573817387a1b78187419731b398b198917498a3b1939783817387a184a18741a341a490a940b398b794a09490a3a983978398735273817384a153718741a341a041a940974087a3a983817387a175a1a4718471a3718741a041))).map Grid.toRows)
private def box27686_31_gram421_run0 : Option (Grid 12) := box27686_31_gram421_run0Rows.map Grid.ofRows
private theorem box27686_31_gram421_run0_eq : (box27686_31_gram419_right.bind (run row27686Orientation.signs 32 0x805185b995b89873b573b73287a1b781957185718741973195b8b398b198b265b794917497839873b573817387a1b78187419731b398b198917498a3b1939783817387a184a18741a341a490a940b398b794a09490a3a983978398735273817384a153718741a341a041a940974087a3a983817387a175a1a4718471a3718741a041)) = box27686_31_gram421_run0 := by decide +kernel

private def box27686_31_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram421_run0.bind (run row27686Orientation.signs 32 0x805185b995b89873b573b73287a1b781957185718741973195b8b398b198b265b794917497839873b573817387a1b78187419731b398b198917498a3b19397838173))).map Grid.toRows)
private def box27686_31_gram421_run32 : Option (Grid 12) := box27686_31_gram421_run32Rows.map Grid.ofRows
private theorem box27686_31_gram421_run32_eq : (box27686_31_gram421_run0.bind (run row27686Orientation.signs 32 0x805185b995b89873b573b73287a1b781957185718741973195b8b398b198b265b794917497839873b573817387a1b78187419731b398b198917498a3b19397838173)) = box27686_31_gram421_run32 := by decide +kernel

private def box27686_31_gram421_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram421_run32.bind (run row27686Orientation.signs 1 0x8051))).map Grid.toRows)
private def box27686_31_gram421_run64 : Option (Grid 12) := box27686_31_gram421_run64Rows.map Grid.ofRows
private theorem box27686_31_gram421_run64_eq : (box27686_31_gram421_run32.bind (run row27686Orientation.signs 1 0x8051)) = box27686_31_gram421_run64 := by decide +kernel

private theorem box27686_31_gram421_run : box27686_31_gram419_right.bind (run row27686Orientation.signs 65 0x805185b995b89873b573b73287a1b781957185718741973195b8b398b198b265b794917497839873b573817387a1b78187419731b398b198917498a3b1939783817387a184a18741a341a490a940b398b794a09490a3a983978398735273817384a153718741a341a041a940974087a3a983817387a175a1a4718471a3718741a041) = box27686_31_gram421_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x805185b995b89873b573b73287a1b781957185718741973195b8b398b198b265b794917497839873b573817387a1b78187419731b398b198917498a3b1939783817387a184a18741a341a490a940b398b794a09490a3a983978398735273817384a153718741a341a041a940974087a3a983817387a175a1a4718471a3718741a041 box27686_31_gram421_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x805185b995b89873b573b73287a1b781957185718741973195b8b398b198b265b794917497839873b573817387a1b78187419731b398b198917498a3b19397838173 box27686_31_gram421_run32_eq (box27686_31_gram421_run64_eq))

def box27686_31_gram421 : Tree 12 := .close 65 0x805185b995b89873b573b73287a1b781957185718741973195b8b398b198b265b794917497839873b573817387a1b78187419731b398b198917498a3b1939783817387a184a18741a341a490a940b398b794a09490a3a983978398735273817384a153718741a341a041a940974087a3a983817387a175a1a4718471a3718741a041
private theorem box27686_31_gram421_checked : box27686_31_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram419_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram421_run (by decide +kernel)

def box27686_31_gram419 : Tree 12 := .split 20 0x8173874181738741849398408493847184738073983197314031327087a3a0739143a37143717031 1 10 (108857933793623) box27686_31_gram420 box27686_31_gram421
private theorem box27686_31_gram419_checked : box27686_31_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram417_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram419_run box27686_31_gram419_left_eq box27686_31_gram419_right_eq box27686_31_gram420_checked box27686_31_gram421_checked

def box27686_31_gram417 : Tree 12 := .split 0 0x0 1 7 (-108857933793625) box27686_31_gram418 box27686_31_gram419
private theorem box27686_31_gram417_checked : box27686_31_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram411_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram417_run box27686_31_gram417_left_eq box27686_31_gram417_right_eq box27686_31_gram418_checked box27686_31_gram419_checked

def box27686_31_gram411 : Tree 12 := .split 7 0x403191434371437575a154a1a471 3 7 (-12912544200996) box27686_31_gram412 box27686_31_gram417
private theorem box27686_31_gram411_checked : box27686_31_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram407_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram411_run box27686_31_gram411_left_eq box27686_31_gram411_right_eq box27686_31_gram412_checked box27686_31_gram417_checked

def box27686_31_gram407 : Tree 12 := .split 0 0x0 1 10 (97653386698533) box27686_31_gram408 box27686_31_gram411
theorem box27686_31_gram407_checked : box27686_31_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram406_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram407_run box27686_31_gram407_left_eq box27686_31_gram407_right_eq box27686_31_gram408_checked box27686_31_gram411_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
