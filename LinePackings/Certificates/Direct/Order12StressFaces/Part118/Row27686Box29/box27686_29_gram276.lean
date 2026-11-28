module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram168_right.bind (run row27686Orientation.signs 31 0x75a381a370a3a183a381a03181a3a183a38181a3a183a38181a3a183a38181a3a183a38181a3a38181a3a1835073a38175a381a370a3a381a03181a3a351))).map Grid.toRows)
private def box27686_29_gram276_run0 : Option (Grid 12) := box27686_29_gram276_run0Rows.map Grid.ofRows
private theorem box27686_29_gram276_run0_eq : (box27686_29_gram168_right.bind (run row27686Orientation.signs 31 0x75a381a370a3a183a381a03181a3a183a38181a3a183a38181a3a183a38181a3a183a38181a3a38181a3a1835073a38175a381a370a3a381a03181a3a351)) = box27686_29_gram276_run0 := by decide +kernel

private theorem box27686_29_gram276_run : box27686_29_gram168_right.bind (run row27686Orientation.signs 31 0x75a381a370a3a183a381a03181a3a183a38181a3a183a38181a3a183a38181a3a183a38181a3a38181a3a1835073a38175a381a370a3a381a03181a3a351) = box27686_29_gram276_run0 :=
  box27686_29_gram276_run0_eq

private def box27686_29_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram276_run0 0 0 1 7 (-157039149943754) false).map Grid.toRows)
private def box27686_29_gram276_left : Option (Grid 12) := box27686_29_gram276_leftRows.map Grid.ofRows
private theorem box27686_29_gram276_left_eq : splitChild? row27686Orientation.signs box27686_29_gram276_run0 0 0 1 7 (-157039149943754) false = box27686_29_gram276_left := by decide +kernel

private def box27686_29_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram276_run0 0 0 1 7 (-157039149943754) true).map Grid.toRows)
private def box27686_29_gram276_right : Option (Grid 12) := box27686_29_gram276_rightRows.map Grid.ofRows
private theorem box27686_29_gram276_right_eq : splitChild? row27686Orientation.signs box27686_29_gram276_run0 0 0 1 7 (-157039149943754) true = box27686_29_gram276_right := by decide +kernel

private def box27686_29_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram276_left.bind (run row27686Orientation.signs 13 0x75a3a351753153a771a5a17575a37153a3815371735175317130))).map Grid.toRows)
private def box27686_29_gram277_run0 : Option (Grid 12) := box27686_29_gram277_run0Rows.map Grid.ofRows
private theorem box27686_29_gram277_run0_eq : (box27686_29_gram276_left.bind (run row27686Orientation.signs 13 0x75a3a351753153a771a5a17575a37153a3815371735175317130)) = box27686_29_gram277_run0 := by decide +kernel

private theorem box27686_29_gram277_run : box27686_29_gram276_left.bind (run row27686Orientation.signs 13 0x75a3a351753153a771a5a17575a37153a3815371735175317130) = box27686_29_gram277_run0 :=
  box27686_29_gram277_run0_eq

def box27686_29_gram277 : Tree 12 := .close 13 0x75a3a351753153a771a5a17575a37153a3815371735175317130
private theorem box27686_29_gram277_checked : box27686_29_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram276_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram277_run (by decide +kernel)

private def box27686_29_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram276_right.bind (run row27686Orientation.signs 6 0x9541983080a384a1a4715471))).map Grid.toRows)
private def box27686_29_gram278_run0 : Option (Grid 12) := box27686_29_gram278_run0Rows.map Grid.ofRows
private theorem box27686_29_gram278_run0_eq : (box27686_29_gram276_right.bind (run row27686Orientation.signs 6 0x9541983080a384a1a4715471)) = box27686_29_gram278_run0 := by decide +kernel

private theorem box27686_29_gram278_run : box27686_29_gram276_right.bind (run row27686Orientation.signs 6 0x9541983080a384a1a4715471) = box27686_29_gram278_run0 :=
  box27686_29_gram278_run0_eq

private def box27686_29_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram278_run0 0 0 3 7 (-2111913671677) false).map Grid.toRows)
private def box27686_29_gram278_left : Option (Grid 12) := box27686_29_gram278_leftRows.map Grid.ofRows
private theorem box27686_29_gram278_left_eq : splitChild? row27686Orientation.signs box27686_29_gram278_run0 0 0 3 7 (-2111913671677) false = box27686_29_gram278_left := by decide +kernel

private def box27686_29_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram278_run0 0 0 3 7 (-2111913671677) true).map Grid.toRows)
private def box27686_29_gram278_right : Option (Grid 12) := box27686_29_gram278_rightRows.map Grid.ofRows
private theorem box27686_29_gram278_right_eq : splitChild? row27686Orientation.signs box27686_29_gram278_run0 0 0 3 7 (-2111913671677) true = box27686_29_gram278_right := by decide +kernel

private def box27686_29_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram278_left.bind (run row27686Orientation.signs 14 0x9840849380a184714371a0519741403184754375917487a371a385a1))).map Grid.toRows)
private def box27686_29_gram279_run0 : Option (Grid 12) := box27686_29_gram279_run0Rows.map Grid.ofRows
private theorem box27686_29_gram279_run0_eq : (box27686_29_gram278_left.bind (run row27686Orientation.signs 14 0x9840849380a184714371a0519741403184754375917487a371a385a1)) = box27686_29_gram279_run0 := by decide +kernel

private theorem box27686_29_gram279_run : box27686_29_gram278_left.bind (run row27686Orientation.signs 14 0x9840849380a184714371a0519741403184754375917487a371a385a1) = box27686_29_gram279_run0 :=
  box27686_29_gram279_run0_eq

private def box27686_29_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram279_run0 0 0 1 10 (181516773664891) false).map Grid.toRows)
private def box27686_29_gram279_left : Option (Grid 12) := box27686_29_gram279_leftRows.map Grid.ofRows
private theorem box27686_29_gram279_left_eq : splitChild? row27686Orientation.signs box27686_29_gram279_run0 0 0 1 10 (181516773664891) false = box27686_29_gram279_left := by decide +kernel

private def box27686_29_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram279_run0 0 0 1 10 (181516773664891) true).map Grid.toRows)
private def box27686_29_gram279_right : Option (Grid 12) := box27686_29_gram279_rightRows.map Grid.ofRows
private theorem box27686_29_gram279_right_eq : splitChild? row27686Orientation.signs box27686_29_gram279_run0 0 0 1 10 (181516773664891) true = box27686_29_gram279_right := by decide +kernel

private def box27686_29_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram279_left.bind (run row27686Orientation.signs 32 0xb19797b5b1a571949174b7a397a391a3ba73b5739573b753ba81a3819741b3a9a9b895b8b7a8ba98b198719475a391a381a3a9319810917497a3a9b8b3a8ba81a381b198917497a391a381a3b193a973987397408510a9b8b3a8b398917497a387a391a390a380a370a3a9739873ba81a0319740a9b870a3b19398739173ba81a381a03140319740b3a8b398437587a375a391a381a390a370a3b193a983a9739873917387a185a153a1a3815471a03140319740b3a8b398437587a375a391a381a390a370a3a983a973987353a1a3815471a03140319740437587a375a381a370a3a983987387a153a150a1a3815471a0314031974087a375a381a370a380a1a381a051a031))).map Grid.toRows)
private def box27686_29_gram280_run0 : Option (Grid 12) := box27686_29_gram280_run0Rows.map Grid.ofRows
private theorem box27686_29_gram280_run0_eq : (box27686_29_gram279_left.bind (run row27686Orientation.signs 32 0xb19797b5b1a571949174b7a397a391a3ba73b5739573b753ba81a3819741b3a9a9b895b8b7a8ba98b198719475a391a381a3a9319810917497a3a9b8b3a8ba81a381b198917497a391a381a3b193a973987397408510a9b8b3a8b398917497a387a391a390a380a370a3a9739873ba81a0319740a9b870a3b19398739173ba81a381a03140319740b3a8b398437587a375a391a381a390a370a3b193a983a9739873917387a185a153a1a3815471a03140319740b3a8b398437587a375a391a381a390a370a3a983a973987353a1a3815471a03140319740437587a375a381a370a3a983987387a153a150a1a3815471a0314031974087a375a381a370a380a1a381a051a031)) = box27686_29_gram280_run0 := by decide +kernel

private def box27686_29_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram280_run0.bind (run row27686Orientation.signs 32 0xb19797b5b1a571949174b7a397a391a3ba73b5739573b753ba81a3819741b3a9a9b895b8b7a8ba98b198719475a391a381a3a9319810917497a3a9b8b3a8ba81a381b198917497a391a381a3b193a973987397408510a9b8b3a8b398917497a387a391a390a380a370a3a9739873ba81a0319740a9b870a3b19398739173ba81a381a03140319740b3a8b398437587a375a391a381a390a370a3b193a983a9739873917387a185a153a1a3815471a03140319740b3a8b398437587a375a391a381a390a370a3))).map Grid.toRows)
private def box27686_29_gram280_run32 : Option (Grid 12) := box27686_29_gram280_run32Rows.map Grid.ofRows
private theorem box27686_29_gram280_run32_eq : (box27686_29_gram280_run0.bind (run row27686Orientation.signs 32 0xb19797b5b1a571949174b7a397a391a3ba73b5739573b753ba81a3819741b3a9a9b895b8b7a8ba98b198719475a391a381a3a9319810917497a3a9b8b3a8ba81a381b198917497a391a381a3b193a973987397408510a9b8b3a8b398917497a387a391a390a380a370a3a9739873ba81a0319740a9b870a3b19398739173ba81a381a03140319740b3a8b398437587a375a391a381a390a370a3b193a983a9739873917387a185a153a1a3815471a03140319740b3a8b398437587a375a391a381a390a370a3)) = box27686_29_gram280_run32 := by decide +kernel

private def box27686_29_gram280_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram280_run32.bind (run row27686Orientation.signs 32 0xb19797b5b1a571949174b7a397a391a3ba73b5739573b753ba81a3819741b3a9a9b895b8b7a8ba98b198719475a391a381a3a9319810917497a3a9b8b3a8ba81a381b198917497a391a381a3b193a973987397408510a9b8b3a8b398917497a387a391a390a380a370a3a9739873ba81a0319740a9b870a3b19398739173ba81a381a0314031))).map Grid.toRows)
private def box27686_29_gram280_run64 : Option (Grid 12) := box27686_29_gram280_run64Rows.map Grid.ofRows
private theorem box27686_29_gram280_run64_eq : (box27686_29_gram280_run32.bind (run row27686Orientation.signs 32 0xb19797b5b1a571949174b7a397a391a3ba73b5739573b753ba81a3819741b3a9a9b895b8b7a8ba98b198719475a391a381a3a9319810917497a3a9b8b3a8ba81a381b198917497a391a381a3b193a973987397408510a9b8b3a8b398917497a387a391a390a380a370a3a9739873ba81a0319740a9b870a3b19398739173ba81a381a0314031)) = box27686_29_gram280_run64 := by decide +kernel

private def box27686_29_gram280_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram280_run64.bind (run row27686Orientation.signs 32 0xb19797b5b1a571949174b7a397a391a3ba73b5739573b753ba81a3819741b3a9a9b895b8b7a8ba98b198719475a391a381a3a9319810917497a3a9b8b3a8ba81a381b1989174))).map Grid.toRows)
private def box27686_29_gram280_run96 : Option (Grid 12) := box27686_29_gram280_run96Rows.map Grid.ofRows
private theorem box27686_29_gram280_run96_eq : (box27686_29_gram280_run64.bind (run row27686Orientation.signs 32 0xb19797b5b1a571949174b7a397a391a3ba73b5739573b753ba81a3819741b3a9a9b895b8b7a8ba98b198719475a391a381a3a9319810917497a3a9b8b3a8ba81a381b1989174)) = box27686_29_gram280_run96 := by decide +kernel

private def box27686_29_gram280_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram280_run96.bind (run row27686Orientation.signs 3 0xb19797b5b1a5))).map Grid.toRows)
private def box27686_29_gram280_run128 : Option (Grid 12) := box27686_29_gram280_run128Rows.map Grid.ofRows
private theorem box27686_29_gram280_run128_eq : (box27686_29_gram280_run96.bind (run row27686Orientation.signs 3 0xb19797b5b1a5)) = box27686_29_gram280_run128 := by decide +kernel

private theorem box27686_29_gram280_run : box27686_29_gram279_left.bind (run row27686Orientation.signs 131 0xb19797b5b1a571949174b7a397a391a3ba73b5739573b753ba81a3819741b3a9a9b895b8b7a8ba98b198719475a391a381a3a9319810917497a3a9b8b3a8ba81a381b198917497a391a381a3b193a973987397408510a9b8b3a8b398917497a387a391a390a380a370a3a9739873ba81a0319740a9b870a3b19398739173ba81a381a03140319740b3a8b398437587a375a391a381a390a370a3b193a983a9739873917387a185a153a1a3815471a03140319740b3a8b398437587a375a391a381a390a370a3a983a973987353a1a3815471a03140319740437587a375a381a370a3a983987387a153a150a1a3815471a0314031974087a375a381a370a380a1a381a051a031) = box27686_29_gram280_run128 :=
  run_from_eq row27686Orientation.signs 32 99 0xb19797b5b1a571949174b7a397a391a3ba73b5739573b753ba81a3819741b3a9a9b895b8b7a8ba98b198719475a391a381a3a9319810917497a3a9b8b3a8ba81a381b198917497a391a381a3b193a973987397408510a9b8b3a8b398917497a387a391a390a380a370a3a9739873ba81a0319740a9b870a3b19398739173ba81a381a03140319740b3a8b398437587a375a391a381a390a370a3b193a983a9739873917387a185a153a1a3815471a03140319740b3a8b398437587a375a391a381a390a370a3a983a973987353a1a3815471a03140319740437587a375a381a370a3a983987387a153a150a1a3815471a0314031974087a375a381a370a380a1a381a051a031 box27686_29_gram280_run0_eq (run_from_eq row27686Orientation.signs 32 67 0xb19797b5b1a571949174b7a397a391a3ba73b5739573b753ba81a3819741b3a9a9b895b8b7a8ba98b198719475a391a381a3a9319810917497a3a9b8b3a8ba81a381b198917497a391a381a3b193a973987397408510a9b8b3a8b398917497a387a391a390a380a370a3a9739873ba81a0319740a9b870a3b19398739173ba81a381a03140319740b3a8b398437587a375a391a381a390a370a3b193a983a9739873917387a185a153a1a3815471a03140319740b3a8b398437587a375a391a381a390a370a3 box27686_29_gram280_run32_eq (run_from_eq row27686Orientation.signs 32 35 0xb19797b5b1a571949174b7a397a391a3ba73b5739573b753ba81a3819741b3a9a9b895b8b7a8ba98b198719475a391a381a3a9319810917497a3a9b8b3a8ba81a381b198917497a391a381a3b193a973987397408510a9b8b3a8b398917497a387a391a390a380a370a3a9739873ba81a0319740a9b870a3b19398739173ba81a381a0314031 box27686_29_gram280_run64_eq (run_from_eq row27686Orientation.signs 32 3 0xb19797b5b1a571949174b7a397a391a3ba73b5739573b753ba81a3819741b3a9a9b895b8b7a8ba98b198719475a391a381a3a9319810917497a3a9b8b3a8ba81a381b1989174 box27686_29_gram280_run96_eq (box27686_29_gram280_run128_eq))))

def box27686_29_gram280 : Tree 12 := .close 131 0xb19797b5b1a571949174b7a397a391a3ba73b5739573b753ba81a3819741b3a9a9b895b8b7a8ba98b198719475a391a381a3a9319810917497a3a9b8b3a8ba81a381b198917497a391a381a3b193a973987397408510a9b8b3a8b398917497a387a391a390a380a370a3a9739873ba81a0319740a9b870a3b19398739173ba81a381a03140319740b3a8b398437587a375a391a381a390a370a3b193a983a9739873917387a185a153a1a3815471a03140319740b3a8b398437587a375a391a381a390a370a3a983a973987353a1a3815471a03140319740437587a375a381a370a3a983987387a153a150a1a3815471a0314031974087a375a381a370a380a1a381a051a031
private theorem box27686_29_gram280_checked : box27686_29_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram279_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram280_run (by decide +kernel)

private def box27686_29_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram279_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_29_gram281_run0 : Option (Grid 12) := box27686_29_gram281_run0Rows.map Grid.ofRows
private theorem box27686_29_gram281_run0_eq : (box27686_29_gram279_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_29_gram281_run0 := by decide +kernel

private theorem box27686_29_gram281_run : box27686_29_gram279_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_29_gram281_run0 :=
  box27686_29_gram281_run0_eq

def box27686_29_gram281 : Tree 12 := .close 1 0xa031
private theorem box27686_29_gram281_checked : box27686_29_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram279_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram281_run (by decide +kernel)

def box27686_29_gram279 : Tree 12 := .split 14 0x9840849380a184714371a0519741403184754375917487a371a385a1 1 10 (181516773664891) box27686_29_gram280 box27686_29_gram281
private theorem box27686_29_gram279_checked : box27686_29_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram278_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram279_run box27686_29_gram279_left_eq box27686_29_gram279_right_eq box27686_29_gram280_checked box27686_29_gram281_checked

private theorem box27686_29_gram282_run : box27686_29_gram278_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram278_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram278_right

private def box27686_29_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram278_right 0 0 1 7 (-138183711573464) false).map Grid.toRows)
private def box27686_29_gram282_left : Option (Grid 12) := box27686_29_gram282_leftRows.map Grid.ofRows
private theorem box27686_29_gram282_left_eq : splitChild? row27686Orientation.signs box27686_29_gram278_right 0 0 1 7 (-138183711573464) false = box27686_29_gram282_left := by decide +kernel

private def box27686_29_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram278_right 0 0 1 7 (-138183711573464) true).map Grid.toRows)
private def box27686_29_gram282_right : Option (Grid 12) := box27686_29_gram282_rightRows.map Grid.ofRows
private theorem box27686_29_gram282_right_eq : splitChild? row27686Orientation.signs box27686_29_gram278_right 0 0 1 7 (-138183711573464) true = box27686_29_gram282_right := by decide +kernel

private def box27686_29_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram282_left.bind (run row27686Orientation.signs 5 0xa031a37575a353717531))).map Grid.toRows)
private def box27686_29_gram283_run0 : Option (Grid 12) := box27686_29_gram283_run0Rows.map Grid.ofRows
private theorem box27686_29_gram283_run0_eq : (box27686_29_gram282_left.bind (run row27686Orientation.signs 5 0xa031a37575a353717531)) = box27686_29_gram283_run0 := by decide +kernel

private theorem box27686_29_gram283_run : box27686_29_gram282_left.bind (run row27686Orientation.signs 5 0xa031a37575a353717531) = box27686_29_gram283_run0 :=
  box27686_29_gram283_run0_eq

def box27686_29_gram283 : Tree 12 := .close 5 0xa031a37575a353717531
private theorem box27686_29_gram283_checked : box27686_29_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram282_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram283_run (by decide +kernel)

private def box27686_29_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram282_right.bind (run row27686Orientation.signs 4 0x2130537143719741))).map Grid.toRows)
private def box27686_29_gram284_run0 : Option (Grid 12) := box27686_29_gram284_run0Rows.map Grid.ofRows
private theorem box27686_29_gram284_run0_eq : (box27686_29_gram282_right.bind (run row27686Orientation.signs 4 0x2130537143719741)) = box27686_29_gram284_run0 := by decide +kernel

private theorem box27686_29_gram284_run : box27686_29_gram282_right.bind (run row27686Orientation.signs 4 0x2130537143719741) = box27686_29_gram284_run0 :=
  box27686_29_gram284_run0_eq

private def box27686_29_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram284_run0 0 0 1 10 (178355473245063) false).map Grid.toRows)
private def box27686_29_gram284_left : Option (Grid 12) := box27686_29_gram284_leftRows.map Grid.ofRows
private theorem box27686_29_gram284_left_eq : splitChild? row27686Orientation.signs box27686_29_gram284_run0 0 0 1 10 (178355473245063) false = box27686_29_gram284_left := by decide +kernel

private def box27686_29_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram284_run0 0 0 1 10 (178355473245063) true).map Grid.toRows)
private def box27686_29_gram284_right : Option (Grid 12) := box27686_29_gram284_rightRows.map Grid.ofRows
private theorem box27686_29_gram284_right_eq : splitChild? row27686Orientation.signs box27686_29_gram284_run0 0 0 1 10 (178355473245063) true = box27686_29_gram284_right := by decide +kernel

private def box27686_29_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram284_left.bind (run row27686Orientation.signs 32 0x81a390a3a381a94081a3a983a381984081a3a3818471a031403181a387a1a381437587a375a381a353a1a381547175a381a3a38181a3a38181a3a38181a3a38181a3a381a471a05150313210))).map Grid.toRows)
private def box27686_29_gram285_run0 : Option (Grid 12) := box27686_29_gram285_run0Rows.map Grid.ofRows
private theorem box27686_29_gram285_run0_eq : (box27686_29_gram284_left.bind (run row27686Orientation.signs 32 0x81a390a3a381a94081a3a983a381984081a3a3818471a031403181a387a1a381437587a375a381a353a1a381547175a381a3a38181a3a38181a3a38181a3a38181a3a381a471a05150313210)) = box27686_29_gram285_run0 := by decide +kernel

private def box27686_29_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram285_run0.bind (run row27686Orientation.signs 6 0x81a390a3a381a94081a3a983))).map Grid.toRows)
private def box27686_29_gram285_run32 : Option (Grid 12) := box27686_29_gram285_run32Rows.map Grid.ofRows
private theorem box27686_29_gram285_run32_eq : (box27686_29_gram285_run0.bind (run row27686Orientation.signs 6 0x81a390a3a381a94081a3a983)) = box27686_29_gram285_run32 := by decide +kernel

private theorem box27686_29_gram285_run : box27686_29_gram284_left.bind (run row27686Orientation.signs 38 0x81a390a3a381a94081a3a983a381984081a3a3818471a031403181a387a1a381437587a375a381a353a1a381547175a381a3a38181a3a38181a3a38181a3a38181a3a381a471a05150313210) = box27686_29_gram285_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x81a390a3a381a94081a3a983a381984081a3a3818471a031403181a387a1a381437587a375a381a353a1a381547175a381a3a38181a3a38181a3a38181a3a38181a3a381a471a05150313210 box27686_29_gram285_run0_eq (box27686_29_gram285_run32_eq)

private def box27686_29_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram285_run32 0 0 3 7 (9634827184666) false).map Grid.toRows)
private def box27686_29_gram285_left : Option (Grid 12) := box27686_29_gram285_leftRows.map Grid.ofRows
private theorem box27686_29_gram285_left_eq : splitChild? row27686Orientation.signs box27686_29_gram285_run32 0 0 3 7 (9634827184666) false = box27686_29_gram285_left := by decide +kernel

private def box27686_29_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram285_run32 0 0 3 7 (9634827184666) true).map Grid.toRows)
private def box27686_29_gram285_right : Option (Grid 12) := box27686_29_gram285_rightRows.map Grid.ofRows
private theorem box27686_29_gram285_right_eq : splitChild? row27686Orientation.signs box27686_29_gram285_run32 0 0 3 7 (9634827184666) true = box27686_29_gram285_right := by decide +kernel

private def box27686_29_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram285_left.bind (run row27686Orientation.signs 32 0xa031a3b9b397b375b793b573b375b7939741a931b375917497a375a391a3b793a9b8b7a8b375ba81b781b7a8b198b19398739173ba819740b3a8b398b193987391734031974087a343717031))).map Grid.toRows)
private def box27686_29_gram286_run0 : Option (Grid 12) := box27686_29_gram286_run0Rows.map Grid.ofRows
private theorem box27686_29_gram286_run0_eq : (box27686_29_gram285_left.bind (run row27686Orientation.signs 32 0xa031a3b9b397b375b793b573b375b7939741a931b375917497a375a391a3b793a9b8b7a8b375ba81b781b7a8b198b19398739173ba819740b3a8b398b193987391734031974087a343717031)) = box27686_29_gram286_run0 := by decide +kernel

private def box27686_29_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram286_run0.bind (run row27686Orientation.signs 6 0xa031a3b9b397b375b793b573))).map Grid.toRows)
private def box27686_29_gram286_run32 : Option (Grid 12) := box27686_29_gram286_run32Rows.map Grid.ofRows
private theorem box27686_29_gram286_run32_eq : (box27686_29_gram286_run0.bind (run row27686Orientation.signs 6 0xa031a3b9b397b375b793b573)) = box27686_29_gram286_run32 := by decide +kernel

private theorem box27686_29_gram286_run : box27686_29_gram285_left.bind (run row27686Orientation.signs 38 0xa031a3b9b397b375b793b573b375b7939741a931b375917497a375a391a3b793a9b8b7a8b375ba81b781b7a8b198b19398739173ba819740b3a8b398b193987391734031974087a343717031) = box27686_29_gram286_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa031a3b9b397b375b793b573b375b7939741a931b375917497a375a391a3b793a9b8b7a8b375ba81b781b7a8b198b19398739173ba819740b3a8b398b193987391734031974087a343717031 box27686_29_gram286_run0_eq (box27686_29_gram286_run32_eq)

def box27686_29_gram286 : Tree 12 := .close 38 0xa031a3b9b397b375b793b573b375b7939741a931b375917497a375a391a3b793a9b8b7a8b375ba81b781b7a8b198b19398739173ba819740b3a8b398b193987391734031974087a343717031
private theorem box27686_29_gram286_checked : box27686_29_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram285_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram286_run (by decide +kernel)

private def box27686_29_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram285_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273537132a0b39752b6b375b265b793b573a273527332a09740b7a8b398b37587a375a390a370a3a983a9739873a27387a1ba81b781a3815371a031403132a09740b7a8b19891a5437587a375a381a390a3b193a97398739573a273917387a1ba81a38154715371a031403132a09740b398437587a375a381a390a370a3b1939873a273a38154715371403132a0a9409740b3a8437575a391a381a390a3a273a3815471537143717531a031703132a0a940))).map Grid.toRows)
private def box27686_29_gram287_run0 : Option (Grid 12) := box27686_29_gram287_run0Rows.map Grid.ofRows
private theorem box27686_29_gram287_run0_eq : (box27686_29_gram285_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273537132a0b39752b6b375b265b793b573a273527332a09740b7a8b398b37587a375a390a370a3a983a9739873a27387a1ba81b781a3815371a031403132a09740b7a8b19891a5437587a375a381a390a3b193a97398739573a273917387a1ba81a38154715371a031403132a09740b398437587a375a381a390a370a3b1939873a273a38154715371403132a0a9409740b3a8437575a391a381a390a3a273a3815471537143717531a031703132a0a940)) = box27686_29_gram287_run0 := by decide +kernel

private def box27686_29_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram287_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273537132a0b39752b6b375b265b793b573a273527332a09740b7a8b398b37587a375a390a370a3a983a9739873a27387a1ba81b781a3815371a031403132a09740b7a8b19891a5437587a375a381a390a3b193a97398739573a273917387a1ba81a38154715371a031403132a09740b398))).map Grid.toRows)
private def box27686_29_gram287_run32 : Option (Grid 12) := box27686_29_gram287_run32Rows.map Grid.ofRows
private theorem box27686_29_gram287_run32_eq : (box27686_29_gram287_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273537132a0b39752b6b375b265b793b573a273527332a09740b7a8b398b37587a375a390a370a3a983a9739873a27387a1ba81b781a3815371a031403132a09740b7a8b19891a5437587a375a381a390a3b193a97398739573a273917387a1ba81a38154715371a031403132a09740b398)) = box27686_29_gram287_run32 := by decide +kernel

private def box27686_29_gram287_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram287_run32.bind (run row27686Orientation.signs 29 0x52b6b265b573b2735273537132a0b39752b6b375b265b793b573a273527332a09740b7a8b398b37587a375a390a370a3a983a9739873a27387a1))).map Grid.toRows)
private def box27686_29_gram287_run64 : Option (Grid 12) := box27686_29_gram287_run64Rows.map Grid.ofRows
private theorem box27686_29_gram287_run64_eq : (box27686_29_gram287_run32.bind (run row27686Orientation.signs 29 0x52b6b265b573b2735273537132a0b39752b6b375b265b793b573a273527332a09740b7a8b398b37587a375a390a370a3a983a9739873a27387a1)) = box27686_29_gram287_run64 := by decide +kernel

private theorem box27686_29_gram287_run : box27686_29_gram285_right.bind (run row27686Orientation.signs 93 0x52b6b265b573b2735273537132a0b39752b6b375b265b793b573a273527332a09740b7a8b398b37587a375a390a370a3a983a9739873a27387a1ba81b781a3815371a031403132a09740b7a8b19891a5437587a375a381a390a3b193a97398739573a273917387a1ba81a38154715371a031403132a09740b398437587a375a381a390a370a3b1939873a273a38154715371403132a0a9409740b3a8437575a391a381a390a3a273a3815471537143717531a031703132a0a940) = box27686_29_gram287_run64 :=
  run_from_eq row27686Orientation.signs 32 61 0x52b6b265b573b2735273537132a0b39752b6b375b265b793b573a273527332a09740b7a8b398b37587a375a390a370a3a983a9739873a27387a1ba81b781a3815371a031403132a09740b7a8b19891a5437587a375a381a390a3b193a97398739573a273917387a1ba81a38154715371a031403132a09740b398437587a375a381a390a370a3b1939873a273a38154715371403132a0a9409740b3a8437575a391a381a390a3a273a3815471537143717531a031703132a0a940 box27686_29_gram287_run0_eq (run_from_eq row27686Orientation.signs 32 29 0x52b6b265b573b2735273537132a0b39752b6b375b265b793b573a273527332a09740b7a8b398b37587a375a390a370a3a983a9739873a27387a1ba81b781a3815371a031403132a09740b7a8b19891a5437587a375a381a390a3b193a97398739573a273917387a1ba81a38154715371a031403132a09740b398 box27686_29_gram287_run32_eq (box27686_29_gram287_run64_eq))

def box27686_29_gram287 : Tree 12 := .close 93 0x52b6b265b573b2735273537132a0b39752b6b375b265b793b573a273527332a09740b7a8b398b37587a375a390a370a3a983a9739873a27387a1ba81b781a3815371a031403132a09740b7a8b19891a5437587a375a381a390a3b193a97398739573a273917387a1ba81a38154715371a031403132a09740b398437587a375a381a390a370a3b1939873a273a38154715371403132a0a9409740b3a8437575a391a381a390a3a273a3815471537143717531a031703132a0a940
private theorem box27686_29_gram287_checked : box27686_29_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram285_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram287_run (by decide +kernel)

def box27686_29_gram285 : Tree 12 := .split 38 0x81a390a3a381a94081a3a983a381984081a3a3818471a031403181a387a1a381437587a375a381a353a1a381547175a381a3a38181a3a38181a3a38181a3a38181a3a381a471a05150313210 3 7 (9634827184666) box27686_29_gram286 box27686_29_gram287
private theorem box27686_29_gram285_checked : box27686_29_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram284_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram285_run box27686_29_gram285_left_eq box27686_29_gram285_right_eq box27686_29_gram286_checked box27686_29_gram287_checked

private def box27686_29_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram284_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_29_gram288_run0 : Option (Grid 12) := box27686_29_gram288_run0Rows.map Grid.ofRows
private theorem box27686_29_gram288_run0_eq : (box27686_29_gram284_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_29_gram288_run0 := by decide +kernel

private theorem box27686_29_gram288_run : box27686_29_gram284_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_29_gram288_run0 :=
  box27686_29_gram288_run0_eq

def box27686_29_gram288 : Tree 12 := .close 1 0xa031
private theorem box27686_29_gram288_checked : box27686_29_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram284_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram288_run (by decide +kernel)

def box27686_29_gram284 : Tree 12 := .split 4 0x2130537143719741 1 10 (178355473245063) box27686_29_gram285 box27686_29_gram288
private theorem box27686_29_gram284_checked : box27686_29_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram282_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram284_run box27686_29_gram284_left_eq box27686_29_gram284_right_eq box27686_29_gram285_checked box27686_29_gram288_checked

def box27686_29_gram282 : Tree 12 := .split 0 0x0 1 7 (-138183711573464) box27686_29_gram283 box27686_29_gram284
private theorem box27686_29_gram282_checked : box27686_29_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram278_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram282_run box27686_29_gram282_left_eq box27686_29_gram282_right_eq box27686_29_gram283_checked box27686_29_gram284_checked

def box27686_29_gram278 : Tree 12 := .split 6 0x9541983080a384a1a4715471 3 7 (-2111913671677) box27686_29_gram279 box27686_29_gram282
private theorem box27686_29_gram278_checked : box27686_29_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram276_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram278_run box27686_29_gram278_left_eq box27686_29_gram278_right_eq box27686_29_gram279_checked box27686_29_gram282_checked

def box27686_29_gram276 : Tree 12 := .split 31 0x75a381a370a3a183a381a03181a3a183a38181a3a183a38181a3a183a38181a3a183a38181a3a38181a3a1835073a38175a381a370a3a381a03181a3a351 1 7 (-157039149943754) box27686_29_gram277 box27686_29_gram278
theorem box27686_29_gram276_checked : box27686_29_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram168_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram276_run box27686_29_gram276_left_eq box27686_29_gram276_right_eq box27686_29_gram277_checked box27686_29_gram278_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
