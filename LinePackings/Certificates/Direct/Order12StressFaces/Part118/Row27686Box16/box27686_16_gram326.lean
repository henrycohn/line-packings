module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_16_gram326_run : box27686_16_gram325_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram325_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram325_left

private def box27686_16_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram325_left 0 0 3 7 (-19883711533846) false).map Grid.toRows)
private def box27686_16_gram326_left : Option (Grid 12) := box27686_16_gram326_leftRows.map Grid.ofRows
private theorem box27686_16_gram326_left_eq : splitChild? row27686Orientation.signs box27686_16_gram325_left 0 0 3 7 (-19883711533846) false = box27686_16_gram326_left := by decide +kernel

private def box27686_16_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram325_left 0 0 3 7 (-19883711533846) true).map Grid.toRows)
private def box27686_16_gram326_right : Option (Grid 12) := box27686_16_gram326_rightRows.map Grid.ofRows
private theorem box27686_16_gram326_right_eq : splitChild? row27686Orientation.signs box27686_16_gram325_left 0 0 3 7 (-19883711533846) true = box27686_16_gram326_right := by decide +kernel

private def box27686_16_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram326_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_16_gram327_run0 : Option (Grid 12) := box27686_16_gram327_run0Rows.map Grid.ofRows
private theorem box27686_16_gram327_run0_eq : (box27686_16_gram326_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_16_gram327_run0 := by decide +kernel

private theorem box27686_16_gram327_run : box27686_16_gram326_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_16_gram327_run0 :=
  box27686_16_gram327_run0_eq

private def box27686_16_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram327_run0 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram327_left : Option (Grid 12) := box27686_16_gram327_leftRows.map Grid.ofRows
private theorem box27686_16_gram327_left_eq : splitChild? row27686Orientation.signs box27686_16_gram327_run0 0 0 1 7 (-103035995500933) false = box27686_16_gram327_left := by decide +kernel

private def box27686_16_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram327_run0 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram327_right : Option (Grid 12) := box27686_16_gram327_rightRows.map Grid.ofRows
private theorem box27686_16_gram327_right_eq : splitChild? row27686Orientation.signs box27686_16_gram327_run0 0 0 1 7 (-103035995500933) true = box27686_16_gram327_right := by decide +kernel

private def box27686_16_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram327_left.bind (run row27686Orientation.signs 12 0x31a7a38787a38793a37173a887939871974087a3a3717031))).map Grid.toRows)
private def box27686_16_gram328_run0 : Option (Grid 12) := box27686_16_gram328_run0Rows.map Grid.ofRows
private theorem box27686_16_gram328_run0_eq : (box27686_16_gram327_left.bind (run row27686Orientation.signs 12 0x31a7a38787a38793a37173a887939871974087a3a3717031)) = box27686_16_gram328_run0 := by decide +kernel

private theorem box27686_16_gram328_run : box27686_16_gram327_left.bind (run row27686Orientation.signs 12 0x31a7a38787a38793a37173a887939871974087a3a3717031) = box27686_16_gram328_run0 :=
  box27686_16_gram328_run0_eq

def box27686_16_gram328 : Tree 12 := .close 12 0x31a7a38787a38793a37173a887939871974087a3a3717031
private theorem box27686_16_gram328_checked : box27686_16_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram327_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram328_run (by decide +kernel)

private def box27686_16_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram327_right.bind (run row27686Orientation.signs 24 0xb783b398b7948793849398739731a94097409140904398715371a041403132709740914087a3a072a471a37143717031))).map Grid.toRows)
private def box27686_16_gram329_run0 : Option (Grid 12) := box27686_16_gram329_run0Rows.map Grid.ofRows
private theorem box27686_16_gram329_run0_eq : (box27686_16_gram327_right.bind (run row27686Orientation.signs 24 0xb783b398b7948793849398739731a94097409140904398715371a041403132709740914087a3a072a471a37143717031)) = box27686_16_gram329_run0 := by decide +kernel

private theorem box27686_16_gram329_run : box27686_16_gram327_right.bind (run row27686Orientation.signs 24 0xb783b398b7948793849398739731a94097409140904398715371a041403132709740914087a3a072a471a37143717031) = box27686_16_gram329_run0 :=
  box27686_16_gram329_run0_eq

private def box27686_16_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram329_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram329_left : Option (Grid 12) := box27686_16_gram329_leftRows.map Grid.ofRows
private theorem box27686_16_gram329_left_eq : splitChild? row27686Orientation.signs box27686_16_gram329_run0 0 0 1 10 (126123127244601) false = box27686_16_gram329_left := by decide +kernel

private def box27686_16_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram329_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram329_right : Option (Grid 12) := box27686_16_gram329_rightRows.map Grid.ofRows
private theorem box27686_16_gram329_right_eq : splitChild? row27686Orientation.signs box27686_16_gram329_run0 0 0 1 10 (126123127244601) true = box27686_16_gram329_right := by decide +kernel

private def box27686_16_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram329_left.bind (run row27686Orientation.signs 11 0x7431431040a8a094a08480a3a9838073a471a371a041))).map Grid.toRows)
private def box27686_16_gram330_run0 : Option (Grid 12) := box27686_16_gram330_run0Rows.map Grid.ofRows
private theorem box27686_16_gram330_run0_eq : (box27686_16_gram329_left.bind (run row27686Orientation.signs 11 0x7431431040a8a094a08480a3a9838073a471a371a041)) = box27686_16_gram330_run0 := by decide +kernel

private theorem box27686_16_gram330_run : box27686_16_gram329_left.bind (run row27686Orientation.signs 11 0x7431431040a8a094a08480a3a9838073a471a371a041) = box27686_16_gram330_run0 :=
  box27686_16_gram330_run0_eq

def box27686_16_gram330 : Tree 12 := .close 11 0x7431431040a8a094a08480a3a9838073a471a371a041
private theorem box27686_16_gram330_checked : box27686_16_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram329_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram330_run (by decide +kernel)

private def box27686_16_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram329_right.bind (run row27686Orientation.signs 32 0xb78585a4b573b732758154818571875184518741a49085b9b3a995b8b39884a7b265b79497a390a3a9839873b5739573857352738173b792857154715371a341a04192a0a940b265b79497a387a392a3a983b573a2735273a07375a1a471a371a341a041))).map Grid.toRows)
private def box27686_16_gram331_run0 : Option (Grid 12) := box27686_16_gram331_run0Rows.map Grid.ofRows
private theorem box27686_16_gram331_run0_eq : (box27686_16_gram329_right.bind (run row27686Orientation.signs 32 0xb78585a4b573b732758154818571875184518741a49085b9b3a995b8b39884a7b265b79497a390a3a9839873b5739573857352738173b792857154715371a341a04192a0a940b265b79497a387a392a3a983b573a2735273a07375a1a471a371a341a041)) = box27686_16_gram331_run0 := by decide +kernel

private def box27686_16_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram331_run0.bind (run row27686Orientation.signs 18 0xb78585a4b573b732758154818571875184518741a49085b9b3a995b8b39884a7b265b794))).map Grid.toRows)
private def box27686_16_gram331_run32 : Option (Grid 12) := box27686_16_gram331_run32Rows.map Grid.ofRows
private theorem box27686_16_gram331_run32_eq : (box27686_16_gram331_run0.bind (run row27686Orientation.signs 18 0xb78585a4b573b732758154818571875184518741a49085b9b3a995b8b39884a7b265b794)) = box27686_16_gram331_run32 := by decide +kernel

private theorem box27686_16_gram331_run : box27686_16_gram329_right.bind (run row27686Orientation.signs 50 0xb78585a4b573b732758154818571875184518741a49085b9b3a995b8b39884a7b265b79497a390a3a9839873b5739573857352738173b792857154715371a341a04192a0a940b265b79497a387a392a3a983b573a2735273a07375a1a471a371a341a041) = box27686_16_gram331_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xb78585a4b573b732758154818571875184518741a49085b9b3a995b8b39884a7b265b79497a390a3a9839873b5739573857352738173b792857154715371a341a04192a0a940b265b79497a387a392a3a983b573a2735273a07375a1a471a371a341a041 box27686_16_gram331_run0_eq (box27686_16_gram331_run32_eq)

def box27686_16_gram331 : Tree 12 := .close 50 0xb78585a4b573b732758154818571875184518741a49085b9b3a995b8b39884a7b265b79497a390a3a9839873b5739573857352738173b792857154715371a341a04192a0a940b265b79497a387a392a3a983b573a2735273a07375a1a471a371a341a041
private theorem box27686_16_gram331_checked : box27686_16_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram329_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram331_run (by decide +kernel)

def box27686_16_gram329 : Tree 12 := .split 24 0xb783b398b7948793849398739731a94097409140904398715371a041403132709740914087a3a072a471a37143717031 1 10 (126123127244601) box27686_16_gram330 box27686_16_gram331
private theorem box27686_16_gram329_checked : box27686_16_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram327_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram329_run box27686_16_gram329_left_eq box27686_16_gram329_right_eq box27686_16_gram330_checked box27686_16_gram331_checked

def box27686_16_gram327 : Tree 12 := .split 2 0x40314371 1 7 (-103035995500933) box27686_16_gram328 box27686_16_gram329
private theorem box27686_16_gram327_checked : box27686_16_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram326_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram327_run box27686_16_gram327_left_eq box27686_16_gram327_right_eq box27686_16_gram328_checked box27686_16_gram329_checked

private theorem box27686_16_gram332_run : box27686_16_gram326_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram326_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram326_right

private def box27686_16_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram326_right 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram332_left : Option (Grid 12) := box27686_16_gram332_leftRows.map Grid.ofRows
private theorem box27686_16_gram332_left_eq : splitChild? row27686Orientation.signs box27686_16_gram326_right 0 0 1 7 (-103035995500933) false = box27686_16_gram332_left := by decide +kernel

private def box27686_16_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram326_right 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram332_right : Option (Grid 12) := box27686_16_gram332_rightRows.map Grid.ofRows
private theorem box27686_16_gram332_right_eq : splitChild? row27686Orientation.signs box27686_16_gram326_right 0 0 1 7 (-103035995500933) true = box27686_16_gram332_right := by decide +kernel

private def box27686_16_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram332_left.bind (run row27686Orientation.signs 9 0x73a8879373a887939871974087a3a3717031))).map Grid.toRows)
private def box27686_16_gram333_run0 : Option (Grid 12) := box27686_16_gram333_run0Rows.map Grid.ofRows
private theorem box27686_16_gram333_run0_eq : (box27686_16_gram332_left.bind (run row27686Orientation.signs 9 0x73a8879373a887939871974087a3a3717031)) = box27686_16_gram333_run0 := by decide +kernel

private theorem box27686_16_gram333_run : box27686_16_gram332_left.bind (run row27686Orientation.signs 9 0x73a8879373a887939871974087a3a3717031) = box27686_16_gram333_run0 :=
  box27686_16_gram333_run0_eq

def box27686_16_gram333 : Tree 12 := .close 9 0x73a8879373a887939871974087a3a3717031
private theorem box27686_16_gram333_checked : box27686_16_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram332_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram333_run (by decide +kernel)

private def box27686_16_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram332_right.bind (run row27686Orientation.signs 19 0xb783a9408793a9839840974080738471a04184314031327087a38493a072a471a37143717031))).map Grid.toRows)
private def box27686_16_gram334_run0 : Option (Grid 12) := box27686_16_gram334_run0Rows.map Grid.ofRows
private theorem box27686_16_gram334_run0_eq : (box27686_16_gram332_right.bind (run row27686Orientation.signs 19 0xb783a9408793a9839840974080738471a04184314031327087a38493a072a471a37143717031)) = box27686_16_gram334_run0 := by decide +kernel

private theorem box27686_16_gram334_run : box27686_16_gram332_right.bind (run row27686Orientation.signs 19 0xb783a9408793a9839840974080738471a04184314031327087a38493a072a471a37143717031) = box27686_16_gram334_run0 :=
  box27686_16_gram334_run0_eq

private def box27686_16_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram334_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram334_left : Option (Grid 12) := box27686_16_gram334_leftRows.map Grid.ofRows
private theorem box27686_16_gram334_left_eq : splitChild? row27686Orientation.signs box27686_16_gram334_run0 0 0 1 10 (126123127244601) false = box27686_16_gram334_left := by decide +kernel

private def box27686_16_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram334_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram334_right : Option (Grid 12) := box27686_16_gram334_rightRows.map Grid.ofRows
private theorem box27686_16_gram334_right_eq : splitChild? row27686Orientation.signs box27686_16_gram334_run0 0 0 1 10 (126123127244601) true = box27686_16_gram334_right := by decide +kernel

private def box27686_16_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram334_left.bind (run row27686Orientation.signs 11 0x40a880a4a09480a38493a9839873807387a1a471a371))).map Grid.toRows)
private def box27686_16_gram335_run0 : Option (Grid 12) := box27686_16_gram335_run0Rows.map Grid.ofRows
private theorem box27686_16_gram335_run0_eq : (box27686_16_gram334_left.bind (run row27686Orientation.signs 11 0x40a880a4a09480a38493a9839873807387a1a471a371)) = box27686_16_gram335_run0 := by decide +kernel

private theorem box27686_16_gram335_run : box27686_16_gram334_left.bind (run row27686Orientation.signs 11 0x40a880a4a09480a38493a9839873807387a1a471a371) = box27686_16_gram335_run0 :=
  box27686_16_gram335_run0_eq

def box27686_16_gram335 : Tree 12 := .close 11 0x40a880a4a09480a38493a9839873807387a1a471a371
private theorem box27686_16_gram335_checked : box27686_16_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram334_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram335_run (by decide +kernel)

private def box27686_16_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram334_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573ba32b3a9b265b783b573a940b398987352735371a041b79497a387a390a3a983a27375a1a471a371))).map Grid.toRows)
private def box27686_16_gram336_run0 : Option (Grid 12) := box27686_16_gram336_run0Rows.map Grid.ofRows
private theorem box27686_16_gram336_run0_eq : (box27686_16_gram334_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573ba32b3a9b265b783b573a940b398987352735371a041b79497a387a390a3a983a27375a1a471a371)) = box27686_16_gram336_run0 := by decide +kernel

private theorem box27686_16_gram336_run : box27686_16_gram334_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573ba32b3a9b265b783b573a940b398987352735371a041b79497a387a390a3a983a27375a1a471a371) = box27686_16_gram336_run0 :=
  box27686_16_gram336_run0_eq

def box27686_16_gram336 : Tree 12 := .close 23 0x52b6b2a3b573ba32b3a9b265b783b573a940b398987352735371a041b79497a387a390a3a983a27375a1a471a371
private theorem box27686_16_gram336_checked : box27686_16_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram334_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram336_run (by decide +kernel)

def box27686_16_gram334 : Tree 12 := .split 19 0xb783a9408793a9839840974080738471a04184314031327087a38493a072a471a37143717031 1 10 (126123127244601) box27686_16_gram335 box27686_16_gram336
private theorem box27686_16_gram334_checked : box27686_16_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram332_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram334_run box27686_16_gram334_left_eq box27686_16_gram334_right_eq box27686_16_gram335_checked box27686_16_gram336_checked

def box27686_16_gram332 : Tree 12 := .split 0 0x0 1 7 (-103035995500933) box27686_16_gram333 box27686_16_gram334
private theorem box27686_16_gram332_checked : box27686_16_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram326_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram332_run box27686_16_gram332_left_eq box27686_16_gram332_right_eq box27686_16_gram333_checked box27686_16_gram334_checked

def box27686_16_gram326 : Tree 12 := .split 0 0x0 3 7 (-19883711533846) box27686_16_gram327 box27686_16_gram332
theorem box27686_16_gram326_checked : box27686_16_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram325_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram326_run box27686_16_gram326_left_eq box27686_16_gram326_right_eq box27686_16_gram327_checked box27686_16_gram332_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
