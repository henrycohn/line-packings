module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram1744_run : box27686_25_gram1743_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1743_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1743_left

private def box27686_25_gram1744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1743_left 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram1744_left : Option (Grid 12) := box27686_25_gram1744_leftRows.map Grid.ofRows
private theorem box27686_25_gram1744_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1743_left 0 0 1 7 (-95180821442664) false = box27686_25_gram1744_left := by decide +kernel

private def box27686_25_gram1744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1743_left 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram1744_right : Option (Grid 12) := box27686_25_gram1744_rightRows.map Grid.ofRows
private theorem box27686_25_gram1744_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1743_left 0 0 1 7 (-95180821442664) true = box27686_25_gram1744_right := by decide +kernel

private def box27686_25_gram1745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1744_left.bind (run row27686Orientation.signs 13 0x50739541321084a787a375a387a1a47154719741a17391737031))).map Grid.toRows)
private def box27686_25_gram1745_run0 : Option (Grid 12) := box27686_25_gram1745_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1745_run0_eq : (box27686_25_gram1744_left.bind (run row27686Orientation.signs 13 0x50739541321084a787a375a387a1a47154719741a17391737031)) = box27686_25_gram1745_run0 := by decide +kernel

private theorem box27686_25_gram1745_run : box27686_25_gram1744_left.bind (run row27686Orientation.signs 13 0x50739541321084a787a375a387a1a47154719741a17391737031) = box27686_25_gram1745_run0 :=
  box27686_25_gram1745_run0_eq

private def box27686_25_gram1745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1745_run0 0 0 1 10 (180679673045581) false).map Grid.toRows)
private def box27686_25_gram1745_left : Option (Grid 12) := box27686_25_gram1745_leftRows.map Grid.ofRows
private theorem box27686_25_gram1745_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1745_run0 0 0 1 10 (180679673045581) false = box27686_25_gram1745_left := by decide +kernel

private def box27686_25_gram1745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1745_run0 0 0 1 10 (180679673045581) true).map Grid.toRows)
private def box27686_25_gram1745_right : Option (Grid 12) := box27686_25_gram1745_rightRows.map Grid.ofRows
private theorem box27686_25_gram1745_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1745_run0 0 0 1 10 (180679673045581) true = box27686_25_gram1745_right := by decide +kernel

private def box27686_25_gram1746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1745_left.bind (run row27686Orientation.signs 17 0xa341a031403143a78471a341b3a843a787a381a380a3a34143a782a1a471a051a031))).map Grid.toRows)
private def box27686_25_gram1746_run0 : Option (Grid 12) := box27686_25_gram1746_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1746_run0_eq : (box27686_25_gram1745_left.bind (run row27686Orientation.signs 17 0xa341a031403143a78471a341b3a843a787a381a380a3a34143a782a1a471a051a031)) = box27686_25_gram1746_run0 := by decide +kernel

private theorem box27686_25_gram1746_run : box27686_25_gram1745_left.bind (run row27686Orientation.signs 17 0xa341a031403143a78471a341b3a843a787a381a380a3a34143a782a1a471a051a031) = box27686_25_gram1746_run0 :=
  box27686_25_gram1746_run0_eq

private def box27686_25_gram1746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1746_run0 0 0 3 7 (31491043460220) false).map Grid.toRows)
private def box27686_25_gram1746_left : Option (Grid 12) := box27686_25_gram1746_leftRows.map Grid.ofRows
private theorem box27686_25_gram1746_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1746_run0 0 0 3 7 (31491043460220) false = box27686_25_gram1746_left := by decide +kernel

private def box27686_25_gram1746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1746_run0 0 0 3 7 (31491043460220) true).map Grid.toRows)
private def box27686_25_gram1746_right : Option (Grid 12) := box27686_25_gram1746_rightRows.map Grid.ofRows
private theorem box27686_25_gram1746_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1746_run0 0 0 3 7 (31491043460220) true = box27686_25_gram1746_right := by decide +kernel

private def box27686_25_gram1747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1746_left.bind (run row27686Orientation.signs 9 0xa27332a0a273403132a0984043a787a3a273))).map Grid.toRows)
private def box27686_25_gram1747_run0 : Option (Grid 12) := box27686_25_gram1747_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1747_run0_eq : (box27686_25_gram1746_left.bind (run row27686Orientation.signs 9 0xa27332a0a273403132a0984043a787a3a273)) = box27686_25_gram1747_run0 := by decide +kernel

private theorem box27686_25_gram1747_run : box27686_25_gram1746_left.bind (run row27686Orientation.signs 9 0xa27332a0a273403132a0984043a787a3a273) = box27686_25_gram1747_run0 :=
  box27686_25_gram1747_run0_eq

private def box27686_25_gram1747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1747_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram1747_left : Option (Grid 12) := box27686_25_gram1747_leftRows.map Grid.ofRows
private theorem box27686_25_gram1747_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1747_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram1747_left := by decide +kernel

private def box27686_25_gram1747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1747_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram1747_right : Option (Grid 12) := box27686_25_gram1747_rightRows.map Grid.ofRows
private theorem box27686_25_gram1747_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1747_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram1747_right := by decide +kernel

private def box27686_25_gram1748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1747_left.bind (run row27686Orientation.signs 32 0x52b6b5735273b73232a0b2a8b265b573a27382735273ba81b781a051503132a0b7a8b398b19875a3b193ba839873a2739173537132a09740b39887a375a381a39873a273a07390735371a3414031974075a3a4714371703132a0))).map Grid.toRows)
private def box27686_25_gram1748_run0 : Option (Grid 12) := box27686_25_gram1748_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1748_run0_eq : (box27686_25_gram1747_left.bind (run row27686Orientation.signs 32 0x52b6b5735273b73232a0b2a8b265b573a27382735273ba81b781a051503132a0b7a8b398b19875a3b193ba839873a2739173537132a09740b39887a375a381a39873a273a07390735371a3414031974075a3a4714371703132a0)) = box27686_25_gram1748_run0 := by decide +kernel

private def box27686_25_gram1748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1748_run0.bind (run row27686Orientation.signs 13 0x52b6b5735273b73232a0b2a8b265b573a27382735273ba81b781))).map Grid.toRows)
private def box27686_25_gram1748_run32 : Option (Grid 12) := box27686_25_gram1748_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1748_run32_eq : (box27686_25_gram1748_run0.bind (run row27686Orientation.signs 13 0x52b6b5735273b73232a0b2a8b265b573a27382735273ba81b781)) = box27686_25_gram1748_run32 := by decide +kernel

private theorem box27686_25_gram1748_run : box27686_25_gram1747_left.bind (run row27686Orientation.signs 45 0x52b6b5735273b73232a0b2a8b265b573a27382735273ba81b781a051503132a0b7a8b398b19875a3b193ba839873a2739173537132a09740b39887a375a381a39873a273a07390735371a3414031974075a3a4714371703132a0) = box27686_25_gram1748_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b5735273b73232a0b2a8b265b573a27382735273ba81b781a051503132a0b7a8b398b19875a3b193ba839873a2739173537132a09740b39887a375a381a39873a273a07390735371a3414031974075a3a4714371703132a0 box27686_25_gram1748_run0_eq (box27686_25_gram1748_run32_eq)

def box27686_25_gram1748 : Tree 12 := .close 45 0x52b6b5735273b73232a0b2a8b265b573a27382735273ba81b781a051503132a0b7a8b398b19875a3b193ba839873a2739173537132a09740b39887a375a381a39873a273a07390735371a3414031974075a3a4714371703132a0
private theorem box27686_25_gram1748_checked : box27686_25_gram1748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1747_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1748_run (by decide +kernel)

private def box27686_25_gram1749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1747_right.bind (run row27686Orientation.signs 32 0x53b7b397b79597a3b7939573b5629571a9b8b7a8b2a852b6b375b265b793b573ba81b78197409140b7a8b3a8b2a8b398b19897a375a381a390a3ba93b193a9739873a27382735273914387a1ba815371a3414031a94097409140b3a8b39843a787a375a381a390a3b193a9739873a34140313270a940974043a7a0739143a471537143717031))).map Grid.toRows)
private def box27686_25_gram1749_run0 : Option (Grid 12) := box27686_25_gram1749_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1749_run0_eq : (box27686_25_gram1747_right.bind (run row27686Orientation.signs 32 0x53b7b397b79597a3b7939573b5629571a9b8b7a8b2a852b6b375b265b793b573ba81b78197409140b7a8b3a8b2a8b398b19897a375a381a390a3ba93b193a9739873a27382735273914387a1ba815371a3414031a94097409140b3a8b39843a787a375a381a390a3b193a9739873a34140313270a940974043a7a0739143a471537143717031)) = box27686_25_gram1749_run0 := by decide +kernel

private def box27686_25_gram1749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1749_run0.bind (run row27686Orientation.signs 32 0x53b7b397b79597a3b7939573b5629571a9b8b7a8b2a852b6b375b265b793b573ba81b78197409140b7a8b3a8b2a8b398b19897a375a381a390a3ba93b193a9739873a2738273))).map Grid.toRows)
private def box27686_25_gram1749_run32 : Option (Grid 12) := box27686_25_gram1749_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1749_run32_eq : (box27686_25_gram1749_run0.bind (run row27686Orientation.signs 32 0x53b7b397b79597a3b7939573b5629571a9b8b7a8b2a852b6b375b265b793b573ba81b78197409140b7a8b3a8b2a8b398b19897a375a381a390a3ba93b193a9739873a2738273)) = box27686_25_gram1749_run32 := by decide +kernel

private def box27686_25_gram1749_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1749_run32.bind (run row27686Orientation.signs 3 0x53b7b397b795))).map Grid.toRows)
private def box27686_25_gram1749_run64 : Option (Grid 12) := box27686_25_gram1749_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1749_run64_eq : (box27686_25_gram1749_run32.bind (run row27686Orientation.signs 3 0x53b7b397b795)) = box27686_25_gram1749_run64 := by decide +kernel

private theorem box27686_25_gram1749_run : box27686_25_gram1747_right.bind (run row27686Orientation.signs 67 0x53b7b397b79597a3b7939573b5629571a9b8b7a8b2a852b6b375b265b793b573ba81b78197409140b7a8b3a8b2a8b398b19897a375a381a390a3ba93b193a9739873a27382735273914387a1ba815371a3414031a94097409140b3a8b39843a787a375a381a390a3b193a9739873a34140313270a940974043a7a0739143a471537143717031) = box27686_25_gram1749_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x53b7b397b79597a3b7939573b5629571a9b8b7a8b2a852b6b375b265b793b573ba81b78197409140b7a8b3a8b2a8b398b19897a375a381a390a3ba93b193a9739873a27382735273914387a1ba815371a3414031a94097409140b3a8b39843a787a375a381a390a3b193a9739873a34140313270a940974043a7a0739143a471537143717031 box27686_25_gram1749_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x53b7b397b79597a3b7939573b5629571a9b8b7a8b2a852b6b375b265b793b573ba81b78197409140b7a8b3a8b2a8b398b19897a375a381a390a3ba93b193a9739873a2738273 box27686_25_gram1749_run32_eq (box27686_25_gram1749_run64_eq))

def box27686_25_gram1749 : Tree 12 := .close 67 0x53b7b397b79597a3b7939573b5629571a9b8b7a8b2a852b6b375b265b793b573ba81b78197409140b7a8b3a8b2a8b398b19897a375a381a390a3ba93b193a9739873a27382735273914387a1ba815371a3414031a94097409140b3a8b39843a787a375a381a390a3b193a9739873a34140313270a940974043a7a0739143a471537143717031
private theorem box27686_25_gram1749_checked : box27686_25_gram1749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1747_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1749_run (by decide +kernel)

def box27686_25_gram1747 : Tree 12 := .split 9 0xa27332a0a273403132a0984043a787a3a273 1 7 (-106521794291262) box27686_25_gram1748 box27686_25_gram1749
private theorem box27686_25_gram1747_checked : box27686_25_gram1747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1746_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1747_run box27686_25_gram1747_left_eq box27686_25_gram1747_right_eq box27686_25_gram1748_checked box27686_25_gram1749_checked

private def box27686_25_gram1750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1746_right.bind (run row27686Orientation.signs 27 0xa27332a0a27332a0a27332a0a273974075a35371a3415431403132a0a940b3a843a775a370a3a983a2735371a341984043a775a37031))).map Grid.toRows)
private def box27686_25_gram1750_run0 : Option (Grid 12) := box27686_25_gram1750_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1750_run0_eq : (box27686_25_gram1746_right.bind (run row27686Orientation.signs 27 0xa27332a0a27332a0a27332a0a273974075a35371a3415431403132a0a940b3a843a775a370a3a983a2735371a341984043a775a37031)) = box27686_25_gram1750_run0 := by decide +kernel

private theorem box27686_25_gram1750_run : box27686_25_gram1746_right.bind (run row27686Orientation.signs 27 0xa27332a0a27332a0a27332a0a273974075a35371a3415431403132a0a940b3a843a775a370a3a983a2735371a341984043a775a37031) = box27686_25_gram1750_run0 :=
  box27686_25_gram1750_run0_eq

private def box27686_25_gram1750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1750_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram1750_left : Option (Grid 12) := box27686_25_gram1750_leftRows.map Grid.ofRows
private theorem box27686_25_gram1750_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1750_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram1750_left := by decide +kernel

private def box27686_25_gram1750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1750_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram1750_right : Option (Grid 12) := box27686_25_gram1750_rightRows.map Grid.ofRows
private theorem box27686_25_gram1750_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1750_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram1750_right := by decide +kernel

private def box27686_25_gram1751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1750_left.bind (run row27686Orientation.signs 32 0xb9839873b3a2ba82ba32b2618261735132a0974086b9b1a8b398b19891a561a5a695a675a375a17587a396a375a381a390a370a3b193a983a97398739573a27382732173a073a65371539143635253717351a051a3417031403132a09740914063204375a175607587a375a390a3a973a2735273a07350737053a471547163715371327173517531703132a0))).map Grid.toRows)
private def box27686_25_gram1751_run0 : Option (Grid 12) := box27686_25_gram1751_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1751_run0_eq : (box27686_25_gram1750_left.bind (run row27686Orientation.signs 32 0xb9839873b3a2ba82ba32b2618261735132a0974086b9b1a8b398b19891a561a5a695a675a375a17587a396a375a381a390a370a3b193a983a97398739573a27382732173a073a65371539143635253717351a051a3417031403132a09740914063204375a175607587a375a390a3a973a2735273a07350737053a471547163715371327173517531703132a0)) = box27686_25_gram1751_run0 := by decide +kernel

private def box27686_25_gram1751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1751_run0.bind (run row27686Orientation.signs 32 0xb9839873b3a2ba82ba32b2618261735132a0974086b9b1a8b398b19891a561a5a695a675a375a17587a396a375a381a390a370a3b193a983a97398739573a27382732173a073a65371539143))).map Grid.toRows)
private def box27686_25_gram1751_run32 : Option (Grid 12) := box27686_25_gram1751_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1751_run32_eq : (box27686_25_gram1751_run0.bind (run row27686Orientation.signs 32 0xb9839873b3a2ba82ba32b2618261735132a0974086b9b1a8b398b19891a561a5a695a675a375a17587a396a375a381a390a370a3b193a983a97398739573a27382732173a073a65371539143)) = box27686_25_gram1751_run32 := by decide +kernel

private def box27686_25_gram1751_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1751_run32.bind (run row27686Orientation.signs 6 0xb9839873b3a2ba82ba32b261))).map Grid.toRows)
private def box27686_25_gram1751_run64 : Option (Grid 12) := box27686_25_gram1751_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1751_run64_eq : (box27686_25_gram1751_run32.bind (run row27686Orientation.signs 6 0xb9839873b3a2ba82ba32b261)) = box27686_25_gram1751_run64 := by decide +kernel

private theorem box27686_25_gram1751_run : box27686_25_gram1750_left.bind (run row27686Orientation.signs 70 0xb9839873b3a2ba82ba32b2618261735132a0974086b9b1a8b398b19891a561a5a695a675a375a17587a396a375a381a390a370a3b193a983a97398739573a27382732173a073a65371539143635253717351a051a3417031403132a09740914063204375a175607587a375a390a3a973a2735273a07350737053a471547163715371327173517531703132a0) = box27686_25_gram1751_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xb9839873b3a2ba82ba32b2618261735132a0974086b9b1a8b398b19891a561a5a695a675a375a17587a396a375a381a390a370a3b193a983a97398739573a27382732173a073a65371539143635253717351a051a3417031403132a09740914063204375a175607587a375a390a3a973a2735273a07350737053a471547163715371327173517531703132a0 box27686_25_gram1751_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xb9839873b3a2ba82ba32b2618261735132a0974086b9b1a8b398b19891a561a5a695a675a375a17587a396a375a381a390a370a3b193a983a97398739573a27382732173a073a65371539143 box27686_25_gram1751_run32_eq (box27686_25_gram1751_run64_eq))

def box27686_25_gram1751 : Tree 12 := .close 70 0xb9839873b3a2ba82ba32b2618261735132a0974086b9b1a8b398b19891a561a5a695a675a375a17587a396a375a381a390a370a3b193a983a97398739573a27382732173a073a65371539143635253717351a051a3417031403132a09740914063204375a175607587a375a390a3a973a2735273a07350737053a471547163715371327173517531703132a0
private theorem box27686_25_gram1751_checked : box27686_25_gram1751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1750_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1751_run (by decide +kernel)

private def box27686_25_gram1752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1750_right.bind (run row27686Orientation.signs 32 0xa152215052b6b573a273b78132a0b7a8b2a8b398b198ba93b193a9739873a27382735273a0739143ba8132a0a94097409140b3a843a787a375a381a390a3b193a973a2739143a051a3415031403132a0a94043a7a4717031))).map Grid.toRows)
private def box27686_25_gram1752_run0 : Option (Grid 12) := box27686_25_gram1752_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1752_run0_eq : (box27686_25_gram1750_right.bind (run row27686Orientation.signs 32 0xa152215052b6b573a273b78132a0b7a8b2a8b398b198ba93b193a9739873a27382735273a0739143ba8132a0a94097409140b3a843a787a375a381a390a3b193a973a2739143a051a3415031403132a0a94043a7a4717031)) = box27686_25_gram1752_run0 := by decide +kernel

private def box27686_25_gram1752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1752_run0.bind (run row27686Orientation.signs 12 0xa152215052b6b573a273b78132a0b7a8b2a8b398b198ba93))).map Grid.toRows)
private def box27686_25_gram1752_run32 : Option (Grid 12) := box27686_25_gram1752_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1752_run32_eq : (box27686_25_gram1752_run0.bind (run row27686Orientation.signs 12 0xa152215052b6b573a273b78132a0b7a8b2a8b398b198ba93)) = box27686_25_gram1752_run32 := by decide +kernel

private theorem box27686_25_gram1752_run : box27686_25_gram1750_right.bind (run row27686Orientation.signs 44 0xa152215052b6b573a273b78132a0b7a8b2a8b398b198ba93b193a9739873a27382735273a0739143ba8132a0a94097409140b3a843a787a375a381a390a3b193a973a2739143a051a3415031403132a0a94043a7a4717031) = box27686_25_gram1752_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa152215052b6b573a273b78132a0b7a8b2a8b398b198ba93b193a9739873a27382735273a0739143ba8132a0a94097409140b3a843a787a375a381a390a3b193a973a2739143a051a3415031403132a0a94043a7a4717031 box27686_25_gram1752_run0_eq (box27686_25_gram1752_run32_eq)

def box27686_25_gram1752 : Tree 12 := .close 44 0xa152215052b6b573a273b78132a0b7a8b2a8b398b198ba93b193a9739873a27382735273a0739143ba8132a0a94097409140b3a843a787a375a381a390a3b193a973a2739143a051a3415031403132a0a94043a7a4717031
private theorem box27686_25_gram1752_checked : box27686_25_gram1752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1750_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1752_run (by decide +kernel)

def box27686_25_gram1750 : Tree 12 := .split 27 0xa27332a0a27332a0a27332a0a273974075a35371a3415431403132a0a940b3a843a775a370a3a983a2735371a341984043a775a37031 1 7 (-106521794291262) box27686_25_gram1751 box27686_25_gram1752
private theorem box27686_25_gram1750_checked : box27686_25_gram1750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1746_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1750_run box27686_25_gram1750_left_eq box27686_25_gram1750_right_eq box27686_25_gram1751_checked box27686_25_gram1752_checked

def box27686_25_gram1746 : Tree 12 := .split 17 0xa341a031403143a78471a341b3a843a787a381a380a3a34143a782a1a471a051a031 3 7 (31491043460220) box27686_25_gram1747 box27686_25_gram1750
private theorem box27686_25_gram1746_checked : box27686_25_gram1746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1745_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1746_run box27686_25_gram1746_left_eq box27686_25_gram1746_right_eq box27686_25_gram1747_checked box27686_25_gram1750_checked

private def box27686_25_gram1753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1745_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_25_gram1753_run0 : Option (Grid 12) := box27686_25_gram1753_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1753_run0_eq : (box27686_25_gram1745_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_25_gram1753_run0 := by decide +kernel

private theorem box27686_25_gram1753_run : box27686_25_gram1745_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_25_gram1753_run0 :=
  box27686_25_gram1753_run0_eq

def box27686_25_gram1753 : Tree 12 := .close 1 0xa031
private theorem box27686_25_gram1753_checked : box27686_25_gram1753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1745_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1753_run (by decide +kernel)

def box27686_25_gram1745 : Tree 12 := .split 13 0x50739541321084a787a375a387a1a47154719741a17391737031 1 10 (180679673045581) box27686_25_gram1746 box27686_25_gram1753
private theorem box27686_25_gram1745_checked : box27686_25_gram1745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1744_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1745_run box27686_25_gram1745_left_eq box27686_25_gram1745_right_eq box27686_25_gram1746_checked box27686_25_gram1753_checked

private def box27686_25_gram1754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1744_right.bind (run row27686Orientation.signs 12 0x50419283827354714031327043a787a375a387a1a4717031))).map Grid.toRows)
private def box27686_25_gram1754_run0 : Option (Grid 12) := box27686_25_gram1754_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1754_run0_eq : (box27686_25_gram1744_right.bind (run row27686Orientation.signs 12 0x50419283827354714031327043a787a375a387a1a4717031)) = box27686_25_gram1754_run0 := by decide +kernel

private theorem box27686_25_gram1754_run : box27686_25_gram1744_right.bind (run row27686Orientation.signs 12 0x50419283827354714031327043a787a375a387a1a4717031) = box27686_25_gram1754_run0 :=
  box27686_25_gram1754_run0_eq

private def box27686_25_gram1754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1754_run0 0 0 1 10 (176925907698257) false).map Grid.toRows)
private def box27686_25_gram1754_left : Option (Grid 12) := box27686_25_gram1754_leftRows.map Grid.ofRows
private theorem box27686_25_gram1754_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1754_run0 0 0 1 10 (176925907698257) false = box27686_25_gram1754_left := by decide +kernel

private def box27686_25_gram1754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1754_run0 0 0 1 10 (176925907698257) true).map Grid.toRows)
private def box27686_25_gram1754_right : Option (Grid 12) := box27686_25_gram1754_rightRows.map Grid.ofRows
private theorem box27686_25_gram1754_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1754_run0 0 0 1 10 (176925907698257) true = box27686_25_gram1754_right := by decide +kernel

private def box27686_25_gram1755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1754_left.bind (run row27686Orientation.signs 5 0xa34143a7a341a471a051))).map Grid.toRows)
private def box27686_25_gram1755_run0 : Option (Grid 12) := box27686_25_gram1755_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1755_run0_eq : (box27686_25_gram1754_left.bind (run row27686Orientation.signs 5 0xa34143a7a341a471a051)) = box27686_25_gram1755_run0 := by decide +kernel

private theorem box27686_25_gram1755_run : box27686_25_gram1754_left.bind (run row27686Orientation.signs 5 0xa34143a7a341a471a051) = box27686_25_gram1755_run0 :=
  box27686_25_gram1755_run0_eq

private def box27686_25_gram1755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1755_run0 0 0 3 7 (31491043460220) false).map Grid.toRows)
private def box27686_25_gram1755_left : Option (Grid 12) := box27686_25_gram1755_leftRows.map Grid.ofRows
private theorem box27686_25_gram1755_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1755_run0 0 0 3 7 (31491043460220) false = box27686_25_gram1755_left := by decide +kernel

private def box27686_25_gram1755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1755_run0 0 0 3 7 (31491043460220) true).map Grid.toRows)
private def box27686_25_gram1755_right : Option (Grid 12) := box27686_25_gram1755_rightRows.map Grid.ofRows
private theorem box27686_25_gram1755_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1755_run0 0 0 3 7 (31491043460220) true = box27686_25_gram1755_right := by decide +kernel

private def box27686_25_gram1756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1755_left.bind (run row27686Orientation.signs 32 0x21b661a5b175b265b571a621b7a8b2a8b1a8b19861a5ba93b193a27382732173a6539143635282a1537132a0a9409840b3a884a743a7a67587a375a352a381a371a321a390a380a3a273a0738073637287a184715371a341a431a0317031403132a0a94084a743a787a375a381a371a3a273a073a4715371a341a431703132a043a775a371a3a273a0737031))).map Grid.toRows)
private def box27686_25_gram1756_run0 : Option (Grid 12) := box27686_25_gram1756_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1756_run0_eq : (box27686_25_gram1755_left.bind (run row27686Orientation.signs 32 0x21b661a5b175b265b571a621b7a8b2a8b1a8b19861a5ba93b193a27382732173a6539143635282a1537132a0a9409840b3a884a743a7a67587a375a352a381a371a321a390a380a3a273a0738073637287a184715371a341a431a0317031403132a0a94084a743a787a375a381a371a3a273a073a4715371a341a431703132a043a775a371a3a273a0737031)) = box27686_25_gram1756_run0 := by decide +kernel

private def box27686_25_gram1756_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1756_run0.bind (run row27686Orientation.signs 32 0x21b661a5b175b265b571a621b7a8b2a8b1a8b19861a5ba93b193a27382732173a6539143635282a1537132a0a9409840b3a884a743a7a67587a375a352a381a371a321a390a380a3a273a073))).map Grid.toRows)
private def box27686_25_gram1756_run32 : Option (Grid 12) := box27686_25_gram1756_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1756_run32_eq : (box27686_25_gram1756_run0.bind (run row27686Orientation.signs 32 0x21b661a5b175b265b571a621b7a8b2a8b1a8b19861a5ba93b193a27382732173a6539143635282a1537132a0a9409840b3a884a743a7a67587a375a352a381a371a321a390a380a3a273a073)) = box27686_25_gram1756_run32 := by decide +kernel

private def box27686_25_gram1756_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1756_run32.bind (run row27686Orientation.signs 6 0x21b661a5b175b265b571a621))).map Grid.toRows)
private def box27686_25_gram1756_run64 : Option (Grid 12) := box27686_25_gram1756_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1756_run64_eq : (box27686_25_gram1756_run32.bind (run row27686Orientation.signs 6 0x21b661a5b175b265b571a621)) = box27686_25_gram1756_run64 := by decide +kernel

private theorem box27686_25_gram1756_run : box27686_25_gram1755_left.bind (run row27686Orientation.signs 70 0x21b661a5b175b265b571a621b7a8b2a8b1a8b19861a5ba93b193a27382732173a6539143635282a1537132a0a9409840b3a884a743a7a67587a375a352a381a371a321a390a380a3a273a0738073637287a184715371a341a431a0317031403132a0a94084a743a787a375a381a371a3a273a073a4715371a341a431703132a043a775a371a3a273a0737031) = box27686_25_gram1756_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x21b661a5b175b265b571a621b7a8b2a8b1a8b19861a5ba93b193a27382732173a6539143635282a1537132a0a9409840b3a884a743a7a67587a375a352a381a371a321a390a380a3a273a0738073637287a184715371a341a431a0317031403132a0a94084a743a787a375a381a371a3a273a073a4715371a341a431703132a043a775a371a3a273a0737031 box27686_25_gram1756_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x21b661a5b175b265b571a621b7a8b2a8b1a8b19861a5ba93b193a27382732173a6539143635282a1537132a0a9409840b3a884a743a7a67587a375a352a381a371a321a390a380a3a273a073 box27686_25_gram1756_run32_eq (box27686_25_gram1756_run64_eq))

def box27686_25_gram1756 : Tree 12 := .close 70 0x21b661a5b175b265b571a621b7a8b2a8b1a8b19861a5ba93b193a27382732173a6539143635282a1537132a0a9409840b3a884a743a7a67587a375a352a381a371a321a390a380a3a273a0738073637287a184715371a341a431a0317031403132a0a94084a743a787a375a381a371a3a273a073a4715371a341a431703132a043a775a371a3a273a0737031
private theorem box27686_25_gram1756_checked : box27686_25_gram1756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1755_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1756_run (by decide +kernel)

private def box27686_25_gram1757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1755_right.bind (run row27686Orientation.signs 20 0xa27370a2ba8132a0914090a3b193a27332a0a940b3a881a3a2739143a341a03143a7a341403143a7))).map Grid.toRows)
private def box27686_25_gram1757_run0 : Option (Grid 12) := box27686_25_gram1757_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1757_run0_eq : (box27686_25_gram1755_right.bind (run row27686Orientation.signs 20 0xa27370a2ba8132a0914090a3b193a27332a0a940b3a881a3a2739143a341a03143a7a341403143a7)) = box27686_25_gram1757_run0 := by decide +kernel

private theorem box27686_25_gram1757_run : box27686_25_gram1755_right.bind (run row27686Orientation.signs 20 0xa27370a2ba8132a0914090a3b193a27332a0a940b3a881a3a2739143a341a03143a7a341403143a7) = box27686_25_gram1757_run0 :=
  box27686_25_gram1757_run0_eq

private def box27686_25_gram1757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1757_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram1757_left : Option (Grid 12) := box27686_25_gram1757_leftRows.map Grid.ofRows
private theorem box27686_25_gram1757_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1757_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram1757_left := by decide +kernel

private def box27686_25_gram1757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1757_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram1757_right : Option (Grid 12) := box27686_25_gram1757_rightRows.map Grid.ofRows
private theorem box27686_25_gram1757_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1757_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram1757_right := by decide +kernel

private def box27686_25_gram1758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1757_left.bind (run row27686Orientation.signs 32 0x52b65273b562b5715371b7a8b2a8b19852b6b17582735273914387a1ba81b781b57132a09840b7a8b2a8b1a8b19843a787a375a381a390a380a3ba938493b193a9739873a27382738073914387a184715371a341a031403132a0a940984097409140b3a843a797a387a381a390a3a3414031a94084a743a775a38073a4717031))).map Grid.toRows)
private def box27686_25_gram1758_run0 : Option (Grid 12) := box27686_25_gram1758_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1758_run0_eq : (box27686_25_gram1757_left.bind (run row27686Orientation.signs 32 0x52b65273b562b5715371b7a8b2a8b19852b6b17582735273914387a1ba81b781b57132a09840b7a8b2a8b1a8b19843a787a375a381a390a380a3ba938493b193a9739873a27382738073914387a184715371a341a031403132a0a940984097409140b3a843a797a387a381a390a3a3414031a94084a743a775a38073a4717031)) = box27686_25_gram1758_run0 := by decide +kernel

private def box27686_25_gram1758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1758_run0.bind (run row27686Orientation.signs 32 0x52b65273b562b5715371b7a8b2a8b19852b6b17582735273914387a1ba81b781b57132a09840b7a8b2a8b1a8b19843a787a375a381a390a380a3ba938493b193))).map Grid.toRows)
private def box27686_25_gram1758_run32 : Option (Grid 12) := box27686_25_gram1758_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1758_run32_eq : (box27686_25_gram1758_run0.bind (run row27686Orientation.signs 32 0x52b65273b562b5715371b7a8b2a8b19852b6b17582735273914387a1ba81b781b57132a09840b7a8b2a8b1a8b19843a787a375a381a390a380a3ba938493b193)) = box27686_25_gram1758_run32 := by decide +kernel

private theorem box27686_25_gram1758_run : box27686_25_gram1757_left.bind (run row27686Orientation.signs 64 0x52b65273b562b5715371b7a8b2a8b19852b6b17582735273914387a1ba81b781b57132a09840b7a8b2a8b1a8b19843a787a375a381a390a380a3ba938493b193a9739873a27382738073914387a184715371a341a031403132a0a940984097409140b3a843a797a387a381a390a3a3414031a94084a743a775a38073a4717031) = box27686_25_gram1758_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x52b65273b562b5715371b7a8b2a8b19852b6b17582735273914387a1ba81b781b57132a09840b7a8b2a8b1a8b19843a787a375a381a390a380a3ba938493b193a9739873a27382738073914387a184715371a341a031403132a0a940984097409140b3a843a797a387a381a390a3a3414031a94084a743a775a38073a4717031 box27686_25_gram1758_run0_eq (box27686_25_gram1758_run32_eq)

def box27686_25_gram1758 : Tree 12 := .close 64 0x52b65273b562b5715371b7a8b2a8b19852b6b17582735273914387a1ba81b781b57132a09840b7a8b2a8b1a8b19843a787a375a381a390a380a3ba938493b193a9739873a27382738073914387a184715371a341a031403132a0a940984097409140b3a843a797a387a381a390a3a3414031a94084a743a775a38073a4717031
private theorem box27686_25_gram1758_checked : box27686_25_gram1758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1757_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1758_run (by decide +kernel)

private def box27686_25_gram1759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1757_right.bind (run row27686Orientation.signs 32 0x61b8b19898b661a5a67575a381a39143b1629671a341a6218621762198409740914086b9b2a843a76175b26597a396a375a381a321a390a380a3ba93b573a273827352732173a653914370a2769296726352b78184715371a341a031403132a0a9409840974043a761a5a675b37597a387a375a392a381a390a380a3b193a2735273a0739143637282a1b7815371a341403132a0a9409140b7a884a743a775a390a3b193a0738073914376a287a1a4716371537143717031))).map Grid.toRows)
private def box27686_25_gram1759_run0 : Option (Grid 12) := box27686_25_gram1759_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1759_run0_eq : (box27686_25_gram1757_right.bind (run row27686Orientation.signs 32 0x61b8b19898b661a5a67575a381a39143b1629671a341a6218621762198409740914086b9b2a843a76175b26597a396a375a381a321a390a380a3ba93b573a273827352732173a653914370a2769296726352b78184715371a341a031403132a0a9409840974043a761a5a675b37597a387a375a392a381a390a380a3b193a2735273a0739143637282a1b7815371a341403132a0a9409140b7a884a743a775a390a3b193a0738073914376a287a1a4716371537143717031)) = box27686_25_gram1759_run0 := by decide +kernel

private def box27686_25_gram1759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1759_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b661a5a67575a381a39143b1629671a341a6218621762198409740914086b9b2a843a76175b26597a396a375a381a321a390a380a3ba93b573a273827352732173a653914370a2769296726352b78184715371a341a031403132a0a9409840974043a761a5a675b37597a387a375a392a381a3))).map Grid.toRows)
private def box27686_25_gram1759_run32 : Option (Grid 12) := box27686_25_gram1759_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1759_run32_eq : (box27686_25_gram1759_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b661a5a67575a381a39143b1629671a341a6218621762198409740914086b9b2a843a76175b26597a396a375a381a321a390a380a3ba93b573a273827352732173a653914370a2769296726352b78184715371a341a031403132a0a9409840974043a761a5a675b37597a387a375a392a381a3)) = box27686_25_gram1759_run32 := by decide +kernel

private def box27686_25_gram1759_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1759_run32.bind (run row27686Orientation.signs 28 0x61b8b19898b661a5a67575a381a39143b1629671a341a6218621762198409740914086b9b2a843a76175b26597a396a375a381a321a390a3))).map Grid.toRows)
private def box27686_25_gram1759_run64 : Option (Grid 12) := box27686_25_gram1759_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1759_run64_eq : (box27686_25_gram1759_run32.bind (run row27686Orientation.signs 28 0x61b8b19898b661a5a67575a381a39143b1629671a341a6218621762198409740914086b9b2a843a76175b26597a396a375a381a321a390a3)) = box27686_25_gram1759_run64 := by decide +kernel

private theorem box27686_25_gram1759_run : box27686_25_gram1757_right.bind (run row27686Orientation.signs 92 0x61b8b19898b661a5a67575a381a39143b1629671a341a6218621762198409740914086b9b2a843a76175b26597a396a375a381a321a390a380a3ba93b573a273827352732173a653914370a2769296726352b78184715371a341a031403132a0a9409840974043a761a5a675b37597a387a375a392a381a390a380a3b193a2735273a0739143637282a1b7815371a341403132a0a9409140b7a884a743a775a390a3b193a0738073914376a287a1a4716371537143717031) = box27686_25_gram1759_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0x61b8b19898b661a5a67575a381a39143b1629671a341a6218621762198409740914086b9b2a843a76175b26597a396a375a381a321a390a380a3ba93b573a273827352732173a653914370a2769296726352b78184715371a341a031403132a0a9409840974043a761a5a675b37597a387a375a392a381a390a380a3b193a2735273a0739143637282a1b7815371a341403132a0a9409140b7a884a743a775a390a3b193a0738073914376a287a1a4716371537143717031 box27686_25_gram1759_run0_eq (run_from_eq row27686Orientation.signs 32 28 0x61b8b19898b661a5a67575a381a39143b1629671a341a6218621762198409740914086b9b2a843a76175b26597a396a375a381a321a390a380a3ba93b573a273827352732173a653914370a2769296726352b78184715371a341a031403132a0a9409840974043a761a5a675b37597a387a375a392a381a3 box27686_25_gram1759_run32_eq (box27686_25_gram1759_run64_eq))

def box27686_25_gram1759 : Tree 12 := .close 92 0x61b8b19898b661a5a67575a381a39143b1629671a341a6218621762198409740914086b9b2a843a76175b26597a396a375a381a321a390a380a3ba93b573a273827352732173a653914370a2769296726352b78184715371a341a031403132a0a9409840974043a761a5a675b37597a387a375a392a381a390a380a3b193a2735273a0739143637282a1b7815371a341403132a0a9409140b7a884a743a775a390a3b193a0738073914376a287a1a4716371537143717031
private theorem box27686_25_gram1759_checked : box27686_25_gram1759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1757_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1759_run (by decide +kernel)

def box27686_25_gram1757 : Tree 12 := .split 20 0xa27370a2ba8132a0914090a3b193a27332a0a940b3a881a3a2739143a341a03143a7a341403143a7 1 7 (-83839848594067) box27686_25_gram1758 box27686_25_gram1759
private theorem box27686_25_gram1757_checked : box27686_25_gram1757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1755_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1757_run box27686_25_gram1757_left_eq box27686_25_gram1757_right_eq box27686_25_gram1758_checked box27686_25_gram1759_checked

def box27686_25_gram1755 : Tree 12 := .split 5 0xa34143a7a341a471a051 3 7 (31491043460220) box27686_25_gram1756 box27686_25_gram1757
private theorem box27686_25_gram1755_checked : box27686_25_gram1755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1754_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1755_run box27686_25_gram1755_left_eq box27686_25_gram1755_right_eq box27686_25_gram1756_checked box27686_25_gram1757_checked

private def box27686_25_gram1760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1754_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_25_gram1760_run0 : Option (Grid 12) := box27686_25_gram1760_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1760_run0_eq : (box27686_25_gram1754_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_25_gram1760_run0 := by decide +kernel

private theorem box27686_25_gram1760_run : box27686_25_gram1754_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_25_gram1760_run0 :=
  box27686_25_gram1760_run0_eq

def box27686_25_gram1760 : Tree 12 := .close 1 0xa031
private theorem box27686_25_gram1760_checked : box27686_25_gram1760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1754_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1760_run (by decide +kernel)

def box27686_25_gram1754 : Tree 12 := .split 12 0x50419283827354714031327043a787a375a387a1a4717031 1 10 (176925907698257) box27686_25_gram1755 box27686_25_gram1760
private theorem box27686_25_gram1754_checked : box27686_25_gram1754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1744_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1754_run box27686_25_gram1754_left_eq box27686_25_gram1754_right_eq box27686_25_gram1755_checked box27686_25_gram1760_checked

def box27686_25_gram1744 : Tree 12 := .split 0 0x0 1 7 (-95180821442664) box27686_25_gram1745 box27686_25_gram1754
theorem box27686_25_gram1744_checked : box27686_25_gram1744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1743_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1744_run box27686_25_gram1744_left_eq box27686_25_gram1744_right_eq box27686_25_gram1745_checked box27686_25_gram1754_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
