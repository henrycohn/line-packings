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
private def box27686_31_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram308_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_31_gram309_run0 : Option (Grid 12) := box27686_31_gram309_run0Rows.map Grid.ofRows
private theorem box27686_31_gram309_run0_eq : (box27686_31_gram308_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_31_gram309_run0 := by decide +kernel

private theorem box27686_31_gram309_run : box27686_31_gram308_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_31_gram309_run0 :=
  box27686_31_gram309_run0_eq

private def box27686_31_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram309_run0 0 0 1 10 (97653386698533) false).map Grid.toRows)
private def box27686_31_gram309_left : Option (Grid 12) := box27686_31_gram309_leftRows.map Grid.ofRows
private theorem box27686_31_gram309_left_eq : splitChild? row27686Orientation.signs box27686_31_gram309_run0 0 0 1 10 (97653386698533) false = box27686_31_gram309_left := by decide +kernel

private def box27686_31_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram309_run0 0 0 1 10 (97653386698533) true).map Grid.toRows)
private def box27686_31_gram309_right : Option (Grid 12) := box27686_31_gram309_rightRows.map Grid.ofRows
private theorem box27686_31_gram309_right_eq : splitChild? row27686Orientation.signs box27686_31_gram309_run0 0 0 1 10 (97653386698533) true = box27686_31_gram309_right := by decide +kernel

private def box27686_31_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram309_left.bind (run row27686Orientation.signs 32 0x71a881a77184817487a18741817487a1817387a184a187418173874184939840849384a1987184719741403184738073914387a14371437587a354a1a471a371))).map Grid.toRows)
private def box27686_31_gram310_run0 : Option (Grid 12) := box27686_31_gram310_run0Rows.map Grid.ofRows
private theorem box27686_31_gram310_run0_eq : (box27686_31_gram309_left.bind (run row27686Orientation.signs 32 0x71a881a77184817487a18741817487a1817387a184a187418173874184939840849384a1987184719741403184738073914387a14371437587a354a1a471a371)) = box27686_31_gram310_run0 := by decide +kernel

private theorem box27686_31_gram310_run : box27686_31_gram309_left.bind (run row27686Orientation.signs 32 0x71a881a77184817487a18741817487a1817387a184a187418173874184939840849384a1987184719741403184738073914387a14371437587a354a1a471a371) = box27686_31_gram310_run0 :=
  box27686_31_gram310_run0_eq

def box27686_31_gram310 : Tree 12 := .close 32 0x71a881a77184817487a18741817487a1817387a184a187418173874184939840849384a1987184719741403184738073914387a14371437587a354a1a471a371
private theorem box27686_31_gram310_checked : box27686_31_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram309_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram310_run (by decide +kernel)

private def box27686_31_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram309_right.bind (run row27686Orientation.signs 7 0x9741403191434371437554a1a471))).map Grid.toRows)
private def box27686_31_gram311_run0 : Option (Grid 12) := box27686_31_gram311_run0Rows.map Grid.ofRows
private theorem box27686_31_gram311_run0_eq : (box27686_31_gram309_right.bind (run row27686Orientation.signs 7 0x9741403191434371437554a1a471)) = box27686_31_gram311_run0 := by decide +kernel

private theorem box27686_31_gram311_run : box27686_31_gram309_right.bind (run row27686Orientation.signs 7 0x9741403191434371437554a1a471) = box27686_31_gram311_run0 :=
  box27686_31_gram311_run0_eq

private def box27686_31_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram311_run0 0 0 3 7 (-36345323343147) false).map Grid.toRows)
private def box27686_31_gram311_left : Option (Grid 12) := box27686_31_gram311_leftRows.map Grid.ofRows
private theorem box27686_31_gram311_left_eq : splitChild? row27686Orientation.signs box27686_31_gram311_run0 0 0 3 7 (-36345323343147) false = box27686_31_gram311_left := by decide +kernel

private def box27686_31_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram311_run0 0 0 3 7 (-36345323343147) true).map Grid.toRows)
private def box27686_31_gram311_right : Option (Grid 12) := box27686_31_gram311_rightRows.map Grid.ofRows
private theorem box27686_31_gram311_right_eq : splitChild? row27686Orientation.signs box27686_31_gram311_run0 0 0 3 7 (-36345323343147) true = box27686_31_gram311_right := by decide +kernel

private theorem box27686_31_gram312_run : box27686_31_gram311_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram311_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram311_left

private def box27686_31_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram311_left 0 0 1 7 (-108857933793625) false).map Grid.toRows)
private def box27686_31_gram312_left : Option (Grid 12) := box27686_31_gram312_leftRows.map Grid.ofRows
private theorem box27686_31_gram312_left_eq : splitChild? row27686Orientation.signs box27686_31_gram311_left 0 0 1 7 (-108857933793625) false = box27686_31_gram312_left := by decide +kernel

private def box27686_31_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram311_left 0 0 1 7 (-108857933793625) true).map Grid.toRows)
private def box27686_31_gram312_right : Option (Grid 12) := box27686_31_gram312_rightRows.map Grid.ofRows
private theorem box27686_31_gram312_right_eq : splitChild? row27686Orientation.signs box27686_31_gram311_left 0 0 1 7 (-108857933793625) true = box27686_31_gram312_right := by decide +kernel

private def box27686_31_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram312_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_31_gram313_run0 : Option (Grid 12) := box27686_31_gram313_run0Rows.map Grid.ofRows
private theorem box27686_31_gram313_run0_eq : (box27686_31_gram312_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_31_gram313_run0 := by decide +kernel

private theorem box27686_31_gram313_run : box27686_31_gram312_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_31_gram313_run0 :=
  box27686_31_gram313_run0_eq

def box27686_31_gram313 : Tree 12 := .close 2 0x71434371
private theorem box27686_31_gram313_checked : box27686_31_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram312_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram313_run (by decide +kernel)

private def box27686_31_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram312_right.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_31_gram314_run0 : Option (Grid 12) := box27686_31_gram314_run0Rows.map Grid.ofRows
private theorem box27686_31_gram314_run0_eq : (box27686_31_gram312_right.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_31_gram314_run0 := by decide +kernel

private theorem box27686_31_gram314_run : box27686_31_gram312_right.bind (run row27686Orientation.signs 2 0x71434371) = box27686_31_gram314_run0 :=
  box27686_31_gram314_run0_eq

def box27686_31_gram314 : Tree 12 := .close 2 0x71434371
private theorem box27686_31_gram314_checked : box27686_31_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram312_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram314_run (by decide +kernel)

def box27686_31_gram312 : Tree 12 := .split 0 0x0 1 7 (-108857933793625) box27686_31_gram313 box27686_31_gram314
private theorem box27686_31_gram312_checked : box27686_31_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram311_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram312_run box27686_31_gram312_left_eq box27686_31_gram312_right_eq box27686_31_gram313_checked box27686_31_gram314_checked

private theorem box27686_31_gram315_run : box27686_31_gram311_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram311_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram311_right

private def box27686_31_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram311_right 0 0 1 7 (-108857933793625) false).map Grid.toRows)
private def box27686_31_gram315_left : Option (Grid 12) := box27686_31_gram315_leftRows.map Grid.ofRows
private theorem box27686_31_gram315_left_eq : splitChild? row27686Orientation.signs box27686_31_gram311_right 0 0 1 7 (-108857933793625) false = box27686_31_gram315_left := by decide +kernel

private def box27686_31_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram311_right 0 0 1 7 (-108857933793625) true).map Grid.toRows)
private def box27686_31_gram315_right : Option (Grid 12) := box27686_31_gram315_rightRows.map Grid.ofRows
private theorem box27686_31_gram315_right_eq : splitChild? row27686Orientation.signs box27686_31_gram311_right 0 0 1 7 (-108857933793625) true = box27686_31_gram315_right := by decide +kernel

private def box27686_31_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram315_left.bind (run row27686Orientation.signs 15 0x71a881a7817487a387938493a37173a887939871974087a3a37143717031))).map Grid.toRows)
private def box27686_31_gram316_run0 : Option (Grid 12) := box27686_31_gram316_run0Rows.map Grid.ofRows
private theorem box27686_31_gram316_run0_eq : (box27686_31_gram315_left.bind (run row27686Orientation.signs 15 0x71a881a7817487a387938493a37173a887939871974087a3a37143717031)) = box27686_31_gram316_run0 := by decide +kernel

private theorem box27686_31_gram316_run : box27686_31_gram315_left.bind (run row27686Orientation.signs 15 0x71a881a7817487a387938493a37173a887939871974087a3a37143717031) = box27686_31_gram316_run0 :=
  box27686_31_gram316_run0_eq

def box27686_31_gram316 : Tree 12 := .close 15 0x71a881a7817487a387938493a37173a887939871974087a3a37143717031
private theorem box27686_31_gram316_checked : box27686_31_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram315_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram316_run (by decide +kernel)

private def box27686_31_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram315_right.bind (run row27686Orientation.signs 29 0x80418793849398739173a9409840974087938493a98380739043987184715371a04140313270974087a384939143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram317_run0 : Option (Grid 12) := box27686_31_gram317_run0Rows.map Grid.ofRows
private theorem box27686_31_gram317_run0_eq : (box27686_31_gram315_right.bind (run row27686Orientation.signs 29 0x80418793849398739173a9409840974087938493a98380739043987184715371a04140313270974087a384939143a07275a1a471a37143717031)) = box27686_31_gram317_run0 := by decide +kernel

private theorem box27686_31_gram317_run : box27686_31_gram315_right.bind (run row27686Orientation.signs 29 0x80418793849398739173a9409840974087938493a98380739043987184715371a04140313270974087a384939143a07275a1a471a37143717031) = box27686_31_gram317_run0 :=
  box27686_31_gram317_run0_eq

private def box27686_31_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram317_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram317_left : Option (Grid 12) := box27686_31_gram317_leftRows.map Grid.ofRows
private theorem box27686_31_gram317_left_eq : splitChild? row27686Orientation.signs box27686_31_gram317_run0 0 0 1 10 (108857933793623) false = box27686_31_gram317_left := by decide +kernel

private def box27686_31_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram317_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram317_right : Option (Grid 12) := box27686_31_gram317_rightRows.map Grid.ofRows
private theorem box27686_31_gram317_right_eq : splitChild? row27686Orientation.signs box27686_31_gram317_run0 0 0 1 10 (108857933793623) true = box27686_31_gram317_right := by decide +kernel

private def box27686_31_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram317_left.bind (run row27686Orientation.signs 14 0xa084a083807387a184a173a880a4a094a983817387a184a1a471a371))).map Grid.toRows)
private def box27686_31_gram318_run0 : Option (Grid 12) := box27686_31_gram318_run0Rows.map Grid.ofRows
private theorem box27686_31_gram318_run0_eq : (box27686_31_gram317_left.bind (run row27686Orientation.signs 14 0xa084a083807387a184a173a880a4a094a983817387a184a1a471a371)) = box27686_31_gram318_run0 := by decide +kernel

private theorem box27686_31_gram318_run : box27686_31_gram317_left.bind (run row27686Orientation.signs 14 0xa084a083807387a184a173a880a4a094a983817387a184a1a471a371) = box27686_31_gram318_run0 :=
  box27686_31_gram318_run0_eq

def box27686_31_gram318 : Tree 12 := .close 14 0xa084a083807387a184a173a880a4a094a983817387a184a1a471a371
private theorem box27686_31_gram318_checked : box27686_31_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram317_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram318_run (by decide +kernel)

private def box27686_31_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram317_right.bind (run row27686Orientation.signs 32 0xba95ba85a9859574ba939783b573b7817581857187518741a94085b995b8b398b3759873b5738173b352b73287a185a1b78185718741a041b398b1a5b2659873b5738173b352b73287a1ba818741b7a8b398b198b2659873b573817387a1ba81b7818741b7a8b398b1989873817387a1ba818741b198817384a18741b193817384a18741b39887a3a98398739573527381739571847154715371a341914087a395a390a3a98375a1a471a371a341))).map Grid.toRows)
private def box27686_31_gram319_run0 : Option (Grid 12) := box27686_31_gram319_run0Rows.map Grid.ofRows
private theorem box27686_31_gram319_run0_eq : (box27686_31_gram317_right.bind (run row27686Orientation.signs 32 0xba95ba85a9859574ba939783b573b7817581857187518741a94085b995b8b398b3759873b5738173b352b73287a185a1b78185718741a041b398b1a5b2659873b5738173b352b73287a1ba818741b7a8b398b198b2659873b573817387a1ba81b7818741b7a8b398b1989873817387a1ba818741b198817384a18741b193817384a18741b39887a3a98398739573527381739571847154715371a341914087a395a390a3a98375a1a471a371a341)) = box27686_31_gram319_run0 := by decide +kernel

private def box27686_31_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram319_run0.bind (run row27686Orientation.signs 32 0xba95ba85a9859574ba939783b573b7817581857187518741a94085b995b8b398b3759873b5738173b352b73287a185a1b78185718741a041b398b1a5b2659873b5738173b352b73287a1ba818741b7a8b398b198b2659873b573817387a1ba81b7818741b7a8b398b19898738173))).map Grid.toRows)
private def box27686_31_gram319_run32 : Option (Grid 12) := box27686_31_gram319_run32Rows.map Grid.ofRows
private theorem box27686_31_gram319_run32_eq : (box27686_31_gram319_run0.bind (run row27686Orientation.signs 32 0xba95ba85a9859574ba939783b573b7817581857187518741a94085b995b8b398b3759873b5738173b352b73287a185a1b78185718741a041b398b1a5b2659873b5738173b352b73287a1ba818741b7a8b398b198b2659873b573817387a1ba81b7818741b7a8b398b19898738173)) = box27686_31_gram319_run32 := by decide +kernel

private def box27686_31_gram319_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram319_run32.bind (run row27686Orientation.signs 23 0xba95ba85a9859574ba939783b573b7817581857187518741a94085b995b8b398b3759873b5738173b352b73287a1))).map Grid.toRows)
private def box27686_31_gram319_run64 : Option (Grid 12) := box27686_31_gram319_run64Rows.map Grid.ofRows
private theorem box27686_31_gram319_run64_eq : (box27686_31_gram319_run32.bind (run row27686Orientation.signs 23 0xba95ba85a9859574ba939783b573b7817581857187518741a94085b995b8b398b3759873b5738173b352b73287a1)) = box27686_31_gram319_run64 := by decide +kernel

private theorem box27686_31_gram319_run : box27686_31_gram317_right.bind (run row27686Orientation.signs 87 0xba95ba85a9859574ba939783b573b7817581857187518741a94085b995b8b398b3759873b5738173b352b73287a185a1b78185718741a041b398b1a5b2659873b5738173b352b73287a1ba818741b7a8b398b198b2659873b573817387a1ba81b7818741b7a8b398b1989873817387a1ba818741b198817384a18741b193817384a18741b39887a3a98398739573527381739571847154715371a341914087a395a390a3a98375a1a471a371a341) = box27686_31_gram319_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0xba95ba85a9859574ba939783b573b7817581857187518741a94085b995b8b398b3759873b5738173b352b73287a185a1b78185718741a041b398b1a5b2659873b5738173b352b73287a1ba818741b7a8b398b198b2659873b573817387a1ba81b7818741b7a8b398b1989873817387a1ba818741b198817384a18741b193817384a18741b39887a3a98398739573527381739571847154715371a341914087a395a390a3a98375a1a471a371a341 box27686_31_gram319_run0_eq (run_from_eq row27686Orientation.signs 32 23 0xba95ba85a9859574ba939783b573b7817581857187518741a94085b995b8b398b3759873b5738173b352b73287a185a1b78185718741a041b398b1a5b2659873b5738173b352b73287a1ba818741b7a8b398b198b2659873b573817387a1ba81b7818741b7a8b398b19898738173 box27686_31_gram319_run32_eq (box27686_31_gram319_run64_eq))

def box27686_31_gram319 : Tree 12 := .close 87 0xba95ba85a9859574ba939783b573b7817581857187518741a94085b995b8b398b3759873b5738173b352b73287a185a1b78185718741a041b398b1a5b2659873b5738173b352b73287a1ba818741b7a8b398b198b2659873b573817387a1ba81b7818741b7a8b398b1989873817387a1ba818741b198817384a18741b193817384a18741b39887a3a98398739573527381739571847154715371a341914087a395a390a3a98375a1a471a371a341
private theorem box27686_31_gram319_checked : box27686_31_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram317_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram319_run (by decide +kernel)

def box27686_31_gram317 : Tree 12 := .split 29 0x80418793849398739173a9409840974087938493a98380739043987184715371a04140313270974087a384939143a07275a1a471a37143717031 1 10 (108857933793623) box27686_31_gram318 box27686_31_gram319
private theorem box27686_31_gram317_checked : box27686_31_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram315_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram317_run box27686_31_gram317_left_eq box27686_31_gram317_right_eq box27686_31_gram318_checked box27686_31_gram319_checked

def box27686_31_gram315 : Tree 12 := .split 0 0x0 1 7 (-108857933793625) box27686_31_gram316 box27686_31_gram317
private theorem box27686_31_gram315_checked : box27686_31_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram311_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram315_run box27686_31_gram315_left_eq box27686_31_gram315_right_eq box27686_31_gram316_checked box27686_31_gram317_checked

def box27686_31_gram311 : Tree 12 := .split 7 0x9741403191434371437554a1a471 3 7 (-36345323343147) box27686_31_gram312 box27686_31_gram315
private theorem box27686_31_gram311_checked : box27686_31_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram309_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram311_run box27686_31_gram311_left_eq box27686_31_gram311_right_eq box27686_31_gram312_checked box27686_31_gram315_checked

def box27686_31_gram309 : Tree 12 := .split 1 0x7031 1 10 (97653386698533) box27686_31_gram310 box27686_31_gram311
theorem box27686_31_gram309_checked : box27686_31_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram308_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram309_run box27686_31_gram309_left_eq box27686_31_gram309_right_eq box27686_31_gram310_checked box27686_31_gram311_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
