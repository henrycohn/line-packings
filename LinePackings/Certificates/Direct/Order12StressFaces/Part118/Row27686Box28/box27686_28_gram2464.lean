module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram2464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2463_left.bind (run row27686Orientation.signs 22 0x32a061a5a273a653635232a0a273527376a232a075a3a27363725371a031321075a32173a072a37170312130))).map Grid.toRows)
private def box27686_28_gram2464_run0 : Option (Grid 12) := box27686_28_gram2464_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2464_run0_eq : (box27686_28_gram2463_left.bind (run row27686Orientation.signs 22 0x32a061a5a273a653635232a0a273527376a232a075a3a27363725371a031321075a32173a072a37170312130)) = box27686_28_gram2464_run0 := by decide +kernel

private theorem box27686_28_gram2464_run : box27686_28_gram2463_left.bind (run row27686Orientation.signs 22 0x32a061a5a273a653635232a0a273527376a232a075a3a27363725371a031321075a32173a072a37170312130) = box27686_28_gram2464_run0 :=
  box27686_28_gram2464_run0_eq

private def box27686_28_gram2464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2464_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram2464_left : Option (Grid 12) := box27686_28_gram2464_leftRows.map Grid.ofRows
private theorem box27686_28_gram2464_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2464_run0 0 0 1 10 (152780222060810) false = box27686_28_gram2464_left := by decide +kernel

private def box27686_28_gram2464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2464_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram2464_right : Option (Grid 12) := box27686_28_gram2464_rightRows.map Grid.ofRows
private theorem box27686_28_gram2464_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2464_run0 0 0 1 10 (152780222060810) true = box27686_28_gram2464_right := by decide +kernel

private def box27686_28_gram2465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2464_left.bind (run row27686Orientation.signs 12 0x213061a52173a6536352527332a043a775a154a1a471a031))).map Grid.toRows)
private def box27686_28_gram2465_run0 : Option (Grid 12) := box27686_28_gram2465_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2465_run0_eq : (box27686_28_gram2464_left.bind (run row27686Orientation.signs 12 0x213061a52173a6536352527332a043a775a154a1a471a031)) = box27686_28_gram2465_run0 := by decide +kernel

private theorem box27686_28_gram2465_run : box27686_28_gram2464_left.bind (run row27686Orientation.signs 12 0x213061a52173a6536352527332a043a775a154a1a471a031) = box27686_28_gram2465_run0 :=
  box27686_28_gram2465_run0_eq

private def box27686_28_gram2465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2465_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram2465_left : Option (Grid 12) := box27686_28_gram2465_leftRows.map Grid.ofRows
private theorem box27686_28_gram2465_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2465_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram2465_left := by decide +kernel

private def box27686_28_gram2465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2465_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram2465_right : Option (Grid 12) := box27686_28_gram2465_rightRows.map Grid.ofRows
private theorem box27686_28_gram2465_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2465_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram2465_right := by decide +kernel

private theorem box27686_28_gram2466_run : box27686_28_gram2465_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2465_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2465_left

private def box27686_28_gram2466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2465_left 0 0 3 7 (50360198565897) false).map Grid.toRows)
private def box27686_28_gram2466_left : Option (Grid 12) := box27686_28_gram2466_leftRows.map Grid.ofRows
private theorem box27686_28_gram2466_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2465_left 0 0 3 7 (50360198565897) false = box27686_28_gram2466_left := by decide +kernel

private def box27686_28_gram2466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2465_left 0 0 3 7 (50360198565897) true).map Grid.toRows)
private def box27686_28_gram2466_right : Option (Grid 12) := box27686_28_gram2466_rightRows.map Grid.ofRows
private theorem box27686_28_gram2466_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2465_left 0 0 3 7 (50360198565897) true = box27686_28_gram2466_right := by decide +kernel

private def box27686_28_gram2467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2466_left.bind (run row27686Orientation.signs 32 0xa27382738173217387a1537132a0a94061a575a390a3a273a62132a0a9409574a2732173a07353719731403132a043a787a375a39143a072a371537143717031))).map Grid.toRows)
private def box27686_28_gram2467_run0 : Option (Grid 12) := box27686_28_gram2467_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2467_run0_eq : (box27686_28_gram2466_left.bind (run row27686Orientation.signs 32 0xa27382738173217387a1537132a0a94061a575a390a3a273a62132a0a9409574a2732173a07353719731403132a043a787a375a39143a072a371537143717031)) = box27686_28_gram2467_run0 := by decide +kernel

private theorem box27686_28_gram2467_run : box27686_28_gram2466_left.bind (run row27686Orientation.signs 32 0xa27382738173217387a1537132a0a94061a575a390a3a273a62132a0a9409574a2732173a07353719731403132a043a787a375a39143a072a371537143717031) = box27686_28_gram2467_run0 :=
  box27686_28_gram2467_run0_eq

private def box27686_28_gram2467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2467_run0 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2467_left : Option (Grid 12) := box27686_28_gram2467_leftRows.map Grid.ofRows
private theorem box27686_28_gram2467_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2467_run0 0 0 1 10 (147143773887987) false = box27686_28_gram2467_left := by decide +kernel

private def box27686_28_gram2467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2467_run0 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2467_right : Option (Grid 12) := box27686_28_gram2467_rightRows.map Grid.ofRows
private theorem box27686_28_gram2467_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2467_run0 0 0 1 10 (147143773887987) true = box27686_28_gram2467_right := by decide +kernel

private def box27686_28_gram2468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2467_left.bind (run row27686Orientation.signs 24 0x32a0a27382732173862132a08573a27382738173217387a1a051705132a0a07350735371705161a5507375a182a1a621))).map Grid.toRows)
private def box27686_28_gram2468_run0 : Option (Grid 12) := box27686_28_gram2468_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2468_run0_eq : (box27686_28_gram2467_left.bind (run row27686Orientation.signs 24 0x32a0a27382732173862132a08573a27382738173217387a1a051705132a0a07350735371705161a5507375a182a1a621)) = box27686_28_gram2468_run0 := by decide +kernel

private theorem box27686_28_gram2468_run : box27686_28_gram2467_left.bind (run row27686Orientation.signs 24 0x32a0a27382732173862132a08573a27382738173217387a1a051705132a0a07350735371705161a5507375a182a1a621) = box27686_28_gram2468_run0 :=
  box27686_28_gram2468_run0_eq

private def box27686_28_gram2468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2468_run0 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram2468_left : Option (Grid 12) := box27686_28_gram2468_leftRows.map Grid.ofRows
private theorem box27686_28_gram2468_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2468_run0 0 0 1 7 (-45441405010381) false = box27686_28_gram2468_left := by decide +kernel

private def box27686_28_gram2468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2468_run0 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram2468_right : Option (Grid 12) := box27686_28_gram2468_rightRows.map Grid.ofRows
private theorem box27686_28_gram2468_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2468_run0 0 0 1 7 (-45441405010381) true = box27686_28_gram2468_right := by decide +kernel

private def box27686_28_gram2469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2468_left.bind (run row27686Orientation.signs 32 0x96b898b698a2967197318621762192a0a94086b998b696756175a27381732173a0739853975395439143904375a19671a4715471a37153714371705197317621))).map Grid.toRows)
private def box27686_28_gram2469_run0 : Option (Grid 12) := box27686_28_gram2469_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2469_run0_eq : (box27686_28_gram2468_left.bind (run row27686Orientation.signs 32 0x96b898b698a2967197318621762192a0a94086b998b696756175a27381732173a0739853975395439143904375a19671a4715471a37153714371705197317621)) = box27686_28_gram2469_run0 := by decide +kernel

private theorem box27686_28_gram2469_run : box27686_28_gram2468_left.bind (run row27686Orientation.signs 32 0x96b898b698a2967197318621762192a0a94086b998b696756175a27381732173a0739853975395439143904375a19671a4715471a37153714371705197317621) = box27686_28_gram2469_run0 :=
  box27686_28_gram2469_run0_eq

def box27686_28_gram2469 : Tree 12 := .close 32 0x96b898b698a2967197318621762192a0a94086b998b696756175a27381732173a0739853975395439143904375a19671a4715471a37153714371705197317621
private theorem box27686_28_gram2469_checked : box27686_28_gram2469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2468_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2469_run (by decide +kernel)

private def box27686_28_gram2470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2468_right.bind (run row27686Orientation.signs 32 0x632132a063b996b861b8b39898b681b6b17661a56175b794b193a2732173a07398539543b162b781967154715371705197315031a6218621762132a086b998b696756175b384957484a38573a27381732173a0739853975395439143a07287a175a154a19671a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_28_gram2470_run0 : Option (Grid 12) := box27686_28_gram2470_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2470_run0_eq : (box27686_28_gram2468_right.bind (run row27686Orientation.signs 32 0x632132a063b996b861b8b39898b681b6b17661a56175b794b193a2732173a07398539543b162b781967154715371705197315031a6218621762132a086b998b696756175b384957484a38573a27381732173a0739853975395439143a07287a175a154a19671a4715471a3715371437170317621)) = box27686_28_gram2470_run0 := by decide +kernel

private def box27686_28_gram2470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2470_run0.bind (run row27686Orientation.signs 26 0x632132a063b996b861b8b39898b681b6b17661a56175b794b193a2732173a07398539543b162b781967154715371705197315031))).map Grid.toRows)
private def box27686_28_gram2470_run32 : Option (Grid 12) := box27686_28_gram2470_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2470_run32_eq : (box27686_28_gram2470_run0.bind (run row27686Orientation.signs 26 0x632132a063b996b861b8b39898b681b6b17661a56175b794b193a2732173a07398539543b162b781967154715371705197315031)) = box27686_28_gram2470_run32 := by decide +kernel

private theorem box27686_28_gram2470_run : box27686_28_gram2468_right.bind (run row27686Orientation.signs 58 0x632132a063b996b861b8b39898b681b6b17661a56175b794b193a2732173a07398539543b162b781967154715371705197315031a6218621762132a086b998b696756175b384957484a38573a27381732173a0739853975395439143a07287a175a154a19671a4715471a3715371437170317621) = box27686_28_gram2470_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x632132a063b996b861b8b39898b681b6b17661a56175b794b193a2732173a07398539543b162b781967154715371705197315031a6218621762132a086b998b696756175b384957484a38573a27381732173a0739853975395439143a07287a175a154a19671a4715471a3715371437170317621 box27686_28_gram2470_run0_eq (box27686_28_gram2470_run32_eq)

def box27686_28_gram2470 : Tree 12 := .close 58 0x632132a063b996b861b8b39898b681b6b17661a56175b794b193a2732173a07398539543b162b781967154715371705197315031a6218621762132a086b998b696756175b384957484a38573a27381732173a0739853975395439143a07287a175a154a19671a4715471a3715371437170317621
private theorem box27686_28_gram2470_checked : box27686_28_gram2470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2468_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2470_run (by decide +kernel)

def box27686_28_gram2468 : Tree 12 := .split 24 0x32a0a27382732173862132a08573a27382738173217387a1a051705132a0a07350735371705161a5507375a182a1a621 1 7 (-45441405010381) box27686_28_gram2469 box27686_28_gram2470
private theorem box27686_28_gram2468_checked : box27686_28_gram2468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2467_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2468_run box27686_28_gram2468_left_eq box27686_28_gram2468_right_eq box27686_28_gram2469_checked box27686_28_gram2470_checked

private def box27686_28_gram2471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2467_right.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a5b175b794975395627632b7819671b5716371a621762192a032a0a94086b963b996b821a798b661a5b38497a392a390a3b493b193a2735273217398a281a287a182a1b7819671a6218621762192a032a0a940914086b984a721a798b661a5b794b384b18497a390a3b193a27382738173217397539543914387a1967153719731a0314031a6218621762132a0a94098409140b3a884a743a761a587a390a380a3a273817380739753954387a175a154a182a1a471a371a031a621))).map Grid.toRows)
private def box27686_28_gram2471_run0 : Option (Grid 12) := box27686_28_gram2471_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2471_run0_eq : (box27686_28_gram2467_right.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a5b175b794975395627632b7819671b5716371a621762192a032a0a94086b963b996b821a798b661a5b38497a392a390a3b493b193a2735273217398a281a287a182a1b7819671a6218621762192a032a0a940914086b984a721a798b661a5b794b384b18497a390a3b193a27382738173217397539543914387a1967153719731a0314031a6218621762132a0a94098409140b3a884a743a761a587a390a380a3a273817380739753954387a175a154a182a1a471a371a031a621)) = box27686_28_gram2471_run0 := by decide +kernel

private def box27686_28_gram2471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2471_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a5b175b794975395627632b7819671b5716371a621762192a032a0a94086b963b996b821a798b661a5b38497a392a390a3b493b193a2735273217398a281a287a182a1b7819671a6218621762192a032a0a940914086b984a721a798b661a5b794b384b18497a390a3b193a27382738173217397539543914387a1))).map Grid.toRows)
private def box27686_28_gram2471_run32 : Option (Grid 12) := box27686_28_gram2471_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2471_run32_eq : (box27686_28_gram2471_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a5b175b794975395627632b7819671b5716371a621762192a032a0a94086b963b996b821a798b661a5b38497a392a390a3b493b193a2735273217398a281a287a182a1b7819671a6218621762192a032a0a940914086b984a721a798b661a5b794b384b18497a390a3b193a27382738173217397539543914387a1)) = box27686_28_gram2471_run32 := by decide +kernel

private def box27686_28_gram2471_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2471_run32.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a5b175b794975395627632b7819671b5716371a621762192a032a0a94086b963b996b821a798b661a5b38497a392a390a3b493b193a27352732173))).map Grid.toRows)
private def box27686_28_gram2471_run64 : Option (Grid 12) := box27686_28_gram2471_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2471_run64_eq : (box27686_28_gram2471_run32.bind (run row27686Orientation.signs 32 0x61b8b19898b681b6b17661a5b175b794975395627632b7819671b5716371a621762192a032a0a94086b963b996b821a798b661a5b38497a392a390a3b493b193a27352732173)) = box27686_28_gram2471_run64 := by decide +kernel

private def box27686_28_gram2471_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2471_run64.bind (run row27686Orientation.signs 3 0x61b8b19898b6))).map Grid.toRows)
private def box27686_28_gram2471_run96 : Option (Grid 12) := box27686_28_gram2471_run96Rows.map Grid.ofRows
private theorem box27686_28_gram2471_run96_eq : (box27686_28_gram2471_run64.bind (run row27686Orientation.signs 3 0x61b8b19898b6)) = box27686_28_gram2471_run96 := by decide +kernel

private theorem box27686_28_gram2471_run : box27686_28_gram2467_right.bind (run row27686Orientation.signs 99 0x61b8b19898b681b6b17661a5b175b794975395627632b7819671b5716371a621762192a032a0a94086b963b996b821a798b661a5b38497a392a390a3b493b193a2735273217398a281a287a182a1b7819671a6218621762192a032a0a940914086b984a721a798b661a5b794b384b18497a390a3b193a27382738173217397539543914387a1967153719731a0314031a6218621762132a0a94098409140b3a884a743a761a587a390a380a3a273817380739753954387a175a154a182a1a471a371a031a621) = box27686_28_gram2471_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x61b8b19898b681b6b17661a5b175b794975395627632b7819671b5716371a621762192a032a0a94086b963b996b821a798b661a5b38497a392a390a3b493b193a2735273217398a281a287a182a1b7819671a6218621762192a032a0a940914086b984a721a798b661a5b794b384b18497a390a3b193a27382738173217397539543914387a1967153719731a0314031a6218621762132a0a94098409140b3a884a743a761a587a390a380a3a273817380739753954387a175a154a182a1a471a371a031a621 box27686_28_gram2471_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x61b8b19898b681b6b17661a5b175b794975395627632b7819671b5716371a621762192a032a0a94086b963b996b821a798b661a5b38497a392a390a3b493b193a2735273217398a281a287a182a1b7819671a6218621762192a032a0a940914086b984a721a798b661a5b794b384b18497a390a3b193a27382738173217397539543914387a1 box27686_28_gram2471_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x61b8b19898b681b6b17661a5b175b794975395627632b7819671b5716371a621762192a032a0a94086b963b996b821a798b661a5b38497a392a390a3b493b193a27352732173 box27686_28_gram2471_run64_eq (box27686_28_gram2471_run96_eq)))

def box27686_28_gram2471 : Tree 12 := .close 99 0x61b8b19898b681b6b17661a5b175b794975395627632b7819671b5716371a621762192a032a0a94086b963b996b821a798b661a5b38497a392a390a3b493b193a2735273217398a281a287a182a1b7819671a6218621762192a032a0a940914086b984a721a798b661a5b794b384b18497a390a3b193a27382738173217397539543914387a1967153719731a0314031a6218621762132a0a94098409140b3a884a743a761a587a390a380a3a273817380739753954387a175a154a182a1a471a371a031a621
private theorem box27686_28_gram2471_checked : box27686_28_gram2471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2467_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2471_run (by decide +kernel)

def box27686_28_gram2467 : Tree 12 := .split 32 0xa27382738173217387a1537132a0a94061a575a390a3a273a62132a0a9409574a2732173a07353719731403132a043a787a375a39143a072a371537143717031 1 10 (147143773887987) box27686_28_gram2468 box27686_28_gram2471
private theorem box27686_28_gram2467_checked : box27686_28_gram2467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2466_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2467_run box27686_28_gram2467_left_eq box27686_28_gram2467_right_eq box27686_28_gram2468_checked box27686_28_gram2471_checked

private def box27686_28_gram2472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2466_right.bind (run row27686Orientation.signs 13 0x217332a0a940a273a073403132a087a3a273a072a37143717031))).map Grid.toRows)
private def box27686_28_gram2472_run0 : Option (Grid 12) := box27686_28_gram2472_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2472_run0_eq : (box27686_28_gram2466_right.bind (run row27686Orientation.signs 13 0x217332a0a940a273a073403132a087a3a273a072a37143717031)) = box27686_28_gram2472_run0 := by decide +kernel

private theorem box27686_28_gram2472_run : box27686_28_gram2466_right.bind (run row27686Orientation.signs 13 0x217332a0a940a273a073403132a087a3a273a072a37143717031) = box27686_28_gram2472_run0 :=
  box27686_28_gram2472_run0_eq

private def box27686_28_gram2472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2472_run0 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2472_left : Option (Grid 12) := box27686_28_gram2472_leftRows.map Grid.ofRows
private theorem box27686_28_gram2472_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2472_run0 0 0 1 10 (147143773887987) false = box27686_28_gram2472_left := by decide +kernel

private def box27686_28_gram2472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2472_run0 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2472_right : Option (Grid 12) := box27686_28_gram2472_rightRows.map Grid.ofRows
private theorem box27686_28_gram2472_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2472_run0 0 0 1 10 (147143773887987) true = box27686_28_gram2472_right := by decide +kernel

private def box27686_28_gram2473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2472_left.bind (run row27686Orientation.signs 32 0x2173862132a0a940954061a590a3a27382732173a051a62132a0a94061a5a27321735073a0517051a62132a090a38573a2738173507387a1a05170515031537195748173507387a175a154a182a1))).map Grid.toRows)
private def box27686_28_gram2473_run0 : Option (Grid 12) := box27686_28_gram2473_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2473_run0_eq : (box27686_28_gram2472_left.bind (run row27686Orientation.signs 32 0x2173862132a0a940954061a590a3a27382732173a051a62132a0a94061a5a27321735073a0517051a62132a090a38573a2738173507387a1a05170515031537195748173507387a175a154a182a1)) = box27686_28_gram2473_run0 := by decide +kernel

private def box27686_28_gram2473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2473_run0.bind (run row27686Orientation.signs 7 0x2173862132a0a940954061a590a3))).map Grid.toRows)
private def box27686_28_gram2473_run32 : Option (Grid 12) := box27686_28_gram2473_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2473_run32_eq : (box27686_28_gram2473_run0.bind (run row27686Orientation.signs 7 0x2173862132a0a940954061a590a3)) = box27686_28_gram2473_run32 := by decide +kernel

private theorem box27686_28_gram2473_run : box27686_28_gram2472_left.bind (run row27686Orientation.signs 39 0x2173862132a0a940954061a590a3a27382732173a051a62132a0a94061a5a27321735073a0517051a62132a090a38573a2738173507387a1a05170515031537195748173507387a175a154a182a1) = box27686_28_gram2473_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x2173862132a0a940954061a590a3a27382732173a051a62132a0a94061a5a27321735073a0517051a62132a090a38573a2738173507387a1a05170515031537195748173507387a175a154a182a1 box27686_28_gram2473_run0_eq (box27686_28_gram2473_run32_eq)

private def box27686_28_gram2473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2473_run32 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram2473_left : Option (Grid 12) := box27686_28_gram2473_leftRows.map Grid.ofRows
private theorem box27686_28_gram2473_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2473_run32 0 0 1 7 (-45441405010381) false = box27686_28_gram2473_left := by decide +kernel

private def box27686_28_gram2473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2473_run32 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram2473_right : Option (Grid 12) := box27686_28_gram2473_rightRows.map Grid.ofRows
private theorem box27686_28_gram2473_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2473_run32 0 0 1 7 (-45441405010381) true = box27686_28_gram2473_right := by decide +kernel

private def box27686_28_gram2474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2473_left.bind (run row27686Orientation.signs 32 0x96b898b698a2967197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a37153714371705197317621))).map Grid.toRows)
private def box27686_28_gram2474_run0 : Option (Grid 12) := box27686_28_gram2474_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2474_run0_eq : (box27686_28_gram2473_left.bind (run row27686Orientation.signs 32 0x96b898b698a2967197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a37153714371705197317621)) = box27686_28_gram2474_run0 := by decide +kernel

private def box27686_28_gram2474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2474_run0.bind (run row27686Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box27686_28_gram2474_run32 : Option (Grid 12) := box27686_28_gram2474_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2474_run32_eq : (box27686_28_gram2474_run0.bind (run row27686Orientation.signs 1 0x96b8)) = box27686_28_gram2474_run32 := by decide +kernel

private theorem box27686_28_gram2474_run : box27686_28_gram2473_left.bind (run row27686Orientation.signs 33 0x96b898b698a2967197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a37153714371705197317621) = box27686_28_gram2474_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x96b898b698a2967197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a37153714371705197317621 box27686_28_gram2474_run0_eq (box27686_28_gram2474_run32_eq)

def box27686_28_gram2474 : Tree 12 := .close 33 0x96b898b698a2967197318621762192a0a94086b998b696756175a27381732173a07398539753954391439043a07275a19671a4715471a37153714371705197317621
private theorem box27686_28_gram2474_checked : box27686_28_gram2474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2473_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2474_run (by decide +kernel)

private def box27686_28_gram2475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2473_right.bind (run row27686Orientation.signs 32 0x326132a063b996b8b39821a798b661a56175a2732173a07398a2a372a07282a19671705197315031a6218621762192a032a0a94086b921a798b69675617590a3a2738173a07350739853975395439143a07287a175a154a1a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_28_gram2475_run0 : Option (Grid 12) := box27686_28_gram2475_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2475_run0_eq : (box27686_28_gram2473_right.bind (run row27686Orientation.signs 32 0x326132a063b996b8b39821a798b661a56175a2732173a07398a2a372a07282a19671705197315031a6218621762192a032a0a94086b921a798b69675617590a3a2738173a07350739853975395439143a07287a175a154a1a4715471a3715371437170317621)) = box27686_28_gram2475_run0 := by decide +kernel

private def box27686_28_gram2475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2475_run0.bind (run row27686Orientation.signs 19 0x326132a063b996b8b39821a798b661a56175a2732173a07398a2a372a07282a1967170519731))).map Grid.toRows)
private def box27686_28_gram2475_run32 : Option (Grid 12) := box27686_28_gram2475_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2475_run32_eq : (box27686_28_gram2475_run0.bind (run row27686Orientation.signs 19 0x326132a063b996b8b39821a798b661a56175a2732173a07398a2a372a07282a1967170519731)) = box27686_28_gram2475_run32 := by decide +kernel

private theorem box27686_28_gram2475_run : box27686_28_gram2473_right.bind (run row27686Orientation.signs 51 0x326132a063b996b8b39821a798b661a56175a2732173a07398a2a372a07282a19671705197315031a6218621762192a032a0a94086b921a798b69675617590a3a2738173a07350739853975395439143a07287a175a154a1a4715471a3715371437170317621) = box27686_28_gram2475_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x326132a063b996b8b39821a798b661a56175a2732173a07398a2a372a07282a19671705197315031a6218621762192a032a0a94086b921a798b69675617590a3a2738173a07350739853975395439143a07287a175a154a1a4715471a3715371437170317621 box27686_28_gram2475_run0_eq (box27686_28_gram2475_run32_eq)

def box27686_28_gram2475 : Tree 12 := .close 51 0x326132a063b996b8b39821a798b661a56175a2732173a07398a2a372a07282a19671705197315031a6218621762192a032a0a94086b921a798b69675617590a3a2738173a07350739853975395439143a07287a175a154a1a4715471a3715371437170317621
private theorem box27686_28_gram2475_checked : box27686_28_gram2475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2473_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2475_run (by decide +kernel)

def box27686_28_gram2473 : Tree 12 := .split 39 0x2173862132a0a940954061a590a3a27382732173a051a62132a0a94061a5a27321735073a0517051a62132a090a38573a2738173507387a1a05170515031537195748173507387a175a154a182a1 1 7 (-45441405010381) box27686_28_gram2474 box27686_28_gram2475
private theorem box27686_28_gram2473_checked : box27686_28_gram2473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2472_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2473_run box27686_28_gram2473_left_eq box27686_28_gram2473_right_eq box27686_28_gram2474_checked box27686_28_gram2475_checked

private def box27686_28_gram2476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2472_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a2967186217621632192a032a0a94086b996b821a798b661a597a390a3a2738273217398a281a2a07282a1967170515031a6218621762192a032a0a94021a761a597a390a3a27382738173217397539543914387a15371a0314031a62132a0a940954043a721a761a5957487a390a3a2738173507387a175a154a1a471a371a031a621))).map Grid.toRows)
private def box27686_28_gram2476_run0 : Option (Grid 12) := box27686_28_gram2476_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2476_run0_eq : (box27686_28_gram2472_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a2967186217621632192a032a0a94086b996b821a798b661a597a390a3a2738273217398a281a2a07282a1967170515031a6218621762192a032a0a94021a761a597a390a3a27382738173217397539543914387a15371a0314031a62132a0a940954043a721a761a5957487a390a3a2738173507387a175a154a1a471a371a031a621)) = box27686_28_gram2476_run0 := by decide +kernel

private def box27686_28_gram2476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2476_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a2967186217621632192a032a0a94086b996b821a798b661a597a390a3a2738273217398a281a2a07282a1967170515031a6218621762192a032a0a94021a761a597a3))).map Grid.toRows)
private def box27686_28_gram2476_run32 : Option (Grid 12) := box27686_28_gram2476_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2476_run32_eq : (box27686_28_gram2476_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a2967186217621632192a032a0a94086b996b821a798b661a597a390a3a2738273217398a281a2a07282a1967170515031a6218621762192a032a0a94021a761a597a3)) = box27686_28_gram2476_run32 := by decide +kernel

private def box27686_28_gram2476_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2476_run32.bind (run row27686Orientation.signs 6 0x63b996b8b39898b698a29671))).map Grid.toRows)
private def box27686_28_gram2476_run64 : Option (Grid 12) := box27686_28_gram2476_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2476_run64_eq : (box27686_28_gram2476_run32.bind (run row27686Orientation.signs 6 0x63b996b8b39898b698a29671)) = box27686_28_gram2476_run64 := by decide +kernel

private theorem box27686_28_gram2476_run : box27686_28_gram2472_right.bind (run row27686Orientation.signs 70 0x63b996b8b39898b698a2967186217621632192a032a0a94086b996b821a798b661a597a390a3a2738273217398a281a2a07282a1967170515031a6218621762192a032a0a94021a761a597a390a3a27382738173217397539543914387a15371a0314031a62132a0a940954043a721a761a5957487a390a3a2738173507387a175a154a1a471a371a031a621) = box27686_28_gram2476_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x63b996b8b39898b698a2967186217621632192a032a0a94086b996b821a798b661a597a390a3a2738273217398a281a2a07282a1967170515031a6218621762192a032a0a94021a761a597a390a3a27382738173217397539543914387a15371a0314031a62132a0a940954043a721a761a5957487a390a3a2738173507387a175a154a1a471a371a031a621 box27686_28_gram2476_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x63b996b8b39898b698a2967186217621632192a032a0a94086b996b821a798b661a597a390a3a2738273217398a281a2a07282a1967170515031a6218621762192a032a0a94021a761a597a3 box27686_28_gram2476_run32_eq (box27686_28_gram2476_run64_eq))

def box27686_28_gram2476 : Tree 12 := .close 70 0x63b996b8b39898b698a2967186217621632192a032a0a94086b996b821a798b661a597a390a3a2738273217398a281a2a07282a1967170515031a6218621762192a032a0a94021a761a597a390a3a27382738173217397539543914387a15371a0314031a62132a0a940954043a721a761a5957487a390a3a2738173507387a175a154a1a471a371a031a621
private theorem box27686_28_gram2476_checked : box27686_28_gram2476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2472_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2476_run (by decide +kernel)

def box27686_28_gram2472 : Tree 12 := .split 13 0x217332a0a940a273a073403132a087a3a273a072a37143717031 1 10 (147143773887987) box27686_28_gram2473 box27686_28_gram2476
private theorem box27686_28_gram2472_checked : box27686_28_gram2472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2466_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2472_run box27686_28_gram2472_left_eq box27686_28_gram2472_right_eq box27686_28_gram2473_checked box27686_28_gram2476_checked

def box27686_28_gram2466 : Tree 12 := .split 0 0x0 3 7 (50360198565897) box27686_28_gram2467 box27686_28_gram2472
private theorem box27686_28_gram2466_checked : box27686_28_gram2466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2465_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2466_run box27686_28_gram2466_left_eq box27686_28_gram2466_right_eq box27686_28_gram2467_checked box27686_28_gram2472_checked

private def box27686_28_gram2477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2465_right.bind (run row27686Orientation.signs 32 0xb763b753b562b36263527632b781b2616321b34063b952b6b176b375b1756175b765b265b764b064b593b193b28382732173b34282a1b781762142a032a0b4909640954042a721a76475b175b265b065b79497a375a390a3b593b083a273527381732173605287a1b781b571647153715031762132a0a94095406175b794b384b184957475a390a3b493b193a27352738173217397539543b78153715031762132a0a94084a7b384957475a390a380a350a3914387a180a1537164515341a0314031a940974084a743a781a76175a97487a375a3a07287a1a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_28_gram2477_run0 : Option (Grid 12) := box27686_28_gram2477_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2477_run0_eq : (box27686_28_gram2465_right.bind (run row27686Orientation.signs 32 0xb763b753b562b36263527632b781b2616321b34063b952b6b176b375b1756175b765b265b764b064b593b193b28382732173b34282a1b781762142a032a0b4909640954042a721a76475b175b265b065b79497a375a390a3b593b083a273527381732173605287a1b781b571647153715031762132a0a94095406175b794b384b184957475a390a3b493b193a27352738173217397539543b78153715031762132a0a94084a7b384957475a390a380a350a3914387a180a1537164515341a0314031a940974084a743a781a76175a97487a375a3a07287a1a4715471a3715371437170317621)) = box27686_28_gram2477_run0 := by decide +kernel

private def box27686_28_gram2477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2477_run0.bind (run row27686Orientation.signs 32 0xb763b753b562b36263527632b781b2616321b34063b952b6b176b375b1756175b765b265b764b064b593b193b28382732173b34282a1b781762142a032a0b4909640954042a721a76475b175b265b065b79497a375a390a3b593b083a273527381732173605287a1b781b571647153715031762132a0a94095406175b794b384b184957475a390a3b493b193a27352738173217397539543b78153715031762132a0a94084a7))).map Grid.toRows)
private def box27686_28_gram2477_run32 : Option (Grid 12) := box27686_28_gram2477_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2477_run32_eq : (box27686_28_gram2477_run0.bind (run row27686Orientation.signs 32 0xb763b753b562b36263527632b781b2616321b34063b952b6b176b375b1756175b765b265b764b064b593b193b28382732173b34282a1b781762142a032a0b4909640954042a721a76475b175b265b065b79497a375a390a3b593b083a273527381732173605287a1b781b571647153715031762132a0a94095406175b794b384b184957475a390a3b493b193a27352738173217397539543b78153715031762132a0a94084a7)) = box27686_28_gram2477_run32 := by decide +kernel

private def box27686_28_gram2477_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2477_run32.bind (run row27686Orientation.signs 32 0xb763b753b562b36263527632b781b2616321b34063b952b6b176b375b1756175b765b265b764b064b593b193b28382732173b34282a1b781762142a032a0b4909640954042a721a76475b175b265b065b79497a375a390a3b593b083a2735273817321736052))).map Grid.toRows)
private def box27686_28_gram2477_run64 : Option (Grid 12) := box27686_28_gram2477_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2477_run64_eq : (box27686_28_gram2477_run32.bind (run row27686Orientation.signs 32 0xb763b753b562b36263527632b781b2616321b34063b952b6b176b375b1756175b765b265b764b064b593b193b28382732173b34282a1b781762142a032a0b4909640954042a721a76475b175b265b065b79497a375a390a3b593b083a2735273817321736052)) = box27686_28_gram2477_run64 := by decide +kernel

private def box27686_28_gram2477_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2477_run64.bind (run row27686Orientation.signs 19 0xb763b753b562b36263527632b781b2616321b34063b952b6b176b375b1756175b765b265b764))).map Grid.toRows)
private def box27686_28_gram2477_run96 : Option (Grid 12) := box27686_28_gram2477_run96Rows.map Grid.ofRows
private theorem box27686_28_gram2477_run96_eq : (box27686_28_gram2477_run64.bind (run row27686Orientation.signs 19 0xb763b753b562b36263527632b781b2616321b34063b952b6b176b375b1756175b765b265b764)) = box27686_28_gram2477_run96 := by decide +kernel

private theorem box27686_28_gram2477_run : box27686_28_gram2465_right.bind (run row27686Orientation.signs 115 0xb763b753b562b36263527632b781b2616321b34063b952b6b176b375b1756175b765b265b764b064b593b193b28382732173b34282a1b781762142a032a0b4909640954042a721a76475b175b265b065b79497a375a390a3b593b083a273527381732173605287a1b781b571647153715031762132a0a94095406175b794b384b184957475a390a3b493b193a27352738173217397539543b78153715031762132a0a94084a7b384957475a390a380a350a3914387a180a1537164515341a0314031a940974084a743a781a76175a97487a375a3a07287a1a4715471a3715371437170317621) = box27686_28_gram2477_run96 :=
  run_from_eq row27686Orientation.signs 32 83 0xb763b753b562b36263527632b781b2616321b34063b952b6b176b375b1756175b765b265b764b064b593b193b28382732173b34282a1b781762142a032a0b4909640954042a721a76475b175b265b065b79497a375a390a3b593b083a273527381732173605287a1b781b571647153715031762132a0a94095406175b794b384b184957475a390a3b493b193a27352738173217397539543b78153715031762132a0a94084a7b384957475a390a380a350a3914387a180a1537164515341a0314031a940974084a743a781a76175a97487a375a3a07287a1a4715471a3715371437170317621 box27686_28_gram2477_run0_eq (run_from_eq row27686Orientation.signs 32 51 0xb763b753b562b36263527632b781b2616321b34063b952b6b176b375b1756175b765b265b764b064b593b193b28382732173b34282a1b781762142a032a0b4909640954042a721a76475b175b265b065b79497a375a390a3b593b083a273527381732173605287a1b781b571647153715031762132a0a94095406175b794b384b184957475a390a3b493b193a27352738173217397539543b78153715031762132a0a94084a7 box27686_28_gram2477_run32_eq (run_from_eq row27686Orientation.signs 32 19 0xb763b753b562b36263527632b781b2616321b34063b952b6b176b375b1756175b765b265b764b064b593b193b28382732173b34282a1b781762142a032a0b4909640954042a721a76475b175b265b065b79497a375a390a3b593b083a2735273817321736052 box27686_28_gram2477_run64_eq (box27686_28_gram2477_run96_eq)))

def box27686_28_gram2477 : Tree 12 := .close 115 0xb763b753b562b36263527632b781b2616321b34063b952b6b176b375b1756175b765b265b764b064b593b193b28382732173b34282a1b781762142a032a0b4909640954042a721a76475b175b265b065b79497a375a390a3b593b083a273527381732173605287a1b781b571647153715031762132a0a94095406175b794b384b184957475a390a3b493b193a27352738173217397539543b78153715031762132a0a94084a7b384957475a390a380a350a3914387a180a1537164515341a0314031a940974084a743a781a76175a97487a375a3a07287a1a4715471a3715371437170317621
private theorem box27686_28_gram2477_checked : box27686_28_gram2477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2465_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2477_run (by decide +kernel)

def box27686_28_gram2465 : Tree 12 := .split 12 0x213061a52173a6536352527332a043a775a154a1a471a031 1 7 (-39887057426491) box27686_28_gram2466 box27686_28_gram2477
private theorem box27686_28_gram2465_checked : box27686_28_gram2465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2464_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2465_run box27686_28_gram2465_left_eq box27686_28_gram2465_right_eq box27686_28_gram2466_checked box27686_28_gram2477_checked

private def box27686_28_gram2478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2464_right.bind (run row27686Orientation.signs 32 0x632132a0612063b960b996b821a798b6b37661a5b375b764b06496a375a321a390a3b083a273a07280a1b78164717051a0315031a62186217621a3216321602132a0b490a940984063b984a781a721a761a56475b794b384b184b08497a387a396a375a371a321a390a380a350a3b493b193b083a2738273a07287a182a180a1a37163715371645170515341a03150314031a6217621632132a0a94084a743a781a721a76175b38487a375a391a371a321a390a380a350a3a273a07287a1a471a37153715341a03170314031762132a0a94084a743a781a721a787a375a371a321a3a27387a154a1a471a371a031))).map Grid.toRows)
private def box27686_28_gram2478_run0 : Option (Grid 12) := box27686_28_gram2478_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2478_run0_eq : (box27686_28_gram2464_right.bind (run row27686Orientation.signs 32 0x632132a0612063b960b996b821a798b6b37661a5b375b764b06496a375a321a390a3b083a273a07280a1b78164717051a0315031a62186217621a3216321602132a0b490a940984063b984a781a721a761a56475b794b384b184b08497a387a396a375a371a321a390a380a350a3b493b193b083a2738273a07287a182a180a1a37163715371645170515341a03150314031a6217621632132a0a94084a743a781a721a76175b38487a375a391a371a321a390a380a350a3a273a07287a1a471a37153715341a03170314031762132a0a94084a743a781a721a787a375a371a321a3a27387a154a1a471a371a031)) = box27686_28_gram2478_run0 := by decide +kernel

private def box27686_28_gram2478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2478_run0.bind (run row27686Orientation.signs 32 0x632132a0612063b960b996b821a798b6b37661a5b375b764b06496a375a321a390a3b083a273a07280a1b78164717051a0315031a62186217621a3216321602132a0b490a940984063b984a781a721a761a56475b794b384b184b08497a387a396a375a371a321a390a380a350a3b493b193b083a2738273a07287a182a180a1a37163715371645170515341a03150314031a6217621632132a0a94084a743a781a721a76175b38487a375a391a3))).map Grid.toRows)
private def box27686_28_gram2478_run32 : Option (Grid 12) := box27686_28_gram2478_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2478_run32_eq : (box27686_28_gram2478_run0.bind (run row27686Orientation.signs 32 0x632132a0612063b960b996b821a798b6b37661a5b375b764b06496a375a321a390a3b083a273a07280a1b78164717051a0315031a62186217621a3216321602132a0b490a940984063b984a781a721a761a56475b794b384b184b08497a387a396a375a371a321a390a380a350a3b493b193b083a2738273a07287a182a180a1a37163715371645170515341a03150314031a6217621632132a0a94084a743a781a721a76175b38487a375a391a3)) = box27686_28_gram2478_run32 := by decide +kernel

private def box27686_28_gram2478_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2478_run32.bind (run row27686Orientation.signs 32 0x632132a0612063b960b996b821a798b6b37661a5b375b764b06496a375a321a390a3b083a273a07280a1b78164717051a0315031a62186217621a3216321602132a0b490a940984063b984a781a721a761a56475b794b384b184b08497a387a396a375a371a321a390a380a350a3))).map Grid.toRows)
private def box27686_28_gram2478_run64 : Option (Grid 12) := box27686_28_gram2478_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2478_run64_eq : (box27686_28_gram2478_run32.bind (run row27686Orientation.signs 32 0x632132a0612063b960b996b821a798b6b37661a5b375b764b06496a375a321a390a3b083a273a07280a1b78164717051a0315031a62186217621a3216321602132a0b490a940984063b984a781a721a761a56475b794b384b184b08497a387a396a375a371a321a390a380a350a3)) = box27686_28_gram2478_run64 := by decide +kernel

private def box27686_28_gram2478_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2478_run64.bind (run row27686Orientation.signs 23 0x632132a0612063b960b996b821a798b6b37661a5b375b764b06496a375a321a390a3b083a273a07280a1b7816471))).map Grid.toRows)
private def box27686_28_gram2478_run96 : Option (Grid 12) := box27686_28_gram2478_run96Rows.map Grid.ofRows
private theorem box27686_28_gram2478_run96_eq : (box27686_28_gram2478_run64.bind (run row27686Orientation.signs 23 0x632132a0612063b960b996b821a798b6b37661a5b375b764b06496a375a321a390a3b083a273a07280a1b7816471)) = box27686_28_gram2478_run96 := by decide +kernel

private theorem box27686_28_gram2478_run : box27686_28_gram2464_right.bind (run row27686Orientation.signs 119 0x632132a0612063b960b996b821a798b6b37661a5b375b764b06496a375a321a390a3b083a273a07280a1b78164717051a0315031a62186217621a3216321602132a0b490a940984063b984a781a721a761a56475b794b384b184b08497a387a396a375a371a321a390a380a350a3b493b193b083a2738273a07287a182a180a1a37163715371645170515341a03150314031a6217621632132a0a94084a743a781a721a76175b38487a375a391a371a321a390a380a350a3a273a07287a1a471a37153715341a03170314031762132a0a94084a743a781a721a787a375a371a321a3a27387a154a1a471a371a031) = box27686_28_gram2478_run96 :=
  run_from_eq row27686Orientation.signs 32 87 0x632132a0612063b960b996b821a798b6b37661a5b375b764b06496a375a321a390a3b083a273a07280a1b78164717051a0315031a62186217621a3216321602132a0b490a940984063b984a781a721a761a56475b794b384b184b08497a387a396a375a371a321a390a380a350a3b493b193b083a2738273a07287a182a180a1a37163715371645170515341a03150314031a6217621632132a0a94084a743a781a721a76175b38487a375a391a371a321a390a380a350a3a273a07287a1a471a37153715341a03170314031762132a0a94084a743a781a721a787a375a371a321a3a27387a154a1a471a371a031 box27686_28_gram2478_run0_eq (run_from_eq row27686Orientation.signs 32 55 0x632132a0612063b960b996b821a798b6b37661a5b375b764b06496a375a321a390a3b083a273a07280a1b78164717051a0315031a62186217621a3216321602132a0b490a940984063b984a781a721a761a56475b794b384b184b08497a387a396a375a371a321a390a380a350a3b493b193b083a2738273a07287a182a180a1a37163715371645170515341a03150314031a6217621632132a0a94084a743a781a721a76175b38487a375a391a3 box27686_28_gram2478_run32_eq (run_from_eq row27686Orientation.signs 32 23 0x632132a0612063b960b996b821a798b6b37661a5b375b764b06496a375a321a390a3b083a273a07280a1b78164717051a0315031a62186217621a3216321602132a0b490a940984063b984a781a721a761a56475b794b384b184b08497a387a396a375a371a321a390a380a350a3 box27686_28_gram2478_run64_eq (box27686_28_gram2478_run96_eq)))

def box27686_28_gram2478 : Tree 12 := .close 119 0x632132a0612063b960b996b821a798b6b37661a5b375b764b06496a375a321a390a3b083a273a07280a1b78164717051a0315031a62186217621a3216321602132a0b490a940984063b984a781a721a761a56475b794b384b184b08497a387a396a375a371a321a390a380a350a3b493b193b083a2738273a07287a182a180a1a37163715371645170515341a03150314031a6217621632132a0a94084a743a781a721a76175b38487a375a391a371a321a390a380a350a3a273a07287a1a471a37153715341a03170314031762132a0a94084a743a781a721a787a375a371a321a3a27387a154a1a471a371a031
private theorem box27686_28_gram2478_checked : box27686_28_gram2478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2464_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2478_run (by decide +kernel)

def box27686_28_gram2464 : Tree 12 := .split 22 0x32a061a5a273a653635232a0a273527376a232a075a3a27363725371a031321075a32173a072a37170312130 1 10 (152780222060810) box27686_28_gram2465 box27686_28_gram2478
theorem box27686_28_gram2464_checked : box27686_28_gram2464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2463_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2464_run box27686_28_gram2464_left_eq box27686_28_gram2464_right_eq box27686_28_gram2465_checked box27686_28_gram2478_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
