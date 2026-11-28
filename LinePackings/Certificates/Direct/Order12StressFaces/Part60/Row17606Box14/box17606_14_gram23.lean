module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box14.Bounds

/-! # Gram checks for row 17606 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17606_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram22_left.bind (run row17606Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17606_14_gram23_run0 : Option (Grid 12) := box17606_14_gram23_run0Rows.map Grid.ofRows
private theorem box17606_14_gram23_run0_eq : (box17606_14_gram22_left.bind (run row17606Orientation.signs 1 0x6052)) = box17606_14_gram23_run0 := by decide +kernel

private theorem box17606_14_gram23_run : box17606_14_gram22_left.bind (run row17606Orientation.signs 1 0x6052) = box17606_14_gram23_run0 :=
  box17606_14_gram23_run0_eq

private def box17606_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram23_run0 0 0 1 5 (165176446014548) false).map Grid.toRows)
private def box17606_14_gram23_left : Option (Grid 12) := box17606_14_gram23_leftRows.map Grid.ofRows
private theorem box17606_14_gram23_left_eq : splitChild? row17606Orientation.signs box17606_14_gram23_run0 0 0 1 5 (165176446014548) false = box17606_14_gram23_left := by decide +kernel

private def box17606_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram23_run0 0 0 1 5 (165176446014548) true).map Grid.toRows)
private def box17606_14_gram23_right : Option (Grid 12) := box17606_14_gram23_rightRows.map Grid.ofRows
private theorem box17606_14_gram23_right_eq : splitChild? row17606Orientation.signs box17606_14_gram23_run0 0 0 1 5 (165176446014548) true = box17606_14_gram23_right := by decide +kernel

private def box17606_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram23_left.bind (run row17606Orientation.signs 1 0xb154))).map Grid.toRows)
private def box17606_14_gram24_run0 : Option (Grid 12) := box17606_14_gram24_run0Rows.map Grid.ofRows
private theorem box17606_14_gram24_run0_eq : (box17606_14_gram23_left.bind (run row17606Orientation.signs 1 0xb154)) = box17606_14_gram24_run0 := by decide +kernel

private theorem box17606_14_gram24_run : box17606_14_gram23_left.bind (run row17606Orientation.signs 1 0xb154) = box17606_14_gram24_run0 :=
  box17606_14_gram24_run0_eq

private def box17606_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram24_run0 0 0 0 5 (143099958150569) false).map Grid.toRows)
private def box17606_14_gram24_left : Option (Grid 12) := box17606_14_gram24_leftRows.map Grid.ofRows
private theorem box17606_14_gram24_left_eq : splitChild? row17606Orientation.signs box17606_14_gram24_run0 0 0 0 5 (143099958150569) false = box17606_14_gram24_left := by decide +kernel

private def box17606_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram24_run0 0 0 0 5 (143099958150569) true).map Grid.toRows)
private def box17606_14_gram24_right : Option (Grid 12) := box17606_14_gram24_rightRows.map Grid.ofRows
private theorem box17606_14_gram24_right_eq : splitChild? row17606Orientation.signs box17606_14_gram24_run0 0 0 0 5 (143099958150569) true = box17606_14_gram24_right := by decide +kernel

private def box17606_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram24_left.bind (run row17606Orientation.signs 7 0x82b1956095629260321060522150))).map Grid.toRows)
private def box17606_14_gram25_run0 : Option (Grid 12) := box17606_14_gram25_run0Rows.map Grid.ofRows
private theorem box17606_14_gram25_run0_eq : (box17606_14_gram24_left.bind (run row17606Orientation.signs 7 0x82b1956095629260321060522150)) = box17606_14_gram25_run0 := by decide +kernel

private theorem box17606_14_gram25_run : box17606_14_gram24_left.bind (run row17606Orientation.signs 7 0x82b1956095629260321060522150) = box17606_14_gram25_run0 :=
  box17606_14_gram25_run0_eq

private def box17606_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram25_run0 0 0 1 5 (143099958150569) false).map Grid.toRows)
private def box17606_14_gram25_left : Option (Grid 12) := box17606_14_gram25_leftRows.map Grid.ofRows
private theorem box17606_14_gram25_left_eq : splitChild? row17606Orientation.signs box17606_14_gram25_run0 0 0 1 5 (143099958150569) false = box17606_14_gram25_left := by decide +kernel

private def box17606_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram25_run0 0 0 1 5 (143099958150569) true).map Grid.toRows)
private def box17606_14_gram25_right : Option (Grid 12) := box17606_14_gram25_rightRows.map Grid.ofRows
private theorem box17606_14_gram25_right_eq : splitChild? row17606Orientation.signs box17606_14_gram25_run0 0 0 1 5 (143099958150569) true = box17606_14_gram25_right := by decide +kernel

private def box17606_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram25_left.bind (run row17606Orientation.signs 32 0x82a742b57385b265a2434321b690b09842b5b265b690b960b098b960b098b960b098b960b098b960b098b960b083b981b941b321b6908095b3859185985385b1b981b051b9419460a895a395b154b054b98391839853425385b1425140518521b32121505310))).map Grid.toRows)
private def box17606_14_gram26_run0 : Option (Grid 12) := box17606_14_gram26_run0Rows.map Grid.ofRows
private theorem box17606_14_gram26_run0_eq : (box17606_14_gram25_left.bind (run row17606Orientation.signs 32 0x82a742b57385b265a2434321b690b09842b5b265b690b960b098b960b098b960b098b960b098b960b098b960b083b981b941b321b6908095b3859185985385b1b981b051b9419460a895a395b154b054b98391839853425385b1425140518521b32121505310)) = box17606_14_gram26_run0 := by decide +kernel

private def box17606_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram26_run0.bind (run row17606Orientation.signs 19 0x82a742b57385b265a2434321b690b09842b5b265b690b960b098b960b098b960b098b960b098))).map Grid.toRows)
private def box17606_14_gram26_run32 : Option (Grid 12) := box17606_14_gram26_run32Rows.map Grid.ofRows
private theorem box17606_14_gram26_run32_eq : (box17606_14_gram26_run0.bind (run row17606Orientation.signs 19 0x82a742b57385b265a2434321b690b09842b5b265b690b960b098b960b098b960b098b960b098)) = box17606_14_gram26_run32 := by decide +kernel

private theorem box17606_14_gram26_run : box17606_14_gram25_left.bind (run row17606Orientation.signs 51 0x82a742b57385b265a2434321b690b09842b5b265b690b960b098b960b098b960b098b960b098b960b098b960b083b981b941b321b6908095b3859185985385b1b981b051b9419460a895a395b154b054b98391839853425385b1425140518521b32121505310) = box17606_14_gram26_run32 :=
  run_from_eq row17606Orientation.signs 32 19 0x82a742b57385b265a2434321b690b09842b5b265b690b960b098b960b098b960b098b960b098b960b098b960b083b981b941b321b6908095b3859185985385b1b981b051b9419460a895a395b154b054b98391839853425385b1425140518521b32121505310 box17606_14_gram26_run0_eq (box17606_14_gram26_run32_eq)

private def box17606_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram26_run32 0 0 0 5 (132061714218579) false).map Grid.toRows)
private def box17606_14_gram26_left : Option (Grid 12) := box17606_14_gram26_leftRows.map Grid.ofRows
private theorem box17606_14_gram26_left_eq : splitChild? row17606Orientation.signs box17606_14_gram26_run32 0 0 0 5 (132061714218579) false = box17606_14_gram26_left := by decide +kernel

private def box17606_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram26_run32 0 0 0 5 (132061714218579) true).map Grid.toRows)
private def box17606_14_gram26_right : Option (Grid 12) := box17606_14_gram26_rightRows.map Grid.ofRows
private theorem box17606_14_gram26_right_eq : splitChild? row17606Orientation.signs box17606_14_gram26_run32 0 0 0 5 (132061714218579) true = box17606_14_gram26_right := by decide +kernel

private def box17606_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram26_left.bind (run row17606Orientation.signs 17 0xb281b2518130512021b882a7a89580959853a543a243432185909560215032405310))).map Grid.toRows)
private def box17606_14_gram27_run0 : Option (Grid 12) := box17606_14_gram27_run0Rows.map Grid.ofRows
private theorem box17606_14_gram27_run0_eq : (box17606_14_gram26_left.bind (run row17606Orientation.signs 17 0xb281b2518130512021b882a7a89580959853a543a243432185909560215032405310)) = box17606_14_gram27_run0 := by decide +kernel

private theorem box17606_14_gram27_run : box17606_14_gram26_left.bind (run row17606Orientation.signs 17 0xb281b2518130512021b882a7a89580959853a543a243432185909560215032405310) = box17606_14_gram27_run0 :=
  box17606_14_gram27_run0_eq

def box17606_14_gram27 : Tree 12 := .close 17 0xb281b2518130512021b882a7a89580959853a543a243432185909560215032405310
private theorem box17606_14_gram27_checked : box17606_14_gram27.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box17606_14_gram27_run (by decide +kernel)

private def box17606_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram26_right.bind (run row17606Orientation.signs 17 0x21b821988297928797a5926598539753a543753282b1432195609250215032405310))).map Grid.toRows)
private def box17606_14_gram28_run0 : Option (Grid 12) := box17606_14_gram28_run0Rows.map Grid.ofRows
private theorem box17606_14_gram28_run0_eq : (box17606_14_gram26_right.bind (run row17606Orientation.signs 17 0x21b821988297928797a5926598539753a543753282b1432195609250215032405310)) = box17606_14_gram28_run0 := by decide +kernel

private theorem box17606_14_gram28_run : box17606_14_gram26_right.bind (run row17606Orientation.signs 17 0x21b821988297928797a5926598539753a543753282b1432195609250215032405310) = box17606_14_gram28_run0 :=
  box17606_14_gram28_run0_eq

def box17606_14_gram28 : Tree 12 := .close 17 0x21b821988297928797a5926598539753a543753282b1432195609250215032405310
private theorem box17606_14_gram28_checked : box17606_14_gram28.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box17606_14_gram28_run (by decide +kernel)

def box17606_14_gram26 : Tree 12 := .split 51 0x82a742b57385b265a2434321b690b09842b5b265b690b960b098b960b098b960b098b960b098b960b098b960b083b981b941b321b6908095b3859185985385b1b981b051b9419460a895a395b154b054b98391839853425385b1425140518521b32121505310 0 5 (132061714218579) box17606_14_gram27 box17606_14_gram28
private theorem box17606_14_gram26_checked : box17606_14_gram26.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box17606_14_gram26_run box17606_14_gram26_left_eq box17606_14_gram26_right_eq box17606_14_gram27_checked box17606_14_gram28_checked

private def box17606_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram25_right.bind (run row17606Orientation.signs 32 0xb47574a374537532b781321073a5a395a38573857185a8757154215474a342a3a853a5437532743285b1432121303210a287a395739573857185a375815442a3a85397534253a54375324321a28784b597a5a3957395a3857385a87542a3a8539753a543753285b182b1432121303210a28797a5a3957385a375815442a3a8534253a5437532a28784b5a3957385a853a543753285b182b1432121303210a39573858154a54343212130321084b585b1425121303210a395b154853282b121505310))).map Grid.toRows)
private def box17606_14_gram29_run0 : Option (Grid 12) := box17606_14_gram29_run0Rows.map Grid.ofRows
private theorem box17606_14_gram29_run0_eq : (box17606_14_gram25_right.bind (run row17606Orientation.signs 32 0xb47574a374537532b781321073a5a395a38573857185a8757154215474a342a3a853a5437532743285b1432121303210a287a395739573857185a375815442a3a85397534253a54375324321a28784b597a5a3957395a3857385a87542a3a8539753a543753285b182b1432121303210a28797a5a3957385a375815442a3a8534253a5437532a28784b5a3957385a853a543753285b182b1432121303210a39573858154a54343212130321084b585b1425121303210a395b154853282b121505310)) = box17606_14_gram29_run0 := by decide +kernel

private def box17606_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram29_run0.bind (run row17606Orientation.signs 32 0xb47574a374537532b781321073a5a395a38573857185a8757154215474a342a3a853a5437532743285b1432121303210a287a395739573857185a375815442a3a85397534253a54375324321a28784b597a5a3957395a3857385a87542a3a8539753a543753285b182b1432121303210a28797a5a3957385a375815442a3a8534253))).map Grid.toRows)
private def box17606_14_gram29_run32 : Option (Grid 12) := box17606_14_gram29_run32Rows.map Grid.ofRows
private theorem box17606_14_gram29_run32_eq : (box17606_14_gram29_run0.bind (run row17606Orientation.signs 32 0xb47574a374537532b781321073a5a395a38573857185a8757154215474a342a3a853a5437532743285b1432121303210a287a395739573857185a375815442a3a85397534253a54375324321a28784b597a5a3957395a3857385a87542a3a8539753a543753285b182b1432121303210a28797a5a3957385a375815442a3a8534253)) = box17606_14_gram29_run32 := by decide +kernel

private def box17606_14_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram29_run32.bind (run row17606Orientation.signs 32 0xb47574a374537532b781321073a5a395a38573857185a8757154215474a342a3a853a5437532743285b1432121303210a287a395739573857185a375815442a3a853))).map Grid.toRows)
private def box17606_14_gram29_run64 : Option (Grid 12) := box17606_14_gram29_run64Rows.map Grid.ofRows
private theorem box17606_14_gram29_run64_eq : (box17606_14_gram29_run32.bind (run row17606Orientation.signs 32 0xb47574a374537532b781321073a5a395a38573857185a8757154215474a342a3a853a5437532743285b1432121303210a287a395739573857185a375815442a3a853)) = box17606_14_gram29_run64 := by decide +kernel

private def box17606_14_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram29_run64.bind (run row17606Orientation.signs 1 0xb475))).map Grid.toRows)
private def box17606_14_gram29_run96 : Option (Grid 12) := box17606_14_gram29_run96Rows.map Grid.ofRows
private theorem box17606_14_gram29_run96_eq : (box17606_14_gram29_run64.bind (run row17606Orientation.signs 1 0xb475)) = box17606_14_gram29_run96 := by decide +kernel

private theorem box17606_14_gram29_run : box17606_14_gram25_right.bind (run row17606Orientation.signs 97 0xb47574a374537532b781321073a5a395a38573857185a8757154215474a342a3a853a5437532743285b1432121303210a287a395739573857185a375815442a3a85397534253a54375324321a28784b597a5a3957395a3857385a87542a3a8539753a543753285b182b1432121303210a28797a5a3957385a375815442a3a8534253a5437532a28784b5a3957385a853a543753285b182b1432121303210a39573858154a54343212130321084b585b1425121303210a395b154853282b121505310) = box17606_14_gram29_run96 :=
  run_from_eq row17606Orientation.signs 32 65 0xb47574a374537532b781321073a5a395a38573857185a8757154215474a342a3a853a5437532743285b1432121303210a287a395739573857185a375815442a3a85397534253a54375324321a28784b597a5a3957395a3857385a87542a3a8539753a543753285b182b1432121303210a28797a5a3957385a375815442a3a8534253a5437532a28784b5a3957385a853a543753285b182b1432121303210a39573858154a54343212130321084b585b1425121303210a395b154853282b121505310 box17606_14_gram29_run0_eq (run_from_eq row17606Orientation.signs 32 33 0xb47574a374537532b781321073a5a395a38573857185a8757154215474a342a3a853a5437532743285b1432121303210a287a395739573857185a375815442a3a85397534253a54375324321a28784b597a5a3957395a3857385a87542a3a8539753a543753285b182b1432121303210a28797a5a3957385a375815442a3a8534253 box17606_14_gram29_run32_eq (run_from_eq row17606Orientation.signs 32 1 0xb47574a374537532b781321073a5a395a38573857185a8757154215474a342a3a853a5437532743285b1432121303210a287a395739573857185a375815442a3a853 box17606_14_gram29_run64_eq (box17606_14_gram29_run96_eq)))

def box17606_14_gram29 : Tree 12 := .close 97 0xb47574a374537532b781321073a5a395a38573857185a8757154215474a342a3a853a5437532743285b1432121303210a287a395739573857185a375815442a3a85397534253a54375324321a28784b597a5a3957395a3857385a87542a3a8539753a543753285b182b1432121303210a28797a5a3957385a375815442a3a8534253a5437532a28784b5a3957385a853a543753285b182b1432121303210a39573858154a54343212130321084b585b1425121303210a395b154853282b121505310
private theorem box17606_14_gram29_checked : box17606_14_gram29.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box17606_14_gram29_run (by decide +kernel)

def box17606_14_gram25 : Tree 12 := .split 7 0x82b1956095629260321060522150 1 5 (143099958150569) box17606_14_gram26 box17606_14_gram29
private theorem box17606_14_gram25_checked : box17606_14_gram25.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box17606_14_gram25_run box17606_14_gram25_left_eq box17606_14_gram25_right_eq box17606_14_gram26_checked box17606_14_gram29_checked

private def box17606_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram24_right.bind (run row17606Orientation.signs 5 0x9460605282b140512150))).map Grid.toRows)
private def box17606_14_gram30_run0 : Option (Grid 12) := box17606_14_gram30_run0Rows.map Grid.ofRows
private theorem box17606_14_gram30_run0_eq : (box17606_14_gram24_right.bind (run row17606Orientation.signs 5 0x9460605282b140512150)) = box17606_14_gram30_run0 := by decide +kernel

private theorem box17606_14_gram30_run : box17606_14_gram24_right.bind (run row17606Orientation.signs 5 0x9460605282b140512150) = box17606_14_gram30_run0 :=
  box17606_14_gram30_run0_eq

private def box17606_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram30_run0 0 0 1 5 (143099958150569) false).map Grid.toRows)
private def box17606_14_gram30_left : Option (Grid 12) := box17606_14_gram30_leftRows.map Grid.ofRows
private theorem box17606_14_gram30_left_eq : splitChild? row17606Orientation.signs box17606_14_gram30_run0 0 0 1 5 (143099958150569) false = box17606_14_gram30_left := by decide +kernel

private def box17606_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram30_run0 0 0 1 5 (143099958150569) true).map Grid.toRows)
private def box17606_14_gram30_right : Option (Grid 12) := box17606_14_gram30_rightRows.map Grid.ofRows
private theorem box17606_14_gram30_right_eq : splitChild? row17606Orientation.signs box17606_14_gram30_run0 0 0 1 5 (143099958150569) true = box17606_14_gram30_right := by decide +kernel

private def box17606_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram30_left.bind (run row17606Orientation.signs 32 0x90524031432142503240a3957385926595609052926540314321956090529265985395608693954385b19460634032404310b154425180514051852121505310))).map Grid.toRows)
private def box17606_14_gram31_run0 : Option (Grid 12) := box17606_14_gram31_run0Rows.map Grid.ofRows
private theorem box17606_14_gram31_run0_eq : (box17606_14_gram30_left.bind (run row17606Orientation.signs 32 0x90524031432142503240a3957385926595609052926540314321956090529265985395608693954385b19460634032404310b154425180514051852121505310)) = box17606_14_gram31_run0 := by decide +kernel

private theorem box17606_14_gram31_run : box17606_14_gram30_left.bind (run row17606Orientation.signs 32 0x90524031432142503240a3957385926595609052926540314321956090529265985395608693954385b19460634032404310b154425180514051852121505310) = box17606_14_gram31_run0 :=
  box17606_14_gram31_run0_eq

private def box17606_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram31_run0 0 0 0 5 (154138202082558) false).map Grid.toRows)
private def box17606_14_gram31_left : Option (Grid 12) := box17606_14_gram31_leftRows.map Grid.ofRows
private theorem box17606_14_gram31_left_eq : splitChild? row17606Orientation.signs box17606_14_gram31_run0 0 0 0 5 (154138202082558) false = box17606_14_gram31_left := by decide +kernel

private def box17606_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram31_run0 0 0 0 5 (154138202082558) true).map Grid.toRows)
private def box17606_14_gram31_right : Option (Grid 12) := box17606_14_gram31_rightRows.map Grid.ofRows
private theorem box17606_14_gram31_right_eq : splitChild? row17606Orientation.signs box17606_14_gram31_run0 0 0 0 5 (154138202082558) true = box17606_14_gram31_right := by decide +kernel

private def box17606_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram31_left.bind (run row17606Orientation.signs 19 0x21b821988297928797a5826598539753a543753282b143218690956092504250915021505310))).map Grid.toRows)
private def box17606_14_gram32_run0 : Option (Grid 12) := box17606_14_gram32_run0Rows.map Grid.ofRows
private theorem box17606_14_gram32_run0_eq : (box17606_14_gram31_left.bind (run row17606Orientation.signs 19 0x21b821988297928797a5826598539753a543753282b143218690956092504250915021505310)) = box17606_14_gram32_run0 := by decide +kernel

private theorem box17606_14_gram32_run : box17606_14_gram31_left.bind (run row17606Orientation.signs 19 0x21b821988297928797a5826598539753a543753282b143218690956092504250915021505310) = box17606_14_gram32_run0 :=
  box17606_14_gram32_run0_eq

def box17606_14_gram32 : Tree 12 := .close 19 0x21b821988297928797a5826598539753a543753282b143218690956092504250915021505310
private theorem box17606_14_gram32_checked : box17606_14_gram32.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box17606_14_gram32_run (by decide +kernel)

private def box17606_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram31_right.bind (run row17606Orientation.signs 19 0x21b821988297928797a5826598539753a543753282b143218690956092504250215032405310))).map Grid.toRows)
private def box17606_14_gram33_run0 : Option (Grid 12) := box17606_14_gram33_run0Rows.map Grid.ofRows
private theorem box17606_14_gram33_run0_eq : (box17606_14_gram31_right.bind (run row17606Orientation.signs 19 0x21b821988297928797a5826598539753a543753282b143218690956092504250215032405310)) = box17606_14_gram33_run0 := by decide +kernel

private theorem box17606_14_gram33_run : box17606_14_gram31_right.bind (run row17606Orientation.signs 19 0x21b821988297928797a5826598539753a543753282b143218690956092504250215032405310) = box17606_14_gram33_run0 :=
  box17606_14_gram33_run0_eq

def box17606_14_gram33 : Tree 12 := .close 19 0x21b821988297928797a5826598539753a543753282b143218690956092504250215032405310
private theorem box17606_14_gram33_checked : box17606_14_gram33.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box17606_14_gram33_run (by decide +kernel)

def box17606_14_gram31 : Tree 12 := .split 32 0x90524031432142503240a3957385926595609052926540314321956090529265985395608693954385b19460634032404310b154425180514051852121505310 0 5 (154138202082558) box17606_14_gram32 box17606_14_gram33
private theorem box17606_14_gram31_checked : box17606_14_gram31.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box17606_14_gram31_run box17606_14_gram31_left_eq box17606_14_gram31_right_eq box17606_14_gram32_checked box17606_14_gram33_checked

private def box17606_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram30_right.bind (run row17606Orientation.signs 32 0xa39573957385a37597534253a543753285b1956097a5a3957385a3758154a543905275324321324084b5a3957385a375926598534253a543753285b1432195603240a3957385a37581544253a543905275324321324084b5a3957385a37592654253753285b18031432195603240738581544253905275324321324084b5738592654253753285b1432195603240738581544253905275324321324084b5738592654253753285b1432195603240809573858154905284b5926598538653635285b185214321956095403210b1544251405121505310))).map Grid.toRows)
private def box17606_14_gram34_run0 : Option (Grid 12) := box17606_14_gram34_run0Rows.map Grid.ofRows
private theorem box17606_14_gram34_run0_eq : (box17606_14_gram30_right.bind (run row17606Orientation.signs 32 0xa39573957385a37597534253a543753285b1956097a5a3957385a3758154a543905275324321324084b5a3957385a375926598534253a543753285b1432195603240a3957385a37581544253a543905275324321324084b5a3957385a37592654253753285b18031432195603240738581544253905275324321324084b5738592654253753285b1432195603240738581544253905275324321324084b5738592654253753285b1432195603240809573858154905284b5926598538653635285b185214321956095403210b1544251405121505310)) = box17606_14_gram34_run0 := by decide +kernel

private def box17606_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram34_run0.bind (run row17606Orientation.signs 32 0xa39573957385a37597534253a543753285b1956097a5a3957385a3758154a543905275324321324084b5a3957385a375926598534253a543753285b1432195603240a3957385a37581544253a543905275324321324084b5a3957385a37592654253753285b18031432195603240738581544253905275324321324084b5738592654253753285b14321956032407385815442539052))).map Grid.toRows)
private def box17606_14_gram34_run32 : Option (Grid 12) := box17606_14_gram34_run32Rows.map Grid.ofRows
private theorem box17606_14_gram34_run32_eq : (box17606_14_gram34_run0.bind (run row17606Orientation.signs 32 0xa39573957385a37597534253a543753285b1956097a5a3957385a3758154a543905275324321324084b5a3957385a375926598534253a543753285b1432195603240a3957385a37581544253a543905275324321324084b5a3957385a37592654253753285b18031432195603240738581544253905275324321324084b5738592654253753285b14321956032407385815442539052)) = box17606_14_gram34_run32 := by decide +kernel

private def box17606_14_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram34_run32.bind (run row17606Orientation.signs 32 0xa39573957385a37597534253a543753285b1956097a5a3957385a3758154a543905275324321324084b5a3957385a375926598534253a543753285b1432195603240a3957385a37581544253a5439052753243213240))).map Grid.toRows)
private def box17606_14_gram34_run64 : Option (Grid 12) := box17606_14_gram34_run64Rows.map Grid.ofRows
private theorem box17606_14_gram34_run64_eq : (box17606_14_gram34_run32.bind (run row17606Orientation.signs 32 0xa39573957385a37597534253a543753285b1956097a5a3957385a3758154a543905275324321324084b5a3957385a375926598534253a543753285b1432195603240a3957385a37581544253a5439052753243213240)) = box17606_14_gram34_run64 := by decide +kernel

private def box17606_14_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram34_run64.bind (run row17606Orientation.signs 11 0xa39573957385a37597534253a543753285b1956097a5))).map Grid.toRows)
private def box17606_14_gram34_run96 : Option (Grid 12) := box17606_14_gram34_run96Rows.map Grid.ofRows
private theorem box17606_14_gram34_run96_eq : (box17606_14_gram34_run64.bind (run row17606Orientation.signs 11 0xa39573957385a37597534253a543753285b1956097a5)) = box17606_14_gram34_run96 := by decide +kernel

private theorem box17606_14_gram34_run : box17606_14_gram30_right.bind (run row17606Orientation.signs 107 0xa39573957385a37597534253a543753285b1956097a5a3957385a3758154a543905275324321324084b5a3957385a375926598534253a543753285b1432195603240a3957385a37581544253a543905275324321324084b5a3957385a37592654253753285b18031432195603240738581544253905275324321324084b5738592654253753285b1432195603240738581544253905275324321324084b5738592654253753285b1432195603240809573858154905284b5926598538653635285b185214321956095403210b1544251405121505310) = box17606_14_gram34_run96 :=
  run_from_eq row17606Orientation.signs 32 75 0xa39573957385a37597534253a543753285b1956097a5a3957385a3758154a543905275324321324084b5a3957385a375926598534253a543753285b1432195603240a3957385a37581544253a543905275324321324084b5a3957385a37592654253753285b18031432195603240738581544253905275324321324084b5738592654253753285b1432195603240738581544253905275324321324084b5738592654253753285b1432195603240809573858154905284b5926598538653635285b185214321956095403210b1544251405121505310 box17606_14_gram34_run0_eq (run_from_eq row17606Orientation.signs 32 43 0xa39573957385a37597534253a543753285b1956097a5a3957385a3758154a543905275324321324084b5a3957385a375926598534253a543753285b1432195603240a3957385a37581544253a543905275324321324084b5a3957385a37592654253753285b18031432195603240738581544253905275324321324084b5738592654253753285b14321956032407385815442539052 box17606_14_gram34_run32_eq (run_from_eq row17606Orientation.signs 32 11 0xa39573957385a37597534253a543753285b1956097a5a3957385a3758154a543905275324321324084b5a3957385a375926598534253a543753285b1432195603240a3957385a37581544253a5439052753243213240 box17606_14_gram34_run64_eq (box17606_14_gram34_run96_eq)))

private def box17606_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram34_run96 0 0 0 5 (154138202082558) false).map Grid.toRows)
private def box17606_14_gram34_left : Option (Grid 12) := box17606_14_gram34_leftRows.map Grid.ofRows
private theorem box17606_14_gram34_left_eq : splitChild? row17606Orientation.signs box17606_14_gram34_run96 0 0 0 5 (154138202082558) false = box17606_14_gram34_left := by decide +kernel

private def box17606_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram34_run96 0 0 0 5 (154138202082558) true).map Grid.toRows)
private def box17606_14_gram34_right : Option (Grid 12) := box17606_14_gram34_rightRows.map Grid.ofRows
private theorem box17606_14_gram34_right_eq : splitChild? row17606Orientation.signs box17606_14_gram34_run96 0 0 0 5 (154138202082558) true = box17606_14_gram34_right := by decide +kernel

private def box17606_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram34_left.bind (run row17606Orientation.signs 14 0x928797a582659853a543753282b14321869095609250215032405310))).map Grid.toRows)
private def box17606_14_gram35_run0 : Option (Grid 12) := box17606_14_gram35_run0Rows.map Grid.ofRows
private theorem box17606_14_gram35_run0_eq : (box17606_14_gram34_left.bind (run row17606Orientation.signs 14 0x928797a582659853a543753282b14321869095609250215032405310)) = box17606_14_gram35_run0 := by decide +kernel

private theorem box17606_14_gram35_run : box17606_14_gram34_left.bind (run row17606Orientation.signs 14 0x928797a582659853a543753282b14321869095609250215032405310) = box17606_14_gram35_run0 :=
  box17606_14_gram35_run0_eq

def box17606_14_gram35 : Tree 12 := .close 14 0x928797a582659853a543753282b14321869095609250215032405310
private theorem box17606_14_gram35_checked : box17606_14_gram35.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box17606_14_gram35_run (by decide +kernel)

private def box17606_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram34_right.bind (run row17606Orientation.signs 13 0x5397958797a573a5a39573859853a54375324321956021505310))).map Grid.toRows)
private def box17606_14_gram36_run0 : Option (Grid 12) := box17606_14_gram36_run0Rows.map Grid.ofRows
private theorem box17606_14_gram36_run0_eq : (box17606_14_gram34_right.bind (run row17606Orientation.signs 13 0x5397958797a573a5a39573859853a54375324321956021505310)) = box17606_14_gram36_run0 := by decide +kernel

private theorem box17606_14_gram36_run : box17606_14_gram34_right.bind (run row17606Orientation.signs 13 0x5397958797a573a5a39573859853a54375324321956021505310) = box17606_14_gram36_run0 :=
  box17606_14_gram36_run0_eq

def box17606_14_gram36 : Tree 12 := .close 13 0x5397958797a573a5a39573859853a54375324321956021505310
private theorem box17606_14_gram36_checked : box17606_14_gram36.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box17606_14_gram36_run (by decide +kernel)

def box17606_14_gram34 : Tree 12 := .split 107 0xa39573957385a37597534253a543753285b1956097a5a3957385a3758154a543905275324321324084b5a3957385a375926598534253a543753285b1432195603240a3957385a37581544253a543905275324321324084b5a3957385a37592654253753285b18031432195603240738581544253905275324321324084b5738592654253753285b1432195603240738581544253905275324321324084b5738592654253753285b1432195603240809573858154905284b5926598538653635285b185214321956095403210b1544251405121505310 0 5 (154138202082558) box17606_14_gram35 box17606_14_gram36
private theorem box17606_14_gram34_checked : box17606_14_gram34.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box17606_14_gram34_run box17606_14_gram34_left_eq box17606_14_gram34_right_eq box17606_14_gram35_checked box17606_14_gram36_checked

def box17606_14_gram30 : Tree 12 := .split 5 0x9460605282b140512150 1 5 (143099958150569) box17606_14_gram31 box17606_14_gram34
private theorem box17606_14_gram30_checked : box17606_14_gram30.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box17606_14_gram30_run box17606_14_gram30_left_eq box17606_14_gram30_right_eq box17606_14_gram31_checked box17606_14_gram34_checked

def box17606_14_gram24 : Tree 12 := .split 1 0xb154 0 5 (143099958150569) box17606_14_gram25 box17606_14_gram30
private theorem box17606_14_gram24_checked : box17606_14_gram24.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box17606_14_gram24_run box17606_14_gram24_left_eq box17606_14_gram24_right_eq box17606_14_gram25_checked box17606_14_gram30_checked

private def box17606_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram23_right.bind (run row17606Orientation.signs 21 0x215442539543432121303210215442534321213032102154946042502130432032102154405121505310))).map Grid.toRows)
private def box17606_14_gram37_run0 : Option (Grid 12) := box17606_14_gram37_run0Rows.map Grid.ofRows
private theorem box17606_14_gram37_run0_eq : (box17606_14_gram23_right.bind (run row17606Orientation.signs 21 0x215442539543432121303210215442534321213032102154946042502130432032102154405121505310)) = box17606_14_gram37_run0 := by decide +kernel

private theorem box17606_14_gram37_run : box17606_14_gram23_right.bind (run row17606Orientation.signs 21 0x215442539543432121303210215442534321213032102154946042502130432032102154405121505310) = box17606_14_gram37_run0 :=
  box17606_14_gram37_run0_eq

private def box17606_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram37_run0 0 0 0 5 (143099958150569) false).map Grid.toRows)
private def box17606_14_gram37_left : Option (Grid 12) := box17606_14_gram37_leftRows.map Grid.ofRows
private theorem box17606_14_gram37_left_eq : splitChild? row17606Orientation.signs box17606_14_gram37_run0 0 0 0 5 (143099958150569) false = box17606_14_gram37_left := by decide +kernel

private def box17606_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram37_run0 0 0 0 5 (143099958150569) true).map Grid.toRows)
private def box17606_14_gram37_right : Option (Grid 12) := box17606_14_gram37_rightRows.map Grid.ofRows
private theorem box17606_14_gram37_right_eq : splitChild? row17606Orientation.signs box17606_14_gram37_run0 0 0 0 5 (143099958150569) true = box17606_14_gram37_right := by decide +kernel

private def box17606_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram37_left.bind (run row17606Orientation.signs 32 0x512021b882a7b154a853a543a24385b15120a395b1544253a543813282b14321213053205120321082a7a395b154a853a543a24385b143212130532051203210a395b1544253853282b14321956021305320512053103210b15460522150213051203210))).map Grid.toRows)
private def box17606_14_gram38_run0 : Option (Grid 12) := box17606_14_gram38_run0Rows.map Grid.ofRows
private theorem box17606_14_gram38_run0_eq : (box17606_14_gram37_left.bind (run row17606Orientation.signs 32 0x512021b882a7b154a853a543a24385b15120a395b1544253a543813282b14321213053205120321082a7a395b154a853a543a24385b143212130532051203210a395b1544253853282b14321956021305320512053103210b15460522150213051203210)) = box17606_14_gram38_run0 := by decide +kernel

private def box17606_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram38_run0.bind (run row17606Orientation.signs 18 0x512021b882a7b154a853a543a24385b15120a395b1544253a543813282b1432121305320))).map Grid.toRows)
private def box17606_14_gram38_run32 : Option (Grid 12) := box17606_14_gram38_run32Rows.map Grid.ofRows
private theorem box17606_14_gram38_run32_eq : (box17606_14_gram38_run0.bind (run row17606Orientation.signs 18 0x512021b882a7b154a853a543a24385b15120a395b1544253a543813282b1432121305320)) = box17606_14_gram38_run32 := by decide +kernel

private theorem box17606_14_gram38_run : box17606_14_gram37_left.bind (run row17606Orientation.signs 50 0x512021b882a7b154a853a543a24385b15120a395b1544253a543813282b14321213053205120321082a7a395b154a853a543a24385b143212130532051203210a395b1544253853282b14321956021305320512053103210b15460522150213051203210) = box17606_14_gram38_run32 :=
  run_from_eq row17606Orientation.signs 32 18 0x512021b882a7b154a853a543a24385b15120a395b1544253a543813282b14321213053205120321082a7a395b154a853a543a24385b143212130532051203210a395b1544253853282b14321956021305320512053103210b15460522150213051203210 box17606_14_gram38_run0_eq (box17606_14_gram38_run32_eq)

def box17606_14_gram38 : Tree 12 := .close 50 0x512021b882a7b154a853a543a24385b15120a395b1544253a543813282b14321213053205120321082a7a395b154a853a543a24385b143212130532051203210a395b1544253853282b14321956021305320512053103210b15460522150213051203210
private theorem box17606_14_gram38_checked : box17606_14_gram38.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box17606_14_gram38_run (by decide +kernel)

private def box17606_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram37_right.bind (run row17606Orientation.signs 32 0x53969265215442536390956032109052213032105396926543216390956090529265956021306310321090526142926521544253432195604253905292659560905292659560615260524052213053103210))).map Grid.toRows)
private def box17606_14_gram39_run0 : Option (Grid 12) := box17606_14_gram39_run0Rows.map Grid.ofRows
private theorem box17606_14_gram39_run0_eq : (box17606_14_gram37_right.bind (run row17606Orientation.signs 32 0x53969265215442536390956032109052213032105396926543216390956090529265956021306310321090526142926521544253432195604253905292659560905292659560615260524052213053103210)) = box17606_14_gram39_run0 := by decide +kernel

private def box17606_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram39_run0.bind (run row17606Orientation.signs 9 0x539692652154425363909560321090522130))).map Grid.toRows)
private def box17606_14_gram39_run32 : Option (Grid 12) := box17606_14_gram39_run32Rows.map Grid.ofRows
private theorem box17606_14_gram39_run32_eq : (box17606_14_gram39_run0.bind (run row17606Orientation.signs 9 0x539692652154425363909560321090522130)) = box17606_14_gram39_run32 := by decide +kernel

private theorem box17606_14_gram39_run : box17606_14_gram37_right.bind (run row17606Orientation.signs 41 0x53969265215442536390956032109052213032105396926543216390956090529265956021306310321090526142926521544253432195604253905292659560905292659560615260524052213053103210) = box17606_14_gram39_run32 :=
  run_from_eq row17606Orientation.signs 32 9 0x53969265215442536390956032109052213032105396926543216390956090529265956021306310321090526142926521544253432195604253905292659560905292659560615260524052213053103210 box17606_14_gram39_run0_eq (box17606_14_gram39_run32_eq)

private def box17606_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram39_run32 0 0 1 5 (187252933878527) false).map Grid.toRows)
private def box17606_14_gram39_left : Option (Grid 12) := box17606_14_gram39_leftRows.map Grid.ofRows
private theorem box17606_14_gram39_left_eq : splitChild? row17606Orientation.signs box17606_14_gram39_run32 0 0 1 5 (187252933878527) false = box17606_14_gram39_left := by decide +kernel

private def box17606_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram39_run32 0 0 1 5 (187252933878527) true).map Grid.toRows)
private def box17606_14_gram39_right : Option (Grid 12) := box17606_14_gram39_rightRows.map Grid.ofRows
private theorem box17606_14_gram39_right_eq : splitChild? row17606Orientation.signs box17606_14_gram39_run32 0 0 1 5 (187252933878527) true = box17606_14_gram39_right := by decide +kernel

private def box17606_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram39_left.bind (run row17606Orientation.signs 32 0x43213240213042539052432132402130a39592652154425343219560324021304253905285b14321324021309265853282b143219560324021303210b1542154425390524051432153103210))).map Grid.toRows)
private def box17606_14_gram40_run0 : Option (Grid 12) := box17606_14_gram40_run0Rows.map Grid.ofRows
private theorem box17606_14_gram40_run0_eq : (box17606_14_gram39_left.bind (run row17606Orientation.signs 32 0x43213240213042539052432132402130a39592652154425343219560324021304253905285b14321324021309265853282b143219560324021303210b1542154425390524051432153103210)) = box17606_14_gram40_run0 := by decide +kernel

private def box17606_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram40_run0.bind (run row17606Orientation.signs 6 0x432132402130425390524321))).map Grid.toRows)
private def box17606_14_gram40_run32 : Option (Grid 12) := box17606_14_gram40_run32Rows.map Grid.ofRows
private theorem box17606_14_gram40_run32_eq : (box17606_14_gram40_run0.bind (run row17606Orientation.signs 6 0x432132402130425390524321)) = box17606_14_gram40_run32 := by decide +kernel

private theorem box17606_14_gram40_run : box17606_14_gram39_left.bind (run row17606Orientation.signs 38 0x43213240213042539052432132402130a39592652154425343219560324021304253905285b14321324021309265853282b143219560324021303210b1542154425390524051432153103210) = box17606_14_gram40_run32 :=
  run_from_eq row17606Orientation.signs 32 6 0x43213240213042539052432132402130a39592652154425343219560324021304253905285b14321324021309265853282b143219560324021303210b1542154425390524051432153103210 box17606_14_gram40_run0_eq (box17606_14_gram40_run32_eq)

private def box17606_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram40_run32 0 0 0 5 (154138202082558) false).map Grid.toRows)
private def box17606_14_gram40_left : Option (Grid 12) := box17606_14_gram40_leftRows.map Grid.ofRows
private theorem box17606_14_gram40_left_eq : splitChild? row17606Orientation.signs box17606_14_gram40_run32 0 0 0 5 (154138202082558) false = box17606_14_gram40_left := by decide +kernel

private def box17606_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram40_run32 0 0 0 5 (154138202082558) true).map Grid.toRows)
private def box17606_14_gram40_right : Option (Grid 12) := box17606_14_gram40_rightRows.map Grid.ofRows
private theorem box17606_14_gram40_right_eq : splitChild? row17606Orientation.signs box17606_14_gram40_run32 0 0 0 5 (154138202082558) true = box17606_14_gram40_right := by decide +kernel

private def box17606_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram40_left.bind (run row17606Orientation.signs 32 0x328773a5a395a543a342753282b143219560321021b882a7a287a3957385a8534253a543a2439052753282b14321956021303210a395738592654253a5436052432195602150324021305310))).map Grid.toRows)
private def box17606_14_gram41_run0 : Option (Grid 12) := box17606_14_gram41_run0Rows.map Grid.ofRows
private theorem box17606_14_gram41_run0_eq : (box17606_14_gram40_left.bind (run row17606Orientation.signs 32 0x328773a5a395a543a342753282b143219560321021b882a7a287a3957385a8534253a543a2439052753282b14321956021303210a395738592654253a5436052432195602150324021305310)) = box17606_14_gram41_run0 := by decide +kernel

private def box17606_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram41_run0.bind (run row17606Orientation.signs 6 0x328773a5a395a543a3427532))).map Grid.toRows)
private def box17606_14_gram41_run32 : Option (Grid 12) := box17606_14_gram41_run32Rows.map Grid.ofRows
private theorem box17606_14_gram41_run32_eq : (box17606_14_gram41_run0.bind (run row17606Orientation.signs 6 0x328773a5a395a543a3427532)) = box17606_14_gram41_run32 := by decide +kernel

private theorem box17606_14_gram41_run : box17606_14_gram40_left.bind (run row17606Orientation.signs 38 0x328773a5a395a543a342753282b143219560321021b882a7a287a3957385a8534253a543a2439052753282b14321956021303210a395738592654253a5436052432195602150324021305310) = box17606_14_gram41_run32 :=
  run_from_eq row17606Orientation.signs 32 6 0x328773a5a395a543a342753282b143219560321021b882a7a287a3957385a8534253a543a2439052753282b14321956021303210a395738592654253a5436052432195602150324021305310 box17606_14_gram41_run0_eq (box17606_14_gram41_run32_eq)

def box17606_14_gram41 : Tree 12 := .close 38 0x328773a5a395a543a342753282b143219560321021b882a7a287a3957385a8534253a543a2439052753282b14321956021303210a395738592654253a5436052432195602150324021305310
private theorem box17606_14_gram41_checked : box17606_14_gram41.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box17606_14_gram41_run (by decide +kernel)

private def box17606_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram40_right.bind (run row17606Orientation.signs 5 0x52969260925090526052))).map Grid.toRows)
private def box17606_14_gram42_run0 : Option (Grid 12) := box17606_14_gram42_run0Rows.map Grid.ofRows
private theorem box17606_14_gram42_run0_eq : (box17606_14_gram40_right.bind (run row17606Orientation.signs 5 0x52969260925090526052)) = box17606_14_gram42_run0 := by decide +kernel

private theorem box17606_14_gram42_run : box17606_14_gram40_right.bind (run row17606Orientation.signs 5 0x52969260925090526052) = box17606_14_gram42_run0 :=
  box17606_14_gram42_run0_eq

def box17606_14_gram42 : Tree 12 := .close 5 0x52969260925090526052
private theorem box17606_14_gram42_checked : box17606_14_gram42.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box17606_14_gram42_run (by decide +kernel)

def box17606_14_gram40 : Tree 12 := .split 38 0x43213240213042539052432132402130a39592652154425343219560324021304253905285b14321324021309265853282b143219560324021303210b1542154425390524051432153103210 0 5 (154138202082558) box17606_14_gram41 box17606_14_gram42
private theorem box17606_14_gram40_checked : box17606_14_gram40.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box17606_14_gram40_run box17606_14_gram40_left_eq box17606_14_gram40_right_eq box17606_14_gram41_checked box17606_14_gram42_checked

private def box17606_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram39_right.bind (run row17606Orientation.signs 25 0x953232515321213032105396926551b421b46342b142953242b1b24143212130321021b4b154425343212150213053103210))).map Grid.toRows)
private def box17606_14_gram43_run0 : Option (Grid 12) := box17606_14_gram43_run0Rows.map Grid.ofRows
private theorem box17606_14_gram43_run0_eq : (box17606_14_gram39_right.bind (run row17606Orientation.signs 25 0x953232515321213032105396926551b421b46342b142953242b1b24143212130321021b4b154425343212150213053103210)) = box17606_14_gram43_run0 := by decide +kernel

private theorem box17606_14_gram43_run : box17606_14_gram39_right.bind (run row17606Orientation.signs 25 0x953232515321213032105396926551b421b46342b142953242b1b24143212130321021b4b154425343212150213053103210) = box17606_14_gram43_run0 :=
  box17606_14_gram43_run0_eq

def box17606_14_gram43 : Tree 12 := .close 25 0x953232515321213032105396926551b421b46342b142953242b1b24143212130321021b4b154425343212150213053103210
private theorem box17606_14_gram43_checked : box17606_14_gram43.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box17606_14_gram43_run (by decide +kernel)

def box17606_14_gram39 : Tree 12 := .split 41 0x53969265215442536390956032109052213032105396926543216390956090529265956021306310321090526142926521544253432195604253905292659560905292659560615260524052213053103210 1 5 (187252933878527) box17606_14_gram40 box17606_14_gram43
private theorem box17606_14_gram39_checked : box17606_14_gram39.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box17606_14_gram39_run box17606_14_gram39_left_eq box17606_14_gram39_right_eq box17606_14_gram40_checked box17606_14_gram43_checked

def box17606_14_gram37 : Tree 12 := .split 21 0x215442539543432121303210215442534321213032102154946042502130432032102154405121505310 0 5 (143099958150569) box17606_14_gram38 box17606_14_gram39
private theorem box17606_14_gram37_checked : box17606_14_gram37.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box17606_14_gram37_run box17606_14_gram37_left_eq box17606_14_gram37_right_eq box17606_14_gram38_checked box17606_14_gram39_checked

def box17606_14_gram23 : Tree 12 := .split 1 0x6052 1 5 (165176446014548) box17606_14_gram24 box17606_14_gram37
theorem box17606_14_gram23_checked : box17606_14_gram23.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box17606_14_gram23_run box17606_14_gram23_left_eq box17606_14_gram23_right_eq box17606_14_gram24_checked box17606_14_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
