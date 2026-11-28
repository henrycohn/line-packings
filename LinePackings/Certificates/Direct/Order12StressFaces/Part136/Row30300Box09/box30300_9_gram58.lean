module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.Bounds

/-! # Gram checks for row 30300 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_9_gram58_run : box30300_9_gram46_right.bind (run row30300Orientation.signs 0 0x0) = box30300_9_gram46_right :=
  run_from_zero row30300Orientation.signs 0 box30300_9_gram46_right

private def box30300_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram46_right 0 0 4 5 (103149883684098) false).map Grid.toRows)
private def box30300_9_gram58_left : Option (Grid 12) := box30300_9_gram58_leftRows.map Grid.ofRows
private theorem box30300_9_gram58_left_eq : splitChild? row30300Orientation.signs box30300_9_gram46_right 0 0 4 5 (103149883684098) false = box30300_9_gram58_left := by decide +kernel

private def box30300_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram46_right 0 0 4 5 (103149883684098) true).map Grid.toRows)
private def box30300_9_gram58_right : Option (Grid 12) := box30300_9_gram58_rightRows.map Grid.ofRows
private theorem box30300_9_gram58_right_eq : splitChild? row30300Orientation.signs box30300_9_gram46_right 0 0 4 5 (103149883684098) true = box30300_9_gram58_right := by decide +kernel

private def box30300_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram58_left.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_9_gram59_run0 : Option (Grid 12) := box30300_9_gram59_run0Rows.map Grid.ofRows
private theorem box30300_9_gram59_run0_eq : (box30300_9_gram58_left.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_9_gram59_run0 := by decide +kernel

private theorem box30300_9_gram59_run : box30300_9_gram58_left.bind (run row30300Orientation.signs 2 0x21949154) = box30300_9_gram59_run0 :=
  box30300_9_gram59_run0_eq

private def box30300_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram59_run0 0 0 5 6 (95925795842076) false).map Grid.toRows)
private def box30300_9_gram59_left : Option (Grid 12) := box30300_9_gram59_leftRows.map Grid.ofRows
private theorem box30300_9_gram59_left_eq : splitChild? row30300Orientation.signs box30300_9_gram59_run0 0 0 5 6 (95925795842076) false = box30300_9_gram59_left := by decide +kernel

private def box30300_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram59_run0 0 0 5 6 (95925795842076) true).map Grid.toRows)
private def box30300_9_gram59_right : Option (Grid 12) := box30300_9_gram59_rightRows.map Grid.ofRows
private theorem box30300_9_gram59_right_eq : splitChild? row30300Orientation.signs box30300_9_gram59_run0 0 0 5 6 (95925795842076) true = box30300_9_gram59_right := by decide +kernel

private def box30300_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram59_left.bind (run row30300Orientation.signs 4 0xb286746582658564))).map Grid.toRows)
private def box30300_9_gram60_run0 : Option (Grid 12) := box30300_9_gram60_run0Rows.map Grid.ofRows
private theorem box30300_9_gram60_run0_eq : (box30300_9_gram59_left.bind (run row30300Orientation.signs 4 0xb286746582658564)) = box30300_9_gram60_run0 := by decide +kernel

private theorem box30300_9_gram60_run : box30300_9_gram59_left.bind (run row30300Orientation.signs 4 0xb286746582658564) = box30300_9_gram60_run0 :=
  box30300_9_gram60_run0_eq

private def box30300_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram60_run0 0 0 4 5 (97447563911085) false).map Grid.toRows)
private def box30300_9_gram60_left : Option (Grid 12) := box30300_9_gram60_leftRows.map Grid.ofRows
private theorem box30300_9_gram60_left_eq : splitChild? row30300Orientation.signs box30300_9_gram60_run0 0 0 4 5 (97447563911085) false = box30300_9_gram60_left := by decide +kernel

private def box30300_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram60_run0 0 0 4 5 (97447563911085) true).map Grid.toRows)
private def box30300_9_gram60_right : Option (Grid 12) := box30300_9_gram60_rightRows.map Grid.ofRows
private theorem box30300_9_gram60_right_eq : splitChild? row30300Orientation.signs box30300_9_gram60_run0 0 0 4 5 (97447563911085) true = box30300_9_gram60_right := by decide +kernel

private def box30300_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram60_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a365536297329361321072b697b59385316572a4536175ba74b953a85398b29897b5a25492548154ba61a3619361312093b8b598b496a6858265426581652165b19461949864856496549154))).map Grid.toRows)
private def box30300_9_gram61_run0 : Option (Grid 12) := box30300_9_gram61_run0Rows.map Grid.ofRows
private theorem box30300_9_gram61_run0_eq : (box30300_9_gram60_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a365536297329361321072b697b59385316572a4536175ba74b953a85398b29897b5a25492548154ba61a3619361312093b8b598b496a6858265426581652165b19461949864856496549154)) = box30300_9_gram61_run0 := by decide +kernel

private def box30300_9_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram61_run0.bind (run row30300Orientation.signs 12 0x32103298319893b7b3a7b385a365536297329361321072b6))).map Grid.toRows)
private def box30300_9_gram61_run32 : Option (Grid 12) := box30300_9_gram61_run32Rows.map Grid.ofRows
private theorem box30300_9_gram61_run32_eq : (box30300_9_gram61_run0.bind (run row30300Orientation.signs 12 0x32103298319893b7b3a7b385a365536297329361321072b6)) = box30300_9_gram61_run32 := by decide +kernel

private theorem box30300_9_gram61_run : box30300_9_gram60_left.bind (run row30300Orientation.signs 44 0x32103298319893b7b3a7b385a365536297329361321072b697b59385316572a4536175ba74b953a85398b29897b5a25492548154ba61a3619361312093b8b598b496a6858265426581652165b19461949864856496549154) = box30300_9_gram61_run32 :=
  run_from_eq row30300Orientation.signs 32 12 0x32103298319893b7b3a7b385a365536297329361321072b697b59385316572a4536175ba74b953a85398b29897b5a25492548154ba61a3619361312093b8b598b496a6858265426581652165b19461949864856496549154 box30300_9_gram61_run0_eq (box30300_9_gram61_run32_eq)

def box30300_9_gram61 : Tree 12 := .close 44 0x32103298319893b7b3a7b385a365536297329361321072b697b59385316572a4536175ba74b953a85398b29897b5a25492548154ba61a3619361312093b8b598b496a6858265426581652165b19461949864856496549154
private theorem box30300_9_gram61_checked : box30300_9_gram61.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram60_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram61_run (by decide +kernel)

private def box30300_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram60_right.bind (run row30300Orientation.signs 32 0x74b963a893b7b3a797b571a5a195b3857465a36153619051a94175ba63a853a875a492545042a6b176a1ba61a36150213120b598539871a5a19574654265216575a4b19461949864a9549654a6b19361965142514051a9415021312093b8b46574652165b19498648564a6549654a254a15491546154))).map Grid.toRows)
private def box30300_9_gram62_run0 : Option (Grid 12) := box30300_9_gram62_run0Rows.map Grid.ofRows
private theorem box30300_9_gram62_run0_eq : (box30300_9_gram60_right.bind (run row30300Orientation.signs 32 0x74b963a893b7b3a797b571a5a195b3857465a36153619051a94175ba63a853a875a492545042a6b176a1ba61a36150213120b598539871a5a19574654265216575a4b19461949864a9549654a6b19361965142514051a9415021312093b8b46574652165b19498648564a6549654a254a15491546154)) = box30300_9_gram62_run0 := by decide +kernel

private def box30300_9_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram62_run0.bind (run row30300Orientation.signs 27 0x74b963a893b7b3a797b571a5a195b3857465a36153619051a94175ba63a853a875a492545042a6b176a1ba61a36150213120b5985398))).map Grid.toRows)
private def box30300_9_gram62_run32 : Option (Grid 12) := box30300_9_gram62_run32Rows.map Grid.ofRows
private theorem box30300_9_gram62_run32_eq : (box30300_9_gram62_run0.bind (run row30300Orientation.signs 27 0x74b963a893b7b3a797b571a5a195b3857465a36153619051a94175ba63a853a875a492545042a6b176a1ba61a36150213120b5985398)) = box30300_9_gram62_run32 := by decide +kernel

private theorem box30300_9_gram62_run : box30300_9_gram60_right.bind (run row30300Orientation.signs 59 0x74b963a893b7b3a797b571a5a195b3857465a36153619051a94175ba63a853a875a492545042a6b176a1ba61a36150213120b598539871a5a19574654265216575a4b19461949864a9549654a6b19361965142514051a9415021312093b8b46574652165b19498648564a6549654a254a15491546154) = box30300_9_gram62_run32 :=
  run_from_eq row30300Orientation.signs 32 27 0x74b963a893b7b3a797b571a5a195b3857465a36153619051a94175ba63a853a875a492545042a6b176a1ba61a36150213120b598539871a5a19574654265216575a4b19461949864a9549654a6b19361965142514051a9415021312093b8b46574652165b19498648564a6549654a254a15491546154 box30300_9_gram62_run0_eq (box30300_9_gram62_run32_eq)

private def box30300_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram62_run32 0 0 5 6 (90739482343493) false).map Grid.toRows)
private def box30300_9_gram62_left : Option (Grid 12) := box30300_9_gram62_leftRows.map Grid.ofRows
private theorem box30300_9_gram62_left_eq : splitChild? row30300Orientation.signs box30300_9_gram62_run32 0 0 5 6 (90739482343493) false = box30300_9_gram62_left := by decide +kernel

private def box30300_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram62_run32 0 0 5 6 (90739482343493) true).map Grid.toRows)
private def box30300_9_gram62_right : Option (Grid 12) := box30300_9_gram62_rightRows.map Grid.ofRows
private theorem box30300_9_gram62_right_eq : splitChild? row30300Orientation.signs box30300_9_gram62_run32 0 0 5 6 (90739482343493) true = box30300_9_gram62_right := by decide +kernel

private def box30300_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram62_left.bind (run row30300Orientation.signs 28 0x329893b7b3a7b385925453629732a36193613120321063a853a8b59872b631a6a195a985a685b26582654265216572a46194986485649654))).map Grid.toRows)
private def box30300_9_gram63_run0 : Option (Grid 12) := box30300_9_gram63_run0Rows.map Grid.ofRows
private theorem box30300_9_gram63_run0_eq : (box30300_9_gram62_left.bind (run row30300Orientation.signs 28 0x329893b7b3a7b385925453629732a36193613120321063a853a8b59872b631a6a195a985a685b26582654265216572a46194986485649654)) = box30300_9_gram63_run0 := by decide +kernel

private theorem box30300_9_gram63_run : box30300_9_gram62_left.bind (run row30300Orientation.signs 28 0x329893b7b3a7b385925453629732a36193613120321063a853a8b59872b631a6a195a985a685b26582654265216572a46194986485649654) = box30300_9_gram63_run0 :=
  box30300_9_gram63_run0_eq

def box30300_9_gram63 : Tree 12 := .close 28 0x329893b7b3a7b385925453629732a36193613120321063a853a8b59872b631a6a195a985a685b26582654265216572a46194986485649654
private theorem box30300_9_gram63_checked : box30300_9_gram63.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram62_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram63_run (by decide +kernel)

private def box30300_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram62_right.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a7b3859254815497329761a3619361536171303120321063a853a8b59893b7b3a772b6819631967096b385b865b26582654265216572a498648564a654965461546052a361))).map Grid.toRows)
private def box30300_9_gram64_run0 : Option (Grid 12) := box30300_9_gram64_run0Rows.map Grid.ofRows
private theorem box30300_9_gram64_run0_eq : (box30300_9_gram62_right.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a7b3859254815497329761a3619361536171303120321063a853a8b59893b7b3a772b6819631967096b385b865b26582654265216572a498648564a654965461546052a361)) = box30300_9_gram64_run0 := by decide +kernel

private def box30300_9_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram64_run0.bind (run row30300Orientation.signs 10 0x93212130312032103298319893b7b3a7b3859254))).map Grid.toRows)
private def box30300_9_gram64_run32 : Option (Grid 12) := box30300_9_gram64_run32Rows.map Grid.ofRows
private theorem box30300_9_gram64_run32_eq : (box30300_9_gram64_run0.bind (run row30300Orientation.signs 10 0x93212130312032103298319893b7b3a7b3859254)) = box30300_9_gram64_run32 := by decide +kernel

private theorem box30300_9_gram64_run : box30300_9_gram62_right.bind (run row30300Orientation.signs 42 0x93212130312032103298319893b7b3a7b3859254815497329761a3619361536171303120321063a853a8b59893b7b3a772b6819631967096b385b865b26582654265216572a498648564a654965461546052a361) = box30300_9_gram64_run32 :=
  run_from_eq row30300Orientation.signs 32 10 0x93212130312032103298319893b7b3a7b3859254815497329761a3619361536171303120321063a853a8b59893b7b3a772b6819631967096b385b865b26582654265216572a498648564a654965461546052a361 box30300_9_gram64_run0_eq (box30300_9_gram64_run32_eq)

def box30300_9_gram64 : Tree 12 := .close 42 0x93212130312032103298319893b7b3a7b3859254815497329761a3619361536171303120321063a853a8b59893b7b3a772b6819631967096b385b865b26582654265216572a498648564a654965461546052a361
private theorem box30300_9_gram64_checked : box30300_9_gram64.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram62_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram64_run (by decide +kernel)

def box30300_9_gram62 : Tree 12 := .split 59 0x74b963a893b7b3a797b571a5a195b3857465a36153619051a94175ba63a853a875a492545042a6b176a1ba61a36150213120b598539871a5a19574654265216575a4b19461949864a9549654a6b19361965142514051a9415021312093b8b46574652165b19498648564a6549654a254a15491546154 5 6 (90739482343493) box30300_9_gram63 box30300_9_gram64
private theorem box30300_9_gram62_checked : box30300_9_gram62.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram60_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram62_run box30300_9_gram62_left_eq box30300_9_gram62_right_eq box30300_9_gram63_checked box30300_9_gram64_checked

def box30300_9_gram60 : Tree 12 := .split 4 0xb286746582658564 4 5 (97447563911085) box30300_9_gram61 box30300_9_gram62
private theorem box30300_9_gram60_checked : box30300_9_gram60.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram59_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram60_run box30300_9_gram60_left_eq box30300_9_gram60_right_eq box30300_9_gram61_checked box30300_9_gram62_checked

private def box30300_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram59_right.bind (run row30300Orientation.signs 16 0xa942a2659254a6b193b842b6b265b594b1948196b286b46582658564a6549654))).map Grid.toRows)
private def box30300_9_gram65_run0 : Option (Grid 12) := box30300_9_gram65_run0Rows.map Grid.ofRows
private theorem box30300_9_gram65_run0_eq : (box30300_9_gram59_right.bind (run row30300Orientation.signs 16 0xa942a2659254a6b193b842b6b265b594b1948196b286b46582658564a6549654)) = box30300_9_gram65_run0 := by decide +kernel

private theorem box30300_9_gram65_run : box30300_9_gram59_right.bind (run row30300Orientation.signs 16 0xa942a2659254a6b193b842b6b265b594b1948196b286b46582658564a6549654) = box30300_9_gram65_run0 :=
  box30300_9_gram65_run0_eq

private def box30300_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram65_run0 0 0 4 5 (97447563911085) false).map Grid.toRows)
private def box30300_9_gram65_left : Option (Grid 12) := box30300_9_gram65_leftRows.map Grid.ofRows
private theorem box30300_9_gram65_left_eq : splitChild? row30300Orientation.signs box30300_9_gram65_run0 0 0 4 5 (97447563911085) false = box30300_9_gram65_left := by decide +kernel

private def box30300_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram65_run0 0 0 4 5 (97447563911085) true).map Grid.toRows)
private def box30300_9_gram65_right : Option (Grid 12) := box30300_9_gram65_rightRows.map Grid.ofRows
private theorem box30300_9_gram65_right_eq : splitChild? row30300Orientation.signs box30300_9_gram65_run0 0 0 4 5 (97447563911085) true = box30300_9_gram65_right := by decide +kernel

private def box30300_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram65_left.bind (run row30300Orientation.signs 32 0x319693b7b37697b575a4746575a476a1b36163a871a5746575a4a36175ba63a8ba61a36131207465216575a461848154a6b1a1957465b594b19461848564a954965491548154))).map Grid.toRows)
private def box30300_9_gram66_run0 : Option (Grid 12) := box30300_9_gram66_run0Rows.map Grid.ofRows
private theorem box30300_9_gram66_run0_eq : (box30300_9_gram65_left.bind (run row30300Orientation.signs 32 0x319693b7b37697b575a4746575a476a1b36163a871a5746575a4a36175ba63a8ba61a36131207465216575a461848154a6b1a1957465b594b19461848564a954965491548154)) = box30300_9_gram66_run0 := by decide +kernel

private def box30300_9_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram66_run0.bind (run row30300Orientation.signs 3 0x319693b7b376))).map Grid.toRows)
private def box30300_9_gram66_run32 : Option (Grid 12) := box30300_9_gram66_run32Rows.map Grid.ofRows
private theorem box30300_9_gram66_run32_eq : (box30300_9_gram66_run0.bind (run row30300Orientation.signs 3 0x319693b7b376)) = box30300_9_gram66_run32 := by decide +kernel

private theorem box30300_9_gram66_run : box30300_9_gram65_left.bind (run row30300Orientation.signs 35 0x319693b7b37697b575a4746575a476a1b36163a871a5746575a4a36175ba63a8ba61a36131207465216575a461848154a6b1a1957465b594b19461848564a954965491548154) = box30300_9_gram66_run32 :=
  run_from_eq row30300Orientation.signs 32 3 0x319693b7b37697b575a4746575a476a1b36163a871a5746575a4a36175ba63a8ba61a36131207465216575a461848154a6b1a1957465b594b19461848564a954965491548154 box30300_9_gram66_run0_eq (box30300_9_gram66_run32_eq)

private def box30300_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram66_run32 0 0 5 6 (101112109340659) false).map Grid.toRows)
private def box30300_9_gram66_left : Option (Grid 12) := box30300_9_gram66_leftRows.map Grid.ofRows
private theorem box30300_9_gram66_left_eq : splitChild? row30300Orientation.signs box30300_9_gram66_run32 0 0 5 6 (101112109340659) false = box30300_9_gram66_left := by decide +kernel

private def box30300_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram66_run32 0 0 5 6 (101112109340659) true).map Grid.toRows)
private def box30300_9_gram66_right : Option (Grid 12) := box30300_9_gram66_rightRows.map Grid.ofRows
private theorem box30300_9_gram66_right_eq : splitChild? row30300Orientation.signs box30300_9_gram66_run32 0 0 5 6 (101112109340659) true = box30300_9_gram66_right := by decide +kernel

private def box30300_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram66_left.bind (run row30300Orientation.signs 29 0x93b7b3a7b385a3659382536297323210b59893b7316572a49254b36193615361312074b953a85398a26582654265216598648564965461549361))).map Grid.toRows)
private def box30300_9_gram67_run0 : Option (Grid 12) := box30300_9_gram67_run0Rows.map Grid.ofRows
private theorem box30300_9_gram67_run0_eq : (box30300_9_gram66_left.bind (run row30300Orientation.signs 29 0x93b7b3a7b385a3659382536297323210b59893b7316572a49254b36193615361312074b953a85398a26582654265216598648564965461549361)) = box30300_9_gram67_run0 := by decide +kernel

private theorem box30300_9_gram67_run : box30300_9_gram66_left.bind (run row30300Orientation.signs 29 0x93b7b3a7b385a3659382536297323210b59893b7316572a49254b36193615361312074b953a85398a26582654265216598648564965461549361) = box30300_9_gram67_run0 :=
  box30300_9_gram67_run0_eq

def box30300_9_gram67 : Tree 12 := .close 29 0x93b7b3a7b385a3659382536297323210b59893b7316572a49254b36193615361312074b953a85398a26582654265216598648564965461549361
private theorem box30300_9_gram67_checked : box30300_9_gram67.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram66_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram67_run (by decide +kernel)

private def box30300_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram66_right.bind (run row30300Orientation.signs 32 0x4321213031203210329893b73196b37692549763438276a1b36193613290316096b893b742b6b37697b571a5b265216575a4b594b1946184b86498548154439276a1b36190619051316075ba63a83196b586b465746582658564a6549654605293615061))).map Grid.toRows)
private def box30300_9_gram68_run0 : Option (Grid 12) := box30300_9_gram68_run0Rows.map Grid.ofRows
private theorem box30300_9_gram68_run0_eq : (box30300_9_gram66_right.bind (run row30300Orientation.signs 32 0x4321213031203210329893b73196b37692549763438276a1b36193613290316096b893b742b6b37697b571a5b265216575a4b594b1946184b86498548154439276a1b36190619051316075ba63a83196b586b465746582658564a6549654605293615061)) = box30300_9_gram68_run0 := by decide +kernel

private def box30300_9_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram68_run0.bind (run row30300Orientation.signs 18 0x4321213031203210329893b73196b37692549763438276a1b36193613290316096b893b7))).map Grid.toRows)
private def box30300_9_gram68_run32 : Option (Grid 12) := box30300_9_gram68_run32Rows.map Grid.ofRows
private theorem box30300_9_gram68_run32_eq : (box30300_9_gram68_run0.bind (run row30300Orientation.signs 18 0x4321213031203210329893b73196b37692549763438276a1b36193613290316096b893b7)) = box30300_9_gram68_run32 := by decide +kernel

private theorem box30300_9_gram68_run : box30300_9_gram66_right.bind (run row30300Orientation.signs 50 0x4321213031203210329893b73196b37692549763438276a1b36193613290316096b893b742b6b37697b571a5b265216575a4b594b1946184b86498548154439276a1b36190619051316075ba63a83196b586b465746582658564a6549654605293615061) = box30300_9_gram68_run32 :=
  run_from_eq row30300Orientation.signs 32 18 0x4321213031203210329893b73196b37692549763438276a1b36193613290316096b893b742b6b37697b571a5b265216575a4b594b1946184b86498548154439276a1b36190619051316075ba63a83196b586b465746582658564a6549654605293615061 box30300_9_gram68_run0_eq (box30300_9_gram68_run32_eq)

def box30300_9_gram68 : Tree 12 := .close 50 0x4321213031203210329893b73196b37692549763438276a1b36193613290316096b893b742b6b37697b571a5b265216575a4b594b1946184b86498548154439276a1b36190619051316075ba63a83196b586b465746582658564a6549654605293615061
private theorem box30300_9_gram68_checked : box30300_9_gram68.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram66_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram68_run (by decide +kernel)

def box30300_9_gram66 : Tree 12 := .split 35 0x319693b7b37697b575a4746575a476a1b36163a871a5746575a4a36175ba63a8ba61a36131207465216575a461848154a6b1a1957465b594b19461848564a954965491548154 5 6 (101112109340659) box30300_9_gram67 box30300_9_gram68
private theorem box30300_9_gram66_checked : box30300_9_gram66.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram65_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram66_run box30300_9_gram66_left_eq box30300_9_gram66_right_eq box30300_9_gram67_checked box30300_9_gram68_checked

private def box30300_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram65_right.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b73196b3769254976376a1b3619361312063a893b7b37697b571a5216575a4b594b194618498548154a6b176a1b361a361312075ba63a8a37671a5a195ba65b465746582652165b594b19461848564a954a654965491548154))).map Grid.toRows)
private def box30300_9_gram69_run0 : Option (Grid 12) := box30300_9_gram69_run0Rows.map Grid.ofRows
private theorem box30300_9_gram69_run0_eq : (box30300_9_gram65_right.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b73196b3769254976376a1b3619361312063a893b7b37697b571a5216575a4b594b194618498548154a6b176a1b361a361312075ba63a8a37671a5a195ba65b465746582652165b594b19461848564a954a654965491548154)) = box30300_9_gram69_run0 := by decide +kernel

private def box30300_9_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram69_run0.bind (run row30300Orientation.signs 19 0x93212130312032103298319893b73196b3769254976376a1b3619361312063a893b7b37697b5))).map Grid.toRows)
private def box30300_9_gram69_run32 : Option (Grid 12) := box30300_9_gram69_run32Rows.map Grid.ofRows
private theorem box30300_9_gram69_run32_eq : (box30300_9_gram69_run0.bind (run row30300Orientation.signs 19 0x93212130312032103298319893b73196b3769254976376a1b3619361312063a893b7b37697b5)) = box30300_9_gram69_run32 := by decide +kernel

private theorem box30300_9_gram69_run : box30300_9_gram65_right.bind (run row30300Orientation.signs 51 0x93212130312032103298319893b73196b3769254976376a1b3619361312063a893b7b37697b571a5216575a4b594b194618498548154a6b176a1b361a361312075ba63a8a37671a5a195ba65b465746582652165b594b19461848564a954a654965491548154) = box30300_9_gram69_run32 :=
  run_from_eq row30300Orientation.signs 32 19 0x93212130312032103298319893b73196b3769254976376a1b3619361312063a893b7b37697b571a5216575a4b594b194618498548154a6b176a1b361a361312075ba63a8a37671a5a195ba65b465746582652165b594b19461848564a954a654965491548154 box30300_9_gram69_run0_eq (box30300_9_gram69_run32_eq)

def box30300_9_gram69 : Tree 12 := .close 51 0x93212130312032103298319893b73196b3769254976376a1b3619361312063a893b7b37697b571a5216575a4b594b194618498548154a6b176a1b361a361312075ba63a8a37671a5a195ba65b465746582652165b594b19461848564a954a654965491548154
private theorem box30300_9_gram69_checked : box30300_9_gram69.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram65_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram69_run (by decide +kernel)

def box30300_9_gram65 : Tree 12 := .split 16 0xa942a2659254a6b193b842b6b265b594b1948196b286b46582658564a6549654 4 5 (97447563911085) box30300_9_gram66 box30300_9_gram69
private theorem box30300_9_gram65_checked : box30300_9_gram65.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram59_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram65_run box30300_9_gram65_left_eq box30300_9_gram65_right_eq box30300_9_gram66_checked box30300_9_gram69_checked

def box30300_9_gram59 : Tree 12 := .split 2 0x21949154 5 6 (95925795842076) box30300_9_gram60 box30300_9_gram65
private theorem box30300_9_gram59_checked : box30300_9_gram59.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram58_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram59_run box30300_9_gram59_left_eq box30300_9_gram59_right_eq box30300_9_gram60_checked box30300_9_gram65_checked

private def box30300_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram58_right.bind (run row30300Orientation.signs 16 0xb594b1946184a6b193b8b2988196b4658265b19421948564a654965491548154))).map Grid.toRows)
private def box30300_9_gram70_run0 : Option (Grid 12) := box30300_9_gram70_run0Rows.map Grid.ofRows
private theorem box30300_9_gram70_run0_eq : (box30300_9_gram58_right.bind (run row30300Orientation.signs 16 0xb594b1946184a6b193b8b2988196b4658265b19421948564a654965491548154)) = box30300_9_gram70_run0 := by decide +kernel

private theorem box30300_9_gram70_run : box30300_9_gram58_right.bind (run row30300Orientation.signs 16 0xb594b1946184a6b193b8b2988196b4658265b19421948564a654965491548154) = box30300_9_gram70_run0 :=
  box30300_9_gram70_run0_eq

private def box30300_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram70_run0 0 0 5 6 (95925795842076) false).map Grid.toRows)
private def box30300_9_gram70_left : Option (Grid 12) := box30300_9_gram70_leftRows.map Grid.ofRows
private theorem box30300_9_gram70_left_eq : splitChild? row30300Orientation.signs box30300_9_gram70_run0 0 0 5 6 (95925795842076) false = box30300_9_gram70_left := by decide +kernel

private def box30300_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram70_run0 0 0 5 6 (95925795842076) true).map Grid.toRows)
private def box30300_9_gram70_right : Option (Grid 12) := box30300_9_gram70_rightRows.map Grid.ofRows
private theorem box30300_9_gram70_right_eq : splitChild? row30300Orientation.signs box30300_9_gram70_run0 0 0 5 6 (95925795842076) true = box30300_9_gram70_right := by decide +kernel

private def box30300_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram70_left.bind (run row30300Orientation.signs 16 0xa94275ba7465a26575a4a6b1a1b5746575a492545042ba6142b67465b2658564))).map Grid.toRows)
private def box30300_9_gram71_run0 : Option (Grid 12) := box30300_9_gram71_run0Rows.map Grid.ofRows
private theorem box30300_9_gram71_run0_eq : (box30300_9_gram70_left.bind (run row30300Orientation.signs 16 0xa94275ba7465a26575a4a6b1a1b5746575a492545042ba6142b67465b2658564)) = box30300_9_gram71_run0 := by decide +kernel

private theorem box30300_9_gram71_run : box30300_9_gram70_left.bind (run row30300Orientation.signs 16 0xa94275ba7465a26575a4a6b1a1b5746575a492545042ba6142b67465b2658564) = box30300_9_gram71_run0 :=
  box30300_9_gram71_run0_eq

private def box30300_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram71_run0 0 0 4 5 (108852203457111) false).map Grid.toRows)
private def box30300_9_gram71_left : Option (Grid 12) := box30300_9_gram71_leftRows.map Grid.ofRows
private theorem box30300_9_gram71_left_eq : splitChild? row30300Orientation.signs box30300_9_gram71_run0 0 0 4 5 (108852203457111) false = box30300_9_gram71_left := by decide +kernel

private def box30300_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram71_run0 0 0 4 5 (108852203457111) true).map Grid.toRows)
private def box30300_9_gram71_right : Option (Grid 12) := box30300_9_gram71_rightRows.map Grid.ofRows
private theorem box30300_9_gram71_right_eq : splitChild? row30300Orientation.signs box30300_9_gram71_run0 0 0 4 5 (108852203457111) true = box30300_9_gram71_right := by decide +kernel

private def box30300_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram71_left.bind (run row30300Orientation.signs 32 0x549343929382438253623210539893b73196b38597635362973276a19361321093b73196b37671a572a476a19761b361312075ba74b996b863a893b7b37671a5a195216571a461849854925481545342a6b176a1ba619761b361a361a941312075ba42b676a571a5a1957465b2658265216575a471a4b594b19461848564a954965491548154))).map Grid.toRows)
private def box30300_9_gram72_run0 : Option (Grid 12) := box30300_9_gram72_run0Rows.map Grid.ofRows
private theorem box30300_9_gram72_run0_eq : (box30300_9_gram71_left.bind (run row30300Orientation.signs 32 0x549343929382438253623210539893b73196b38597635362973276a19361321093b73196b37671a572a476a19761b361312075ba74b996b863a893b7b37671a5a195216571a461849854925481545342a6b176a1ba619761b361a361a941312075ba42b676a571a5a1957465b2658265216575a471a4b594b19461848564a954965491548154)) = box30300_9_gram72_run0 := by decide +kernel

private def box30300_9_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram72_run0.bind (run row30300Orientation.signs 32 0x549343929382438253623210539893b73196b38597635362973276a19361321093b73196b37671a572a476a19761b361312075ba74b996b863a893b7b37671a5a195216571a4))).map Grid.toRows)
private def box30300_9_gram72_run32 : Option (Grid 12) := box30300_9_gram72_run32Rows.map Grid.ofRows
private theorem box30300_9_gram72_run32_eq : (box30300_9_gram72_run0.bind (run row30300Orientation.signs 32 0x549343929382438253623210539893b73196b38597635362973276a19361321093b73196b37671a572a476a19761b361312075ba74b996b863a893b7b37671a5a195216571a4)) = box30300_9_gram72_run32 := by decide +kernel

private def box30300_9_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram72_run32.bind (run row30300Orientation.signs 3 0x549343929382))).map Grid.toRows)
private def box30300_9_gram72_run64 : Option (Grid 12) := box30300_9_gram72_run64Rows.map Grid.ofRows
private theorem box30300_9_gram72_run64_eq : (box30300_9_gram72_run32.bind (run row30300Orientation.signs 3 0x549343929382)) = box30300_9_gram72_run64 := by decide +kernel

private theorem box30300_9_gram72_run : box30300_9_gram71_left.bind (run row30300Orientation.signs 67 0x549343929382438253623210539893b73196b38597635362973276a19361321093b73196b37671a572a476a19761b361312075ba74b996b863a893b7b37671a5a195216571a461849854925481545342a6b176a1ba619761b361a361a941312075ba42b676a571a5a1957465b2658265216575a471a4b594b19461848564a954965491548154) = box30300_9_gram72_run64 :=
  run_from_eq row30300Orientation.signs 32 35 0x549343929382438253623210539893b73196b38597635362973276a19361321093b73196b37671a572a476a19761b361312075ba74b996b863a893b7b37671a5a195216571a461849854925481545342a6b176a1ba619761b361a361a941312075ba42b676a571a5a1957465b2658265216575a471a4b594b19461848564a954965491548154 box30300_9_gram72_run0_eq (run_from_eq row30300Orientation.signs 32 3 0x549343929382438253623210539893b73196b38597635362973276a19361321093b73196b37671a572a476a19761b361312075ba74b996b863a893b7b37671a5a195216571a4 box30300_9_gram72_run32_eq (box30300_9_gram72_run64_eq))

def box30300_9_gram72 : Tree 12 := .close 67 0x549343929382438253623210539893b73196b38597635362973276a19361321093b73196b37671a572a476a19761b361312075ba74b996b863a893b7b37671a5a195216571a461849854925481545342a6b176a1ba619761b361a361a941312075ba42b676a571a5a1957465b2658265216575a471a4b594b19461848564a954965491548154
private theorem box30300_9_gram72_checked : box30300_9_gram72.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram71_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram72_run (by decide +kernel)

private def box30300_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram71_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37697b59285216575a4b594219461849854815476a1b36193613140312075ba63a8b598a3767195b46574658265b165216575a4b1946194618485649854a6549654915481544051))).map Grid.toRows)
private def box30300_9_gram73_run0 : Option (Grid 12) := box30300_9_gram73_run0Rows.map Grid.ofRows
private theorem box30300_9_gram73_run0_eq : (box30300_9_gram71_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b37697b59285216575a4b594219461849854815476a1b36193613140312075ba63a8b598a3767195b46574658265b165216575a4b1946194618485649854a6549654915481544051)) = box30300_9_gram73_run0 := by decide +kernel

private def box30300_9_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram73_run0.bind (run row30300Orientation.signs 8 0x32103298319893b7b37697b592852165))).map Grid.toRows)
private def box30300_9_gram73_run32 : Option (Grid 12) := box30300_9_gram73_run32Rows.map Grid.ofRows
private theorem box30300_9_gram73_run32_eq : (box30300_9_gram73_run0.bind (run row30300Orientation.signs 8 0x32103298319893b7b37697b592852165)) = box30300_9_gram73_run32 := by decide +kernel

private theorem box30300_9_gram73_run : box30300_9_gram71_right.bind (run row30300Orientation.signs 40 0x32103298319893b7b37697b59285216575a4b594219461849854815476a1b36193613140312075ba63a8b598a3767195b46574658265b165216575a4b1946194618485649854a6549654915481544051) = box30300_9_gram73_run32 :=
  run_from_eq row30300Orientation.signs 32 8 0x32103298319893b7b37697b59285216575a4b594219461849854815476a1b36193613140312075ba63a8b598a3767195b46574658265b165216575a4b1946194618485649854a6549654915481544051 box30300_9_gram73_run0_eq (box30300_9_gram73_run32_eq)

def box30300_9_gram73 : Tree 12 := .close 40 0x32103298319893b7b37697b59285216575a4b594219461849854815476a1b36193613140312075ba63a8b598a3767195b46574658265b165216575a4b1946194618485649854a6549654915481544051
private theorem box30300_9_gram73_checked : box30300_9_gram73.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram71_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram73_run (by decide +kernel)

def box30300_9_gram71 : Tree 12 := .split 16 0xa94275ba7465a26575a4a6b1a1b5746575a492545042ba6142b67465b2658564 4 5 (108852203457111) box30300_9_gram72 box30300_9_gram73
private theorem box30300_9_gram71_checked : box30300_9_gram71.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram70_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram71_run box30300_9_gram71_left_eq box30300_9_gram71_right_eq box30300_9_gram72_checked box30300_9_gram73_checked

private def box30300_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram70_right.bind (run row30300Orientation.signs 32 0x32103298319893b731a77196b37697b576b576a571a5a1959285a965716575a4b594618498548154a9b1a6b1b3619361312075ba96b893b863a8b586a376a9b5a1b5ba65b865b46574658265b165216598648564a6549654))).map Grid.toRows)
private def box30300_9_gram74_run0 : Option (Grid 12) := box30300_9_gram74_run0Rows.map Grid.ofRows
private theorem box30300_9_gram74_run0_eq : (box30300_9_gram70_right.bind (run row30300Orientation.signs 32 0x32103298319893b731a77196b37697b576b576a571a5a1959285a965716575a4b594618498548154a9b1a6b1b3619361312075ba96b893b863a8b586a376a9b5a1b5ba65b865b46574658265b165216598648564a6549654)) = box30300_9_gram74_run0 := by decide +kernel

private def box30300_9_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram74_run0.bind (run row30300Orientation.signs 12 0x32103298319893b731a77196b37697b576b576a571a5a195))).map Grid.toRows)
private def box30300_9_gram74_run32 : Option (Grid 12) := box30300_9_gram74_run32Rows.map Grid.ofRows
private theorem box30300_9_gram74_run32_eq : (box30300_9_gram74_run0.bind (run row30300Orientation.signs 12 0x32103298319893b731a77196b37697b576b576a571a5a195)) = box30300_9_gram74_run32 := by decide +kernel

private theorem box30300_9_gram74_run : box30300_9_gram70_right.bind (run row30300Orientation.signs 44 0x32103298319893b731a77196b37697b576b576a571a5a1959285a965716575a4b594618498548154a9b1a6b1b3619361312075ba96b893b863a8b586a376a9b5a1b5ba65b865b46574658265b165216598648564a6549654) = box30300_9_gram74_run32 :=
  run_from_eq row30300Orientation.signs 32 12 0x32103298319893b731a77196b37697b576b576a571a5a1959285a965716575a4b594618498548154a9b1a6b1b3619361312075ba96b893b863a8b586a376a9b5a1b5ba65b865b46574658265b165216598648564a6549654 box30300_9_gram74_run0_eq (box30300_9_gram74_run32_eq)

def box30300_9_gram74 : Tree 12 := .close 44 0x32103298319893b731a77196b37697b576b576a571a5a1959285a965716575a4b594618498548154a9b1a6b1b3619361312075ba96b893b863a8b586a376a9b5a1b5ba65b865b46574658265b165216598648564a6549654
private theorem box30300_9_gram74_checked : box30300_9_gram74.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram70_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram74_run (by decide +kernel)

def box30300_9_gram70 : Tree 12 := .split 16 0xb594b1946184a6b193b8b2988196b4658265b19421948564a654965491548154 5 6 (95925795842076) box30300_9_gram71 box30300_9_gram74
private theorem box30300_9_gram70_checked : box30300_9_gram70.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram58_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram70_run box30300_9_gram70_left_eq box30300_9_gram70_right_eq box30300_9_gram71_checked box30300_9_gram74_checked

def box30300_9_gram58 : Tree 12 := .split 0 0x0 4 5 (103149883684098) box30300_9_gram59 box30300_9_gram70
theorem box30300_9_gram58_checked : box30300_9_gram58.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram46_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram58_run box30300_9_gram58_left_eq box30300_9_gram58_right_eq box30300_9_gram59_checked box30300_9_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
