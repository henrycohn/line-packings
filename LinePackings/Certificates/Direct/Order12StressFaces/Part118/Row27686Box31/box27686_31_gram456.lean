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
private def box27686_31_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram455_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_31_gram456_run0 : Option (Grid 12) := box27686_31_gram456_run0Rows.map Grid.ofRows
private theorem box27686_31_gram456_run0_eq : (box27686_31_gram455_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_31_gram456_run0 := by decide +kernel

private theorem box27686_31_gram456_run : box27686_31_gram455_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_31_gram456_run0 :=
  box27686_31_gram456_run0_eq

private def box27686_31_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram456_run0 0 0 1 10 (97653386698533) false).map Grid.toRows)
private def box27686_31_gram456_left : Option (Grid 12) := box27686_31_gram456_leftRows.map Grid.ofRows
private theorem box27686_31_gram456_left_eq : splitChild? row27686Orientation.signs box27686_31_gram456_run0 0 0 1 10 (97653386698533) false = box27686_31_gram456_left := by decide +kernel

private def box27686_31_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram456_run0 0 0 1 10 (97653386698533) true).map Grid.toRows)
private def box27686_31_gram456_right : Option (Grid 12) := box27686_31_gram456_rightRows.map Grid.ofRows
private theorem box27686_31_gram456_right_eq : splitChild? row27686Orientation.signs box27686_31_gram456_run0 0 0 1 10 (97653386698533) true = box27686_31_gram456_right := by decide +kernel

private def box27686_31_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram456_left.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471))).map Grid.toRows)
private def box27686_31_gram457_run0 : Option (Grid 12) := box27686_31_gram457_run0Rows.map Grid.ofRows
private theorem box27686_31_gram457_run0_eq : (box27686_31_gram456_left.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471)) = box27686_31_gram457_run0 := by decide +kernel

private theorem box27686_31_gram457_run : box27686_31_gram456_left.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471) = box27686_31_gram457_run0 :=
  box27686_31_gram457_run0_eq

private def box27686_31_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram457_run0 0 0 3 7 (10520234941155) false).map Grid.toRows)
private def box27686_31_gram457_left : Option (Grid 12) := box27686_31_gram457_leftRows.map Grid.ofRows
private theorem box27686_31_gram457_left_eq : splitChild? row27686Orientation.signs box27686_31_gram457_run0 0 0 3 7 (10520234941155) false = box27686_31_gram457_left := by decide +kernel

private def box27686_31_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram457_run0 0 0 3 7 (10520234941155) true).map Grid.toRows)
private def box27686_31_gram457_right : Option (Grid 12) := box27686_31_gram457_rightRows.map Grid.ofRows
private theorem box27686_31_gram457_right_eq : splitChild? row27686Orientation.signs box27686_31_gram457_run0 0 0 3 7 (10520234941155) true = box27686_31_gram457_right := by decide +kernel

private def box27686_31_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram457_left.bind (run row27686Orientation.signs 17 0x7193978387a1819098109174978387a198108173807387a187a39143a37143717031))).map Grid.toRows)
private def box27686_31_gram458_run0 : Option (Grid 12) := box27686_31_gram458_run0Rows.map Grid.ofRows
private theorem box27686_31_gram458_run0_eq : (box27686_31_gram457_left.bind (run row27686Orientation.signs 17 0x7193978387a1819098109174978387a198108173807387a187a39143a37143717031)) = box27686_31_gram458_run0 := by decide +kernel

private theorem box27686_31_gram458_run : box27686_31_gram457_left.bind (run row27686Orientation.signs 17 0x7193978387a1819098109174978387a198108173807387a187a39143a37143717031) = box27686_31_gram458_run0 :=
  box27686_31_gram458_run0_eq

def box27686_31_gram458 : Tree 12 := .close 17 0x7193978387a1819098109174978387a198108173807387a187a39143a37143717031
private theorem box27686_31_gram458_checked : box27686_31_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram457_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram458_run (by decide +kernel)

private def box27686_31_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram457_right.bind (run row27686Orientation.signs 16 0x807387a18091819091749783984084a7807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_31_gram459_run0 : Option (Grid 12) := box27686_31_gram459_run0Rows.map Grid.ofRows
private theorem box27686_31_gram459_run0_eq : (box27686_31_gram457_right.bind (run row27686Orientation.signs 16 0x807387a18091819091749783984084a7807387a1403187a38493a37143717031)) = box27686_31_gram459_run0 := by decide +kernel

private theorem box27686_31_gram459_run : box27686_31_gram457_right.bind (run row27686Orientation.signs 16 0x807387a18091819091749783984084a7807387a1403187a38493a37143717031) = box27686_31_gram459_run0 :=
  box27686_31_gram459_run0_eq

def box27686_31_gram459 : Tree 12 := .close 16 0x807387a18091819091749783984084a7807387a1403187a38493a37143717031
private theorem box27686_31_gram459_checked : box27686_31_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram457_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram459_run (by decide +kernel)

def box27686_31_gram457 : Tree 12 := .split 6 0xa3414371437575a154a1a471 3 7 (10520234941155) box27686_31_gram458 box27686_31_gram459
private theorem box27686_31_gram457_checked : box27686_31_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram456_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram457_run box27686_31_gram457_left_eq box27686_31_gram457_right_eq box27686_31_gram458_checked box27686_31_gram459_checked

private def box27686_31_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram456_right.bind (run row27686Orientation.signs 5 0x437575a154a1a471a941))).map Grid.toRows)
private def box27686_31_gram460_run0 : Option (Grid 12) := box27686_31_gram460_run0Rows.map Grid.ofRows
private theorem box27686_31_gram460_run0_eq : (box27686_31_gram456_right.bind (run row27686Orientation.signs 5 0x437575a154a1a471a941)) = box27686_31_gram460_run0 := by decide +kernel

private theorem box27686_31_gram460_run : box27686_31_gram456_right.bind (run row27686Orientation.signs 5 0x437575a154a1a471a941) = box27686_31_gram460_run0 :=
  box27686_31_gram460_run0_eq

private def box27686_31_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram460_run0 0 0 3 7 (10520234941155) false).map Grid.toRows)
private def box27686_31_gram460_left : Option (Grid 12) := box27686_31_gram460_leftRows.map Grid.ofRows
private theorem box27686_31_gram460_left_eq : splitChild? row27686Orientation.signs box27686_31_gram460_run0 0 0 3 7 (10520234941155) false = box27686_31_gram460_left := by decide +kernel

private def box27686_31_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram460_run0 0 0 3 7 (10520234941155) true).map Grid.toRows)
private def box27686_31_gram460_right : Option (Grid 12) := box27686_31_gram460_rightRows.map Grid.ofRows
private theorem box27686_31_gram460_right_eq : splitChild? row27686Orientation.signs box27686_31_gram460_run0 0 0 3 7 (10520234941155) true = box27686_31_gram460_right := by decide +kernel

private theorem box27686_31_gram461_run : box27686_31_gram460_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram460_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram460_left

private def box27686_31_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram460_left 0 0 1 7 (-108857933793625) false).map Grid.toRows)
private def box27686_31_gram461_left : Option (Grid 12) := box27686_31_gram461_leftRows.map Grid.ofRows
private theorem box27686_31_gram461_left_eq : splitChild? row27686Orientation.signs box27686_31_gram460_left 0 0 1 7 (-108857933793625) false = box27686_31_gram461_left := by decide +kernel

private def box27686_31_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram460_left 0 0 1 7 (-108857933793625) true).map Grid.toRows)
private def box27686_31_gram461_right : Option (Grid 12) := box27686_31_gram461_rightRows.map Grid.ofRows
private theorem box27686_31_gram461_right_eq : splitChild? row27686Orientation.signs box27686_31_gram460_left 0 0 1 7 (-108857933793625) true = box27686_31_gram461_right := by decide +kernel

private def box27686_31_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram461_left.bind (run row27686Orientation.signs 21 0x40a884a780a7a09487938493a9839740981097a38073a3414031a94087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_31_gram462_run0 : Option (Grid 12) := box27686_31_gram462_run0Rows.map Grid.ofRows
private theorem box27686_31_gram462_run0_eq : (box27686_31_gram461_left.bind (run row27686Orientation.signs 21 0x40a884a780a7a09487938493a9839740981097a38073a3414031a94087a3a0739143a471a37143717031)) = box27686_31_gram462_run0 := by decide +kernel

private theorem box27686_31_gram462_run : box27686_31_gram461_left.bind (run row27686Orientation.signs 21 0x40a884a780a7a09487938493a9839740981097a38073a3414031a94087a3a0739143a471a37143717031) = box27686_31_gram462_run0 :=
  box27686_31_gram462_run0_eq

def box27686_31_gram462 : Tree 12 := .close 21 0x40a884a780a7a09487938493a9839740981097a38073a3414031a94087a3a0739143a471a37143717031
private theorem box27686_31_gram462_checked : box27686_31_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram461_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram462_run (by decide +kernel)

private def box27686_31_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram461_right.bind (run row27686Orientation.signs 32 0x7193978387a1819098109174978390839873807387a1809191749783817387a18741817387a184a18471874181738471879384939740981087a38073a3419731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_31_gram463_run0 : Option (Grid 12) := box27686_31_gram463_run0Rows.map Grid.ofRows
private theorem box27686_31_gram463_run0_eq : (box27686_31_gram461_right.bind (run row27686Orientation.signs 32 0x7193978387a1819098109174978390839873807387a1809191749783817387a18741817387a184a18471874181738471879384939740981087a38073a3419731403187a39143a471a37143717031)) = box27686_31_gram463_run0 := by decide +kernel

private def box27686_31_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram463_run0.bind (run row27686Orientation.signs 7 0x7193978387a18190981091749783))).map Grid.toRows)
private def box27686_31_gram463_run32 : Option (Grid 12) := box27686_31_gram463_run32Rows.map Grid.ofRows
private theorem box27686_31_gram463_run32_eq : (box27686_31_gram463_run0.bind (run row27686Orientation.signs 7 0x7193978387a18190981091749783)) = box27686_31_gram463_run32 := by decide +kernel

private theorem box27686_31_gram463_run : box27686_31_gram461_right.bind (run row27686Orientation.signs 39 0x7193978387a1819098109174978390839873807387a1809191749783817387a18741817387a184a18471874181738471879384939740981087a38073a3419731403187a39143a471a37143717031) = box27686_31_gram463_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x7193978387a1819098109174978390839873807387a1809191749783817387a18741817387a184a18471874181738471879384939740981087a38073a3419731403187a39143a471a37143717031 box27686_31_gram463_run0_eq (box27686_31_gram463_run32_eq)

def box27686_31_gram463 : Tree 12 := .close 39 0x7193978387a1819098109174978390839873807387a1809191749783817387a18741817387a184a18471874181738471879384939740981087a38073a3419731403187a39143a471a37143717031
private theorem box27686_31_gram463_checked : box27686_31_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram461_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram463_run (by decide +kernel)

def box27686_31_gram461 : Tree 12 := .split 0 0x0 1 7 (-108857933793625) box27686_31_gram462 box27686_31_gram463
private theorem box27686_31_gram461_checked : box27686_31_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram460_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram461_run box27686_31_gram461_left_eq box27686_31_gram461_right_eq box27686_31_gram462_checked box27686_31_gram463_checked

private def box27686_31_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram460_right.bind (run row27686Orientation.signs 5 0xa3414031917391434371))).map Grid.toRows)
private def box27686_31_gram464_run0 : Option (Grid 12) := box27686_31_gram464_run0Rows.map Grid.ofRows
private theorem box27686_31_gram464_run0_eq : (box27686_31_gram460_right.bind (run row27686Orientation.signs 5 0xa3414031917391434371)) = box27686_31_gram464_run0 := by decide +kernel

private theorem box27686_31_gram464_run : box27686_31_gram460_right.bind (run row27686Orientation.signs 5 0xa3414031917391434371) = box27686_31_gram464_run0 :=
  box27686_31_gram464_run0_eq

private def box27686_31_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram464_run0 0 0 1 7 (-108857933793625) false).map Grid.toRows)
private def box27686_31_gram464_left : Option (Grid 12) := box27686_31_gram464_leftRows.map Grid.ofRows
private theorem box27686_31_gram464_left_eq : splitChild? row27686Orientation.signs box27686_31_gram464_run0 0 0 1 7 (-108857933793625) false = box27686_31_gram464_left := by decide +kernel

private def box27686_31_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram464_run0 0 0 1 7 (-108857933793625) true).map Grid.toRows)
private def box27686_31_gram464_right : Option (Grid 12) := box27686_31_gram464_rightRows.map Grid.ofRows
private theorem box27686_31_gram464_right_eq : splitChild? row27686Orientation.signs box27686_31_gram464_run0 0 0 1 7 (-108857933793625) true = box27686_31_gram464_right := by decide +kernel

private def box27686_31_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram464_left.bind (run row27686Orientation.signs 14 0xa094a983a0739871a3414031974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_31_gram465_run0 : Option (Grid 12) := box27686_31_gram465_run0Rows.map Grid.ofRows
private theorem box27686_31_gram465_run0_eq : (box27686_31_gram464_left.bind (run row27686Orientation.signs 14 0xa094a983a0739871a3414031974087a39143a471a371437197417031)) = box27686_31_gram465_run0 := by decide +kernel

private theorem box27686_31_gram465_run : box27686_31_gram464_left.bind (run row27686Orientation.signs 14 0xa094a983a0739871a3414031974087a39143a471a371437197417031) = box27686_31_gram465_run0 :=
  box27686_31_gram465_run0_eq

def box27686_31_gram465 : Tree 12 := .close 14 0xa094a983a0739871a3414031974087a39143a471a371437197417031
private theorem box27686_31_gram465_checked : box27686_31_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram464_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram465_run (by decide +kernel)

private def box27686_31_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram464_right.bind (run row27686Orientation.signs 32 0xa0848493807387a184a0a490431040a880a4a0948193a98398739173a0739073807387a184a18471a3418041a490a94084938193a9839783987391739073a341a490974097a387a3a983a0739871a3414031a940974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_31_gram466_run0 : Option (Grid 12) := box27686_31_gram466_run0Rows.map Grid.ofRows
private theorem box27686_31_gram466_run0_eq : (box27686_31_gram464_right.bind (run row27686Orientation.signs 32 0xa0848493807387a184a0a490431040a880a4a0948193a98398739173a0739073807387a184a18471a3418041a490a94084938193a9839783987391739073a341a490974097a387a3a983a0739871a3414031a940974087a3a0739143a471a371437197417031)) = box27686_31_gram466_run0 := by decide +kernel

private def box27686_31_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram466_run0.bind (run row27686Orientation.signs 19 0xa0848493807387a184a0a490431040a880a4a0948193a98398739173a0739073807387a184a1))).map Grid.toRows)
private def box27686_31_gram466_run32 : Option (Grid 12) := box27686_31_gram466_run32Rows.map Grid.ofRows
private theorem box27686_31_gram466_run32_eq : (box27686_31_gram466_run0.bind (run row27686Orientation.signs 19 0xa0848493807387a184a0a490431040a880a4a0948193a98398739173a0739073807387a184a1)) = box27686_31_gram466_run32 := by decide +kernel

private theorem box27686_31_gram466_run : box27686_31_gram464_right.bind (run row27686Orientation.signs 51 0xa0848493807387a184a0a490431040a880a4a0948193a98398739173a0739073807387a184a18471a3418041a490a94084938193a9839783987391739073a341a490974097a387a3a983a0739871a3414031a940974087a3a0739143a471a371437197417031) = box27686_31_gram466_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xa0848493807387a184a0a490431040a880a4a0948193a98398739173a0739073807387a184a18471a3418041a490a94084938193a9839783987391739073a341a490974097a387a3a983a0739871a3414031a940974087a3a0739143a471a371437197417031 box27686_31_gram466_run0_eq (box27686_31_gram466_run32_eq)

def box27686_31_gram466 : Tree 12 := .close 51 0xa0848493807387a184a0a490431040a880a4a0948193a98398739173a0739073807387a184a18471a3418041a490a94084938193a9839783987391739073a341a490974097a387a3a983a0739871a3414031a940974087a3a0739143a471a371437197417031
private theorem box27686_31_gram466_checked : box27686_31_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram464_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram466_run (by decide +kernel)

def box27686_31_gram464 : Tree 12 := .split 5 0xa3414031917391434371 1 7 (-108857933793625) box27686_31_gram465 box27686_31_gram466
private theorem box27686_31_gram464_checked : box27686_31_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram460_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram464_run box27686_31_gram464_left_eq box27686_31_gram464_right_eq box27686_31_gram465_checked box27686_31_gram466_checked

def box27686_31_gram460 : Tree 12 := .split 5 0x437575a154a1a471a941 3 7 (10520234941155) box27686_31_gram461 box27686_31_gram464
private theorem box27686_31_gram460_checked : box27686_31_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram456_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram460_run box27686_31_gram460_left_eq box27686_31_gram460_right_eq box27686_31_gram461_checked box27686_31_gram464_checked

def box27686_31_gram456 : Tree 12 := .split 1 0xa471 1 10 (97653386698533) box27686_31_gram457 box27686_31_gram460
theorem box27686_31_gram456_checked : box27686_31_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram455_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram456_run box27686_31_gram456_left_eq box27686_31_gram456_right_eq box27686_31_gram457_checked box27686_31_gram460_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
