module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram1740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1739_left.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_15_gram1740_run0 : Option (Grid 11) := box17503_15_gram1740_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1740_run0_eq : (box17503_15_gram1739_left.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_15_gram1740_run0 := by decide +kernel

private theorem box17503_15_gram1740_run : box17503_15_gram1739_left.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_15_gram1740_run0 :=
  box17503_15_gram1740_run0_eq

private def box17503_15_gram1740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1740_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram1740_left : Option (Grid 11) := box17503_15_gram1740_leftRows.map Grid.ofRows
private theorem box17503_15_gram1740_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1740_run0 0 0 1 8 (189161105121101) false = box17503_15_gram1740_left := by decide +kernel

private def box17503_15_gram1740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1740_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram1740_right : Option (Grid 11) := box17503_15_gram1740_rightRows.map Grid.ofRows
private theorem box17503_15_gram1740_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1740_run0 0 0 1 8 (189161105121101) true = box17503_15_gram1740_right := by decide +kernel

private def box17503_15_gram1741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1740_left.bind (run row17503Orientation.signs 8 0x954354a14381903153a851a884a1a38193818031))).map Grid.toRows)
private def box17503_15_gram1741_run0 : Option (Grid 11) := box17503_15_gram1741_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1741_run0_eq : (box17503_15_gram1740_left.bind (run row17503Orientation.signs 8 0x954354a14381903153a851a884a1a38193818031)) = box17503_15_gram1741_run0 := by decide +kernel

private def box17503_15_gram1741_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1741_run0.bind (run row17503Orientation.signs 2 0x954354a1))).map Grid.toRows)
private def box17503_15_gram1741_run8 : Option (Grid 11) := box17503_15_gram1741_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1741_run8_eq : (box17503_15_gram1741_run0.bind (run row17503Orientation.signs 2 0x954354a1)) = box17503_15_gram1741_run8 := by decide +kernel

private theorem box17503_15_gram1741_run : box17503_15_gram1740_left.bind (run row17503Orientation.signs 10 0x954354a14381903153a851a884a1a38193818031) = box17503_15_gram1741_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x954354a14381903153a851a884a1a38193818031 box17503_15_gram1741_run0_eq (box17503_15_gram1741_run8_eq)

private def box17503_15_gram1741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1741_run8 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1741_left : Option (Grid 11) := box17503_15_gram1741_leftRows.map Grid.ofRows
private theorem box17503_15_gram1741_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1741_run8 0 0 1 10 (121284412105608) false = box17503_15_gram1741_left := by decide +kernel

private def box17503_15_gram1741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1741_run8 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1741_right : Option (Grid 11) := box17503_15_gram1741_rightRows.map Grid.ofRows
private theorem box17503_15_gram1741_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1741_run8 0 0 1 10 (121284412105608) true = box17503_15_gram1741_right := by decide +kernel

private def box17503_15_gram1742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1741_left.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94382a0a25121a0a25121a075a14381a25121a051a884a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram1742_run0 : Option (Grid 11) := box17503_15_gram1742_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1742_run0_eq : (box17503_15_gram1741_left.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94382a0a25121a0a25121a075a14381a25121a051a884a1a381a081a251)) = box17503_15_gram1742_run0 := by decide +kernel

private def box17503_15_gram1742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1742_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94382a0a25121a0a25121a075a1))).map Grid.toRows)
private def box17503_15_gram1742_run8 : Option (Grid 11) := box17503_15_gram1742_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1742_run8_eq : (box17503_15_gram1742_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94382a0a25121a0a25121a075a1)) = box17503_15_gram1742_run8 := by decide +kernel

private def box17503_15_gram1742_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1742_run8.bind (run row17503Orientation.signs 5 0x93a8a285a94382a093a8))).map Grid.toRows)
private def box17503_15_gram1742_run16 : Option (Grid 11) := box17503_15_gram1742_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1742_run16_eq : (box17503_15_gram1742_run8.bind (run row17503Orientation.signs 5 0x93a8a285a94382a093a8)) = box17503_15_gram1742_run16 := by decide +kernel

private theorem box17503_15_gram1742_run : box17503_15_gram1741_left.bind (run row17503Orientation.signs 21 0x93a8a285a94382a093a8a285a94382a0a25121a0a25121a075a14381a25121a051a884a1a381a081a251) = box17503_15_gram1742_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x93a8a285a94382a093a8a285a94382a0a25121a0a25121a075a14381a25121a051a884a1a381a081a251 box17503_15_gram1742_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x93a8a285a94382a093a8a285a94382a0a25121a0a25121a075a1 box17503_15_gram1742_run8_eq (box17503_15_gram1742_run16_eq))

private def box17503_15_gram1742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1742_run16 0 0 8 10 (-72169850332888) false).map Grid.toRows)
private def box17503_15_gram1742_left : Option (Grid 11) := box17503_15_gram1742_leftRows.map Grid.ofRows
private theorem box17503_15_gram1742_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1742_run16 0 0 8 10 (-72169850332888) false = box17503_15_gram1742_left := by decide +kernel

private def box17503_15_gram1742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1742_run16 0 0 8 10 (-72169850332888) true).map Grid.toRows)
private def box17503_15_gram1742_right : Option (Grid 11) := box17503_15_gram1742_rightRows.map Grid.ofRows
private theorem box17503_15_gram1742_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1742_run16 0 0 8 10 (-72169850332888) true = box17503_15_gram1742_right := by decide +kernel

private def box17503_15_gram1743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1742_left.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098905292a1a251502121a095a89276a251725121a097a8a94375a14381a25121a093a891a851a850a8a2859184908487a3a94387a184a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1743_run0 : Option (Grid 11) := box17503_15_gram1743_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1743_run0_eq : (box17503_15_gram1742_left.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098905292a1a251502121a095a89276a251725121a097a8a94375a14381a25121a093a891a851a850a8a2859184908487a3a94387a184a140a1a381a081)) = box17503_15_gram1743_run0 := by decide +kernel

private def box17503_15_gram1743_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1743_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098905292a1a251502121a095a89276a251725121a097a8a94375a14381a25121a093a891a851a850a8a2859184))).map Grid.toRows)
private def box17503_15_gram1743_run8 : Option (Grid 11) := box17503_15_gram1743_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1743_run8_eq : (box17503_15_gram1743_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098905292a1a251502121a095a89276a251725121a097a8a94375a14381a25121a093a891a851a850a8a2859184)) = box17503_15_gram1743_run8 := by decide +kernel

private def box17503_15_gram1743_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1743_run8.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098905292a1a251502121a095a89276a251725121a097a8a94375a14381))).map Grid.toRows)
private def box17503_15_gram1743_run16 : Option (Grid 11) := box17503_15_gram1743_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1743_run16_eq : (box17503_15_gram1743_run8.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098905292a1a251502121a095a89276a251725121a097a8a94375a14381)) = box17503_15_gram1743_run16 := by decide +kernel

private def box17503_15_gram1743_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1743_run16.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098905292a1a251502121a095a8))).map Grid.toRows)
private def box17503_15_gram1743_run24 : Option (Grid 11) := box17503_15_gram1743_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1743_run24_eq : (box17503_15_gram1743_run16.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098905292a1a251502121a095a8)) = box17503_15_gram1743_run24 := by decide +kernel

private def box17503_15_gram1743_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1743_run24.bind (run row17503Orientation.signs 4 0x809490a2a941a041))).map Grid.toRows)
private def box17503_15_gram1743_run32 : Option (Grid 11) := box17503_15_gram1743_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1743_run32_eq : (box17503_15_gram1743_run24.bind (run row17503Orientation.signs 4 0x809490a2a941a041)) = box17503_15_gram1743_run32 := by decide +kernel

private theorem box17503_15_gram1743_run : box17503_15_gram1742_left.bind (run row17503Orientation.signs 36 0x809490a2a941a04191804098905292a1a251502121a095a89276a251725121a097a8a94375a14381a25121a093a891a851a850a8a2859184908487a3a94387a184a140a1a381a081) = box17503_15_gram1743_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x809490a2a941a04191804098905292a1a251502121a095a89276a251725121a097a8a94375a14381a25121a093a891a851a850a8a2859184908487a3a94387a184a140a1a381a081 box17503_15_gram1743_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x809490a2a941a04191804098905292a1a251502121a095a89276a251725121a097a8a94375a14381a25121a093a891a851a850a8a2859184 box17503_15_gram1743_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a2a941a04191804098905292a1a251502121a095a89276a251725121a097a8a94375a14381 box17503_15_gram1743_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2a941a04191804098905292a1a251502121a095a8 box17503_15_gram1743_run24_eq (box17503_15_gram1743_run32_eq))))

def box17503_15_gram1743 : Tree 11 := .close 36 0x809490a2a941a04191804098905292a1a251502121a095a89276a251725121a097a8a94375a14381a25121a093a891a851a850a8a2859184908487a3a94387a184a140a1a381a081
private theorem box17503_15_gram1743_checked : box17503_15_gram1743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1742_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1743_run (by decide +kernel)

private def box17503_15_gram1744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1742_right.bind (run row17503Orientation.signs 8 0x80944093905292a140a1a271a251a04121a093a8409872969276a2859285a943954350439762905254a192a14381a251725182a021a097a895a893a853a891a851a850a8a285918487a3a94387a184a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1744_run0 : Option (Grid 11) := box17503_15_gram1744_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1744_run0_eq : (box17503_15_gram1742_right.bind (run row17503Orientation.signs 8 0x80944093905292a140a1a271a251a04121a093a8409872969276a2859285a943954350439762905254a192a14381a251725182a021a097a895a893a853a891a851a850a8a285918487a3a94387a184a140a1a381a08182a0)) = box17503_15_gram1744_run0 := by decide +kernel

private def box17503_15_gram1744_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1744_run0.bind (run row17503Orientation.signs 8 0x80944093905292a140a1a271a251a04121a093a8409872969276a2859285a943954350439762905254a192a14381a251725182a021a097a895a893a853a891a851a850a8a2859184))).map Grid.toRows)
private def box17503_15_gram1744_run8 : Option (Grid 11) := box17503_15_gram1744_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1744_run8_eq : (box17503_15_gram1744_run0.bind (run row17503Orientation.signs 8 0x80944093905292a140a1a271a251a04121a093a8409872969276a2859285a943954350439762905254a192a14381a251725182a021a097a895a893a853a891a851a850a8a2859184)) = box17503_15_gram1744_run8 := by decide +kernel

private def box17503_15_gram1744_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1744_run8.bind (run row17503Orientation.signs 8 0x80944093905292a140a1a271a251a04121a093a8409872969276a2859285a943954350439762905254a192a14381a251725182a021a097a8))).map Grid.toRows)
private def box17503_15_gram1744_run16 : Option (Grid 11) := box17503_15_gram1744_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1744_run16_eq : (box17503_15_gram1744_run8.bind (run row17503Orientation.signs 8 0x80944093905292a140a1a271a251a04121a093a8409872969276a2859285a943954350439762905254a192a14381a251725182a021a097a8)) = box17503_15_gram1744_run16 := by decide +kernel

private def box17503_15_gram1744_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1744_run16.bind (run row17503Orientation.signs 8 0x80944093905292a140a1a271a251a04121a093a8409872969276a2859285a9439543504397629052))).map Grid.toRows)
private def box17503_15_gram1744_run24 : Option (Grid 11) := box17503_15_gram1744_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1744_run24_eq : (box17503_15_gram1744_run16.bind (run row17503Orientation.signs 8 0x80944093905292a140a1a271a251a04121a093a8409872969276a2859285a9439543504397629052)) = box17503_15_gram1744_run24 := by decide +kernel

private def box17503_15_gram1744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1744_run24.bind (run row17503Orientation.signs 8 0x80944093905292a140a1a271a251a04121a093a840987296))).map Grid.toRows)
private def box17503_15_gram1744_run32 : Option (Grid 11) := box17503_15_gram1744_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1744_run32_eq : (box17503_15_gram1744_run24.bind (run row17503Orientation.signs 8 0x80944093905292a140a1a271a251a04121a093a840987296)) = box17503_15_gram1744_run32 := by decide +kernel

private def box17503_15_gram1744_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1744_run32.bind (run row17503Orientation.signs 4 0x80944093905292a1))).map Grid.toRows)
private def box17503_15_gram1744_run40 : Option (Grid 11) := box17503_15_gram1744_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1744_run40_eq : (box17503_15_gram1744_run32.bind (run row17503Orientation.signs 4 0x80944093905292a1)) = box17503_15_gram1744_run40 := by decide +kernel

private theorem box17503_15_gram1744_run : box17503_15_gram1742_right.bind (run row17503Orientation.signs 44 0x80944093905292a140a1a271a251a04121a093a8409872969276a2859285a943954350439762905254a192a14381a251725182a021a097a895a893a853a891a851a850a8a285918487a3a94387a184a140a1a381a08182a0) = box17503_15_gram1744_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x80944093905292a140a1a271a251a04121a093a8409872969276a2859285a943954350439762905254a192a14381a251725182a021a097a895a893a853a891a851a850a8a285918487a3a94387a184a140a1a381a08182a0 box17503_15_gram1744_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x80944093905292a140a1a271a251a04121a093a8409872969276a2859285a943954350439762905254a192a14381a251725182a021a097a895a893a853a891a851a850a8a2859184 box17503_15_gram1744_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x80944093905292a140a1a271a251a04121a093a8409872969276a2859285a943954350439762905254a192a14381a251725182a021a097a8 box17503_15_gram1744_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x80944093905292a140a1a271a251a04121a093a8409872969276a2859285a9439543504397629052 box17503_15_gram1744_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x80944093905292a140a1a271a251a04121a093a840987296 box17503_15_gram1744_run32_eq (box17503_15_gram1744_run40_eq)))))

def box17503_15_gram1744 : Tree 11 := .close 44 0x80944093905292a140a1a271a251a04121a093a8409872969276a2859285a943954350439762905254a192a14381a251725182a021a097a895a893a853a891a851a850a8a285918487a3a94387a184a140a1a381a08182a0
private theorem box17503_15_gram1744_checked : box17503_15_gram1744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1742_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1744_run (by decide +kernel)

def box17503_15_gram1742 : Tree 11 := .split 21 0x93a8a285a94382a093a8a285a94382a0a25121a0a25121a075a14381a25121a051a884a1a381a081a251 8 10 (-72169850332888) box17503_15_gram1743 box17503_15_gram1744
private theorem box17503_15_gram1742_checked : box17503_15_gram1742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1741_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1742_run box17503_15_gram1742_left_eq box17503_15_gram1742_right_eq box17503_15_gram1743_checked box17503_15_gram1744_checked

private def box17503_15_gram1745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1741_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a8a943a25121a0a25121a093a8a943a25121a093a8a9434381a251215093a851a850a8a94384a1a381a081))).map Grid.toRows)
private def box17503_15_gram1745_run0 : Option (Grid 11) := box17503_15_gram1745_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1745_run0_eq : (box17503_15_gram1741_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a8a943a25121a0a25121a093a8a943a25121a093a8a9434381a251215093a851a850a8a94384a1a381a081)) = box17503_15_gram1745_run0 := by decide +kernel

private def box17503_15_gram1745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1745_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a8a943a25121a0a25121a093a8a943a25121a093a8a9434381a251))).map Grid.toRows)
private def box17503_15_gram1745_run8 : Option (Grid 11) := box17503_15_gram1745_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1745_run8_eq : (box17503_15_gram1745_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a8a943a25121a0a25121a093a8a943a25121a093a8a9434381a251)) = box17503_15_gram1745_run8 := by decide +kernel

private def box17503_15_gram1745_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1745_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a8a943a25121a0a25121a0))).map Grid.toRows)
private def box17503_15_gram1745_run16 : Option (Grid 11) := box17503_15_gram1745_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1745_run16_eq : (box17503_15_gram1745_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a8a943a25121a0a25121a0)) = box17503_15_gram1745_run16 := by decide +kernel

private def box17503_15_gram1745_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1745_run16.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_15_gram1745_run24 : Option (Grid 11) := box17503_15_gram1745_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1745_run24_eq : (box17503_15_gram1745_run16.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_15_gram1745_run24 := by decide +kernel

private theorem box17503_15_gram1745_run : box17503_15_gram1741_right.bind (run row17503Orientation.signs 28 0xa25121a0a25121a0a25121a093a8a943a25121a0a25121a093a8a943a25121a093a8a9434381a251215093a851a850a8a94384a1a381a081) = box17503_15_gram1745_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa25121a0a25121a0a25121a093a8a943a25121a0a25121a093a8a943a25121a093a8a9434381a251215093a851a850a8a94384a1a381a081 box17503_15_gram1745_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa25121a0a25121a0a25121a093a8a943a25121a0a25121a093a8a943a25121a093a8a9434381a251 box17503_15_gram1745_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a0a25121a093a8a943a25121a0a25121a0 box17503_15_gram1745_run16_eq (box17503_15_gram1745_run24_eq)))

private def box17503_15_gram1745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1745_run24 0 0 8 10 (-72169850332888) false).map Grid.toRows)
private def box17503_15_gram1745_left : Option (Grid 11) := box17503_15_gram1745_leftRows.map Grid.ofRows
private theorem box17503_15_gram1745_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1745_run24 0 0 8 10 (-72169850332888) false = box17503_15_gram1745_left := by decide +kernel

private def box17503_15_gram1745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1745_run24 0 0 8 10 (-72169850332888) true).map Grid.toRows)
private def box17503_15_gram1745_right : Option (Grid 11) := box17503_15_gram1745_rightRows.map Grid.ofRows
private theorem box17503_15_gram1745_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1745_run24 0 0 8 10 (-72169850332888) true = box17503_15_gram1745_right := by decide +kernel

private def box17503_15_gram1746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1745_left.bind (run row17503Orientation.signs 8 0x905292a1a25121a0a251502121a0a25121a0a25121a095a893a8a94393a8a9439043a25121a093a8a94375a14381a25193a891a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1746_run0 : Option (Grid 11) := box17503_15_gram1746_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1746_run0_eq : (box17503_15_gram1745_left.bind (run row17503Orientation.signs 8 0x905292a1a25121a0a251502121a0a25121a0a25121a095a893a8a94393a8a9439043a25121a093a8a94375a14381a25193a891a851a850a89184a94384a140a1a381a081)) = box17503_15_gram1746_run0 := by decide +kernel

private def box17503_15_gram1746_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1746_run0.bind (run row17503Orientation.signs 8 0x905292a1a25121a0a251502121a0a25121a0a25121a095a893a8a94393a8a9439043a25121a093a8a94375a14381a25193a891a8))).map Grid.toRows)
private def box17503_15_gram1746_run8 : Option (Grid 11) := box17503_15_gram1746_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1746_run8_eq : (box17503_15_gram1746_run0.bind (run row17503Orientation.signs 8 0x905292a1a25121a0a251502121a0a25121a0a25121a095a893a8a94393a8a9439043a25121a093a8a94375a14381a25193a891a8)) = box17503_15_gram1746_run8 := by decide +kernel

private def box17503_15_gram1746_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1746_run8.bind (run row17503Orientation.signs 8 0x905292a1a25121a0a251502121a0a25121a0a25121a095a893a8a94393a8a9439043a251))).map Grid.toRows)
private def box17503_15_gram1746_run16 : Option (Grid 11) := box17503_15_gram1746_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1746_run16_eq : (box17503_15_gram1746_run8.bind (run row17503Orientation.signs 8 0x905292a1a25121a0a251502121a0a25121a0a25121a095a893a8a94393a8a9439043a251)) = box17503_15_gram1746_run16 := by decide +kernel

private def box17503_15_gram1746_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1746_run16.bind (run row17503Orientation.signs 8 0x905292a1a25121a0a251502121a0a25121a0a251))).map Grid.toRows)
private def box17503_15_gram1746_run24 : Option (Grid 11) := box17503_15_gram1746_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1746_run24_eq : (box17503_15_gram1746_run16.bind (run row17503Orientation.signs 8 0x905292a1a25121a0a251502121a0a25121a0a251)) = box17503_15_gram1746_run24 := by decide +kernel

private def box17503_15_gram1746_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1746_run24.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_15_gram1746_run32 : Option (Grid 11) := box17503_15_gram1746_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1746_run32_eq : (box17503_15_gram1746_run24.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_15_gram1746_run32 := by decide +kernel

private theorem box17503_15_gram1746_run : box17503_15_gram1745_left.bind (run row17503Orientation.signs 34 0x905292a1a25121a0a251502121a0a25121a0a25121a095a893a8a94393a8a9439043a25121a093a8a94375a14381a25193a891a851a850a89184a94384a140a1a381a081) = box17503_15_gram1746_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x905292a1a25121a0a251502121a0a25121a0a25121a095a893a8a94393a8a9439043a25121a093a8a94375a14381a25193a891a851a850a89184a94384a140a1a381a081 box17503_15_gram1746_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x905292a1a25121a0a251502121a0a25121a0a25121a095a893a8a94393a8a9439043a25121a093a8a94375a14381a25193a891a8 box17503_15_gram1746_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x905292a1a25121a0a251502121a0a25121a0a25121a095a893a8a94393a8a9439043a251 box17503_15_gram1746_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a1a25121a0a251502121a0a25121a0a251 box17503_15_gram1746_run24_eq (box17503_15_gram1746_run32_eq))))

private def box17503_15_gram1746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1746_run32 0 0 1 8 (183193870188513) false).map Grid.toRows)
private def box17503_15_gram1746_left : Option (Grid 11) := box17503_15_gram1746_leftRows.map Grid.ofRows
private theorem box17503_15_gram1746_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1746_run32 0 0 1 8 (183193870188513) false = box17503_15_gram1746_left := by decide +kernel

private def box17503_15_gram1746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1746_run32 0 0 1 8 (183193870188513) true).map Grid.toRows)
private def box17503_15_gram1746_right : Option (Grid 11) := box17503_15_gram1746_rightRows.map Grid.ofRows
private theorem box17503_15_gram1746_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1746_run32 0 0 1 8 (183193870188513) true = box17503_15_gram1746_right := by decide +kernel

private def box17503_15_gram1747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1746_left.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a993a892769184908497a3a943905284a192a140a1a3814381a081a25172518031502121a09180))).map Grid.toRows)
private def box17503_15_gram1747_run0 : Option (Grid 11) := box17503_15_gram1747_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1747_run0_eq : (box17503_15_gram1746_left.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a993a892769184908497a3a943905284a192a140a1a3814381a081a25172518031502121a09180)) = box17503_15_gram1747_run0 := by decide +kernel

private def box17503_15_gram1747_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1747_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a993a892769184908497a3a943905284a192a140a1a381))).map Grid.toRows)
private def box17503_15_gram1747_run8 : Option (Grid 11) := box17503_15_gram1747_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1747_run8_eq : (box17503_15_gram1747_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a993a892769184908497a3a943905284a192a140a1a381)) = box17503_15_gram1747_run8 := by decide +kernel

private def box17503_15_gram1747_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1747_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a993a892769184))).map Grid.toRows)
private def box17503_15_gram1747_run16 : Option (Grid 11) := box17503_15_gram1747_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1747_run16_eq : (box17503_15_gram1747_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130321032a921a993a892769184)) = box17503_15_gram1747_run16 := by decide +kernel

private def box17503_15_gram1747_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1747_run16.bind (run row17503Orientation.signs 2 0xa941a921))).map Grid.toRows)
private def box17503_15_gram1747_run24 : Option (Grid 11) := box17503_15_gram1747_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1747_run24_eq : (box17503_15_gram1747_run16.bind (run row17503Orientation.signs 2 0xa941a921)) = box17503_15_gram1747_run24 := by decide +kernel

private theorem box17503_15_gram1747_run : box17503_15_gram1746_left.bind (run row17503Orientation.signs 26 0xa941a92191802130321032a921a993a892769184908497a3a943905284a192a140a1a3814381a081a25172518031502121a09180) = box17503_15_gram1747_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa941a92191802130321032a921a993a892769184908497a3a943905284a192a140a1a3814381a081a25172518031502121a09180 box17503_15_gram1747_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa941a92191802130321032a921a993a892769184908497a3a943905284a192a140a1a381 box17503_15_gram1747_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa941a92191802130321032a921a993a892769184 box17503_15_gram1747_run16_eq (box17503_15_gram1747_run24_eq)))

def box17503_15_gram1747 : Tree 11 := .close 26 0xa941a92191802130321032a921a993a892769184908497a3a943905284a192a140a1a3814381a081a25172518031502121a09180
private theorem box17503_15_gram1747_checked : box17503_15_gram1747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1746_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1747_run (by decide +kernel)

private def box17503_15_gram1748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1746_right.bind (run row17503Orientation.signs 8 0x907370929762905292a17251502191802130321032a997a875a893a870a872969184908497a387a3a94387a184a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram1748_run0 : Option (Grid 11) := box17503_15_gram1748_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1748_run0_eq : (box17503_15_gram1746_right.bind (run row17503Orientation.signs 8 0x907370929762905292a17251502191802130321032a997a875a893a870a872969184908497a387a3a94387a184a140a1a3814381a0818031)) = box17503_15_gram1748_run0 := by decide +kernel

private def box17503_15_gram1748_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1748_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a17251502191802130321032a997a875a893a870a872969184908497a387a3))).map Grid.toRows)
private def box17503_15_gram1748_run8 : Option (Grid 11) := box17503_15_gram1748_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1748_run8_eq : (box17503_15_gram1748_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a17251502191802130321032a997a875a893a870a872969184908497a387a3)) = box17503_15_gram1748_run8 := by decide +kernel

private def box17503_15_gram1748_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1748_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a17251502191802130321032a997a8))).map Grid.toRows)
private def box17503_15_gram1748_run16 : Option (Grid 11) := box17503_15_gram1748_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1748_run16_eq : (box17503_15_gram1748_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a17251502191802130321032a997a8)) = box17503_15_gram1748_run16 := by decide +kernel

private def box17503_15_gram1748_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1748_run16.bind (run row17503Orientation.signs 4 0x9073709297629052))).map Grid.toRows)
private def box17503_15_gram1748_run24 : Option (Grid 11) := box17503_15_gram1748_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1748_run24_eq : (box17503_15_gram1748_run16.bind (run row17503Orientation.signs 4 0x9073709297629052)) = box17503_15_gram1748_run24 := by decide +kernel

private theorem box17503_15_gram1748_run : box17503_15_gram1746_right.bind (run row17503Orientation.signs 28 0x907370929762905292a17251502191802130321032a997a875a893a870a872969184908497a387a3a94387a184a140a1a3814381a0818031) = box17503_15_gram1748_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x907370929762905292a17251502191802130321032a997a875a893a870a872969184908497a387a3a94387a184a140a1a3814381a0818031 box17503_15_gram1748_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x907370929762905292a17251502191802130321032a997a875a893a870a872969184908497a387a3 box17503_15_gram1748_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x907370929762905292a17251502191802130321032a997a8 box17503_15_gram1748_run16_eq (box17503_15_gram1748_run24_eq)))

def box17503_15_gram1748 : Tree 11 := .close 28 0x907370929762905292a17251502191802130321032a997a875a893a870a872969184908497a387a3a94387a184a140a1a3814381a0818031
private theorem box17503_15_gram1748_checked : box17503_15_gram1748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1746_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1748_run (by decide +kernel)

def box17503_15_gram1746 : Tree 11 := .split 34 0x905292a1a25121a0a251502121a0a25121a0a25121a095a893a8a94393a8a9439043a25121a093a8a94375a14381a25193a891a851a850a89184a94384a140a1a381a081 1 8 (183193870188513) box17503_15_gram1747 box17503_15_gram1748
private theorem box17503_15_gram1746_checked : box17503_15_gram1746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1745_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1746_run box17503_15_gram1746_left_eq box17503_15_gram1746_right_eq box17503_15_gram1747_checked box17503_15_gram1748_checked

private def box17503_15_gram1749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1745_right.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a84098918490435043905292a14381a251a94121a08490918095a893a8a9439043905292a1a25182a021a095a893a8a943504354a14381a25121a093a853a891a851a850a89184a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1749_run0 : Option (Grid 11) := box17503_15_gram1749_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1749_run0_eq : (box17503_15_gram1745_right.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a84098918490435043905292a14381a251a94121a08490918095a893a8a9439043905292a1a25182a021a095a893a8a943504354a14381a25121a093a853a891a851a850a89184a94384a140a1a381a081a25121a0)) = box17503_15_gram1749_run0 := by decide +kernel

private def box17503_15_gram1749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1749_run0.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a84098918490435043905292a14381a251a94121a08490918095a893a8a9439043905292a1a25182a021a095a893a8a943504354a14381a25121a093a853a891a851a850a8))).map Grid.toRows)
private def box17503_15_gram1749_run8 : Option (Grid 11) := box17503_15_gram1749_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1749_run8_eq : (box17503_15_gram1749_run0.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a84098918490435043905292a14381a251a94121a08490918095a893a8a9439043905292a1a25182a021a095a893a8a943504354a14381a25121a093a853a891a851a850a8)) = box17503_15_gram1749_run8 := by decide +kernel

private def box17503_15_gram1749_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1749_run8.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a84098918490435043905292a14381a251a94121a08490918095a893a8a9439043905292a1a25182a021a095a893a8a943504354a1))).map Grid.toRows)
private def box17503_15_gram1749_run16 : Option (Grid 11) := box17503_15_gram1749_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1749_run16_eq : (box17503_15_gram1749_run8.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a84098918490435043905292a14381a251a94121a08490918095a893a8a9439043905292a1a25182a021a095a893a8a943504354a1)) = box17503_15_gram1749_run16 := by decide +kernel

private def box17503_15_gram1749_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1749_run16.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a84098918490435043905292a14381a251a94121a08490918095a893a8a9439043905292a1))).map Grid.toRows)
private def box17503_15_gram1749_run24 : Option (Grid 11) := box17503_15_gram1749_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1749_run24_eq : (box17503_15_gram1749_run16.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a84098918490435043905292a14381a251a94121a08490918095a893a8a9439043905292a1)) = box17503_15_gram1749_run24 := by decide +kernel

private def box17503_15_gram1749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1749_run24.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a84098918490435043905292a14381a251a94121a0))).map Grid.toRows)
private def box17503_15_gram1749_run32 : Option (Grid 11) := box17503_15_gram1749_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1749_run32_eq : (box17503_15_gram1749_run24.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a84098918490435043905292a14381a251a94121a0)) = box17503_15_gram1749_run32 := by decide +kernel

private def box17503_15_gram1749_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1749_run32.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a840989184))).map Grid.toRows)
private def box17503_15_gram1749_run40 : Option (Grid 11) := box17503_15_gram1749_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1749_run40_eq : (box17503_15_gram1749_run32.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a840989184)) = box17503_15_gram1749_run40 := by decide +kernel

private def box17503_15_gram1749_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1749_run40.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941))).map Grid.toRows)
private def box17503_15_gram1749_run48 : Option (Grid 11) := box17503_15_gram1749_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1749_run48_eq : (box17503_15_gram1749_run40.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941)) = box17503_15_gram1749_run48 := by decide +kernel

private def box17503_15_gram1749_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1749_run48.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a8409882959184))).map Grid.toRows)
private def box17503_15_gram1749_run56 : Option (Grid 11) := box17503_15_gram1749_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1749_run56_eq : (box17503_15_gram1749_run48.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a8409882959184)) = box17503_15_gram1749_run56 := by decide +kernel

private def box17503_15_gram1749_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1749_run56.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a2804280))).map Grid.toRows)
private def box17503_15_gram1749_run64 : Option (Grid 11) := box17503_15_gram1749_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1749_run64_eq : (box17503_15_gram1749_run56.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a2804280)) = box17503_15_gram1749_run64 := by decide +kernel

private def box17503_15_gram1749_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1749_run64.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a1))).map Grid.toRows)
private def box17503_15_gram1749_run72 : Option (Grid 11) := box17503_15_gram1749_run72Rows.map Grid.ofRows
private theorem box17503_15_gram1749_run72_eq : (box17503_15_gram1749_run64.bind (run row17503Orientation.signs 8 0x20a5a285a085829480944293504390a2509292a190a1)) = box17503_15_gram1749_run72 := by decide +kernel

private def box17503_15_gram1749_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1749_run72.bind (run row17503Orientation.signs 3 0x20a5a285a085))).map Grid.toRows)
private def box17503_15_gram1749_run80 : Option (Grid 11) := box17503_15_gram1749_run80Rows.map Grid.ofRows
private theorem box17503_15_gram1749_run80_eq : (box17503_15_gram1749_run72.bind (run row17503Orientation.signs 3 0x20a5a285a085)) = box17503_15_gram1749_run80 := by decide +kernel

private theorem box17503_15_gram1749_run : box17503_15_gram1745_right.bind (run row17503Orientation.signs 83 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a84098918490435043905292a14381a251a94121a08490918095a893a8a9439043905292a1a25182a021a095a893a8a943504354a14381a25121a093a853a891a851a850a89184a94384a140a1a381a081a25121a0) = box17503_15_gram1749_run80 :=
  run_from_eq row17503Orientation.signs 8 75 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a84098918490435043905292a14381a251a94121a08490918095a893a8a9439043905292a1a25182a021a095a893a8a943504354a14381a25121a093a853a891a851a850a89184a94384a140a1a381a081a25121a0 box17503_15_gram1749_run0_eq (run_from_eq row17503Orientation.signs 8 67 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a84098918490435043905292a14381a251a94121a08490918095a893a8a9439043905292a1a25182a021a095a893a8a943504354a14381a25121a093a853a891a851a850a8 box17503_15_gram1749_run8_eq (run_from_eq row17503Orientation.signs 8 59 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a84098918490435043905292a14381a251a94121a08490918095a893a8a9439043905292a1a25182a021a095a893a8a943504354a1 box17503_15_gram1749_run16_eq (run_from_eq row17503Orientation.signs 8 51 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a84098918490435043905292a14381a251a94121a08490918095a893a8a9439043905292a1 box17503_15_gram1749_run24_eq (run_from_eq row17503Orientation.signs 8 43 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a84098918490435043905292a14381a251a94121a0 box17503_15_gram1749_run32_eq (run_from_eq row17503Orientation.signs 8 35 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a840989184 box17503_15_gram1749_run40_eq (run_from_eq row17503Orientation.signs 8 27 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941 box17503_15_gram1749_run48_eq (run_from_eq row17503Orientation.signs 8 19 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a8409882959184 box17503_15_gram1749_run56_eq (run_from_eq row17503Orientation.signs 8 11 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a2804280 box17503_15_gram1749_run64_eq (run_from_eq row17503Orientation.signs 8 3 0x20a5a285a085829480944293504390a2509292a190a1 box17503_15_gram1749_run72_eq (box17503_15_gram1749_run80_eq))))))))))

def box17503_15_gram1749 : Tree 11 := .close 83 0x20a5a285a085829480944293504390a2509292a190a150a14381a941a04121a08490a28042809180321082a932a993a84098829591849043905292a140a14381a2514251a941a04121a08490918095a893a84098918490435043905292a14381a251a94121a08490918095a893a8a9439043905292a1a25182a021a095a893a8a943504354a14381a25121a093a853a891a851a850a89184a94384a140a1a381a081a25121a0
private theorem box17503_15_gram1749_checked : box17503_15_gram1749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1745_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1749_run (by decide +kernel)

def box17503_15_gram1745 : Tree 11 := .split 28 0xa25121a0a25121a0a25121a093a8a943a25121a0a25121a093a8a943a25121a093a8a9434381a251215093a851a850a8a94384a1a381a081 8 10 (-72169850332888) box17503_15_gram1746 box17503_15_gram1749
private theorem box17503_15_gram1745_checked : box17503_15_gram1745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1741_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1745_run box17503_15_gram1745_left_eq box17503_15_gram1745_right_eq box17503_15_gram1746_checked box17503_15_gram1749_checked

def box17503_15_gram1741 : Tree 11 := .split 10 0x954354a14381903153a851a884a1a38193818031 1 10 (121284412105608) box17503_15_gram1742 box17503_15_gram1745
private theorem box17503_15_gram1741_checked : box17503_15_gram1741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1740_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1741_run box17503_15_gram1741_left_eq box17503_15_gram1741_right_eq box17503_15_gram1742_checked box17503_15_gram1745_checked

private def box17503_15_gram1750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1740_right.bind (run row17503Orientation.signs 8 0x954354a19381438153a891a851a884a1a3818031))).map Grid.toRows)
private def box17503_15_gram1750_run0 : Option (Grid 11) := box17503_15_gram1750_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1750_run0_eq : (box17503_15_gram1740_right.bind (run row17503Orientation.signs 8 0x954354a19381438153a891a851a884a1a3818031)) = box17503_15_gram1750_run0 := by decide +kernel

private def box17503_15_gram1750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1750_run0.bind (run row17503Orientation.signs 2 0x954354a1))).map Grid.toRows)
private def box17503_15_gram1750_run8 : Option (Grid 11) := box17503_15_gram1750_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1750_run8_eq : (box17503_15_gram1750_run0.bind (run row17503Orientation.signs 2 0x954354a1)) = box17503_15_gram1750_run8 := by decide +kernel

private theorem box17503_15_gram1750_run : box17503_15_gram1740_right.bind (run row17503Orientation.signs 10 0x954354a19381438153a891a851a884a1a3818031) = box17503_15_gram1750_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x954354a19381438153a891a851a884a1a3818031 box17503_15_gram1750_run0_eq (box17503_15_gram1750_run8_eq)

private def box17503_15_gram1750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1750_run8 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1750_left : Option (Grid 11) := box17503_15_gram1750_leftRows.map Grid.ofRows
private theorem box17503_15_gram1750_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1750_run8 0 0 1 10 (121284412105608) false = box17503_15_gram1750_left := by decide +kernel

private def box17503_15_gram1750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1750_run8 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1750_right : Option (Grid 11) := box17503_15_gram1750_rightRows.map Grid.ofRows
private theorem box17503_15_gram1750_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1750_run8 0 0 1 10 (121284412105608) true = box17503_15_gram1750_right := by decide +kernel

private def box17503_15_gram1751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1750_left.bind (run row17503Orientation.signs 1 0xa031))).map Grid.toRows)
private def box17503_15_gram1751_run0 : Option (Grid 11) := box17503_15_gram1751_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1751_run0_eq : (box17503_15_gram1750_left.bind (run row17503Orientation.signs 1 0xa031)) = box17503_15_gram1751_run0 := by decide +kernel

private theorem box17503_15_gram1751_run : box17503_15_gram1750_left.bind (run row17503Orientation.signs 1 0xa031) = box17503_15_gram1751_run0 :=
  box17503_15_gram1751_run0_eq

private def box17503_15_gram1751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1751_run0 0 0 8 10 (-72169850332888) false).map Grid.toRows)
private def box17503_15_gram1751_left : Option (Grid 11) := box17503_15_gram1751_leftRows.map Grid.ofRows
private theorem box17503_15_gram1751_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1751_run0 0 0 8 10 (-72169850332888) false = box17503_15_gram1751_left := by decide +kernel

private def box17503_15_gram1751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1751_run0 0 0 8 10 (-72169850332888) true).map Grid.toRows)
private def box17503_15_gram1751_right : Option (Grid 11) := box17503_15_gram1751_rightRows.map Grid.ofRows
private theorem box17503_15_gram1751_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1751_run0 0 0 8 10 (-72169850332888) true = box17503_15_gram1751_right := by decide +kernel

private def box17503_15_gram1752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1751_left.bind (run row17503Orientation.signs 8 0xa25121a093a854a1a251a94191a851a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram1752_run0 : Option (Grid 11) := box17503_15_gram1752_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1752_run0_eq : (box17503_15_gram1751_left.bind (run row17503Orientation.signs 8 0xa25121a093a854a1a251a94191a851a884a1a381a081)) = box17503_15_gram1752_run0 := by decide +kernel

private def box17503_15_gram1752_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1752_run0.bind (run row17503Orientation.signs 3 0xa25121a093a8))).map Grid.toRows)
private def box17503_15_gram1752_run8 : Option (Grid 11) := box17503_15_gram1752_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1752_run8_eq : (box17503_15_gram1752_run0.bind (run row17503Orientation.signs 3 0xa25121a093a8)) = box17503_15_gram1752_run8 := by decide +kernel

private theorem box17503_15_gram1752_run : box17503_15_gram1751_left.bind (run row17503Orientation.signs 11 0xa25121a093a854a1a251a94191a851a884a1a381a081) = box17503_15_gram1752_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa25121a093a854a1a251a94191a851a884a1a381a081 box17503_15_gram1752_run0_eq (box17503_15_gram1752_run8_eq)

private def box17503_15_gram1752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1752_run8 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1752_left : Option (Grid 11) := box17503_15_gram1752_leftRows.map Grid.ofRows
private theorem box17503_15_gram1752_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1752_run8 0 0 1 8 (195128340053689) false = box17503_15_gram1752_left := by decide +kernel

private def box17503_15_gram1752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1752_run8 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1752_right : Option (Grid 11) := box17503_15_gram1752_rightRows.map Grid.ofRows
private theorem box17503_15_gram1752_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1752_run8 0 0 1 8 (195128340053689) true = box17503_15_gram1752_right := by decide +kernel

private def box17503_15_gram1753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1752_left.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a875a851a8918487a3a94384a1a3814381a081a251803121a0))).map Grid.toRows)
private def box17503_15_gram1753_run0 : Option (Grid 11) := box17503_15_gram1753_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1753_run0_eq : (box17503_15_gram1752_left.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a875a851a8918487a3a94384a1a3814381a081a251803121a0)) = box17503_15_gram1753_run0 := by decide +kernel

private def box17503_15_gram1753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1753_run0.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a875a851a8918487a3))).map Grid.toRows)
private def box17503_15_gram1753_run8 : Option (Grid 11) := box17503_15_gram1753_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1753_run8_eq : (box17503_15_gram1753_run0.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a875a851a8918487a3)) = box17503_15_gram1753_run8 := by decide +kernel

private def box17503_15_gram1753_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1753_run8.bind (run row17503Orientation.signs 2 0x927692a1))).map Grid.toRows)
private def box17503_15_gram1753_run16 : Option (Grid 11) := box17503_15_gram1753_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1753_run16_eq : (box17503_15_gram1753_run8.bind (run row17503Orientation.signs 2 0x927692a1)) = box17503_15_gram1753_run16 := by decide +kernel

private theorem box17503_15_gram1753_run : box17503_15_gram1752_left.bind (run row17503Orientation.signs 18 0x927692a1a251725121a097a875a851a8918487a3a94384a1a3814381a081a251803121a0) = box17503_15_gram1753_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x927692a1a251725121a097a875a851a8918487a3a94384a1a3814381a081a251803121a0 box17503_15_gram1753_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x927692a1a251725121a097a875a851a8918487a3 box17503_15_gram1753_run8_eq (box17503_15_gram1753_run16_eq))

def box17503_15_gram1753 : Tree 11 := .close 18 0x927692a1a251725121a097a875a851a8918487a3a94384a1a3814381a081a251803121a0
private theorem box17503_15_gram1753_checked : box17503_15_gram1753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1752_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1753_run (by decide +kernel)

private def box17503_15_gram1754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1752_right.bind (run row17503Orientation.signs 8 0xa142a251213032103254429354a192a14351a251425121a0321093a853a891a851a8a943a3814381a081a251803121a0))).map Grid.toRows)
private def box17503_15_gram1754_run0 : Option (Grid 11) := box17503_15_gram1754_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1754_run0_eq : (box17503_15_gram1752_right.bind (run row17503Orientation.signs 8 0xa142a251213032103254429354a192a14351a251425121a0321093a853a891a851a8a943a3814381a081a251803121a0)) = box17503_15_gram1754_run0 := by decide +kernel

private def box17503_15_gram1754_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1754_run0.bind (run row17503Orientation.signs 8 0xa142a251213032103254429354a192a14351a251425121a0321093a853a891a8))).map Grid.toRows)
private def box17503_15_gram1754_run8 : Option (Grid 11) := box17503_15_gram1754_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1754_run8_eq : (box17503_15_gram1754_run0.bind (run row17503Orientation.signs 8 0xa142a251213032103254429354a192a14351a251425121a0321093a853a891a8)) = box17503_15_gram1754_run8 := by decide +kernel

private def box17503_15_gram1754_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1754_run8.bind (run row17503Orientation.signs 8 0xa142a251213032103254429354a192a1))).map Grid.toRows)
private def box17503_15_gram1754_run16 : Option (Grid 11) := box17503_15_gram1754_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1754_run16_eq : (box17503_15_gram1754_run8.bind (run row17503Orientation.signs 8 0xa142a251213032103254429354a192a1)) = box17503_15_gram1754_run16 := by decide +kernel

private theorem box17503_15_gram1754_run : box17503_15_gram1752_right.bind (run row17503Orientation.signs 24 0xa142a251213032103254429354a192a14351a251425121a0321093a853a891a851a8a943a3814381a081a251803121a0) = box17503_15_gram1754_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa142a251213032103254429354a192a14351a251425121a0321093a853a891a851a8a943a3814381a081a251803121a0 box17503_15_gram1754_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa142a251213032103254429354a192a14351a251425121a0321093a853a891a8 box17503_15_gram1754_run8_eq (box17503_15_gram1754_run16_eq))

def box17503_15_gram1754 : Tree 11 := .close 24 0xa142a251213032103254429354a192a14351a251425121a0321093a853a891a851a8a943a3814381a081a251803121a0
private theorem box17503_15_gram1754_checked : box17503_15_gram1754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1752_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1754_run (by decide +kernel)

def box17503_15_gram1752 : Tree 11 := .split 11 0xa25121a093a854a1a251a94191a851a884a1a381a081 1 8 (195128340053689) box17503_15_gram1753 box17503_15_gram1754
private theorem box17503_15_gram1752_checked : box17503_15_gram1752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1751_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1752_run box17503_15_gram1752_left_eq box17503_15_gram1752_right_eq box17503_15_gram1753_checked box17503_15_gram1754_checked

private def box17503_15_gram1755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1751_right.bind (run row17503Orientation.signs 8 0x93a892a1a25121a0a943a25121a054a14381a251215091a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram1755_run0 : Option (Grid 11) := box17503_15_gram1755_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1755_run0_eq : (box17503_15_gram1751_right.bind (run row17503Orientation.signs 8 0x93a892a1a25121a0a943a25121a054a14381a251215091a851a850a884a1a381a081)) = box17503_15_gram1755_run0 := by decide +kernel

private def box17503_15_gram1755_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1755_run0.bind (run row17503Orientation.signs 8 0x93a892a1a25121a0a943a25121a054a14381))).map Grid.toRows)
private def box17503_15_gram1755_run8 : Option (Grid 11) := box17503_15_gram1755_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1755_run8_eq : (box17503_15_gram1755_run0.bind (run row17503Orientation.signs 8 0x93a892a1a25121a0a943a25121a054a14381)) = box17503_15_gram1755_run8 := by decide +kernel

private def box17503_15_gram1755_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1755_run8.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_15_gram1755_run16 : Option (Grid 11) := box17503_15_gram1755_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1755_run16_eq : (box17503_15_gram1755_run8.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_15_gram1755_run16 := by decide +kernel

private theorem box17503_15_gram1755_run : box17503_15_gram1751_right.bind (run row17503Orientation.signs 17 0x93a892a1a25121a0a943a25121a054a14381a251215091a851a850a884a1a381a081) = box17503_15_gram1755_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x93a892a1a25121a0a943a25121a054a14381a251215091a851a850a884a1a381a081 box17503_15_gram1755_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x93a892a1a25121a0a943a25121a054a14381 box17503_15_gram1755_run8_eq (box17503_15_gram1755_run16_eq))

private def box17503_15_gram1755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1755_run16 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1755_left : Option (Grid 11) := box17503_15_gram1755_leftRows.map Grid.ofRows
private theorem box17503_15_gram1755_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1755_run16 0 0 1 8 (195128340053689) false = box17503_15_gram1755_left := by decide +kernel

private def box17503_15_gram1755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1755_run16 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1755_right : Option (Grid 11) := box17503_15_gram1755_rightRows.map Grid.ofRows
private theorem box17503_15_gram1755_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1755_run16 0 0 1 8 (195128340053689) true = box17503_15_gram1755_right := by decide +kernel

private def box17503_15_gram1756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1755_left.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a251725121a097a875a893a851a870a850a87296918497a387a3a9439243905287a184a1a3814381a081a2514251803121a03210))).map Grid.toRows)
private def box17503_15_gram1756_run0 : Option (Grid 11) := box17503_15_gram1756_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1756_run0_eq : (box17503_15_gram1755_left.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a251725121a097a875a893a851a870a850a87296918497a387a3a9439243905287a184a1a3814381a081a2514251803121a03210)) = box17503_15_gram1756_run0 := by decide +kernel

private def box17503_15_gram1756_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1756_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a251725121a097a875a893a851a870a850a87296918497a387a3a9439243905287a184a1))).map Grid.toRows)
private def box17503_15_gram1756_run8 : Option (Grid 11) := box17503_15_gram1756_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1756_run8_eq : (box17503_15_gram1756_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a251725121a097a875a893a851a870a850a87296918497a387a3a9439243905287a184a1)) = box17503_15_gram1756_run8 := by decide +kernel

private def box17503_15_gram1756_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1756_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a251725121a097a875a893a851a870a850a87296))).map Grid.toRows)
private def box17503_15_gram1756_run16 : Option (Grid 11) := box17503_15_gram1756_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1756_run16_eq : (box17503_15_gram1756_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a251725121a097a875a893a851a870a850a87296)) = box17503_15_gram1756_run16 := by decide +kernel

private def box17503_15_gram1756_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1756_run16.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a2517251))).map Grid.toRows)
private def box17503_15_gram1756_run24 : Option (Grid 11) := box17503_15_gram1756_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1756_run24_eq : (box17503_15_gram1756_run16.bind (run row17503Orientation.signs 8 0x907370929762905292a190a1a2517251)) = box17503_15_gram1756_run24 := by decide +kernel

private theorem box17503_15_gram1756_run : box17503_15_gram1755_left.bind (run row17503Orientation.signs 32 0x907370929762905292a190a1a251725121a097a875a893a851a870a850a87296918497a387a3a9439243905287a184a1a3814381a081a2514251803121a03210) = box17503_15_gram1756_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x907370929762905292a190a1a251725121a097a875a893a851a870a850a87296918497a387a3a9439243905287a184a1a3814381a081a2514251803121a03210 box17503_15_gram1756_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x907370929762905292a190a1a251725121a097a875a893a851a870a850a87296918497a387a3a9439243905287a184a1 box17503_15_gram1756_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x907370929762905292a190a1a251725121a097a875a893a851a870a850a87296 box17503_15_gram1756_run16_eq (box17503_15_gram1756_run24_eq)))

def box17503_15_gram1756 : Tree 11 := .close 32 0x907370929762905292a190a1a251725121a097a875a893a851a870a850a87296918497a387a3a9439243905287a184a1a3814381a081a2514251803121a03210
private theorem box17503_15_gram1756_checked : box17503_15_gram1756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1755_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1756_run (by decide +kernel)

private def box17503_15_gram1757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1755_right.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a142a14381a2517251325121a0321097a875a893a853a891a851a887a3a94387a184a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram1757_run0 : Option (Grid 11) := box17503_15_gram1757_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1757_run0_eq : (box17503_15_gram1755_right.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a142a14381a2517251325121a0321097a875a893a853a891a851a887a3a94387a184a1a3814381a0818031)) = box17503_15_gram1757_run0 := by decide +kernel

private def box17503_15_gram1757_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1757_run0.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a142a14381a2517251325121a0321097a875a893a853a891a851a8))).map Grid.toRows)
private def box17503_15_gram1757_run8 : Option (Grid 11) := box17503_15_gram1757_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1757_run8_eq : (box17503_15_gram1757_run0.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a142a14381a2517251325121a0321097a875a893a853a891a851a8)) = box17503_15_gram1757_run8 := by decide +kernel

private def box17503_15_gram1757_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1757_run8.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a142a14381a25172513251))).map Grid.toRows)
private def box17503_15_gram1757_run16 : Option (Grid 11) := box17503_15_gram1757_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1757_run16_eq : (box17503_15_gram1757_run8.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a142a14381a25172513251)) = box17503_15_gram1757_run16 := by decide +kernel

private def box17503_15_gram1757_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1757_run16.bind (run row17503Orientation.signs 4 0x32a7729692763254))).map Grid.toRows)
private def box17503_15_gram1757_run24 : Option (Grid 11) := box17503_15_gram1757_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1757_run24_eq : (box17503_15_gram1757_run16.bind (run row17503Orientation.signs 4 0x32a7729692763254)) = box17503_15_gram1757_run24 := by decide +kernel

private theorem box17503_15_gram1757_run : box17503_15_gram1755_right.bind (run row17503Orientation.signs 28 0x32a7729692763254429354a192a142a14381a2517251325121a0321097a875a893a853a891a851a887a3a94387a184a1a3814381a0818031) = box17503_15_gram1757_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x32a7729692763254429354a192a142a14381a2517251325121a0321097a875a893a853a891a851a887a3a94387a184a1a3814381a0818031 box17503_15_gram1757_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x32a7729692763254429354a192a142a14381a2517251325121a0321097a875a893a853a891a851a8 box17503_15_gram1757_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x32a7729692763254429354a192a142a14381a25172513251 box17503_15_gram1757_run16_eq (box17503_15_gram1757_run24_eq)))

def box17503_15_gram1757 : Tree 11 := .close 28 0x32a7729692763254429354a192a142a14381a2517251325121a0321097a875a893a853a891a851a887a3a94387a184a1a3814381a0818031
private theorem box17503_15_gram1757_checked : box17503_15_gram1757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1755_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1757_run (by decide +kernel)

def box17503_15_gram1755 : Tree 11 := .split 17 0x93a892a1a25121a0a943a25121a054a14381a251215091a851a850a884a1a381a081 1 8 (195128340053689) box17503_15_gram1756 box17503_15_gram1757
private theorem box17503_15_gram1755_checked : box17503_15_gram1755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1751_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1755_run box17503_15_gram1755_left_eq box17503_15_gram1755_right_eq box17503_15_gram1756_checked box17503_15_gram1757_checked

def box17503_15_gram1751 : Tree 11 := .split 1 0xa031 8 10 (-72169850332888) box17503_15_gram1752 box17503_15_gram1755
private theorem box17503_15_gram1751_checked : box17503_15_gram1751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1750_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1751_run box17503_15_gram1751_left_eq box17503_15_gram1751_right_eq box17503_15_gram1752_checked box17503_15_gram1755_checked

private def box17503_15_gram1758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1750_right.bind (run row17503Orientation.signs 4 0x903191a451a4a031))).map Grid.toRows)
private def box17503_15_gram1758_run0 : Option (Grid 11) := box17503_15_gram1758_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1758_run0_eq : (box17503_15_gram1750_right.bind (run row17503Orientation.signs 4 0x903191a451a4a031)) = box17503_15_gram1758_run0 := by decide +kernel

private theorem box17503_15_gram1758_run : box17503_15_gram1750_right.bind (run row17503Orientation.signs 4 0x903191a451a4a031) = box17503_15_gram1758_run0 :=
  box17503_15_gram1758_run0_eq

private def box17503_15_gram1758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1758_run0 0 0 8 10 (-72169850332888) false).map Grid.toRows)
private def box17503_15_gram1758_left : Option (Grid 11) := box17503_15_gram1758_leftRows.map Grid.ofRows
private theorem box17503_15_gram1758_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1758_run0 0 0 8 10 (-72169850332888) false = box17503_15_gram1758_left := by decide +kernel

private def box17503_15_gram1758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1758_run0 0 0 8 10 (-72169850332888) true).map Grid.toRows)
private def box17503_15_gram1758_right : Option (Grid 11) := box17503_15_gram1758_rightRows.map Grid.ofRows
private theorem box17503_15_gram1758_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1758_run0 0 0 8 10 (-72169850332888) true = box17503_15_gram1758_right := by decide +kernel

private def box17503_15_gram1759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1758_left.bind (run row17503Orientation.signs 8 0xa285a25121a08295a28592a121a0829592a1a25121a0a285829592a1a25121a0a285829592a1a25121a0a285a25121508295924350434031321043514251215095a893a854a1a941503153a891a851a840a1a381a081))).map Grid.toRows)
private def box17503_15_gram1759_run0 : Option (Grid 11) := box17503_15_gram1759_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1759_run0_eq : (box17503_15_gram1758_left.bind (run row17503Orientation.signs 8 0xa285a25121a08295a28592a121a0829592a1a25121a0a285829592a1a25121a0a285829592a1a25121a0a285a25121508295924350434031321043514251215095a893a854a1a941503153a891a851a840a1a381a081)) = box17503_15_gram1759_run0 := by decide +kernel

private def box17503_15_gram1759_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1759_run0.bind (run row17503Orientation.signs 8 0xa285a25121a08295a28592a121a0829592a1a25121a0a285829592a1a25121a0a285829592a1a25121a0a285a25121508295924350434031321043514251215095a893a854a1))).map Grid.toRows)
private def box17503_15_gram1759_run8 : Option (Grid 11) := box17503_15_gram1759_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1759_run8_eq : (box17503_15_gram1759_run0.bind (run row17503Orientation.signs 8 0xa285a25121a08295a28592a121a0829592a1a25121a0a285829592a1a25121a0a285829592a1a25121a0a285a25121508295924350434031321043514251215095a893a854a1)) = box17503_15_gram1759_run8 := by decide +kernel

private def box17503_15_gram1759_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1759_run8.bind (run row17503Orientation.signs 8 0xa285a25121a08295a28592a121a0829592a1a25121a0a285829592a1a25121a0a285829592a1a25121a0a285a2512150829592435043))).map Grid.toRows)
private def box17503_15_gram1759_run16 : Option (Grid 11) := box17503_15_gram1759_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1759_run16_eq : (box17503_15_gram1759_run8.bind (run row17503Orientation.signs 8 0xa285a25121a08295a28592a121a0829592a1a25121a0a285829592a1a25121a0a285829592a1a25121a0a285a2512150829592435043)) = box17503_15_gram1759_run16 := by decide +kernel

private def box17503_15_gram1759_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1759_run16.bind (run row17503Orientation.signs 8 0xa285a25121a08295a28592a121a0829592a1a25121a0a285829592a1a25121a0a285829592a1))).map Grid.toRows)
private def box17503_15_gram1759_run24 : Option (Grid 11) := box17503_15_gram1759_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1759_run24_eq : (box17503_15_gram1759_run16.bind (run row17503Orientation.signs 8 0xa285a25121a08295a28592a121a0829592a1a25121a0a285829592a1a25121a0a285829592a1)) = box17503_15_gram1759_run24 := by decide +kernel

private def box17503_15_gram1759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1759_run24.bind (run row17503Orientation.signs 8 0xa285a25121a08295a28592a121a0829592a1a25121a0))).map Grid.toRows)
private def box17503_15_gram1759_run32 : Option (Grid 11) := box17503_15_gram1759_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1759_run32_eq : (box17503_15_gram1759_run24.bind (run row17503Orientation.signs 8 0xa285a25121a08295a28592a121a0829592a1a25121a0)) = box17503_15_gram1759_run32 := by decide +kernel

private def box17503_15_gram1759_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1759_run32.bind (run row17503Orientation.signs 3 0xa285a25121a0))).map Grid.toRows)
private def box17503_15_gram1759_run40 : Option (Grid 11) := box17503_15_gram1759_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1759_run40_eq : (box17503_15_gram1759_run32.bind (run row17503Orientation.signs 3 0xa285a25121a0)) = box17503_15_gram1759_run40 := by decide +kernel

private theorem box17503_15_gram1759_run : box17503_15_gram1758_left.bind (run row17503Orientation.signs 43 0xa285a25121a08295a28592a121a0829592a1a25121a0a285829592a1a25121a0a285829592a1a25121a0a285a25121508295924350434031321043514251215095a893a854a1a941503153a891a851a840a1a381a081) = box17503_15_gram1759_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa285a25121a08295a28592a121a0829592a1a25121a0a285829592a1a25121a0a285829592a1a25121a0a285a25121508295924350434031321043514251215095a893a854a1a941503153a891a851a840a1a381a081 box17503_15_gram1759_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa285a25121a08295a28592a121a0829592a1a25121a0a285829592a1a25121a0a285829592a1a25121a0a285a25121508295924350434031321043514251215095a893a854a1 box17503_15_gram1759_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa285a25121a08295a28592a121a0829592a1a25121a0a285829592a1a25121a0a285829592a1a25121a0a285a2512150829592435043 box17503_15_gram1759_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa285a25121a08295a28592a121a0829592a1a25121a0a285829592a1a25121a0a285829592a1 box17503_15_gram1759_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa285a25121a08295a28592a121a0829592a1a25121a0 box17503_15_gram1759_run32_eq (box17503_15_gram1759_run40_eq)))))

private def box17503_15_gram1759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1759_run40 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1759_left : Option (Grid 11) := box17503_15_gram1759_leftRows.map Grid.ofRows
private theorem box17503_15_gram1759_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1759_run40 0 0 1 8 (195128340053689) false = box17503_15_gram1759_left := by decide +kernel

private def box17503_15_gram1759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1759_run40 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1759_right : Option (Grid 11) := box17503_15_gram1759_rightRows.map Grid.ofRows
private theorem box17503_15_gram1759_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1759_run40 0 0 1 8 (195128340053689) true = box17503_15_gram1759_right := by decide +kernel

private def box17503_15_gram1760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1759_left.bind (run row17503Orientation.signs 8 0x409880944093905292a1a25150212130321032a993a891a8a943504354a14381a25121a093a853a851a8a94384a140a1a381a081a251803121a0))).map Grid.toRows)
private def box17503_15_gram1760_run0 : Option (Grid 11) := box17503_15_gram1760_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1760_run0_eq : (box17503_15_gram1759_left.bind (run row17503Orientation.signs 8 0x409880944093905292a1a25150212130321032a993a891a8a943504354a14381a25121a093a853a851a8a94384a140a1a381a081a251803121a0)) = box17503_15_gram1760_run0 := by decide +kernel

private def box17503_15_gram1760_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1760_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a1a25150212130321032a993a891a8a943504354a14381a25121a093a853a851a8))).map Grid.toRows)
private def box17503_15_gram1760_run8 : Option (Grid 11) := box17503_15_gram1760_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1760_run8_eq : (box17503_15_gram1760_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a1a25150212130321032a993a891a8a943504354a14381a25121a093a853a851a8)) = box17503_15_gram1760_run8 := by decide +kernel

private def box17503_15_gram1760_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1760_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a1a25150212130321032a993a891a8a943))).map Grid.toRows)
private def box17503_15_gram1760_run16 : Option (Grid 11) := box17503_15_gram1760_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1760_run16_eq : (box17503_15_gram1760_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a1a25150212130321032a993a891a8a943)) = box17503_15_gram1760_run16 := by decide +kernel

private def box17503_15_gram1760_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1760_run16.bind (run row17503Orientation.signs 5 0x409880944093905292a1))).map Grid.toRows)
private def box17503_15_gram1760_run24 : Option (Grid 11) := box17503_15_gram1760_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1760_run24_eq : (box17503_15_gram1760_run16.bind (run row17503Orientation.signs 5 0x409880944093905292a1)) = box17503_15_gram1760_run24 := by decide +kernel

private theorem box17503_15_gram1760_run : box17503_15_gram1759_left.bind (run row17503Orientation.signs 29 0x409880944093905292a1a25150212130321032a993a891a8a943504354a14381a25121a093a853a851a8a94384a140a1a381a081a251803121a0) = box17503_15_gram1760_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x409880944093905292a1a25150212130321032a993a891a8a943504354a14381a25121a093a853a851a8a94384a140a1a381a081a251803121a0 box17503_15_gram1760_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x409880944093905292a1a25150212130321032a993a891a8a943504354a14381a25121a093a853a851a8 box17503_15_gram1760_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x409880944093905292a1a25150212130321032a993a891a8a943 box17503_15_gram1760_run16_eq (box17503_15_gram1760_run24_eq)))

def box17503_15_gram1760 : Tree 11 := .close 29 0x409880944093905292a1a25150212130321032a993a891a8a943504354a14381a25121a093a853a851a8a94384a140a1a381a081a251803121a0
private theorem box17503_15_gram1760_checked : box17503_15_gram1760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1759_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1760_run (by decide +kernel)

private def box17503_15_gram1761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1759_right.bind (run row17503Orientation.signs 8 0xa921a28091802130a210321082a9a09832544293a943905292a14351a251325150212130321095a893a8a94354a190814351325121a0a21093a853a851a850a8a381a0818031))).map Grid.toRows)
private def box17503_15_gram1761_run0 : Option (Grid 11) := box17503_15_gram1761_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1761_run0_eq : (box17503_15_gram1759_right.bind (run row17503Orientation.signs 8 0xa921a28091802130a210321082a9a09832544293a943905292a14351a251325150212130321095a893a8a94354a190814351325121a0a21093a853a851a850a8a381a0818031)) = box17503_15_gram1761_run0 := by decide +kernel

private def box17503_15_gram1761_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1761_run0.bind (run row17503Orientation.signs 8 0xa921a28091802130a210321082a9a09832544293a943905292a14351a251325150212130321095a893a8a94354a190814351325121a0))).map Grid.toRows)
private def box17503_15_gram1761_run8 : Option (Grid 11) := box17503_15_gram1761_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1761_run8_eq : (box17503_15_gram1761_run0.bind (run row17503Orientation.signs 8 0xa921a28091802130a210321082a9a09832544293a943905292a14351a251325150212130321095a893a8a94354a190814351325121a0)) = box17503_15_gram1761_run8 := by decide +kernel

private def box17503_15_gram1761_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1761_run8.bind (run row17503Orientation.signs 8 0xa921a28091802130a210321082a9a09832544293a943905292a14351a2513251502121303210))).map Grid.toRows)
private def box17503_15_gram1761_run16 : Option (Grid 11) := box17503_15_gram1761_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1761_run16_eq : (box17503_15_gram1761_run8.bind (run row17503Orientation.signs 8 0xa921a28091802130a210321082a9a09832544293a943905292a14351a2513251502121303210)) = box17503_15_gram1761_run16 := by decide +kernel

private def box17503_15_gram1761_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1761_run16.bind (run row17503Orientation.signs 8 0xa921a28091802130a210321082a9a09832544293a943))).map Grid.toRows)
private def box17503_15_gram1761_run24 : Option (Grid 11) := box17503_15_gram1761_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1761_run24_eq : (box17503_15_gram1761_run16.bind (run row17503Orientation.signs 8 0xa921a28091802130a210321082a9a09832544293a943)) = box17503_15_gram1761_run24 := by decide +kernel

private def box17503_15_gram1761_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1761_run24.bind (run row17503Orientation.signs 3 0xa921a2809180))).map Grid.toRows)
private def box17503_15_gram1761_run32 : Option (Grid 11) := box17503_15_gram1761_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1761_run32_eq : (box17503_15_gram1761_run24.bind (run row17503Orientation.signs 3 0xa921a2809180)) = box17503_15_gram1761_run32 := by decide +kernel

private theorem box17503_15_gram1761_run : box17503_15_gram1759_right.bind (run row17503Orientation.signs 35 0xa921a28091802130a210321082a9a09832544293a943905292a14351a251325150212130321095a893a8a94354a190814351325121a0a21093a853a851a850a8a381a0818031) = box17503_15_gram1761_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa921a28091802130a210321082a9a09832544293a943905292a14351a251325150212130321095a893a8a94354a190814351325121a0a21093a853a851a850a8a381a0818031 box17503_15_gram1761_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa921a28091802130a210321082a9a09832544293a943905292a14351a251325150212130321095a893a8a94354a190814351325121a0 box17503_15_gram1761_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa921a28091802130a210321082a9a09832544293a943905292a14351a2513251502121303210 box17503_15_gram1761_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa921a28091802130a210321082a9a09832544293a943 box17503_15_gram1761_run24_eq (box17503_15_gram1761_run32_eq))))

def box17503_15_gram1761 : Tree 11 := .close 35 0xa921a28091802130a210321082a9a09832544293a943905292a14351a251325150212130321095a893a8a94354a190814351325121a0a21093a853a851a850a8a381a0818031
private theorem box17503_15_gram1761_checked : box17503_15_gram1761.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1759_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1761_run (by decide +kernel)

def box17503_15_gram1759 : Tree 11 := .split 43 0xa285a25121a08295a28592a121a0829592a1a25121a0a285829592a1a25121a0a285829592a1a25121a0a285a25121508295924350434031321043514251215095a893a854a1a941503153a891a851a840a1a381a081 1 8 (195128340053689) box17503_15_gram1760 box17503_15_gram1761
private theorem box17503_15_gram1759_checked : box17503_15_gram1759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1758_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1759_run box17503_15_gram1759_left_eq box17503_15_gram1759_right_eq box17503_15_gram1760_checked box17503_15_gram1761_checked

private def box17503_15_gram1762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1758_right.bind (run row17503Orientation.signs 8 0x93a8a25121a0a25121a054a1a251a94191a851a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram1762_run0 : Option (Grid 11) := box17503_15_gram1762_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1762_run0_eq : (box17503_15_gram1758_right.bind (run row17503Orientation.signs 8 0x93a8a25121a0a25121a054a1a251a94191a851a884a1a381a081)) = box17503_15_gram1762_run0 := by decide +kernel

private def box17503_15_gram1762_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1762_run0.bind (run row17503Orientation.signs 5 0x93a8a25121a0a25121a0))).map Grid.toRows)
private def box17503_15_gram1762_run8 : Option (Grid 11) := box17503_15_gram1762_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1762_run8_eq : (box17503_15_gram1762_run0.bind (run row17503Orientation.signs 5 0x93a8a25121a0a25121a0)) = box17503_15_gram1762_run8 := by decide +kernel

private theorem box17503_15_gram1762_run : box17503_15_gram1758_right.bind (run row17503Orientation.signs 13 0x93a8a25121a0a25121a054a1a251a94191a851a884a1a381a081) = box17503_15_gram1762_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a8a25121a0a25121a054a1a251a94191a851a884a1a381a081 box17503_15_gram1762_run0_eq (box17503_15_gram1762_run8_eq)

private def box17503_15_gram1762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1762_run8 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1762_left : Option (Grid 11) := box17503_15_gram1762_leftRows.map Grid.ofRows
private theorem box17503_15_gram1762_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1762_run8 0 0 1 8 (195128340053689) false = box17503_15_gram1762_left := by decide +kernel

private def box17503_15_gram1762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1762_run8 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1762_right : Option (Grid 11) := box17503_15_gram1762_rightRows.map Grid.ofRows
private theorem box17503_15_gram1762_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1762_run8 0 0 1 8 (195128340053689) true = box17503_15_gram1762_right := by decide +kernel

private def box17503_15_gram1763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1762_left.bind (run row17503Orientation.signs 8 0x429882a77296927682544293976254a192a142a1a251725121a0321097a875a893a851a87296918497a387a3a943924384a1a3814381a081a2514251803121a0))).map Grid.toRows)
private def box17503_15_gram1763_run0 : Option (Grid 11) := box17503_15_gram1763_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1763_run0_eq : (box17503_15_gram1762_left.bind (run row17503Orientation.signs 8 0x429882a77296927682544293976254a192a142a1a251725121a0321097a875a893a851a87296918497a387a3a943924384a1a3814381a081a2514251803121a0)) = box17503_15_gram1763_run0 := by decide +kernel

private def box17503_15_gram1763_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1763_run0.bind (run row17503Orientation.signs 8 0x429882a77296927682544293976254a192a142a1a251725121a0321097a875a893a851a87296918497a387a3a9439243))).map Grid.toRows)
private def box17503_15_gram1763_run8 : Option (Grid 11) := box17503_15_gram1763_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1763_run8_eq : (box17503_15_gram1763_run0.bind (run row17503Orientation.signs 8 0x429882a77296927682544293976254a192a142a1a251725121a0321097a875a893a851a87296918497a387a3a9439243)) = box17503_15_gram1763_run8 := by decide +kernel

private def box17503_15_gram1763_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1763_run8.bind (run row17503Orientation.signs 8 0x429882a77296927682544293976254a192a142a1a251725121a0321097a875a8))).map Grid.toRows)
private def box17503_15_gram1763_run16 : Option (Grid 11) := box17503_15_gram1763_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1763_run16_eq : (box17503_15_gram1763_run8.bind (run row17503Orientation.signs 8 0x429882a77296927682544293976254a192a142a1a251725121a0321097a875a8)) = box17503_15_gram1763_run16 := by decide +kernel

private def box17503_15_gram1763_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1763_run16.bind (run row17503Orientation.signs 8 0x429882a77296927682544293976254a1))).map Grid.toRows)
private def box17503_15_gram1763_run24 : Option (Grid 11) := box17503_15_gram1763_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1763_run24_eq : (box17503_15_gram1763_run16.bind (run row17503Orientation.signs 8 0x429882a77296927682544293976254a1)) = box17503_15_gram1763_run24 := by decide +kernel

private theorem box17503_15_gram1763_run : box17503_15_gram1762_left.bind (run row17503Orientation.signs 32 0x429882a77296927682544293976254a192a142a1a251725121a0321097a875a893a851a87296918497a387a3a943924384a1a3814381a081a2514251803121a0) = box17503_15_gram1763_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x429882a77296927682544293976254a192a142a1a251725121a0321097a875a893a851a87296918497a387a3a943924384a1a3814381a081a2514251803121a0 box17503_15_gram1763_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x429882a77296927682544293976254a192a142a1a251725121a0321097a875a893a851a87296918497a387a3a9439243 box17503_15_gram1763_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x429882a77296927682544293976254a192a142a1a251725121a0321097a875a8 box17503_15_gram1763_run16_eq (box17503_15_gram1763_run24_eq)))

def box17503_15_gram1763 : Tree 11 := .close 32 0x429882a77296927682544293976254a192a142a1a251725121a0321097a875a893a851a87296918497a387a3a943924384a1a3814381a081a2514251803121a0
private theorem box17503_15_gram1763_checked : box17503_15_gram1763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1762_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1763_run (by decide +kernel)

private def box17503_15_gram1764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1762_right.bind (run row17503Orientation.signs 8 0x312032542154429354a192a14351a2514251325121a0321093a853a851a8a943a3814381a081803121a0))).map Grid.toRows)
private def box17503_15_gram1764_run0 : Option (Grid 11) := box17503_15_gram1764_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1764_run0_eq : (box17503_15_gram1762_right.bind (run row17503Orientation.signs 8 0x312032542154429354a192a14351a2514251325121a0321093a853a851a8a943a3814381a081803121a0)) = box17503_15_gram1764_run0 := by decide +kernel

private def box17503_15_gram1764_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1764_run0.bind (run row17503Orientation.signs 8 0x312032542154429354a192a14351a2514251325121a0321093a8))).map Grid.toRows)
private def box17503_15_gram1764_run8 : Option (Grid 11) := box17503_15_gram1764_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1764_run8_eq : (box17503_15_gram1764_run0.bind (run row17503Orientation.signs 8 0x312032542154429354a192a14351a2514251325121a0321093a8)) = box17503_15_gram1764_run8 := by decide +kernel

private def box17503_15_gram1764_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1764_run8.bind (run row17503Orientation.signs 5 0x312032542154429354a1))).map Grid.toRows)
private def box17503_15_gram1764_run16 : Option (Grid 11) := box17503_15_gram1764_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1764_run16_eq : (box17503_15_gram1764_run8.bind (run row17503Orientation.signs 5 0x312032542154429354a1)) = box17503_15_gram1764_run16 := by decide +kernel

private theorem box17503_15_gram1764_run : box17503_15_gram1762_right.bind (run row17503Orientation.signs 21 0x312032542154429354a192a14351a2514251325121a0321093a853a851a8a943a3814381a081803121a0) = box17503_15_gram1764_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312032542154429354a192a14351a2514251325121a0321093a853a851a8a943a3814381a081803121a0 box17503_15_gram1764_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312032542154429354a192a14351a2514251325121a0321093a8 box17503_15_gram1764_run8_eq (box17503_15_gram1764_run16_eq))

def box17503_15_gram1764 : Tree 11 := .close 21 0x312032542154429354a192a14351a2514251325121a0321093a853a851a8a943a3814381a081803121a0
private theorem box17503_15_gram1764_checked : box17503_15_gram1764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1762_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1764_run (by decide +kernel)

def box17503_15_gram1762 : Tree 11 := .split 13 0x93a8a25121a0a25121a054a1a251a94191a851a884a1a381a081 1 8 (195128340053689) box17503_15_gram1763 box17503_15_gram1764
private theorem box17503_15_gram1762_checked : box17503_15_gram1762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1758_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1762_run box17503_15_gram1762_left_eq box17503_15_gram1762_right_eq box17503_15_gram1763_checked box17503_15_gram1764_checked

def box17503_15_gram1758 : Tree 11 := .split 4 0x903191a451a4a031 8 10 (-72169850332888) box17503_15_gram1759 box17503_15_gram1762
private theorem box17503_15_gram1758_checked : box17503_15_gram1758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1750_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1758_run box17503_15_gram1758_left_eq box17503_15_gram1758_right_eq box17503_15_gram1759_checked box17503_15_gram1762_checked

def box17503_15_gram1750 : Tree 11 := .split 10 0x954354a19381438153a891a851a884a1a3818031 1 10 (121284412105608) box17503_15_gram1751 box17503_15_gram1758
private theorem box17503_15_gram1750_checked : box17503_15_gram1750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1740_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1750_run box17503_15_gram1750_left_eq box17503_15_gram1750_right_eq box17503_15_gram1751_checked box17503_15_gram1758_checked

def box17503_15_gram1740 : Tree 11 := .split 2 0xa94191a8 1 8 (189161105121101) box17503_15_gram1741 box17503_15_gram1750
theorem box17503_15_gram1740_checked : box17503_15_gram1740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1739_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1740_run box17503_15_gram1740_left_eq box17503_15_gram1740_right_eq box17503_15_gram1741_checked box17503_15_gram1750_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
