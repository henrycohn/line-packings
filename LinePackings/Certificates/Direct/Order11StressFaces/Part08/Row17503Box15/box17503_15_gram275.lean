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
private def box17503_15_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram185_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_15_gram275_run0 : Option (Grid 11) := box17503_15_gram275_run0Rows.map Grid.ofRows
private theorem box17503_15_gram275_run0_eq : (box17503_15_gram185_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_15_gram275_run0 := by decide +kernel

private theorem box17503_15_gram275_run : box17503_15_gram185_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_15_gram275_run0 :=
  box17503_15_gram275_run0_eq

private def box17503_15_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram275_run0 0 0 1 10 (78309170554478) false).map Grid.toRows)
private def box17503_15_gram275_left : Option (Grid 11) := box17503_15_gram275_leftRows.map Grid.ofRows
private theorem box17503_15_gram275_left_eq : splitChild? row17503Orientation.signs box17503_15_gram275_run0 0 0 1 10 (78309170554478) false = box17503_15_gram275_left := by decide +kernel

private def box17503_15_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram275_run0 0 0 1 10 (78309170554478) true).map Grid.toRows)
private def box17503_15_gram275_right : Option (Grid 11) := box17503_15_gram275_rightRows.map Grid.ofRows
private theorem box17503_15_gram275_right_eq : splitChild? row17503Orientation.signs box17503_15_gram275_run0 0 0 1 10 (78309170554478) true = box17503_15_gram275_right := by decide +kernel

private theorem box17503_15_gram276_run : box17503_15_gram275_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram275_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram275_left

private def box17503_15_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram275_left 0 0 8 10 (-176538294099918) false).map Grid.toRows)
private def box17503_15_gram276_left : Option (Grid 11) := box17503_15_gram276_leftRows.map Grid.ofRows
private theorem box17503_15_gram276_left_eq : splitChild? row17503Orientation.signs box17503_15_gram275_left 0 0 8 10 (-176538294099918) false = box17503_15_gram276_left := by decide +kernel

private def box17503_15_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram275_left 0 0 8 10 (-176538294099918) true).map Grid.toRows)
private def box17503_15_gram276_right : Option (Grid 11) := box17503_15_gram276_rightRows.map Grid.ofRows
private theorem box17503_15_gram276_right_eq : splitChild? row17503Orientation.signs box17503_15_gram275_left 0 0 8 10 (-176538294099918) true = box17503_15_gram276_right := by decide +kernel

private def box17503_15_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram276_left.bind (run row17503Orientation.signs 8 0xa041403161944391938184a964a981a961a9a69797a1a941934191a887a1))).map Grid.toRows)
private def box17503_15_gram277_run0 : Option (Grid 11) := box17503_15_gram277_run0Rows.map Grid.ofRows
private theorem box17503_15_gram277_run0_eq : (box17503_15_gram276_left.bind (run row17503Orientation.signs 8 0xa041403161944391938184a964a981a961a9a69797a1a941934191a887a1)) = box17503_15_gram277_run0 := by decide +kernel

private def box17503_15_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram277_run0.bind (run row17503Orientation.signs 7 0xa041403161944391938184a964a9))).map Grid.toRows)
private def box17503_15_gram277_run8 : Option (Grid 11) := box17503_15_gram277_run8Rows.map Grid.ofRows
private theorem box17503_15_gram277_run8_eq : (box17503_15_gram277_run0.bind (run row17503Orientation.signs 7 0xa041403161944391938184a964a9)) = box17503_15_gram277_run8 := by decide +kernel

private theorem box17503_15_gram277_run : box17503_15_gram276_left.bind (run row17503Orientation.signs 15 0xa041403161944391938184a964a981a961a9a69797a1a941934191a887a1) = box17503_15_gram277_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa041403161944391938184a964a981a961a9a69797a1a941934191a887a1 box17503_15_gram277_run0_eq (box17503_15_gram277_run8_eq)

private def box17503_15_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram277_run8 0 0 1 8 (175040036782517) false).map Grid.toRows)
private def box17503_15_gram277_left : Option (Grid 11) := box17503_15_gram277_leftRows.map Grid.ofRows
private theorem box17503_15_gram277_left_eq : splitChild? row17503Orientation.signs box17503_15_gram277_run8 0 0 1 8 (175040036782517) false = box17503_15_gram277_left := by decide +kernel

private def box17503_15_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram277_run8 0 0 1 8 (175040036782517) true).map Grid.toRows)
private def box17503_15_gram277_right : Option (Grid 11) := box17503_15_gram277_rightRows.map Grid.ofRows
private theorem box17503_15_gram277_right_eq : splitChild? row17503Orientation.signs box17503_15_gram277_run8 0 0 1 8 (175040036782517) true = box17503_15_gram277_right := by decide +kernel

private def box17503_15_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram277_left.bind (run row17503Orientation.signs 8 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a671a27121a061a9729697a192a1a671a041403121a0718384a14381a0818031))).map Grid.toRows)
private def box17503_15_gram278_run0 : Option (Grid 11) := box17503_15_gram278_run0Rows.map Grid.ofRows
private theorem box17503_15_gram278_run0_eq : (box17503_15_gram277_left.bind (run row17503Orientation.signs 8 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a671a27121a061a9729697a192a1a671a041403121a0718384a14381a0818031)) = box17503_15_gram278_run0 := by decide +kernel

private def box17503_15_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram278_run0.bind (run row17503Orientation.signs 8 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a671a27121a061a9729697a192a1a671))).map Grid.toRows)
private def box17503_15_gram278_run8 : Option (Grid 11) := box17503_15_gram278_run8Rows.map Grid.ofRows
private theorem box17503_15_gram278_run8_eq : (box17503_15_gram278_run0.bind (run row17503Orientation.signs 8 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a671a27121a061a9729697a192a1a671)) = box17503_15_gram278_run8 := by decide +kernel

private def box17503_15_gram278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram278_run8.bind (run row17503Orientation.signs 8 0x21a721a6a285824342a1a671a271726142a02180321061a982a5))).map Grid.toRows)
private def box17503_15_gram278_run16 : Option (Grid 11) := box17503_15_gram278_run16Rows.map Grid.ofRows
private theorem box17503_15_gram278_run16_eq : (box17503_15_gram278_run8.bind (run row17503Orientation.signs 8 0x21a721a6a285824342a1a671a271726142a02180321061a982a5)) = box17503_15_gram278_run16 := by decide +kernel

private def box17503_15_gram278_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram278_run16.bind (run row17503Orientation.signs 5 0x21a721a6a285824342a1))).map Grid.toRows)
private def box17503_15_gram278_run24 : Option (Grid 11) := box17503_15_gram278_run24Rows.map Grid.ofRows
private theorem box17503_15_gram278_run24_eq : (box17503_15_gram278_run16.bind (run row17503Orientation.signs 5 0x21a721a6a285824342a1)) = box17503_15_gram278_run24 := by decide +kernel

private theorem box17503_15_gram278_run : box17503_15_gram277_left.bind (run row17503Orientation.signs 29 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a671a27121a061a9729697a192a1a671a041403121a0718384a14381a0818031) = box17503_15_gram278_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a671a27121a061a9729697a192a1a671a041403121a0718384a14381a0818031 box17503_15_gram278_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a671a27121a061a9729697a192a1a671 box17503_15_gram278_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a721a6a285824342a1a671a271726142a02180321061a982a5 box17503_15_gram278_run16_eq (box17503_15_gram278_run24_eq)))

def box17503_15_gram278 : Tree 11 := .close 29 0x21a721a6a285824342a1a671a271726142a02180321061a982a5a671a27121a061a9729697a192a1a671a041403121a0718384a14381a0818031
private theorem box17503_15_gram278_checked : box17503_15_gram278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram277_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram278_run (by decide +kernel)

private def box17503_15_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram277_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_15_gram279_run0 : Option (Grid 11) := box17503_15_gram279_run0Rows.map Grid.ofRows
private theorem box17503_15_gram279_run0_eq : (box17503_15_gram277_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_15_gram279_run0 := by decide +kernel

private theorem box17503_15_gram279_run : box17503_15_gram277_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_15_gram279_run0 :=
  box17503_15_gram279_run0_eq

def box17503_15_gram279 : Tree 11 := .close 2 0xa0848431
private theorem box17503_15_gram279_checked : box17503_15_gram279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram277_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram279_run (by decide +kernel)

def box17503_15_gram277 : Tree 11 := .split 15 0xa041403161944391938184a964a981a961a9a69797a1a941934191a887a1 1 8 (175040036782517) box17503_15_gram278 box17503_15_gram279
private theorem box17503_15_gram277_checked : box17503_15_gram277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram276_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram277_run box17503_15_gram277_left_eq box17503_15_gram277_right_eq box17503_15_gram278_checked box17503_15_gram279_checked

private def box17503_15_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram276_right.bind (run row17503Orientation.signs 4 0xa28591a882a5a285))).map Grid.toRows)
private def box17503_15_gram280_run0 : Option (Grid 11) := box17503_15_gram280_run0Rows.map Grid.ofRows
private theorem box17503_15_gram280_run0_eq : (box17503_15_gram276_right.bind (run row17503Orientation.signs 4 0xa28591a882a5a285)) = box17503_15_gram280_run0 := by decide +kernel

private theorem box17503_15_gram280_run : box17503_15_gram276_right.bind (run row17503Orientation.signs 4 0xa28591a882a5a285) = box17503_15_gram280_run0 :=
  box17503_15_gram280_run0_eq

private def box17503_15_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram280_run0 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram280_left : Option (Grid 11) := box17503_15_gram280_leftRows.map Grid.ofRows
private theorem box17503_15_gram280_left_eq : splitChild? row17503Orientation.signs box17503_15_gram280_run0 0 0 1 8 (177226635255925) false = box17503_15_gram280_left := by decide +kernel

private def box17503_15_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram280_run0 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram280_right : Option (Grid 11) := box17503_15_gram280_rightRows.map Grid.ofRows
private theorem box17503_15_gram280_right_eq : splitChild? row17503Orientation.signs box17503_15_gram280_run0 0 0 1 8 (177226635255925) true = box17503_15_gram280_right := by decide +kernel

private def box17503_15_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram280_left.bind (run row17503Orientation.signs 4 0x90839381a0818031))).map Grid.toRows)
private def box17503_15_gram281_run0 : Option (Grid 11) := box17503_15_gram281_run0Rows.map Grid.ofRows
private theorem box17503_15_gram281_run0_eq : (box17503_15_gram280_left.bind (run row17503Orientation.signs 4 0x90839381a0818031)) = box17503_15_gram281_run0 := by decide +kernel

private theorem box17503_15_gram281_run : box17503_15_gram280_left.bind (run row17503Orientation.signs 4 0x90839381a0818031) = box17503_15_gram281_run0 :=
  box17503_15_gram281_run0_eq

private def box17503_15_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram281_run0 0 0 1 10 (66030530111298) false).map Grid.toRows)
private def box17503_15_gram281_left : Option (Grid 11) := box17503_15_gram281_leftRows.map Grid.ofRows
private theorem box17503_15_gram281_left_eq : splitChild? row17503Orientation.signs box17503_15_gram281_run0 0 0 1 10 (66030530111298) false = box17503_15_gram281_left := by decide +kernel

private def box17503_15_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram281_run0 0 0 1 10 (66030530111298) true).map Grid.toRows)
private def box17503_15_gram281_right : Option (Grid 11) := box17503_15_gram281_rightRows.map Grid.ofRows
private theorem box17503_15_gram281_right_eq : splitChild? row17503Orientation.signs box17503_15_gram281_run0 0 0 1 10 (66030530111298) true = box17503_15_gram281_right := by decide +kernel

private def box17503_15_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram281_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_15_gram282_run0 : Option (Grid 11) := box17503_15_gram282_run0Rows.map Grid.ofRows
private theorem box17503_15_gram282_run0_eq : (box17503_15_gram281_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_15_gram282_run0 := by decide +kernel

private theorem box17503_15_gram282_run : box17503_15_gram281_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_15_gram282_run0 :=
  box17503_15_gram282_run0_eq

private def box17503_15_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram282_run0 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram282_left : Option (Grid 11) := box17503_15_gram282_leftRows.map Grid.ofRows
private theorem box17503_15_gram282_left_eq : splitChild? row17503Orientation.signs box17503_15_gram282_run0 0 0 8 10 (-164259653656738) false = box17503_15_gram282_left := by decide +kernel

private def box17503_15_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram282_run0 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram282_right : Option (Grid 11) := box17503_15_gram282_rightRows.map Grid.ofRows
private theorem box17503_15_gram282_right_eq : splitChild? row17503Orientation.signs box17503_15_gram282_run0 0 0 8 10 (-164259653656738) true = box17503_15_gram282_right := by decide +kernel

private def box17503_15_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram282_left.bind (run row17503Orientation.signs 8 0x90a1a0414031a980438191a887a184a1))).map Grid.toRows)
private def box17503_15_gram283_run0 : Option (Grid 11) := box17503_15_gram283_run0Rows.map Grid.ofRows
private theorem box17503_15_gram283_run0_eq : (box17503_15_gram282_left.bind (run row17503Orientation.signs 8 0x90a1a0414031a980438191a887a184a1)) = box17503_15_gram283_run0 := by decide +kernel

private theorem box17503_15_gram283_run : box17503_15_gram282_left.bind (run row17503Orientation.signs 8 0x90a1a0414031a980438191a887a184a1) = box17503_15_gram283_run0 :=
  box17503_15_gram283_run0_eq

private def box17503_15_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram283_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram283_left : Option (Grid 11) := box17503_15_gram283_leftRows.map Grid.ofRows
private theorem box17503_15_gram283_left_eq : splitChild? row17503Orientation.signs box17503_15_gram283_run0 0 0 1 8 (165292165390749) false = box17503_15_gram283_left := by decide +kernel

private def box17503_15_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram283_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram283_right : Option (Grid 11) := box17503_15_gram283_rightRows.map Grid.ofRows
private theorem box17503_15_gram283_right_eq : splitChild? row17503Orientation.signs box17503_15_gram283_run0 0 0 1 8 (165292165390749) true = box17503_15_gram283_right := by decide +kernel

private def box17503_15_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram283_left.bind (run row17503Orientation.signs 8 0x51a25172715275a1a271a25121a051a8729697a192a1a251a041403121a0a980512051a850a871834381a08190818031))).map Grid.toRows)
private def box17503_15_gram284_run0 : Option (Grid 11) := box17503_15_gram284_run0Rows.map Grid.ofRows
private theorem box17503_15_gram284_run0_eq : (box17503_15_gram283_left.bind (run row17503Orientation.signs 8 0x51a25172715275a1a271a25121a051a8729697a192a1a251a041403121a0a980512051a850a871834381a08190818031)) = box17503_15_gram284_run0 := by decide +kernel

private def box17503_15_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram284_run0.bind (run row17503Orientation.signs 8 0x51a25172715275a1a271a25121a051a8729697a192a1a251a041403121a0a980))).map Grid.toRows)
private def box17503_15_gram284_run8 : Option (Grid 11) := box17503_15_gram284_run8Rows.map Grid.ofRows
private theorem box17503_15_gram284_run8_eq : (box17503_15_gram284_run0.bind (run row17503Orientation.signs 8 0x51a25172715275a1a271a25121a051a8729697a192a1a251a041403121a0a980)) = box17503_15_gram284_run8 := by decide +kernel

private def box17503_15_gram284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram284_run8.bind (run row17503Orientation.signs 8 0x51a25172715275a1a271a25121a051a8))).map Grid.toRows)
private def box17503_15_gram284_run16 : Option (Grid 11) := box17503_15_gram284_run16Rows.map Grid.ofRows
private theorem box17503_15_gram284_run16_eq : (box17503_15_gram284_run8.bind (run row17503Orientation.signs 8 0x51a25172715275a1a271a25121a051a8)) = box17503_15_gram284_run16 := by decide +kernel

private theorem box17503_15_gram284_run : box17503_15_gram283_left.bind (run row17503Orientation.signs 24 0x51a25172715275a1a271a25121a051a8729697a192a1a251a041403121a0a980512051a850a871834381a08190818031) = box17503_15_gram284_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x51a25172715275a1a271a25121a051a8729697a192a1a251a041403121a0a980512051a850a871834381a08190818031 box17503_15_gram284_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x51a25172715275a1a271a25121a051a8729697a192a1a251a041403121a0a980 box17503_15_gram284_run8_eq (box17503_15_gram284_run16_eq))

def box17503_15_gram284 : Tree 11 := .close 24 0x51a25172715275a1a271a25121a051a8729697a192a1a251a041403121a0a980512051a850a871834381a08190818031
private theorem box17503_15_gram284_checked : box17503_15_gram284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram283_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram284_run (by decide +kernel)

private def box17503_15_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram283_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a980512091a851a850a8718387a1a08190818031))).map Grid.toRows)
private def box17503_15_gram285_run0 : Option (Grid 11) := box17503_15_gram285_run0Rows.map Grid.ofRows
private theorem box17503_15_gram285_run0_eq : (box17503_15_gram283_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a980512091a851a850a8718387a1a08190818031)) = box17503_15_gram285_run0 := by decide +kernel

private def box17503_15_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram285_run0.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a9805120))).map Grid.toRows)
private def box17503_15_gram285_run8 : Option (Grid 11) := box17503_15_gram285_run8Rows.map Grid.ofRows
private theorem box17503_15_gram285_run8_eq : (box17503_15_gram285_run0.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a25121a0a9805120)) = box17503_15_gram285_run8 := by decide +kernel

private theorem box17503_15_gram285_run : box17503_15_gram283_right.bind (run row17503Orientation.signs 16 0x21a7729697a192a1a25121a0a980512091a851a850a8718387a1a08190818031) = box17503_15_gram285_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a7729697a192a1a25121a0a980512091a851a850a8718387a1a08190818031 box17503_15_gram285_run0_eq (box17503_15_gram285_run8_eq)

def box17503_15_gram285 : Tree 11 := .close 16 0x21a7729697a192a1a25121a0a980512091a851a850a8718387a1a08190818031
private theorem box17503_15_gram285_checked : box17503_15_gram285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram283_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram285_run (by decide +kernel)

def box17503_15_gram283 : Tree 11 := .split 8 0x90a1a0414031a980438191a887a184a1 1 8 (165292165390749) box17503_15_gram284 box17503_15_gram285
private theorem box17503_15_gram283_checked : box17503_15_gram283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram282_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram283_run box17503_15_gram283_left_eq box17503_15_gram283_right_eq box17503_15_gram284_checked box17503_15_gram285_checked

private def box17503_15_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram282_right.bind (run row17503Orientation.signs 6 0xa28590a1a98082a590a1a980))).map Grid.toRows)
private def box17503_15_gram286_run0 : Option (Grid 11) := box17503_15_gram286_run0Rows.map Grid.ofRows
private theorem box17503_15_gram286_run0_eq : (box17503_15_gram282_right.bind (run row17503Orientation.signs 6 0xa28590a1a98082a590a1a980)) = box17503_15_gram286_run0 := by decide +kernel

private theorem box17503_15_gram286_run : box17503_15_gram282_right.bind (run row17503Orientation.signs 6 0xa28590a1a98082a590a1a980) = box17503_15_gram286_run0 :=
  box17503_15_gram286_run0_eq

private def box17503_15_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram286_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram286_left : Option (Grid 11) := box17503_15_gram286_leftRows.map Grid.ofRows
private theorem box17503_15_gram286_left_eq : splitChild? row17503Orientation.signs box17503_15_gram286_run0 0 0 1 8 (165292165390749) false = box17503_15_gram286_left := by decide +kernel

private def box17503_15_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram286_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram286_right : Option (Grid 11) := box17503_15_gram286_rightRows.map Grid.ofRows
private theorem box17503_15_gram286_right_eq : splitChild? row17503Orientation.signs box17503_15_gram286_run0 0 0 1 8 (165292165390749) true = box17503_15_gram286_right := by decide +kernel

private def box17503_15_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram286_left.bind (run row17503Orientation.signs 8 0x927692a172a1a25121a051a8a28597a182a0a980512050a8a0818031))).map Grid.toRows)
private def box17503_15_gram287_run0 : Option (Grid 11) := box17503_15_gram287_run0Rows.map Grid.ofRows
private theorem box17503_15_gram287_run0_eq : (box17503_15_gram286_left.bind (run row17503Orientation.signs 8 0x927692a172a1a25121a051a8a28597a182a0a980512050a8a0818031)) = box17503_15_gram287_run0 := by decide +kernel

private def box17503_15_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram287_run0.bind (run row17503Orientation.signs 6 0x927692a172a1a25121a051a8))).map Grid.toRows)
private def box17503_15_gram287_run8 : Option (Grid 11) := box17503_15_gram287_run8Rows.map Grid.ofRows
private theorem box17503_15_gram287_run8_eq : (box17503_15_gram287_run0.bind (run row17503Orientation.signs 6 0x927692a172a1a25121a051a8)) = box17503_15_gram287_run8 := by decide +kernel

private theorem box17503_15_gram287_run : box17503_15_gram286_left.bind (run row17503Orientation.signs 14 0x927692a172a1a25121a051a8a28597a182a0a980512050a8a0818031) = box17503_15_gram287_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927692a172a1a25121a051a8a28597a182a0a980512050a8a0818031 box17503_15_gram287_run0_eq (box17503_15_gram287_run8_eq)

def box17503_15_gram287 : Tree 11 := .close 14 0x927692a172a1a25121a051a8a28597a182a0a980512050a8a0818031
private theorem box17503_15_gram287_checked : box17503_15_gram287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram286_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram287_run (by decide +kernel)

private def box17503_15_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram286_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a597a192a172a1a271a2517251a341823121a0a980321051a8729697a175a192a1a251a041403121a0a980512051a850a8918484a1a3814381a081908184318031))).map Grid.toRows)
private def box17503_15_gram288_run0 : Option (Grid 11) := box17503_15_gram288_run0Rows.map Grid.ofRows
private theorem box17503_15_gram288_run0_eq : (box17503_15_gram286_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a597a192a172a1a271a2517251a341823121a0a980321051a8729697a175a192a1a251a041403121a0a980512051a850a8918484a1a3814381a081908184318031)) = box17503_15_gram288_run0 := by decide +kernel

private def box17503_15_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram288_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a597a192a172a1a271a2517251a341823121a0a980321051a8729697a175a192a1a251a041403121a0a980512051a850a8))).map Grid.toRows)
private def box17503_15_gram288_run8 : Option (Grid 11) := box17503_15_gram288_run8Rows.map Grid.ofRows
private theorem box17503_15_gram288_run8_eq : (box17503_15_gram288_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a597a192a172a1a271a2517251a341823121a0a980321051a8729697a175a192a1a251a041403121a0a980512051a850a8)) = box17503_15_gram288_run8 := by decide +kernel

private def box17503_15_gram288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram288_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a597a192a172a1a271a2517251a341823121a0a980321051a8729697a175a192a1))).map Grid.toRows)
private def box17503_15_gram288_run16 : Option (Grid 11) := box17503_15_gram288_run16Rows.map Grid.ofRows
private theorem box17503_15_gram288_run16_eq : (box17503_15_gram288_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a597a192a172a1a271a2517251a341823121a0a980321051a8729697a175a192a1)) = box17503_15_gram288_run16 := by decide +kernel

private def box17503_15_gram288_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram288_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a597a192a172a1a271a2517251a3418231))).map Grid.toRows)
private def box17503_15_gram288_run24 : Option (Grid 11) := box17503_15_gram288_run24Rows.map Grid.ofRows
private theorem box17503_15_gram288_run24_eq : (box17503_15_gram288_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a597a192a172a1a271a2517251a3418231)) = box17503_15_gram288_run24 := by decide +kernel

private def box17503_15_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram288_run24.bind (run row17503Orientation.signs 7 0x321021a932a821a77296927682a5))).map Grid.toRows)
private def box17503_15_gram288_run32 : Option (Grid 11) := box17503_15_gram288_run32Rows.map Grid.ofRows
private theorem box17503_15_gram288_run32_eq : (box17503_15_gram288_run24.bind (run row17503Orientation.signs 7 0x321021a932a821a77296927682a5)) = box17503_15_gram288_run32 := by decide +kernel

private theorem box17503_15_gram288_run : box17503_15_gram286_right.bind (run row17503Orientation.signs 39 0x321021a932a821a77296927682a597a192a172a1a271a2517251a341823121a0a980321051a8729697a175a192a1a251a041403121a0a980512051a850a8918484a1a3814381a081908184318031) = box17503_15_gram288_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x321021a932a821a77296927682a597a192a172a1a271a2517251a341823121a0a980321051a8729697a175a192a1a251a041403121a0a980512051a850a8918484a1a3814381a081908184318031 box17503_15_gram288_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x321021a932a821a77296927682a597a192a172a1a271a2517251a341823121a0a980321051a8729697a175a192a1a251a041403121a0a980512051a850a8 box17503_15_gram288_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x321021a932a821a77296927682a597a192a172a1a271a2517251a341823121a0a980321051a8729697a175a192a1 box17503_15_gram288_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a932a821a77296927682a597a192a172a1a271a2517251a3418231 box17503_15_gram288_run24_eq (box17503_15_gram288_run32_eq))))

def box17503_15_gram288 : Tree 11 := .close 39 0x321021a932a821a77296927682a597a192a172a1a271a2517251a341823121a0a980321051a8729697a175a192a1a251a041403121a0a980512051a850a8918484a1a3814381a081908184318031
private theorem box17503_15_gram288_checked : box17503_15_gram288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram286_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram288_run (by decide +kernel)

def box17503_15_gram286 : Tree 11 := .split 6 0xa28590a1a98082a590a1a980 1 8 (165292165390749) box17503_15_gram287 box17503_15_gram288
private theorem box17503_15_gram286_checked : box17503_15_gram286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram282_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram286_run box17503_15_gram286_left_eq box17503_15_gram286_right_eq box17503_15_gram287_checked box17503_15_gram288_checked

def box17503_15_gram282 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-164259653656738) box17503_15_gram283 box17503_15_gram286
private theorem box17503_15_gram282_checked : box17503_15_gram282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram281_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram282_run box17503_15_gram282_left_eq box17503_15_gram282_right_eq box17503_15_gram283_checked box17503_15_gram286_checked

private def box17503_15_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram281_right.bind (run row17503Orientation.signs 7 0x90a1a04140314381a94187a184a1))).map Grid.toRows)
private def box17503_15_gram289_run0 : Option (Grid 11) := box17503_15_gram289_run0Rows.map Grid.ofRows
private theorem box17503_15_gram289_run0_eq : (box17503_15_gram281_right.bind (run row17503Orientation.signs 7 0x90a1a04140314381a94187a184a1)) = box17503_15_gram289_run0 := by decide +kernel

private theorem box17503_15_gram289_run : box17503_15_gram281_right.bind (run row17503Orientation.signs 7 0x90a1a04140314381a94187a184a1) = box17503_15_gram289_run0 :=
  box17503_15_gram289_run0_eq

private def box17503_15_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram289_run0 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram289_left : Option (Grid 11) := box17503_15_gram289_leftRows.map Grid.ofRows
private theorem box17503_15_gram289_left_eq : splitChild? row17503Orientation.signs box17503_15_gram289_run0 0 0 8 10 (-164259653656738) false = box17503_15_gram289_left := by decide +kernel

private def box17503_15_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram289_run0 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram289_right : Option (Grid 11) := box17503_15_gram289_rightRows.map Grid.ofRows
private theorem box17503_15_gram289_right_eq : splitChild? row17503Orientation.signs box17503_15_gram289_run0 0 0 8 10 (-164259653656738) true = box17503_15_gram289_right := by decide +kernel

private def box17503_15_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram289_left.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a285824392a1a2714280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a271a041403164a97296a38597a174a192a14381a94121a053a891a87483718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram290_run0 : Option (Grid 11) := box17503_15_gram290_run0Rows.map Grid.ofRows
private theorem box17503_15_gram290_run0_eq : (box17503_15_gram289_left.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a285824392a1a2714280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a271a041403164a97296a38597a174a192a14381a94121a053a891a87483718387a184a140a1a381a081)) = box17503_15_gram290_run0 := by decide +kernel

private def box17503_15_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram290_run0.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a285824392a1a2714280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a271a041403164a97296a38597a174a192a14381a94121a053a8))).map Grid.toRows)
private def box17503_15_gram290_run8 : Option (Grid 11) := box17503_15_gram290_run8Rows.map Grid.ofRows
private theorem box17503_15_gram290_run8_eq : (box17503_15_gram290_run0.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a285824392a1a2714280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a271a041403164a97296a38597a174a192a14381a94121a053a8)) = box17503_15_gram290_run8 := by decide +kernel

private def box17503_15_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram290_run8.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a285824392a1a2714280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a271a041403164a97296))).map Grid.toRows)
private def box17503_15_gram290_run16 : Option (Grid 11) := box17503_15_gram290_run16Rows.map Grid.ofRows
private theorem box17503_15_gram290_run16_eq : (box17503_15_gram290_run8.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a285824392a1a2714280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a271a041403164a97296)) = box17503_15_gram290_run16 := by decide +kernel

private def box17503_15_gram290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram290_run16.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a285824392a1a2714280218032107296427682a592a172a1a27142a021a07296a28592a172a1))).map Grid.toRows)
private def box17503_15_gram290_run24 : Option (Grid 11) := box17503_15_gram290_run24Rows.map Grid.ofRows
private theorem box17503_15_gram290_run24_eq : (box17503_15_gram290_run16.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a285824392a1a2714280218032107296427682a592a172a1a27142a021a07296a28592a172a1)) = box17503_15_gram290_run24 := by decide +kernel

private def box17503_15_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram290_run24.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a285824392a1a2714280218032107296427682a592a1))).map Grid.toRows)
private def box17503_15_gram290_run32 : Option (Grid 11) := box17503_15_gram290_run32Rows.map Grid.ofRows
private theorem box17503_15_gram290_run32_eq : (box17503_15_gram290_run24.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a285824392a1a2714280218032107296427682a592a1)) = box17503_15_gram290_run32 := by decide +kernel

private def box17503_15_gram290_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram290_run32.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a285824392a1))).map Grid.toRows)
private def box17503_15_gram290_run40 : Option (Grid 11) := box17503_15_gram290_run40Rows.map Grid.ofRows
private theorem box17503_15_gram290_run40_eq : (box17503_15_gram290_run32.bind (run row17503Orientation.signs 8 0x83212130321032a821a7729682a5a285824392a1)) = box17503_15_gram290_run40 := by decide +kernel

private def box17503_15_gram290_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram290_run40.bind (run row17503Orientation.signs 2 0x83212130))).map Grid.toRows)
private def box17503_15_gram290_run48 : Option (Grid 11) := box17503_15_gram290_run48Rows.map Grid.ofRows
private theorem box17503_15_gram290_run48_eq : (box17503_15_gram290_run40.bind (run row17503Orientation.signs 2 0x83212130)) = box17503_15_gram290_run48 := by decide +kernel

private theorem box17503_15_gram290_run : box17503_15_gram289_left.bind (run row17503Orientation.signs 50 0x83212130321032a821a7729682a5a285824392a1a2714280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a271a041403164a97296a38597a174a192a14381a94121a053a891a87483718387a184a140a1a381a081) = box17503_15_gram290_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x83212130321032a821a7729682a5a285824392a1a2714280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a271a041403164a97296a38597a174a192a14381a94121a053a891a87483718387a184a140a1a381a081 box17503_15_gram290_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x83212130321032a821a7729682a5a285824392a1a2714280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a271a041403164a97296a38597a174a192a14381a94121a053a8 box17503_15_gram290_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x83212130321032a821a7729682a5a285824392a1a2714280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a271a041403164a97296 box17503_15_gram290_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x83212130321032a821a7729682a5a285824392a1a2714280218032107296427682a592a172a1a27142a021a07296a28592a172a1 box17503_15_gram290_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x83212130321032a821a7729682a5a285824392a1a2714280218032107296427682a592a1 box17503_15_gram290_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x83212130321032a821a7729682a5a285824392a1 box17503_15_gram290_run40_eq (box17503_15_gram290_run48_eq))))))

def box17503_15_gram290 : Tree 11 := .close 50 0x83212130321032a821a7729682a5a285824392a1a2714280218032107296427682a592a172a1a27142a021a07296a28592a172a1a27121a082a5a271a041403164a97296a38597a174a192a14381a94121a053a891a87483718387a184a140a1a381a081
private theorem box17503_15_gram290_checked : box17503_15_gram290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram289_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram290_run (by decide +kernel)

private theorem box17503_15_gram291_run : box17503_15_gram289_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram289_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram289_right

private def box17503_15_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram289_right 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram291_left : Option (Grid 11) := box17503_15_gram291_leftRows.map Grid.ofRows
private theorem box17503_15_gram291_left_eq : splitChild? row17503Orientation.signs box17503_15_gram289_right 0 0 1 8 (165292165390749) false = box17503_15_gram291_left := by decide +kernel

private def box17503_15_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram289_right 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram291_right : Option (Grid 11) := box17503_15_gram291_rightRows.map Grid.ofRows
private theorem box17503_15_gram291_right_eq : splitChild? row17503Orientation.signs box17503_15_gram289_right 0 0 1 8 (165292165390749) true = box17503_15_gram291_right := by decide +kernel

private def box17503_15_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram291_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a07296927675a192a172a1a25151a897a121a0a980512050a87183a08190818031))).map Grid.toRows)
private def box17503_15_gram292_run0 : Option (Grid 11) := box17503_15_gram292_run0Rows.map Grid.ofRows
private theorem box17503_15_gram292_run0_eq : (box17503_15_gram291_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a07296927675a192a172a1a25151a897a121a0a980512050a87183a08190818031)) = box17503_15_gram292_run0 := by decide +kernel

private def box17503_15_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram292_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a07296927675a192a172a1a25151a897a1))).map Grid.toRows)
private def box17503_15_gram292_run8 : Option (Grid 11) := box17503_15_gram292_run8Rows.map Grid.ofRows
private theorem box17503_15_gram292_run8_eq : (box17503_15_gram292_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a07296927675a192a172a1a25151a897a1)) = box17503_15_gram292_run8 := by decide +kernel

private def box17503_15_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram292_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a0))).map Grid.toRows)
private def box17503_15_gram292_run16 : Option (Grid 11) := box17503_15_gram292_run16Rows.map Grid.ofRows
private theorem box17503_15_gram292_run16_eq : (box17503_15_gram292_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a0)) = box17503_15_gram292_run16 := by decide +kernel

private def box17503_15_gram292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram292_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_15_gram292_run24 : Option (Grid 11) := box17503_15_gram292_run24Rows.map Grid.ofRows
private theorem box17503_15_gram292_run24_eq : (box17503_15_gram292_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_15_gram292_run24 := by decide +kernel

private theorem box17503_15_gram292_run : box17503_15_gram291_left.bind (run row17503Orientation.signs 25 0x21a7219772969276976292a1a251725121a07296927675a192a172a1a25151a897a121a0a980512050a87183a08190818031) = box17503_15_gram292_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a7219772969276976292a1a251725121a07296927675a192a172a1a25151a897a121a0a980512050a87183a08190818031 box17503_15_gram292_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a7219772969276976292a1a251725121a07296927675a192a172a1a25151a897a1 box17503_15_gram292_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a7219772969276976292a1a251725121a0 box17503_15_gram292_run16_eq (box17503_15_gram292_run24_eq)))

def box17503_15_gram292 : Tree 11 := .close 25 0x21a7219772969276976292a1a251725121a07296927675a192a172a1a25151a897a121a0a980512050a87183a08190818031
private theorem box17503_15_gram292_checked : box17503_15_gram292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram291_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram292_run (by decide +kernel)

private def box17503_15_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram291_right.bind (run row17503Orientation.signs 8 0x312032a882a5a285824342a1a271a25142a021a05120321050a8729697a192a1a941a341a041403121a091a851a8718387a184a1a3814381a08184318031))).map Grid.toRows)
private def box17503_15_gram293_run0 : Option (Grid 11) := box17503_15_gram293_run0Rows.map Grid.ofRows
private theorem box17503_15_gram293_run0_eq : (box17503_15_gram291_right.bind (run row17503Orientation.signs 8 0x312032a882a5a285824342a1a271a25142a021a05120321050a8729697a192a1a941a341a041403121a091a851a8718387a184a1a3814381a08184318031)) = box17503_15_gram293_run0 := by decide +kernel

private def box17503_15_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram293_run0.bind (run row17503Orientation.signs 8 0x312032a882a5a285824342a1a271a25142a021a05120321050a8729697a192a1a941a341a041403121a091a851a8))).map Grid.toRows)
private def box17503_15_gram293_run8 : Option (Grid 11) := box17503_15_gram293_run8Rows.map Grid.ofRows
private theorem box17503_15_gram293_run8_eq : (box17503_15_gram293_run0.bind (run row17503Orientation.signs 8 0x312032a882a5a285824342a1a271a25142a021a05120321050a8729697a192a1a941a341a041403121a091a851a8)) = box17503_15_gram293_run8 := by decide +kernel

private def box17503_15_gram293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram293_run8.bind (run row17503Orientation.signs 8 0x312032a882a5a285824342a1a271a25142a021a05120321050a8729697a1))).map Grid.toRows)
private def box17503_15_gram293_run16 : Option (Grid 11) := box17503_15_gram293_run16Rows.map Grid.ofRows
private theorem box17503_15_gram293_run16_eq : (box17503_15_gram293_run8.bind (run row17503Orientation.signs 8 0x312032a882a5a285824342a1a271a25142a021a05120321050a8729697a1)) = box17503_15_gram293_run16 := by decide +kernel

private def box17503_15_gram293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram293_run16.bind (run row17503Orientation.signs 7 0x312032a882a5a285824342a1a271))).map Grid.toRows)
private def box17503_15_gram293_run24 : Option (Grid 11) := box17503_15_gram293_run24Rows.map Grid.ofRows
private theorem box17503_15_gram293_run24_eq : (box17503_15_gram293_run16.bind (run row17503Orientation.signs 7 0x312032a882a5a285824342a1a271)) = box17503_15_gram293_run24 := by decide +kernel

private theorem box17503_15_gram293_run : box17503_15_gram291_right.bind (run row17503Orientation.signs 31 0x312032a882a5a285824342a1a271a25142a021a05120321050a8729697a192a1a941a341a041403121a091a851a8718387a184a1a3814381a08184318031) = box17503_15_gram293_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x312032a882a5a285824342a1a271a25142a021a05120321050a8729697a192a1a941a341a041403121a091a851a8718387a184a1a3814381a08184318031 box17503_15_gram293_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x312032a882a5a285824342a1a271a25142a021a05120321050a8729697a192a1a941a341a041403121a091a851a8 box17503_15_gram293_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a882a5a285824342a1a271a25142a021a05120321050a8729697a1 box17503_15_gram293_run16_eq (box17503_15_gram293_run24_eq)))

def box17503_15_gram293 : Tree 11 := .close 31 0x312032a882a5a285824342a1a271a25142a021a05120321050a8729697a192a1a941a341a041403121a091a851a8718387a184a1a3814381a08184318031
private theorem box17503_15_gram293_checked : box17503_15_gram293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram291_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram293_run (by decide +kernel)

def box17503_15_gram291 : Tree 11 := .split 0 0x0 1 8 (165292165390749) box17503_15_gram292 box17503_15_gram293
private theorem box17503_15_gram291_checked : box17503_15_gram291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram289_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram291_run box17503_15_gram291_left_eq box17503_15_gram291_right_eq box17503_15_gram292_checked box17503_15_gram293_checked

def box17503_15_gram289 : Tree 11 := .split 7 0x90a1a04140314381a94187a184a1 8 10 (-164259653656738) box17503_15_gram290 box17503_15_gram291
private theorem box17503_15_gram289_checked : box17503_15_gram289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram281_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram289_run box17503_15_gram289_left_eq box17503_15_gram289_right_eq box17503_15_gram290_checked box17503_15_gram291_checked

def box17503_15_gram281 : Tree 11 := .split 4 0x90839381a0818031 1 10 (66030530111298) box17503_15_gram282 box17503_15_gram289
private theorem box17503_15_gram281_checked : box17503_15_gram281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram280_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram281_run box17503_15_gram281_left_eq box17503_15_gram281_right_eq box17503_15_gram282_checked box17503_15_gram289_checked

private def box17503_15_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram280_right.bind (run row17503Orientation.signs 8 0xa0414031438191a884a1a08184318031))).map Grid.toRows)
private def box17503_15_gram294_run0 : Option (Grid 11) := box17503_15_gram294_run0Rows.map Grid.ofRows
private theorem box17503_15_gram294_run0_eq : (box17503_15_gram280_right.bind (run row17503Orientation.signs 8 0xa0414031438191a884a1a08184318031)) = box17503_15_gram294_run0 := by decide +kernel

private theorem box17503_15_gram294_run : box17503_15_gram280_right.bind (run row17503Orientation.signs 8 0xa0414031438191a884a1a08184318031) = box17503_15_gram294_run0 :=
  box17503_15_gram294_run0_eq

private def box17503_15_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram294_run0 0 0 1 10 (66030530111298) false).map Grid.toRows)
private def box17503_15_gram294_left : Option (Grid 11) := box17503_15_gram294_leftRows.map Grid.ofRows
private theorem box17503_15_gram294_left_eq : splitChild? row17503Orientation.signs box17503_15_gram294_run0 0 0 1 10 (66030530111298) false = box17503_15_gram294_left := by decide +kernel

private def box17503_15_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram294_run0 0 0 1 10 (66030530111298) true).map Grid.toRows)
private def box17503_15_gram294_right : Option (Grid 11) := box17503_15_gram294_rightRows.map Grid.ofRows
private theorem box17503_15_gram294_right_eq : splitChild? row17503Orientation.signs box17503_15_gram294_run0 0 0 1 10 (66030530111298) true = box17503_15_gram294_right := by decide +kernel

private def box17503_15_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram294_left.bind (run row17503Orientation.signs 8 0x813232818231213032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0))).map Grid.toRows)
private def box17503_15_gram295_run0 : Option (Grid 11) := box17503_15_gram295_run0Rows.map Grid.ofRows
private theorem box17503_15_gram295_run0_eq : (box17503_15_gram294_left.bind (run row17503Orientation.signs 8 0x813232818231213032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0)) = box17503_15_gram295_run0 := by decide +kernel

private def box17503_15_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram295_run0.bind (run row17503Orientation.signs 8 0x813232818231213032a882a5a285a271823121a0))).map Grid.toRows)
private def box17503_15_gram295_run8 : Option (Grid 11) := box17503_15_gram295_run8Rows.map Grid.ofRows
private theorem box17503_15_gram295_run8_eq : (box17503_15_gram295_run0.bind (run row17503Orientation.signs 8 0x813232818231213032a882a5a285a271823121a0)) = box17503_15_gram295_run8 := by decide +kernel

private def box17503_15_gram295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram295_run8.bind (run row17503Orientation.signs 2 0x81323281))).map Grid.toRows)
private def box17503_15_gram295_run16 : Option (Grid 11) := box17503_15_gram295_run16Rows.map Grid.ofRows
private theorem box17503_15_gram295_run16_eq : (box17503_15_gram295_run8.bind (run row17503Orientation.signs 2 0x81323281)) = box17503_15_gram295_run16 := by decide +kernel

private theorem box17503_15_gram295_run : box17503_15_gram294_left.bind (run row17503Orientation.signs 18 0x813232818231213032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0) = box17503_15_gram295_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x813232818231213032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0 box17503_15_gram295_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x813232818231213032a882a5a285a271823121a0 box17503_15_gram295_run8_eq (box17503_15_gram295_run16_eq))

def box17503_15_gram295 : Tree 11 := .close 18 0x813232818231213032a882a5a285a271823121a0a3103210729697a192a1a941a04121a0
private theorem box17503_15_gram295_checked : box17503_15_gram295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram294_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram295_run (by decide +kernel)

private def box17503_15_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram294_right.bind (run row17503Orientation.signs 8 0xa285824342a1a271428043103210729682a597a192a1a94142a021a0a21091a8a08484a140a1a081))).map Grid.toRows)
private def box17503_15_gram296_run0 : Option (Grid 11) := box17503_15_gram296_run0Rows.map Grid.ofRows
private theorem box17503_15_gram296_run0_eq : (box17503_15_gram294_right.bind (run row17503Orientation.signs 8 0xa285824342a1a271428043103210729682a597a192a1a94142a021a0a21091a8a08484a140a1a081)) = box17503_15_gram296_run0 := by decide +kernel

private def box17503_15_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram296_run0.bind (run row17503Orientation.signs 8 0xa285824342a1a271428043103210729682a597a192a1a941))).map Grid.toRows)
private def box17503_15_gram296_run8 : Option (Grid 11) := box17503_15_gram296_run8Rows.map Grid.ofRows
private theorem box17503_15_gram296_run8_eq : (box17503_15_gram296_run0.bind (run row17503Orientation.signs 8 0xa285824342a1a271428043103210729682a597a192a1a941)) = box17503_15_gram296_run8 := by decide +kernel

private def box17503_15_gram296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram296_run8.bind (run row17503Orientation.signs 4 0xa285824342a1a271))).map Grid.toRows)
private def box17503_15_gram296_run16 : Option (Grid 11) := box17503_15_gram296_run16Rows.map Grid.ofRows
private theorem box17503_15_gram296_run16_eq : (box17503_15_gram296_run8.bind (run row17503Orientation.signs 4 0xa285824342a1a271)) = box17503_15_gram296_run16 := by decide +kernel

private theorem box17503_15_gram296_run : box17503_15_gram294_right.bind (run row17503Orientation.signs 20 0xa285824342a1a271428043103210729682a597a192a1a94142a021a0a21091a8a08484a140a1a081) = box17503_15_gram296_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa285824342a1a271428043103210729682a597a192a1a94142a021a0a21091a8a08484a140a1a081 box17503_15_gram296_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa285824342a1a271428043103210729682a597a192a1a941 box17503_15_gram296_run8_eq (box17503_15_gram296_run16_eq))

def box17503_15_gram296 : Tree 11 := .close 20 0xa285824342a1a271428043103210729682a597a192a1a94142a021a0a21091a8a08484a140a1a081
private theorem box17503_15_gram296_checked : box17503_15_gram296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram294_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram296_run (by decide +kernel)

def box17503_15_gram294 : Tree 11 := .split 8 0xa0414031438191a884a1a08184318031 1 10 (66030530111298) box17503_15_gram295 box17503_15_gram296
private theorem box17503_15_gram294_checked : box17503_15_gram294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram280_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram294_run box17503_15_gram294_left_eq box17503_15_gram294_right_eq box17503_15_gram295_checked box17503_15_gram296_checked

def box17503_15_gram280 : Tree 11 := .split 4 0xa28591a882a5a285 1 8 (177226635255925) box17503_15_gram281 box17503_15_gram294
private theorem box17503_15_gram280_checked : box17503_15_gram280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram276_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram280_run box17503_15_gram280_left_eq box17503_15_gram280_right_eq box17503_15_gram281_checked box17503_15_gram294_checked

def box17503_15_gram276 : Tree 11 := .split 0 0x0 8 10 (-176538294099918) box17503_15_gram277 box17503_15_gram280
private theorem box17503_15_gram276_checked : box17503_15_gram276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram275_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram276_run box17503_15_gram276_left_eq box17503_15_gram276_right_eq box17503_15_gram277_checked box17503_15_gram280_checked

private def box17503_15_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram275_right.bind (run row17503Orientation.signs 2 0x91a887a1))).map Grid.toRows)
private def box17503_15_gram297_run0 : Option (Grid 11) := box17503_15_gram297_run0Rows.map Grid.ofRows
private theorem box17503_15_gram297_run0_eq : (box17503_15_gram275_right.bind (run row17503Orientation.signs 2 0x91a887a1)) = box17503_15_gram297_run0 := by decide +kernel

private theorem box17503_15_gram297_run : box17503_15_gram275_right.bind (run row17503Orientation.signs 2 0x91a887a1) = box17503_15_gram297_run0 :=
  box17503_15_gram297_run0_eq

private def box17503_15_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram297_run0 0 0 8 10 (-176538294099918) false).map Grid.toRows)
private def box17503_15_gram297_left : Option (Grid 11) := box17503_15_gram297_leftRows.map Grid.ofRows
private theorem box17503_15_gram297_left_eq : splitChild? row17503Orientation.signs box17503_15_gram297_run0 0 0 8 10 (-176538294099918) false = box17503_15_gram297_left := by decide +kernel

private def box17503_15_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram297_run0 0 0 8 10 (-176538294099918) true).map Grid.toRows)
private def box17503_15_gram297_right : Option (Grid 11) := box17503_15_gram297_rightRows.map Grid.ofRows
private theorem box17503_15_gram297_right_eq : splitChild? row17503Orientation.signs box17503_15_gram297_run0 0 0 8 10 (-176538294099918) true = box17503_15_gram297_right := by decide +kernel

private def box17503_15_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram297_left.bind (run row17503Orientation.signs 1 0x41a8))).map Grid.toRows)
private def box17503_15_gram298_run0 : Option (Grid 11) := box17503_15_gram298_run0Rows.map Grid.ofRows
private theorem box17503_15_gram298_run0_eq : (box17503_15_gram297_left.bind (run row17503Orientation.signs 1 0x41a8)) = box17503_15_gram298_run0 := by decide +kernel

private theorem box17503_15_gram298_run : box17503_15_gram297_left.bind (run row17503Orientation.signs 1 0x41a8) = box17503_15_gram298_run0 :=
  box17503_15_gram298_run0_eq

def box17503_15_gram298 : Tree 11 := .close 1 0x41a8
private theorem box17503_15_gram298_checked : box17503_15_gram298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram297_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram298_run (by decide +kernel)

private theorem box17503_15_gram299_run : box17503_15_gram297_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram297_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram297_right

private def box17503_15_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram297_right 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram299_left : Option (Grid 11) := box17503_15_gram299_leftRows.map Grid.ofRows
private theorem box17503_15_gram299_left_eq : splitChild? row17503Orientation.signs box17503_15_gram297_right 0 0 1 8 (177226635255925) false = box17503_15_gram299_left := by decide +kernel

private def box17503_15_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram297_right 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram299_right : Option (Grid 11) := box17503_15_gram299_rightRows.map Grid.ofRows
private theorem box17503_15_gram299_right_eq : splitChild? row17503Orientation.signs box17503_15_gram297_right 0 0 1 8 (177226635255925) true = box17503_15_gram299_right := by decide +kernel

private def box17503_15_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram299_left.bind (run row17503Orientation.signs 4 0x7483438184a18031))).map Grid.toRows)
private def box17503_15_gram300_run0 : Option (Grid 11) := box17503_15_gram300_run0Rows.map Grid.ofRows
private theorem box17503_15_gram300_run0_eq : (box17503_15_gram299_left.bind (run row17503Orientation.signs 4 0x7483438184a18031)) = box17503_15_gram300_run0 := by decide +kernel

private theorem box17503_15_gram300_run : box17503_15_gram299_left.bind (run row17503Orientation.signs 4 0x7483438184a18031) = box17503_15_gram300_run0 :=
  box17503_15_gram300_run0_eq

private def box17503_15_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram300_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram300_left : Option (Grid 11) := box17503_15_gram300_leftRows.map Grid.ofRows
private theorem box17503_15_gram300_left_eq : splitChild? row17503Orientation.signs box17503_15_gram300_run0 0 0 1 10 (90587810997658) false = box17503_15_gram300_left := by decide +kernel

private def box17503_15_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram300_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram300_right : Option (Grid 11) := box17503_15_gram300_rightRows.map Grid.ofRows
private theorem box17503_15_gram300_right_eq : splitChild? row17503Orientation.signs box17503_15_gram300_run0 0 0 1 10 (90587810997658) true = box17503_15_gram300_right := by decide +kernel

private def box17503_15_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram300_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_15_gram301_run0 : Option (Grid 11) := box17503_15_gram301_run0Rows.map Grid.ofRows
private theorem box17503_15_gram301_run0_eq : (box17503_15_gram300_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_15_gram301_run0 := by decide +kernel

private theorem box17503_15_gram301_run : box17503_15_gram300_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_15_gram301_run0 :=
  box17503_15_gram301_run0_eq

private def box17503_15_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram301_run0 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram301_left : Option (Grid 11) := box17503_15_gram301_leftRows.map Grid.ofRows
private theorem box17503_15_gram301_left_eq : splitChild? row17503Orientation.signs box17503_15_gram301_run0 0 0 8 10 (-164259653656738) false = box17503_15_gram301_left := by decide +kernel

private def box17503_15_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram301_run0 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram301_right : Option (Grid 11) := box17503_15_gram301_rightRows.map Grid.ofRows
private theorem box17503_15_gram301_right_eq : splitChild? row17503Orientation.signs box17503_15_gram301_run0 0 0 8 10 (-164259653656738) true = box17503_15_gram301_right := by decide +kernel

private def box17503_15_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram301_left.bind (run row17503Orientation.signs 8 0xa27172612130321061a932a882a5a2858243a671a271428021807296429682a5619492a1a271321064a9a398a697729697a192a193814381a94142a021a091a8718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram302_run0 : Option (Grid 11) := box17503_15_gram302_run0Rows.map Grid.ofRows
private theorem box17503_15_gram302_run0_eq : (box17503_15_gram301_left.bind (run row17503Orientation.signs 8 0xa27172612130321061a932a882a5a2858243a671a271428021807296429682a5619492a1a271321064a9a398a697729697a192a193814381a94142a021a091a8718387a184a140a1a381a081)) = box17503_15_gram302_run0 := by decide +kernel

private def box17503_15_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram302_run0.bind (run row17503Orientation.signs 8 0xa27172612130321061a932a882a5a2858243a671a271428021807296429682a5619492a1a271321064a9a398a697729697a192a193814381a94142a0))).map Grid.toRows)
private def box17503_15_gram302_run8 : Option (Grid 11) := box17503_15_gram302_run8Rows.map Grid.ofRows
private theorem box17503_15_gram302_run8_eq : (box17503_15_gram302_run0.bind (run row17503Orientation.signs 8 0xa27172612130321061a932a882a5a2858243a671a271428021807296429682a5619492a1a271321064a9a398a697729697a192a193814381a94142a0)) = box17503_15_gram302_run8 := by decide +kernel

private def box17503_15_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram302_run8.bind (run row17503Orientation.signs 8 0xa27172612130321061a932a882a5a2858243a671a271428021807296429682a5619492a1a271321064a9a398))).map Grid.toRows)
private def box17503_15_gram302_run16 : Option (Grid 11) := box17503_15_gram302_run16Rows.map Grid.ofRows
private theorem box17503_15_gram302_run16_eq : (box17503_15_gram302_run8.bind (run row17503Orientation.signs 8 0xa27172612130321061a932a882a5a2858243a671a271428021807296429682a5619492a1a271321064a9a398)) = box17503_15_gram302_run16 := by decide +kernel

private def box17503_15_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram302_run16.bind (run row17503Orientation.signs 8 0xa27172612130321061a932a882a5a2858243a671a271428021807296))).map Grid.toRows)
private def box17503_15_gram302_run24 : Option (Grid 11) := box17503_15_gram302_run24Rows.map Grid.ofRows
private theorem box17503_15_gram302_run24_eq : (box17503_15_gram302_run16.bind (run row17503Orientation.signs 8 0xa27172612130321061a932a882a5a2858243a671a271428021807296)) = box17503_15_gram302_run24 := by decide +kernel

private def box17503_15_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram302_run24.bind (run row17503Orientation.signs 6 0xa27172612130321061a932a8))).map Grid.toRows)
private def box17503_15_gram302_run32 : Option (Grid 11) := box17503_15_gram302_run32Rows.map Grid.ofRows
private theorem box17503_15_gram302_run32_eq : (box17503_15_gram302_run24.bind (run row17503Orientation.signs 6 0xa27172612130321061a932a8)) = box17503_15_gram302_run32 := by decide +kernel

private theorem box17503_15_gram302_run : box17503_15_gram301_left.bind (run row17503Orientation.signs 38 0xa27172612130321061a932a882a5a2858243a671a271428021807296429682a5619492a1a271321064a9a398a697729697a192a193814381a94142a021a091a8718387a184a140a1a381a081) = box17503_15_gram302_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa27172612130321061a932a882a5a2858243a671a271428021807296429682a5619492a1a271321064a9a398a697729697a192a193814381a94142a021a091a8718387a184a140a1a381a081 box17503_15_gram302_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa27172612130321061a932a882a5a2858243a671a271428021807296429682a5619492a1a271321064a9a398a697729697a192a193814381a94142a0 box17503_15_gram302_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa27172612130321061a932a882a5a2858243a671a271428021807296429682a5619492a1a271321064a9a398 box17503_15_gram302_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa27172612130321061a932a882a5a2858243a671a271428021807296 box17503_15_gram302_run24_eq (box17503_15_gram302_run32_eq))))

def box17503_15_gram302 : Tree 11 := .close 38 0xa27172612130321061a932a882a5a2858243a671a271428021807296429682a5619492a1a271321064a9a398a697729697a192a193814381a94142a021a091a8718387a184a140a1a381a081
private theorem box17503_15_gram302_checked : box17503_15_gram302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram301_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram302_run (by decide +kernel)

private def box17503_15_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram301_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram303_run0 : Option (Grid 11) := box17503_15_gram303_run0Rows.map Grid.ofRows
private theorem box17503_15_gram303_run0_eq : (box17503_15_gram301_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram303_run0 := by decide +kernel

private theorem box17503_15_gram303_run : box17503_15_gram301_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_15_gram303_run0 :=
  box17503_15_gram303_run0_eq

private def box17503_15_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram303_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram303_left : Option (Grid 11) := box17503_15_gram303_leftRows.map Grid.ofRows
private theorem box17503_15_gram303_left_eq : splitChild? row17503Orientation.signs box17503_15_gram303_run0 0 0 1 8 (165292165390749) false = box17503_15_gram303_left := by decide +kernel

private def box17503_15_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram303_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram303_right : Option (Grid 11) := box17503_15_gram303_rightRows.map Grid.ofRows
private theorem box17503_15_gram303_right_eq : splitChild? row17503Orientation.signs box17503_15_gram303_run0 0 0 1 8 (165292165390749) true = box17503_15_gram303_right := by decide +kernel

private def box17503_15_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram303_left.bind (run row17503Orientation.signs 8 0x3210a041403121a04381a0414031718384a14381a0818031))).map Grid.toRows)
private def box17503_15_gram304_run0 : Option (Grid 11) := box17503_15_gram304_run0Rows.map Grid.ofRows
private theorem box17503_15_gram304_run0_eq : (box17503_15_gram303_left.bind (run row17503Orientation.signs 8 0x3210a041403121a04381a0414031718384a14381a0818031)) = box17503_15_gram304_run0 := by decide +kernel

private def box17503_15_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram304_run0.bind (run row17503Orientation.signs 4 0x3210a041403121a0))).map Grid.toRows)
private def box17503_15_gram304_run8 : Option (Grid 11) := box17503_15_gram304_run8Rows.map Grid.ofRows
private theorem box17503_15_gram304_run8_eq : (box17503_15_gram304_run0.bind (run row17503Orientation.signs 4 0x3210a041403121a0)) = box17503_15_gram304_run8 := by decide +kernel

private theorem box17503_15_gram304_run : box17503_15_gram303_left.bind (run row17503Orientation.signs 12 0x3210a041403121a04381a0414031718384a14381a0818031) = box17503_15_gram304_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x3210a041403121a04381a0414031718384a14381a0818031 box17503_15_gram304_run0_eq (box17503_15_gram304_run8_eq)

private def box17503_15_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram304_run8 0 0 1 10 (84448490776068) false).map Grid.toRows)
private def box17503_15_gram304_left : Option (Grid 11) := box17503_15_gram304_leftRows.map Grid.ofRows
private theorem box17503_15_gram304_left_eq : splitChild? row17503Orientation.signs box17503_15_gram304_run8 0 0 1 10 (84448490776068) false = box17503_15_gram304_left := by decide +kernel

private def box17503_15_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram304_run8 0 0 1 10 (84448490776068) true).map Grid.toRows)
private def box17503_15_gram304_right : Option (Grid 11) := box17503_15_gram304_rightRows.map Grid.ofRows
private theorem box17503_15_gram304_right_eq : splitChild? row17503Orientation.signs box17503_15_gram304_run8 0 0 1 10 (84448490776068) true = box17503_15_gram304_right := by decide +kernel

private def box17503_15_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram304_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1823121a03210a28597a1a941a041823121a0))).map Grid.toRows)
private def box17503_15_gram305_run0 : Option (Grid 11) := box17503_15_gram305_run0Rows.map Grid.ofRows
private theorem box17503_15_gram305_run0_eq : (box17503_15_gram304_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1823121a03210a28597a1a941a041823121a0)) = box17503_15_gram305_run0 := by decide +kernel

private def box17503_15_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram305_run0.bind (run row17503Orientation.signs 5 0x21a77296a28592a18231))).map Grid.toRows)
private def box17503_15_gram305_run8 : Option (Grid 11) := box17503_15_gram305_run8Rows.map Grid.ofRows
private theorem box17503_15_gram305_run8_eq : (box17503_15_gram305_run0.bind (run row17503Orientation.signs 5 0x21a77296a28592a18231)) = box17503_15_gram305_run8 := by decide +kernel

private theorem box17503_15_gram305_run : box17503_15_gram304_left.bind (run row17503Orientation.signs 13 0x21a77296a28592a1823121a03210a28597a1a941a041823121a0) = box17503_15_gram305_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x21a77296a28592a1823121a03210a28597a1a941a041823121a0 box17503_15_gram305_run0_eq (box17503_15_gram305_run8_eq)

def box17503_15_gram305 : Tree 11 := .close 13 0x21a77296a28592a1823121a03210a28597a1a941a041823121a0
private theorem box17503_15_gram305_checked : box17503_15_gram305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram304_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram305_run (by decide +kernel)

private def box17503_15_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram304_right.bind (run row17503Orientation.signs 8 0x813232818231321021a7729682a5a285824397a192a142a14381a271a251a94142a021a0512091a851a850a87296718397a187a184a192a1a081a941))).map Grid.toRows)
private def box17503_15_gram306_run0 : Option (Grid 11) := box17503_15_gram306_run0Rows.map Grid.ofRows
private theorem box17503_15_gram306_run0_eq : (box17503_15_gram304_right.bind (run row17503Orientation.signs 8 0x813232818231321021a7729682a5a285824397a192a142a14381a271a251a94142a021a0512091a851a850a87296718397a187a184a192a1a081a941)) = box17503_15_gram306_run0 := by decide +kernel

private def box17503_15_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram306_run0.bind (run row17503Orientation.signs 8 0x813232818231321021a7729682a5a285824397a192a142a14381a271a251a94142a021a0512091a851a850a8))).map Grid.toRows)
private def box17503_15_gram306_run8 : Option (Grid 11) := box17503_15_gram306_run8Rows.map Grid.ofRows
private theorem box17503_15_gram306_run8_eq : (box17503_15_gram306_run0.bind (run row17503Orientation.signs 8 0x813232818231321021a7729682a5a285824397a192a142a14381a271a251a94142a021a0512091a851a850a8)) = box17503_15_gram306_run8 := by decide +kernel

private def box17503_15_gram306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram306_run8.bind (run row17503Orientation.signs 8 0x813232818231321021a7729682a5a285824397a192a142a14381a271))).map Grid.toRows)
private def box17503_15_gram306_run16 : Option (Grid 11) := box17503_15_gram306_run16Rows.map Grid.ofRows
private theorem box17503_15_gram306_run16_eq : (box17503_15_gram306_run8.bind (run row17503Orientation.signs 8 0x813232818231321021a7729682a5a285824397a192a142a14381a271)) = box17503_15_gram306_run16 := by decide +kernel

private def box17503_15_gram306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram306_run16.bind (run row17503Orientation.signs 6 0x813232818231321021a77296))).map Grid.toRows)
private def box17503_15_gram306_run24 : Option (Grid 11) := box17503_15_gram306_run24Rows.map Grid.ofRows
private theorem box17503_15_gram306_run24_eq : (box17503_15_gram306_run16.bind (run row17503Orientation.signs 6 0x813232818231321021a77296)) = box17503_15_gram306_run24 := by decide +kernel

private theorem box17503_15_gram306_run : box17503_15_gram304_right.bind (run row17503Orientation.signs 30 0x813232818231321021a7729682a5a285824397a192a142a14381a271a251a94142a021a0512091a851a850a87296718397a187a184a192a1a081a941) = box17503_15_gram306_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x813232818231321021a7729682a5a285824397a192a142a14381a271a251a94142a021a0512091a851a850a87296718397a187a184a192a1a081a941 box17503_15_gram306_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x813232818231321021a7729682a5a285824397a192a142a14381a271a251a94142a021a0512091a851a850a8 box17503_15_gram306_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x813232818231321021a7729682a5a285824397a192a142a14381a271 box17503_15_gram306_run16_eq (box17503_15_gram306_run24_eq)))

def box17503_15_gram306 : Tree 11 := .close 30 0x813232818231321021a7729682a5a285824397a192a142a14381a271a251a94142a021a0512091a851a850a87296718397a187a184a192a1a081a941
private theorem box17503_15_gram306_checked : box17503_15_gram306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram304_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram306_run (by decide +kernel)

def box17503_15_gram304 : Tree 11 := .split 12 0x3210a041403121a04381a0414031718384a14381a0818031 1 10 (84448490776068) box17503_15_gram305 box17503_15_gram306
private theorem box17503_15_gram304_checked : box17503_15_gram304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram303_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram304_run box17503_15_gram304_left_eq box17503_15_gram304_right_eq box17503_15_gram305_checked box17503_15_gram306_checked

private def box17503_15_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram303_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27121a042803210729697a192a142a1a941a041403142a021a0a21091a8718387a184a140a14381a08184318031))).map Grid.toRows)
private def box17503_15_gram307_run0 : Option (Grid 11) := box17503_15_gram307_run0Rows.map Grid.ofRows
private theorem box17503_15_gram307_run0_eq : (box17503_15_gram303_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27121a042803210729697a192a142a1a941a041403142a021a0a21091a8718387a184a140a14381a08184318031)) = box17503_15_gram307_run0 := by decide +kernel

private def box17503_15_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram307_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27121a042803210729697a192a142a1a941a041403142a021a0a21091a8))).map Grid.toRows)
private def box17503_15_gram307_run8 : Option (Grid 11) := box17503_15_gram307_run8Rows.map Grid.ofRows
private theorem box17503_15_gram307_run8_eq : (box17503_15_gram307_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27121a042803210729697a192a142a1a941a041403142a021a0a21091a8)) = box17503_15_gram307_run8 := by decide +kernel

private def box17503_15_gram307_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram307_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27121a042803210729697a192a1))).map Grid.toRows)
private def box17503_15_gram307_run16 : Option (Grid 11) := box17503_15_gram307_run16Rows.map Grid.ofRows
private theorem box17503_15_gram307_run16_eq : (box17503_15_gram307_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a27121a042803210729697a192a1)) = box17503_15_gram307_run16 := by decide +kernel

private def box17503_15_gram307_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram307_run16.bind (run row17503Orientation.signs 5 0x21a77296a285824392a1))).map Grid.toRows)
private def box17503_15_gram307_run24 : Option (Grid 11) := box17503_15_gram307_run24Rows.map Grid.ofRows
private theorem box17503_15_gram307_run24_eq : (box17503_15_gram307_run16.bind (run row17503Orientation.signs 5 0x21a77296a285824392a1)) = box17503_15_gram307_run24 := by decide +kernel

private theorem box17503_15_gram307_run : box17503_15_gram303_right.bind (run row17503Orientation.signs 29 0x21a77296a285824392a142a1a27121a042803210729697a192a142a1a941a041403142a021a0a21091a8718387a184a140a14381a08184318031) = box17503_15_gram307_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a77296a285824392a142a1a27121a042803210729697a192a142a1a941a041403142a021a0a21091a8718387a184a140a14381a08184318031 box17503_15_gram307_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a77296a285824392a142a1a27121a042803210729697a192a142a1a941a041403142a021a0a21091a8 box17503_15_gram307_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a77296a285824392a142a1a27121a042803210729697a192a1 box17503_15_gram307_run16_eq (box17503_15_gram307_run24_eq)))

def box17503_15_gram307 : Tree 11 := .close 29 0x21a77296a285824392a142a1a27121a042803210729697a192a142a1a941a041403142a021a0a21091a8718387a184a140a14381a08184318031
private theorem box17503_15_gram307_checked : box17503_15_gram307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram303_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram307_run (by decide +kernel)

def box17503_15_gram303 : Tree 11 := .split 1 0xa285 1 8 (165292165390749) box17503_15_gram304 box17503_15_gram307
private theorem box17503_15_gram303_checked : box17503_15_gram303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram301_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram303_run box17503_15_gram303_left_eq box17503_15_gram303_right_eq box17503_15_gram304_checked box17503_15_gram307_checked

def box17503_15_gram301 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-164259653656738) box17503_15_gram302 box17503_15_gram303
private theorem box17503_15_gram301_checked : box17503_15_gram301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram300_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram301_run box17503_15_gram301_left_eq box17503_15_gram301_right_eq box17503_15_gram302_checked box17503_15_gram303_checked

private def box17503_15_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram300_right.bind (run row17503Orientation.signs 8 0x321021a0619490a1a041403164a961a997a14381a941903191a891a4718387a184a1a081))).map Grid.toRows)
private def box17503_15_gram308_run0 : Option (Grid 11) := box17503_15_gram308_run0Rows.map Grid.ofRows
private theorem box17503_15_gram308_run0_eq : (box17503_15_gram300_right.bind (run row17503Orientation.signs 8 0x321021a0619490a1a041403164a961a997a14381a941903191a891a4718387a184a1a081)) = box17503_15_gram308_run0 := by decide +kernel

private def box17503_15_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram308_run0.bind (run row17503Orientation.signs 8 0x321021a0619490a1a041403164a961a997a14381))).map Grid.toRows)
private def box17503_15_gram308_run8 : Option (Grid 11) := box17503_15_gram308_run8Rows.map Grid.ofRows
private theorem box17503_15_gram308_run8_eq : (box17503_15_gram308_run0.bind (run row17503Orientation.signs 8 0x321021a0619490a1a041403164a961a997a14381)) = box17503_15_gram308_run8 := by decide +kernel

private def box17503_15_gram308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram308_run8.bind (run row17503Orientation.signs 2 0x321021a0))).map Grid.toRows)
private def box17503_15_gram308_run16 : Option (Grid 11) := box17503_15_gram308_run16Rows.map Grid.ofRows
private theorem box17503_15_gram308_run16_eq : (box17503_15_gram308_run8.bind (run row17503Orientation.signs 2 0x321021a0)) = box17503_15_gram308_run16 := by decide +kernel

private theorem box17503_15_gram308_run : box17503_15_gram300_right.bind (run row17503Orientation.signs 18 0x321021a0619490a1a041403164a961a997a14381a941903191a891a4718387a184a1a081) = box17503_15_gram308_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x321021a0619490a1a041403164a961a997a14381a941903191a891a4718387a184a1a081 box17503_15_gram308_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x321021a0619490a1a041403164a961a997a14381 box17503_15_gram308_run8_eq (box17503_15_gram308_run16_eq))

private def box17503_15_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram308_run16 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram308_left : Option (Grid 11) := box17503_15_gram308_leftRows.map Grid.ofRows
private theorem box17503_15_gram308_left_eq : splitChild? row17503Orientation.signs box17503_15_gram308_run16 0 0 8 10 (-164259653656738) false = box17503_15_gram308_left := by decide +kernel

private def box17503_15_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram308_run16 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram308_right : Option (Grid 11) := box17503_15_gram308_rightRows.map Grid.ofRows
private theorem box17503_15_gram308_right_eq : splitChild? row17503Orientation.signs box17503_15_gram308_run16 0 0 8 10 (-164259653656738) true = box17503_15_gram308_right := by decide +kernel

private def box17503_15_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram308_left.bind (run row17503Orientation.signs 8 0x8652864284a142a1a251823165212130321081a932a851a8a3985198429682a5a285a194619495a3824392a142a1a39143919381a941934142a021a0a210421064a995a853a891a884a140a1a981a381a081))).map Grid.toRows)
private def box17503_15_gram309_run0 : Option (Grid 11) := box17503_15_gram309_run0Rows.map Grid.ofRows
private theorem box17503_15_gram309_run0_eq : (box17503_15_gram308_left.bind (run row17503Orientation.signs 8 0x8652864284a142a1a251823165212130321081a932a851a8a3985198429682a5a285a194619495a3824392a142a1a39143919381a941934142a021a0a210421064a995a853a891a884a140a1a981a381a081)) = box17503_15_gram309_run0 := by decide +kernel

private def box17503_15_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram309_run0.bind (run row17503Orientation.signs 8 0x8652864284a142a1a251823165212130321081a932a851a8a3985198429682a5a285a194619495a3824392a142a1a39143919381a941934142a021a0a210421064a9))).map Grid.toRows)
private def box17503_15_gram309_run8 : Option (Grid 11) := box17503_15_gram309_run8Rows.map Grid.ofRows
private theorem box17503_15_gram309_run8_eq : (box17503_15_gram309_run0.bind (run row17503Orientation.signs 8 0x8652864284a142a1a251823165212130321081a932a851a8a3985198429682a5a285a194619495a3824392a142a1a39143919381a941934142a021a0a210421064a9)) = box17503_15_gram309_run8 := by decide +kernel

private def box17503_15_gram309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram309_run8.bind (run row17503Orientation.signs 8 0x8652864284a142a1a251823165212130321081a932a851a8a3985198429682a5a285a194619495a3824392a142a1a3914391))).map Grid.toRows)
private def box17503_15_gram309_run16 : Option (Grid 11) := box17503_15_gram309_run16Rows.map Grid.ofRows
private theorem box17503_15_gram309_run16_eq : (box17503_15_gram309_run8.bind (run row17503Orientation.signs 8 0x8652864284a142a1a251823165212130321081a932a851a8a3985198429682a5a285a194619495a3824392a142a1a3914391)) = box17503_15_gram309_run16 := by decide +kernel

private def box17503_15_gram309_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram309_run16.bind (run row17503Orientation.signs 8 0x8652864284a142a1a251823165212130321081a932a851a8a3985198429682a5a285))).map Grid.toRows)
private def box17503_15_gram309_run24 : Option (Grid 11) := box17503_15_gram309_run24Rows.map Grid.ofRows
private theorem box17503_15_gram309_run24_eq : (box17503_15_gram309_run16.bind (run row17503Orientation.signs 8 0x8652864284a142a1a251823165212130321081a932a851a8a3985198429682a5a285)) = box17503_15_gram309_run24 := by decide +kernel

private def box17503_15_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram309_run24.bind (run row17503Orientation.signs 8 0x8652864284a142a1a2518231652121303210))).map Grid.toRows)
private def box17503_15_gram309_run32 : Option (Grid 11) := box17503_15_gram309_run32Rows.map Grid.ofRows
private theorem box17503_15_gram309_run32_eq : (box17503_15_gram309_run24.bind (run row17503Orientation.signs 8 0x8652864284a142a1a2518231652121303210)) = box17503_15_gram309_run32 := by decide +kernel

private def box17503_15_gram309_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram309_run32.bind (run row17503Orientation.signs 1 0x8652))).map Grid.toRows)
private def box17503_15_gram309_run40 : Option (Grid 11) := box17503_15_gram309_run40Rows.map Grid.ofRows
private theorem box17503_15_gram309_run40_eq : (box17503_15_gram309_run32.bind (run row17503Orientation.signs 1 0x8652)) = box17503_15_gram309_run40 := by decide +kernel

private theorem box17503_15_gram309_run : box17503_15_gram308_left.bind (run row17503Orientation.signs 41 0x8652864284a142a1a251823165212130321081a932a851a8a3985198429682a5a285a194619495a3824392a142a1a39143919381a941934142a021a0a210421064a995a853a891a884a140a1a981a381a081) = box17503_15_gram309_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x8652864284a142a1a251823165212130321081a932a851a8a3985198429682a5a285a194619495a3824392a142a1a39143919381a941934142a021a0a210421064a995a853a891a884a140a1a981a381a081 box17503_15_gram309_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x8652864284a142a1a251823165212130321081a932a851a8a3985198429682a5a285a194619495a3824392a142a1a39143919381a941934142a021a0a210421064a9 box17503_15_gram309_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x8652864284a142a1a251823165212130321081a932a851a8a3985198429682a5a285a194619495a3824392a142a1a3914391 box17503_15_gram309_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x8652864284a142a1a251823165212130321081a932a851a8a3985198429682a5a285 box17503_15_gram309_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x8652864284a142a1a2518231652121303210 box17503_15_gram309_run32_eq (box17503_15_gram309_run40_eq)))))

def box17503_15_gram309 : Tree 11 := .close 41 0x8652864284a142a1a251823165212130321081a932a851a8a3985198429682a5a285a194619495a3824392a142a1a39143919381a941934142a021a0a210421064a995a853a891a884a140a1a981a381a081
private theorem box17503_15_gram309_checked : box17503_15_gram309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram308_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram309_run (by decide +kernel)

private def box17503_15_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram308_right.bind (run row17503Orientation.signs 4 0x53a8a38595a8a381))).map Grid.toRows)
private def box17503_15_gram310_run0 : Option (Grid 11) := box17503_15_gram310_run0Rows.map Grid.ofRows
private theorem box17503_15_gram310_run0_eq : (box17503_15_gram308_right.bind (run row17503Orientation.signs 4 0x53a8a38595a8a381)) = box17503_15_gram310_run0 := by decide +kernel

private theorem box17503_15_gram310_run : box17503_15_gram308_right.bind (run row17503Orientation.signs 4 0x53a8a38595a8a381) = box17503_15_gram310_run0 :=
  box17503_15_gram310_run0_eq

private def box17503_15_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram310_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram310_left : Option (Grid 11) := box17503_15_gram310_leftRows.map Grid.ofRows
private theorem box17503_15_gram310_left_eq : splitChild? row17503Orientation.signs box17503_15_gram310_run0 0 0 1 8 (165292165390749) false = box17503_15_gram310_left := by decide +kernel

private def box17503_15_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram310_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram310_right : Option (Grid 11) := box17503_15_gram310_rightRows.map Grid.ofRows
private theorem box17503_15_gram310_right_eq : splitChild? row17503Orientation.signs box17503_15_gram310_run0 0 0 1 8 (165292165390749) true = box17503_15_gram310_right := by decide +kernel

private def box17503_15_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram310_left.bind (run row17503Orientation.signs 8 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251725142a021a0321061a9427675a170a1a671a251725121a061a9519872969543504397a175a174a154a192a1a671a041403121a053a851a8a3985198a69795a3718340a1a38193814381a08190818031))).map Grid.toRows)
private def box17503_15_gram311_run0 : Option (Grid 11) := box17503_15_gram311_run0Rows.map Grid.ofRows
private theorem box17503_15_gram311_run0_eq : (box17503_15_gram310_left.bind (run row17503Orientation.signs 8 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251725142a021a0321061a9427675a170a1a671a251725121a061a9519872969543504397a175a174a154a192a1a671a041403121a053a851a8a3985198a69795a3718340a1a38193814381a08190818031)) = box17503_15_gram311_run0 := by decide +kernel

private def box17503_15_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram311_run0.bind (run row17503Orientation.signs 8 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251725142a021a0321061a9427675a170a1a671a251725121a061a9519872969543504397a175a174a154a192a1a671a041403121a053a851a8a3985198a69795a3))).map Grid.toRows)
private def box17503_15_gram311_run8 : Option (Grid 11) := box17503_15_gram311_run8Rows.map Grid.ofRows
private theorem box17503_15_gram311_run8_eq : (box17503_15_gram311_run0.bind (run row17503Orientation.signs 8 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251725142a021a0321061a9427675a170a1a671a251725121a061a9519872969543504397a175a174a154a192a1a671a041403121a053a851a8a3985198a69795a3)) = box17503_15_gram311_run8 := by decide +kernel

private def box17503_15_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram311_run8.bind (run row17503Orientation.signs 8 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251725142a021a0321061a9427675a170a1a671a251725121a061a9519872969543504397a175a174a154a192a1a671a041))).map Grid.toRows)
private def box17503_15_gram311_run16 : Option (Grid 11) := box17503_15_gram311_run16Rows.map Grid.ofRows
private theorem box17503_15_gram311_run16_eq : (box17503_15_gram311_run8.bind (run row17503Orientation.signs 8 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251725142a021a0321061a9427675a170a1a671a251725121a061a9519872969543504397a175a174a154a192a1a671a041)) = box17503_15_gram311_run16 := by decide +kernel

private def box17503_15_gram311_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram311_run16.bind (run row17503Orientation.signs 8 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251725142a021a0321061a9427675a170a1a671a251725121a061a9519872969543))).map Grid.toRows)
private def box17503_15_gram311_run24 : Option (Grid 11) := box17503_15_gram311_run24Rows.map Grid.ofRows
private theorem box17503_15_gram311_run24_eq : (box17503_15_gram311_run16.bind (run row17503Orientation.signs 8 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251725142a021a0321061a9427675a170a1a671a251725121a061a9519872969543)) = box17503_15_gram311_run24 := by decide +kernel

private def box17503_15_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram311_run24.bind (run row17503Orientation.signs 8 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251725142a021a0321061a9427675a170a1))).map Grid.toRows)
private def box17503_15_gram311_run32 : Option (Grid 11) := box17503_15_gram311_run32Rows.map Grid.ofRows
private theorem box17503_15_gram311_run32_eq : (box17503_15_gram311_run24.bind (run row17503Orientation.signs 8 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251725142a021a0321061a9427675a170a1)) = box17503_15_gram311_run32 := by decide +kernel

private def box17503_15_gram311_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram311_run32.bind (run row17503Orientation.signs 8 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251))).map Grid.toRows)
private def box17503_15_gram311_run40 : Option (Grid 11) := box17503_15_gram311_run40Rows.map Grid.ofRows
private theorem box17503_15_gram311_run40_eq : (box17503_15_gram311_run32.bind (run row17503Orientation.signs 8 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251)) = box17503_15_gram311_run40 := by decide +kernel

private def box17503_15_gram311_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram311_run40.bind (run row17503Orientation.signs 8 0x209892a690a69276907682a5a28582436052))).map Grid.toRows)
private def box17503_15_gram311_run48 : Option (Grid 11) := box17503_15_gram311_run48Rows.map Grid.ofRows
private theorem box17503_15_gram311_run48_eq : (box17503_15_gram311_run40.bind (run row17503Orientation.signs 8 0x209892a690a69276907682a5a28582436052)) = box17503_15_gram311_run48 := by decide +kernel

private def box17503_15_gram311_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram311_run48.bind (run row17503Orientation.signs 1 0x2098))).map Grid.toRows)
private def box17503_15_gram311_run56 : Option (Grid 11) := box17503_15_gram311_run56Rows.map Grid.ofRows
private theorem box17503_15_gram311_run56_eq : (box17503_15_gram311_run48.bind (run row17503Orientation.signs 1 0x2098)) = box17503_15_gram311_run56 := by decide +kernel

private theorem box17503_15_gram311_run : box17503_15_gram310_left.bind (run row17503Orientation.signs 57 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251725142a021a0321061a9427675a170a1a671a251725121a061a9519872969543504397a175a174a154a192a1a671a041403121a053a851a8a3985198a69795a3718340a1a38193814381a08190818031) = box17503_15_gram311_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251725142a021a0321061a9427675a170a1a671a251725121a061a9519872969543504397a175a174a154a192a1a671a041403121a053a851a8a3985198a69795a3718340a1a38193814381a08190818031 box17503_15_gram311_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251725142a021a0321061a9427675a170a1a671a251725121a061a9519872969543504397a175a174a154a192a1a671a041403121a053a851a8a3985198a69795a3 box17503_15_gram311_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251725142a021a0321061a9427675a170a1a671a251725121a061a9519872969543504397a175a174a154a192a1a671a041 box17503_15_gram311_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251725142a021a0321061a9427675a170a1a671a251725121a061a9519872969543 box17503_15_gram311_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251725142a021a0321061a9427675a170a1 box17503_15_gram311_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251 box17503_15_gram311_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x209892a690a69276907682a5a28582436052 box17503_15_gram311_run48_eq (box17503_15_gram311_run56_eq)))))))

def box17503_15_gram311 : Tree 11 := .close 57 0x209892a690a69276907682a5a2858243605292a142a160a1a6716571a2717261a251725142a021a0321061a9427675a170a1a671a251725121a061a9519872969543504397a175a174a154a192a1a671a041403121a053a851a8a3985198a69795a3718340a1a38193814381a08190818031
private theorem box17503_15_gram311_checked : box17503_15_gram311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram310_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram311_run (by decide +kernel)

private def box17503_15_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram310_right.bind (run row17503Orientation.signs 8 0x32a832a77296927682a5a285a384824392a172a142a14381a251a94142a021a0a210421091a851a85198a08495a384a140a1a981a3819381a08184318031))).map Grid.toRows)
private def box17503_15_gram312_run0 : Option (Grid 11) := box17503_15_gram312_run0Rows.map Grid.ofRows
private theorem box17503_15_gram312_run0_eq : (box17503_15_gram310_right.bind (run row17503Orientation.signs 8 0x32a832a77296927682a5a285a384824392a172a142a14381a251a94142a021a0a210421091a851a85198a08495a384a140a1a981a3819381a08184318031)) = box17503_15_gram312_run0 := by decide +kernel

private def box17503_15_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram312_run0.bind (run row17503Orientation.signs 8 0x32a832a77296927682a5a285a384824392a172a142a14381a251a94142a021a0a210421091a851a85198a08495a3))).map Grid.toRows)
private def box17503_15_gram312_run8 : Option (Grid 11) := box17503_15_gram312_run8Rows.map Grid.ofRows
private theorem box17503_15_gram312_run8_eq : (box17503_15_gram312_run0.bind (run row17503Orientation.signs 8 0x32a832a77296927682a5a285a384824392a172a142a14381a251a94142a021a0a210421091a851a85198a08495a3)) = box17503_15_gram312_run8 := by decide +kernel

private def box17503_15_gram312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram312_run8.bind (run row17503Orientation.signs 8 0x32a832a77296927682a5a285a384824392a172a142a14381a251a94142a0))).map Grid.toRows)
private def box17503_15_gram312_run16 : Option (Grid 11) := box17503_15_gram312_run16Rows.map Grid.ofRows
private theorem box17503_15_gram312_run16_eq : (box17503_15_gram312_run8.bind (run row17503Orientation.signs 8 0x32a832a77296927682a5a285a384824392a172a142a14381a251a94142a0)) = box17503_15_gram312_run16 := by decide +kernel

private def box17503_15_gram312_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram312_run16.bind (run row17503Orientation.signs 7 0x32a832a77296927682a5a285a384))).map Grid.toRows)
private def box17503_15_gram312_run24 : Option (Grid 11) := box17503_15_gram312_run24Rows.map Grid.ofRows
private theorem box17503_15_gram312_run24_eq : (box17503_15_gram312_run16.bind (run row17503Orientation.signs 7 0x32a832a77296927682a5a285a384)) = box17503_15_gram312_run24 := by decide +kernel

private theorem box17503_15_gram312_run : box17503_15_gram310_right.bind (run row17503Orientation.signs 31 0x32a832a77296927682a5a285a384824392a172a142a14381a251a94142a021a0a210421091a851a85198a08495a384a140a1a981a3819381a08184318031) = box17503_15_gram312_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x32a832a77296927682a5a285a384824392a172a142a14381a251a94142a021a0a210421091a851a85198a08495a384a140a1a981a3819381a08184318031 box17503_15_gram312_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x32a832a77296927682a5a285a384824392a172a142a14381a251a94142a021a0a210421091a851a85198a08495a3 box17503_15_gram312_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x32a832a77296927682a5a285a384824392a172a142a14381a251a94142a0 box17503_15_gram312_run16_eq (box17503_15_gram312_run24_eq)))

def box17503_15_gram312 : Tree 11 := .close 31 0x32a832a77296927682a5a285a384824392a172a142a14381a251a94142a021a0a210421091a851a85198a08495a384a140a1a981a3819381a08184318031
private theorem box17503_15_gram312_checked : box17503_15_gram312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram310_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram312_run (by decide +kernel)

def box17503_15_gram310 : Tree 11 := .split 4 0x53a8a38595a8a381 1 8 (165292165390749) box17503_15_gram311 box17503_15_gram312
private theorem box17503_15_gram310_checked : box17503_15_gram310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram308_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram310_run box17503_15_gram310_left_eq box17503_15_gram310_right_eq box17503_15_gram311_checked box17503_15_gram312_checked

def box17503_15_gram308 : Tree 11 := .split 18 0x321021a0619490a1a041403164a961a997a14381a941903191a891a4718387a184a1a081 8 10 (-164259653656738) box17503_15_gram309 box17503_15_gram310
private theorem box17503_15_gram308_checked : box17503_15_gram308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram300_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram308_run box17503_15_gram308_left_eq box17503_15_gram308_right_eq box17503_15_gram309_checked box17503_15_gram310_checked

def box17503_15_gram300 : Tree 11 := .split 4 0x7483438184a18031 1 10 (90587810997658) box17503_15_gram301 box17503_15_gram308
private theorem box17503_15_gram300_checked : box17503_15_gram300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram299_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram300_run box17503_15_gram300_left_eq box17503_15_gram300_right_eq box17503_15_gram301_checked box17503_15_gram308_checked

private def box17503_15_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram299_right.bind (run row17503Orientation.signs 2 0x41a88431))).map Grid.toRows)
private def box17503_15_gram313_run0 : Option (Grid 11) := box17503_15_gram313_run0Rows.map Grid.ofRows
private theorem box17503_15_gram313_run0_eq : (box17503_15_gram299_right.bind (run row17503Orientation.signs 2 0x41a88431)) = box17503_15_gram313_run0 := by decide +kernel

private theorem box17503_15_gram313_run : box17503_15_gram299_right.bind (run row17503Orientation.signs 2 0x41a88431) = box17503_15_gram313_run0 :=
  box17503_15_gram313_run0_eq

def box17503_15_gram313 : Tree 11 := .close 2 0x41a88431
private theorem box17503_15_gram313_checked : box17503_15_gram313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram299_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram313_run (by decide +kernel)

def box17503_15_gram299 : Tree 11 := .split 0 0x0 1 8 (177226635255925) box17503_15_gram300 box17503_15_gram313
private theorem box17503_15_gram299_checked : box17503_15_gram299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram297_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram299_run box17503_15_gram299_left_eq box17503_15_gram299_right_eq box17503_15_gram300_checked box17503_15_gram313_checked

def box17503_15_gram297 : Tree 11 := .split 2 0x91a887a1 8 10 (-176538294099918) box17503_15_gram298 box17503_15_gram299
private theorem box17503_15_gram297_checked : box17503_15_gram297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram275_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram297_run box17503_15_gram297_left_eq box17503_15_gram297_right_eq box17503_15_gram298_checked box17503_15_gram299_checked

def box17503_15_gram275 : Tree 11 := .split 1 0x8431 1 10 (78309170554478) box17503_15_gram276 box17503_15_gram297
theorem box17503_15_gram275_checked : box17503_15_gram275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram185_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram275_run box17503_15_gram275_left_eq box17503_15_gram275_right_eq box17503_15_gram276_checked box17503_15_gram297_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
