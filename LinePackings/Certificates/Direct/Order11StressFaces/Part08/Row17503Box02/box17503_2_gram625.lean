module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram624_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_2_gram625_run0 : Option (Grid 11) := box17503_2_gram625_run0Rows.map Grid.ofRows
private theorem box17503_2_gram625_run0_eq : (box17503_2_gram624_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_2_gram625_run0 := by decide +kernel

private theorem box17503_2_gram625_run : box17503_2_gram624_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_2_gram625_run0 :=
  box17503_2_gram625_run0_eq

private def box17503_2_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram625_run0 0 0 1 10 (143861397634743) false).map Grid.toRows)
private def box17503_2_gram625_left : Option (Grid 11) := box17503_2_gram625_leftRows.map Grid.ofRows
private theorem box17503_2_gram625_left_eq : splitChild? row17503Orientation.signs box17503_2_gram625_run0 0 0 1 10 (143861397634743) false = box17503_2_gram625_left := by decide +kernel

private def box17503_2_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram625_run0 0 0 1 10 (143861397634743) true).map Grid.toRows)
private def box17503_2_gram625_right : Option (Grid 11) := box17503_2_gram625_rightRows.map Grid.ofRows
private theorem box17503_2_gram625_right_eq : splitChild? row17503Orientation.signs box17503_2_gram625_run0 0 0 1 10 (143861397634743) true = box17503_2_gram625_right := by decide +kernel

private theorem box17503_2_gram626_run : box17503_2_gram625_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram625_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram625_left

private def box17503_2_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram625_left 0 0 8 10 (-40569534647558) false).map Grid.toRows)
private def box17503_2_gram626_left : Option (Grid 11) := box17503_2_gram626_leftRows.map Grid.ofRows
private theorem box17503_2_gram626_left_eq : splitChild? row17503Orientation.signs box17503_2_gram625_left 0 0 8 10 (-40569534647558) false = box17503_2_gram626_left := by decide +kernel

private def box17503_2_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram625_left 0 0 8 10 (-40569534647558) true).map Grid.toRows)
private def box17503_2_gram626_right : Option (Grid 11) := box17503_2_gram626_rightRows.map Grid.ofRows
private theorem box17503_2_gram626_right_eq : splitChild? row17503Orientation.signs box17503_2_gram625_left 0 0 8 10 (-40569534647558) true = box17503_2_gram626_right := by decide +kernel

private theorem box17503_2_gram627_run : box17503_2_gram626_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram626_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram626_left

private def box17503_2_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram626_left 0 0 1 8 (45651524794667) false).map Grid.toRows)
private def box17503_2_gram627_left : Option (Grid 11) := box17503_2_gram627_leftRows.map Grid.ofRows
private theorem box17503_2_gram627_left_eq : splitChild? row17503Orientation.signs box17503_2_gram626_left 0 0 1 8 (45651524794667) false = box17503_2_gram627_left := by decide +kernel

private def box17503_2_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram626_left 0 0 1 8 (45651524794667) true).map Grid.toRows)
private def box17503_2_gram627_right : Option (Grid 11) := box17503_2_gram627_rightRows.map Grid.ofRows
private theorem box17503_2_gram627_right_eq : splitChild? row17503Orientation.signs box17503_2_gram626_left 0 0 1 8 (45651524794667) true = box17503_2_gram627_right := by decide +kernel

private def box17503_2_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram627_left.bind (run row17503Orientation.signs 8 0xa18787a3a87387a1a180a320a38787a1a081a8718731))).map Grid.toRows)
private def box17503_2_gram628_run0 : Option (Grid 11) := box17503_2_gram628_run0Rows.map Grid.ofRows
private theorem box17503_2_gram628_run0_eq : (box17503_2_gram627_left.bind (run row17503Orientation.signs 8 0xa18787a3a87387a1a180a320a38787a1a081a8718731)) = box17503_2_gram628_run0 := by decide +kernel

private def box17503_2_gram628_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram628_run0.bind (run row17503Orientation.signs 3 0xa18787a3a873))).map Grid.toRows)
private def box17503_2_gram628_run8 : Option (Grid 11) := box17503_2_gram628_run8Rows.map Grid.ofRows
private theorem box17503_2_gram628_run8_eq : (box17503_2_gram628_run0.bind (run row17503Orientation.signs 3 0xa18787a3a873)) = box17503_2_gram628_run8 := by decide +kernel

private theorem box17503_2_gram628_run : box17503_2_gram627_left.bind (run row17503Orientation.signs 11 0xa18787a3a87387a1a180a320a38787a1a081a8718731) = box17503_2_gram628_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa18787a3a87387a1a180a320a38787a1a081a8718731 box17503_2_gram628_run0_eq (box17503_2_gram628_run8_eq)

def box17503_2_gram628 : Tree 11 := .close 11 0xa18787a3a87387a1a180a320a38787a1a081a8718731
private theorem box17503_2_gram628_checked : box17503_2_gram628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram627_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram628_run (by decide +kernel)

private def box17503_2_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram627_right.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_2_gram629_run0 : Option (Grid 11) := box17503_2_gram629_run0Rows.map Grid.ofRows
private theorem box17503_2_gram629_run0_eq : (box17503_2_gram627_right.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_2_gram629_run0 := by decide +kernel

private theorem box17503_2_gram629_run : box17503_2_gram627_right.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_2_gram629_run0 :=
  box17503_2_gram629_run0_eq

private def box17503_2_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram629_run0 0 0 1 10 (118038431887946) false).map Grid.toRows)
private def box17503_2_gram629_left : Option (Grid 11) := box17503_2_gram629_leftRows.map Grid.ofRows
private theorem box17503_2_gram629_left_eq : splitChild? row17503Orientation.signs box17503_2_gram629_run0 0 0 1 10 (118038431887946) false = box17503_2_gram629_left := by decide +kernel

private def box17503_2_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram629_run0 0 0 1 10 (118038431887946) true).map Grid.toRows)
private def box17503_2_gram629_right : Option (Grid 11) := box17503_2_gram629_rightRows.map Grid.ofRows
private theorem box17503_2_gram629_right_eq : splitChild? row17503Orientation.signs box17503_2_gram629_run0 0 0 1 10 (118038431887946) true = box17503_2_gram629_right := by decide +kernel

private def box17503_2_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram629_left.bind (run row17503Orientation.signs 2 0x81a787a1))).map Grid.toRows)
private def box17503_2_gram630_run0 : Option (Grid 11) := box17503_2_gram630_run0Rows.map Grid.ofRows
private theorem box17503_2_gram630_run0_eq : (box17503_2_gram629_left.bind (run row17503Orientation.signs 2 0x81a787a1)) = box17503_2_gram630_run0 := by decide +kernel

private theorem box17503_2_gram630_run : box17503_2_gram629_left.bind (run row17503Orientation.signs 2 0x81a787a1) = box17503_2_gram630_run0 :=
  box17503_2_gram630_run0_eq

def box17503_2_gram630 : Tree 11 := .close 2 0x81a787a1
private theorem box17503_2_gram630_checked : box17503_2_gram630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram629_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram630_run (by decide +kernel)

private def box17503_2_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram629_right.bind (run row17503Orientation.signs 8 0x87a34381a341403184a04310403143104381403184a043104381403184a043104381403184a0431040314381904184a0431040a1a081a041408184a1))).map Grid.toRows)
private def box17503_2_gram631_run0 : Option (Grid 11) := box17503_2_gram631_run0Rows.map Grid.ofRows
private theorem box17503_2_gram631_run0_eq : (box17503_2_gram629_right.bind (run row17503Orientation.signs 8 0x87a34381a341403184a04310403143104381403184a043104381403184a043104381403184a0431040314381904184a0431040a1a081a041408184a1)) = box17503_2_gram631_run0 := by decide +kernel

private def box17503_2_gram631_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram631_run0.bind (run row17503Orientation.signs 8 0x87a34381a341403184a04310403143104381403184a043104381403184a043104381403184a0431040314381))).map Grid.toRows)
private def box17503_2_gram631_run8 : Option (Grid 11) := box17503_2_gram631_run8Rows.map Grid.ofRows
private theorem box17503_2_gram631_run8_eq : (box17503_2_gram631_run0.bind (run row17503Orientation.signs 8 0x87a34381a341403184a04310403143104381403184a043104381403184a043104381403184a0431040314381)) = box17503_2_gram631_run8 := by decide +kernel

private def box17503_2_gram631_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram631_run8.bind (run row17503Orientation.signs 8 0x87a34381a341403184a04310403143104381403184a0431043814031))).map Grid.toRows)
private def box17503_2_gram631_run16 : Option (Grid 11) := box17503_2_gram631_run16Rows.map Grid.ofRows
private theorem box17503_2_gram631_run16_eq : (box17503_2_gram631_run8.bind (run row17503Orientation.signs 8 0x87a34381a341403184a04310403143104381403184a0431043814031)) = box17503_2_gram631_run16 := by decide +kernel

private def box17503_2_gram631_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram631_run16.bind (run row17503Orientation.signs 6 0x87a34381a341403184a04310))).map Grid.toRows)
private def box17503_2_gram631_run24 : Option (Grid 11) := box17503_2_gram631_run24Rows.map Grid.ofRows
private theorem box17503_2_gram631_run24_eq : (box17503_2_gram631_run16.bind (run row17503Orientation.signs 6 0x87a34381a341403184a04310)) = box17503_2_gram631_run24 := by decide +kernel

private theorem box17503_2_gram631_run : box17503_2_gram629_right.bind (run row17503Orientation.signs 30 0x87a34381a341403184a04310403143104381403184a043104381403184a043104381403184a0431040314381904184a0431040a1a081a041408184a1) = box17503_2_gram631_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x87a34381a341403184a04310403143104381403184a043104381403184a043104381403184a0431040314381904184a0431040a1a081a041408184a1 box17503_2_gram631_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x87a34381a341403184a04310403143104381403184a043104381403184a043104381403184a0431040314381 box17503_2_gram631_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x87a34381a341403184a04310403143104381403184a0431043814031 box17503_2_gram631_run16_eq (box17503_2_gram631_run24_eq)))

private def box17503_2_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram631_run24 0 0 1 8 (70627492183612) false).map Grid.toRows)
private def box17503_2_gram631_left : Option (Grid 11) := box17503_2_gram631_leftRows.map Grid.ofRows
private theorem box17503_2_gram631_left_eq : splitChild? row17503Orientation.signs box17503_2_gram631_run24 0 0 1 8 (70627492183612) false = box17503_2_gram631_left := by decide +kernel

private def box17503_2_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram631_run24 0 0 1 8 (70627492183612) true).map Grid.toRows)
private def box17503_2_gram631_right : Option (Grid 11) := box17503_2_gram631_rightRows.map Grid.ofRows
private theorem box17503_2_gram631_right_eq : splitChild? row17503Orientation.signs box17503_2_gram631_run24 0 0 1 8 (70627492183612) true = box17503_2_gram631_right := by decide +kernel

private def box17503_2_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram631_left.bind (run row17503Orientation.signs 4 0x87a1a8718731a180))).map Grid.toRows)
private def box17503_2_gram632_run0 : Option (Grid 11) := box17503_2_gram632_run0Rows.map Grid.ofRows
private theorem box17503_2_gram632_run0_eq : (box17503_2_gram631_left.bind (run row17503Orientation.signs 4 0x87a1a8718731a180)) = box17503_2_gram632_run0 := by decide +kernel

private theorem box17503_2_gram632_run : box17503_2_gram631_left.bind (run row17503Orientation.signs 4 0x87a1a8718731a180) = box17503_2_gram632_run0 :=
  box17503_2_gram632_run0_eq

def box17503_2_gram632 : Tree 11 := .close 4 0x87a1a8718731a180
private theorem box17503_2_gram632_checked : box17503_2_gram632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram631_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram632_run (by decide +kernel)

private def box17503_2_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram631_right.bind (run row17503Orientation.signs 8 0x431040988094905292718431403184a09580723021304310321071a850a8729697a470a49184908487a374a1a9814381a871a34184319231403184a0743021304310321070a8918487a350a293814381a3418431403184a021a0431091844381a08184318031403184a04310))).map Grid.toRows)
private def box17503_2_gram633_run0 : Option (Grid 11) := box17503_2_gram633_run0Rows.map Grid.ofRows
private theorem box17503_2_gram633_run0_eq : (box17503_2_gram631_right.bind (run row17503Orientation.signs 8 0x431040988094905292718431403184a09580723021304310321071a850a8729697a470a49184908487a374a1a9814381a871a34184319231403184a0743021304310321070a8918487a350a293814381a3418431403184a021a0431091844381a08184318031403184a04310)) = box17503_2_gram633_run0 := by decide +kernel

private def box17503_2_gram633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram633_run0.bind (run row17503Orientation.signs 8 0x431040988094905292718431403184a09580723021304310321071a850a8729697a470a49184908487a374a1a9814381a871a34184319231403184a0743021304310321070a8918487a350a293814381a3418431403184a021a04310))).map Grid.toRows)
private def box17503_2_gram633_run8 : Option (Grid 11) := box17503_2_gram633_run8Rows.map Grid.ofRows
private theorem box17503_2_gram633_run8_eq : (box17503_2_gram633_run0.bind (run row17503Orientation.signs 8 0x431040988094905292718431403184a09580723021304310321071a850a8729697a470a49184908487a374a1a9814381a871a34184319231403184a0743021304310321070a8918487a350a293814381a3418431403184a021a04310)) = box17503_2_gram633_run8 := by decide +kernel

private def box17503_2_gram633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram633_run8.bind (run row17503Orientation.signs 8 0x431040988094905292718431403184a09580723021304310321071a850a8729697a470a49184908487a374a1a9814381a871a34184319231403184a0743021304310321070a8918487a350a2))).map Grid.toRows)
private def box17503_2_gram633_run16 : Option (Grid 11) := box17503_2_gram633_run16Rows.map Grid.ofRows
private theorem box17503_2_gram633_run16_eq : (box17503_2_gram633_run8.bind (run row17503Orientation.signs 8 0x431040988094905292718431403184a09580723021304310321071a850a8729697a470a49184908487a374a1a9814381a871a34184319231403184a0743021304310321070a8918487a350a2)) = box17503_2_gram633_run16 := by decide +kernel

private def box17503_2_gram633_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram633_run16.bind (run row17503Orientation.signs 8 0x431040988094905292718431403184a09580723021304310321071a850a8729697a470a49184908487a374a1a9814381a871a34184319231403184a0))).map Grid.toRows)
private def box17503_2_gram633_run24 : Option (Grid 11) := box17503_2_gram633_run24Rows.map Grid.ofRows
private theorem box17503_2_gram633_run24_eq : (box17503_2_gram633_run16.bind (run row17503Orientation.signs 8 0x431040988094905292718431403184a09580723021304310321071a850a8729697a470a49184908487a374a1a9814381a871a34184319231403184a0)) = box17503_2_gram633_run24 := by decide +kernel

private def box17503_2_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram633_run24.bind (run row17503Orientation.signs 8 0x431040988094905292718431403184a09580723021304310321071a850a8729697a470a49184908487a374a1))).map Grid.toRows)
private def box17503_2_gram633_run32 : Option (Grid 11) := box17503_2_gram633_run32Rows.map Grid.ofRows
private theorem box17503_2_gram633_run32_eq : (box17503_2_gram633_run24.bind (run row17503Orientation.signs 8 0x431040988094905292718431403184a09580723021304310321071a850a8729697a470a49184908487a374a1)) = box17503_2_gram633_run32 := by decide +kernel

private def box17503_2_gram633_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram633_run32.bind (run row17503Orientation.signs 8 0x431040988094905292718431403184a09580723021304310321071a8))).map Grid.toRows)
private def box17503_2_gram633_run40 : Option (Grid 11) := box17503_2_gram633_run40Rows.map Grid.ofRows
private theorem box17503_2_gram633_run40_eq : (box17503_2_gram633_run32.bind (run row17503Orientation.signs 8 0x431040988094905292718431403184a09580723021304310321071a8)) = box17503_2_gram633_run40 := by decide +kernel

private def box17503_2_gram633_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram633_run40.bind (run row17503Orientation.signs 6 0x431040988094905292718431))).map Grid.toRows)
private def box17503_2_gram633_run48 : Option (Grid 11) := box17503_2_gram633_run48Rows.map Grid.ofRows
private theorem box17503_2_gram633_run48_eq : (box17503_2_gram633_run40.bind (run row17503Orientation.signs 6 0x431040988094905292718431)) = box17503_2_gram633_run48 := by decide +kernel

private theorem box17503_2_gram633_run : box17503_2_gram631_right.bind (run row17503Orientation.signs 54 0x431040988094905292718431403184a09580723021304310321071a850a8729697a470a49184908487a374a1a9814381a871a34184319231403184a0743021304310321070a8918487a350a293814381a3418431403184a021a0431091844381a08184318031403184a04310) = box17503_2_gram633_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x431040988094905292718431403184a09580723021304310321071a850a8729697a470a49184908487a374a1a9814381a871a34184319231403184a0743021304310321070a8918487a350a293814381a3418431403184a021a0431091844381a08184318031403184a04310 box17503_2_gram633_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x431040988094905292718431403184a09580723021304310321071a850a8729697a470a49184908487a374a1a9814381a871a34184319231403184a0743021304310321070a8918487a350a293814381a3418431403184a021a04310 box17503_2_gram633_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x431040988094905292718431403184a09580723021304310321071a850a8729697a470a49184908487a374a1a9814381a871a34184319231403184a0743021304310321070a8918487a350a2 box17503_2_gram633_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x431040988094905292718431403184a09580723021304310321071a850a8729697a470a49184908487a374a1a9814381a871a34184319231403184a0 box17503_2_gram633_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x431040988094905292718431403184a09580723021304310321071a850a8729697a470a49184908487a374a1 box17503_2_gram633_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x431040988094905292718431403184a09580723021304310321071a8 box17503_2_gram633_run40_eq (box17503_2_gram633_run48_eq))))))

def box17503_2_gram633 : Tree 11 := .close 54 0x431040988094905292718431403184a09580723021304310321071a850a8729697a470a49184908487a374a1a9814381a871a34184319231403184a0743021304310321070a8918487a350a293814381a3418431403184a021a0431091844381a08184318031403184a04310
private theorem box17503_2_gram633_checked : box17503_2_gram633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram631_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram633_run (by decide +kernel)

def box17503_2_gram631 : Tree 11 := .split 30 0x87a34381a341403184a04310403143104381403184a043104381403184a043104381403184a0431040314381904184a0431040a1a081a041408184a1 1 8 (70627492183612) box17503_2_gram632 box17503_2_gram633
private theorem box17503_2_gram631_checked : box17503_2_gram631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram629_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram631_run box17503_2_gram631_left_eq box17503_2_gram631_right_eq box17503_2_gram632_checked box17503_2_gram633_checked

def box17503_2_gram629 : Tree 11 := .split 4 0x4031438184a18031 1 10 (118038431887946) box17503_2_gram630 box17503_2_gram631
private theorem box17503_2_gram629_checked : box17503_2_gram629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram627_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram629_run box17503_2_gram629_left_eq box17503_2_gram629_right_eq box17503_2_gram630_checked box17503_2_gram631_checked

def box17503_2_gram627 : Tree 11 := .split 0 0x0 1 8 (45651524794667) box17503_2_gram628 box17503_2_gram629
private theorem box17503_2_gram627_checked : box17503_2_gram627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram626_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram627_run box17503_2_gram627_left_eq box17503_2_gram627_right_eq box17503_2_gram628_checked box17503_2_gram629_checked

private def box17503_2_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram626_right.bind (run row17503Orientation.signs 5 0x87a3a38787a3a38787a1))).map Grid.toRows)
private def box17503_2_gram634_run0 : Option (Grid 11) := box17503_2_gram634_run0Rows.map Grid.ofRows
private theorem box17503_2_gram634_run0_eq : (box17503_2_gram626_right.bind (run row17503Orientation.signs 5 0x87a3a38787a3a38787a1)) = box17503_2_gram634_run0 := by decide +kernel

private theorem box17503_2_gram634_run : box17503_2_gram626_right.bind (run row17503Orientation.signs 5 0x87a3a38787a3a38787a1) = box17503_2_gram634_run0 :=
  box17503_2_gram634_run0_eq

private def box17503_2_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram634_run0 0 0 1 8 (45651524794667) false).map Grid.toRows)
private def box17503_2_gram634_left : Option (Grid 11) := box17503_2_gram634_leftRows.map Grid.ofRows
private theorem box17503_2_gram634_left_eq : splitChild? row17503Orientation.signs box17503_2_gram634_run0 0 0 1 8 (45651524794667) false = box17503_2_gram634_left := by decide +kernel

private def box17503_2_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram634_run0 0 0 1 8 (45651524794667) true).map Grid.toRows)
private def box17503_2_gram634_right : Option (Grid 11) := box17503_2_gram634_rightRows.map Grid.ofRows
private theorem box17503_2_gram634_right_eq : splitChild? row17503Orientation.signs box17503_2_gram634_run0 0 0 1 8 (45651524794667) true = box17503_2_gram634_right := by decide +kernel

private def box17503_2_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram634_left.bind (run row17503Orientation.signs 8 0x80418031403184a081a0a140431040a14381a081))).map Grid.toRows)
private def box17503_2_gram635_run0 : Option (Grid 11) := box17503_2_gram635_run0Rows.map Grid.ofRows
private theorem box17503_2_gram635_run0_eq : (box17503_2_gram634_left.bind (run row17503Orientation.signs 8 0x80418031403184a081a0a140431040a14381a081)) = box17503_2_gram635_run0 := by decide +kernel

private def box17503_2_gram635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram635_run0.bind (run row17503Orientation.signs 2 0x80418031))).map Grid.toRows)
private def box17503_2_gram635_run8 : Option (Grid 11) := box17503_2_gram635_run8Rows.map Grid.ofRows
private theorem box17503_2_gram635_run8_eq : (box17503_2_gram635_run0.bind (run row17503Orientation.signs 2 0x80418031)) = box17503_2_gram635_run8 := by decide +kernel

private theorem box17503_2_gram635_run : box17503_2_gram634_left.bind (run row17503Orientation.signs 10 0x80418031403184a081a0a140431040a14381a081) = box17503_2_gram635_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x80418031403184a081a0a140431040a14381a081 box17503_2_gram635_run0_eq (box17503_2_gram635_run8_eq)

def box17503_2_gram635 : Tree 11 := .close 10 0x80418031403184a081a0a140431040a14381a081
private theorem box17503_2_gram635_checked : box17503_2_gram635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram634_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram635_run (by decide +kernel)

private def box17503_2_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram634_right.bind (run row17503Orientation.signs 8 0x9431932121304310321021a881a7a28591a487a3a87387a182a1a981a341403143a0a18021304310a2103210a38791a487a387a140a1a981a04121a0a180a320a387918487a184a1a0818031))).map Grid.toRows)
private def box17503_2_gram636_run0 : Option (Grid 11) := box17503_2_gram636_run0Rows.map Grid.ofRows
private theorem box17503_2_gram636_run0_eq : (box17503_2_gram634_right.bind (run row17503Orientation.signs 8 0x9431932121304310321021a881a7a28591a487a3a87387a182a1a981a341403143a0a18021304310a2103210a38791a487a387a140a1a981a04121a0a180a320a387918487a184a1a0818031)) = box17503_2_gram636_run0 := by decide +kernel

private def box17503_2_gram636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram636_run0.bind (run row17503Orientation.signs 8 0x9431932121304310321021a881a7a28591a487a3a87387a182a1a981a341403143a0a18021304310a2103210a38791a487a387a140a1a981a04121a0))).map Grid.toRows)
private def box17503_2_gram636_run8 : Option (Grid 11) := box17503_2_gram636_run8Rows.map Grid.ofRows
private theorem box17503_2_gram636_run8_eq : (box17503_2_gram636_run0.bind (run row17503Orientation.signs 8 0x9431932121304310321021a881a7a28591a487a3a87387a182a1a981a341403143a0a18021304310a2103210a38791a487a387a140a1a981a04121a0)) = box17503_2_gram636_run8 := by decide +kernel

private def box17503_2_gram636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram636_run8.bind (run row17503Orientation.signs 8 0x9431932121304310321021a881a7a28591a487a3a87387a182a1a981a341403143a0a18021304310a2103210))).map Grid.toRows)
private def box17503_2_gram636_run16 : Option (Grid 11) := box17503_2_gram636_run16Rows.map Grid.ofRows
private theorem box17503_2_gram636_run16_eq : (box17503_2_gram636_run8.bind (run row17503Orientation.signs 8 0x9431932121304310321021a881a7a28591a487a3a87387a182a1a981a341403143a0a18021304310a2103210)) = box17503_2_gram636_run16 := by decide +kernel

private def box17503_2_gram636_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram636_run16.bind (run row17503Orientation.signs 8 0x9431932121304310321021a881a7a28591a487a3a87387a182a1a981))).map Grid.toRows)
private def box17503_2_gram636_run24 : Option (Grid 11) := box17503_2_gram636_run24Rows.map Grid.ofRows
private theorem box17503_2_gram636_run24_eq : (box17503_2_gram636_run16.bind (run row17503Orientation.signs 8 0x9431932121304310321021a881a7a28591a487a3a87387a182a1a981)) = box17503_2_gram636_run24 := by decide +kernel

private def box17503_2_gram636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram636_run24.bind (run row17503Orientation.signs 6 0x9431932121304310321021a8))).map Grid.toRows)
private def box17503_2_gram636_run32 : Option (Grid 11) := box17503_2_gram636_run32Rows.map Grid.ofRows
private theorem box17503_2_gram636_run32_eq : (box17503_2_gram636_run24.bind (run row17503Orientation.signs 6 0x9431932121304310321021a8)) = box17503_2_gram636_run32 := by decide +kernel

private theorem box17503_2_gram636_run : box17503_2_gram634_right.bind (run row17503Orientation.signs 38 0x9431932121304310321021a881a7a28591a487a3a87387a182a1a981a341403143a0a18021304310a2103210a38791a487a387a140a1a981a04121a0a180a320a387918487a184a1a0818031) = box17503_2_gram636_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x9431932121304310321021a881a7a28591a487a3a87387a182a1a981a341403143a0a18021304310a2103210a38791a487a387a140a1a981a04121a0a180a320a387918487a184a1a0818031 box17503_2_gram636_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x9431932121304310321021a881a7a28591a487a3a87387a182a1a981a341403143a0a18021304310a2103210a38791a487a387a140a1a981a04121a0 box17503_2_gram636_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x9431932121304310321021a881a7a28591a487a3a87387a182a1a981a341403143a0a18021304310a2103210 box17503_2_gram636_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x9431932121304310321021a881a7a28591a487a3a87387a182a1a981 box17503_2_gram636_run24_eq (box17503_2_gram636_run32_eq))))

def box17503_2_gram636 : Tree 11 := .close 38 0x9431932121304310321021a881a7a28591a487a3a87387a182a1a981a341403143a0a18021304310a2103210a38791a487a387a140a1a981a04121a0a180a320a387918487a184a1a0818031
private theorem box17503_2_gram636_checked : box17503_2_gram636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram634_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram636_run (by decide +kernel)

def box17503_2_gram634 : Tree 11 := .split 5 0x87a3a38787a3a38787a1 1 8 (45651524794667) box17503_2_gram635 box17503_2_gram636
private theorem box17503_2_gram634_checked : box17503_2_gram634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram626_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram634_run box17503_2_gram634_left_eq box17503_2_gram634_right_eq box17503_2_gram635_checked box17503_2_gram636_checked

def box17503_2_gram626 : Tree 11 := .split 0 0x0 8 10 (-40569534647558) box17503_2_gram627 box17503_2_gram634
private theorem box17503_2_gram626_checked : box17503_2_gram626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram625_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram626_run box17503_2_gram626_left_eq box17503_2_gram626_right_eq box17503_2_gram627_checked box17503_2_gram634_checked

private def box17503_2_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram625_right.bind (run row17503Orientation.signs 2 0x91a4a041))).map Grid.toRows)
private def box17503_2_gram637_run0 : Option (Grid 11) := box17503_2_gram637_run0Rows.map Grid.ofRows
private theorem box17503_2_gram637_run0_eq : (box17503_2_gram625_right.bind (run row17503Orientation.signs 2 0x91a4a041)) = box17503_2_gram637_run0 := by decide +kernel

private theorem box17503_2_gram637_run : box17503_2_gram625_right.bind (run row17503Orientation.signs 2 0x91a4a041) = box17503_2_gram637_run0 :=
  box17503_2_gram637_run0_eq

private def box17503_2_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram637_run0 0 0 8 10 (-40569534647558) false).map Grid.toRows)
private def box17503_2_gram637_left : Option (Grid 11) := box17503_2_gram637_leftRows.map Grid.ofRows
private theorem box17503_2_gram637_left_eq : splitChild? row17503Orientation.signs box17503_2_gram637_run0 0 0 8 10 (-40569534647558) false = box17503_2_gram637_left := by decide +kernel

private def box17503_2_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram637_run0 0 0 8 10 (-40569534647558) true).map Grid.toRows)
private def box17503_2_gram637_right : Option (Grid 11) := box17503_2_gram637_rightRows.map Grid.ofRows
private theorem box17503_2_gram637_right_eq : splitChild? row17503Orientation.signs box17503_2_gram637_run0 0 0 8 10 (-40569534647558) true = box17503_2_gram637_right := by decide +kernel

private theorem box17503_2_gram638_run : box17503_2_gram637_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram637_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram637_left

private def box17503_2_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram637_left 0 0 1 8 (45651524794667) false).map Grid.toRows)
private def box17503_2_gram638_left : Option (Grid 11) := box17503_2_gram638_leftRows.map Grid.ofRows
private theorem box17503_2_gram638_left_eq : splitChild? row17503Orientation.signs box17503_2_gram637_left 0 0 1 8 (45651524794667) false = box17503_2_gram638_left := by decide +kernel

private def box17503_2_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram637_left 0 0 1 8 (45651524794667) true).map Grid.toRows)
private def box17503_2_gram638_right : Option (Grid 11) := box17503_2_gram638_rightRows.map Grid.ofRows
private theorem box17503_2_gram638_right_eq : splitChild? row17503Orientation.signs box17503_2_gram637_left 0 0 1 8 (45651524794667) true = box17503_2_gram638_right := by decide +kernel

private def box17503_2_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram638_left.bind (run row17503Orientation.signs 8 0x80a4a08184314310a04340314310403143104381403184a14381))).map Grid.toRows)
private def box17503_2_gram639_run0 : Option (Grid 11) := box17503_2_gram639_run0Rows.map Grid.ofRows
private theorem box17503_2_gram639_run0_eq : (box17503_2_gram638_left.bind (run row17503Orientation.signs 8 0x80a4a08184314310a04340314310403143104381403184a14381)) = box17503_2_gram639_run0 := by decide +kernel

private def box17503_2_gram639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram639_run0.bind (run row17503Orientation.signs 5 0x80a4a08184314310a043))).map Grid.toRows)
private def box17503_2_gram639_run8 : Option (Grid 11) := box17503_2_gram639_run8Rows.map Grid.ofRows
private theorem box17503_2_gram639_run8_eq : (box17503_2_gram639_run0.bind (run row17503Orientation.signs 5 0x80a4a08184314310a043)) = box17503_2_gram639_run8 := by decide +kernel

private theorem box17503_2_gram639_run : box17503_2_gram638_left.bind (run row17503Orientation.signs 13 0x80a4a08184314310a04340314310403143104381403184a14381) = box17503_2_gram639_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x80a4a08184314310a04340314310403143104381403184a14381 box17503_2_gram639_run0_eq (box17503_2_gram639_run8_eq)

def box17503_2_gram639 : Tree 11 := .close 13 0x80a4a08184314310a04340314310403143104381403184a14381
private theorem box17503_2_gram639_checked : box17503_2_gram639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram638_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram639_run (by decide +kernel)

private def box17503_2_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram638_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram640_run0 : Option (Grid 11) := box17503_2_gram640_run0Rows.map Grid.ofRows
private theorem box17503_2_gram640_run0_eq : (box17503_2_gram638_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram640_run0 := by decide +kernel

private theorem box17503_2_gram640_run : box17503_2_gram638_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram640_run0 :=
  box17503_2_gram640_run0_eq

private def box17503_2_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram640_run0 0 0 1 10 (169684363381540) false).map Grid.toRows)
private def box17503_2_gram640_left : Option (Grid 11) := box17503_2_gram640_leftRows.map Grid.ofRows
private theorem box17503_2_gram640_left_eq : splitChild? row17503Orientation.signs box17503_2_gram640_run0 0 0 1 10 (169684363381540) false = box17503_2_gram640_left := by decide +kernel

private def box17503_2_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram640_run0 0 0 1 10 (169684363381540) true).map Grid.toRows)
private def box17503_2_gram640_right : Option (Grid 11) := box17503_2_gram640_rightRows.map Grid.ofRows
private theorem box17503_2_gram640_right_eq : splitChild? row17503Orientation.signs box17503_2_gram640_run0 0 0 1 10 (169684363381540) true = box17503_2_gram640_right := by decide +kernel

private theorem box17503_2_gram641_run : box17503_2_gram640_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram640_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram640_left

private def box17503_2_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram640_left 0 0 8 10 (-66392500394355) false).map Grid.toRows)
private def box17503_2_gram641_left : Option (Grid 11) := box17503_2_gram641_leftRows.map Grid.ofRows
private theorem box17503_2_gram641_left_eq : splitChild? row17503Orientation.signs box17503_2_gram640_left 0 0 8 10 (-66392500394355) false = box17503_2_gram641_left := by decide +kernel

private def box17503_2_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram640_left 0 0 8 10 (-66392500394355) true).map Grid.toRows)
private def box17503_2_gram641_right : Option (Grid 11) := box17503_2_gram641_rightRows.map Grid.ofRows
private theorem box17503_2_gram641_right_eq : splitChild? row17503Orientation.signs box17503_2_gram640_left 0 0 8 10 (-66392500394355) true = box17503_2_gram641_right := by decide +kernel

private theorem box17503_2_gram642_run : box17503_2_gram641_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram641_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram641_left

private def box17503_2_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram641_left 0 0 1 8 (70627492183612) false).map Grid.toRows)
private def box17503_2_gram642_left : Option (Grid 11) := box17503_2_gram642_leftRows.map Grid.ofRows
private theorem box17503_2_gram642_left_eq : splitChild? row17503Orientation.signs box17503_2_gram641_left 0 0 1 8 (70627492183612) false = box17503_2_gram642_left := by decide +kernel

private def box17503_2_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram641_left 0 0 1 8 (70627492183612) true).map Grid.toRows)
private def box17503_2_gram642_right : Option (Grid 11) := box17503_2_gram642_rightRows.map Grid.ofRows
private theorem box17503_2_gram642_right_eq : splitChild? row17503Orientation.signs box17503_2_gram641_left 0 0 1 8 (70627492183612) true = box17503_2_gram642_right := by decide +kernel

private def box17503_2_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram642_left.bind (run row17503Orientation.signs 8 0xa4204298a285928595439381438184a054a082a042a0a250431053a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram643_run0 : Option (Grid 11) := box17503_2_gram643_run0Rows.map Grid.ofRows
private theorem box17503_2_gram643_run0_eq : (box17503_2_gram642_left.bind (run row17503Orientation.signs 8 0xa4204298a285928595439381438184a054a082a042a0a250431053a850a8918484a140a1a381a0818031)) = box17503_2_gram643_run0 := by decide +kernel

private def box17503_2_gram643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram643_run0.bind (run row17503Orientation.signs 8 0xa4204298a285928595439381438184a054a082a042a0a2504310))).map Grid.toRows)
private def box17503_2_gram643_run8 : Option (Grid 11) := box17503_2_gram643_run8Rows.map Grid.ofRows
private theorem box17503_2_gram643_run8_eq : (box17503_2_gram643_run0.bind (run row17503Orientation.signs 8 0xa4204298a285928595439381438184a054a082a042a0a2504310)) = box17503_2_gram643_run8 := by decide +kernel

private def box17503_2_gram643_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram643_run8.bind (run row17503Orientation.signs 5 0xa4204298a28592859543))).map Grid.toRows)
private def box17503_2_gram643_run16 : Option (Grid 11) := box17503_2_gram643_run16Rows.map Grid.ofRows
private theorem box17503_2_gram643_run16_eq : (box17503_2_gram643_run8.bind (run row17503Orientation.signs 5 0xa4204298a28592859543)) = box17503_2_gram643_run16 := by decide +kernel

private theorem box17503_2_gram643_run : box17503_2_gram642_left.bind (run row17503Orientation.signs 21 0xa4204298a285928595439381438184a054a082a042a0a250431053a850a8918484a140a1a381a0818031) = box17503_2_gram643_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa4204298a285928595439381438184a054a082a042a0a250431053a850a8918484a140a1a381a0818031 box17503_2_gram643_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa4204298a285928595439381438184a054a082a042a0a2504310 box17503_2_gram643_run8_eq (box17503_2_gram643_run16_eq))

def box17503_2_gram643 : Tree 11 := .close 21 0xa4204298a285928595439381438184a054a082a042a0a250431053a850a8918484a140a1a381a0818031
private theorem box17503_2_gram643_checked : box17503_2_gram643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram642_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram643_run (by decide +kernel)

private def box17503_2_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram642_right.bind (run row17503Orientation.signs 8 0x421021984098905292a1a98182a042a021a09580a28591849084904184a082a0a25050a840a1a0818031))).map Grid.toRows)
private def box17503_2_gram644_run0 : Option (Grid 11) := box17503_2_gram644_run0Rows.map Grid.ofRows
private theorem box17503_2_gram644_run0_eq : (box17503_2_gram642_right.bind (run row17503Orientation.signs 8 0x421021984098905292a1a98182a042a021a09580a28591849084904184a082a0a25050a840a1a0818031)) = box17503_2_gram644_run0 := by decide +kernel

private def box17503_2_gram644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram644_run0.bind (run row17503Orientation.signs 8 0x421021984098905292a1a98182a042a021a09580a28591849084))).map Grid.toRows)
private def box17503_2_gram644_run8 : Option (Grid 11) := box17503_2_gram644_run8Rows.map Grid.ofRows
private theorem box17503_2_gram644_run8_eq : (box17503_2_gram644_run0.bind (run row17503Orientation.signs 8 0x421021984098905292a1a98182a042a021a09580a28591849084)) = box17503_2_gram644_run8 := by decide +kernel

private def box17503_2_gram644_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram644_run8.bind (run row17503Orientation.signs 5 0x421021984098905292a1))).map Grid.toRows)
private def box17503_2_gram644_run16 : Option (Grid 11) := box17503_2_gram644_run16Rows.map Grid.ofRows
private theorem box17503_2_gram644_run16_eq : (box17503_2_gram644_run8.bind (run row17503Orientation.signs 5 0x421021984098905292a1)) = box17503_2_gram644_run16 := by decide +kernel

private theorem box17503_2_gram644_run : box17503_2_gram642_right.bind (run row17503Orientation.signs 21 0x421021984098905292a1a98182a042a021a09580a28591849084904184a082a0a25050a840a1a0818031) = box17503_2_gram644_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x421021984098905292a1a98182a042a021a09580a28591849084904184a082a0a25050a840a1a0818031 box17503_2_gram644_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x421021984098905292a1a98182a042a021a09580a28591849084 box17503_2_gram644_run8_eq (box17503_2_gram644_run16_eq))

def box17503_2_gram644 : Tree 11 := .close 21 0x421021984098905292a1a98182a042a021a09580a28591849084904184a082a0a25050a840a1a0818031
private theorem box17503_2_gram644_checked : box17503_2_gram644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram642_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram644_run (by decide +kernel)

def box17503_2_gram642 : Tree 11 := .split 0 0x0 1 8 (70627492183612) box17503_2_gram643 box17503_2_gram644
private theorem box17503_2_gram642_checked : box17503_2_gram642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram641_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram642_run box17503_2_gram642_left_eq box17503_2_gram642_right_eq box17503_2_gram643_checked box17503_2_gram644_checked

private def box17503_2_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram641_right.bind (run row17503Orientation.signs 8 0x809490529231403132a09580a285938491849084438184a082a0a250a310431050a890a440a1a081))).map Grid.toRows)
private def box17503_2_gram645_run0 : Option (Grid 11) := box17503_2_gram645_run0Rows.map Grid.ofRows
private theorem box17503_2_gram645_run0_eq : (box17503_2_gram641_right.bind (run row17503Orientation.signs 8 0x809490529231403132a09580a285938491849084438184a082a0a250a310431050a890a440a1a081)) = box17503_2_gram645_run0 := by decide +kernel

private def box17503_2_gram645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram645_run0.bind (run row17503Orientation.signs 8 0x809490529231403132a09580a285938491849084438184a0))).map Grid.toRows)
private def box17503_2_gram645_run8 : Option (Grid 11) := box17503_2_gram645_run8Rows.map Grid.ofRows
private theorem box17503_2_gram645_run8_eq : (box17503_2_gram645_run0.bind (run row17503Orientation.signs 8 0x809490529231403132a09580a285938491849084438184a0)) = box17503_2_gram645_run8 := by decide +kernel

private def box17503_2_gram645_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram645_run8.bind (run row17503Orientation.signs 4 0x8094905292314031))).map Grid.toRows)
private def box17503_2_gram645_run16 : Option (Grid 11) := box17503_2_gram645_run16Rows.map Grid.ofRows
private theorem box17503_2_gram645_run16_eq : (box17503_2_gram645_run8.bind (run row17503Orientation.signs 4 0x8094905292314031)) = box17503_2_gram645_run16 := by decide +kernel

private theorem box17503_2_gram645_run : box17503_2_gram641_right.bind (run row17503Orientation.signs 20 0x809490529231403132a09580a285938491849084438184a082a0a250a310431050a890a440a1a081) = box17503_2_gram645_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490529231403132a09580a285938491849084438184a082a0a250a310431050a890a440a1a081 box17503_2_gram645_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490529231403132a09580a285938491849084438184a0 box17503_2_gram645_run8_eq (box17503_2_gram645_run16_eq))

def box17503_2_gram645 : Tree 11 := .close 20 0x809490529231403132a09580a285938491849084438184a082a0a250a310431050a890a440a1a081
private theorem box17503_2_gram645_checked : box17503_2_gram645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram641_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram645_run (by decide +kernel)

def box17503_2_gram641 : Tree 11 := .split 0 0x0 8 10 (-66392500394355) box17503_2_gram642 box17503_2_gram645
private theorem box17503_2_gram641_checked : box17503_2_gram641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram640_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram641_run box17503_2_gram641_left_eq box17503_2_gram641_right_eq box17503_2_gram642_checked box17503_2_gram645_checked

private def box17503_2_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram640_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_2_gram646_run0 : Option (Grid 11) := box17503_2_gram646_run0Rows.map Grid.ofRows
private theorem box17503_2_gram646_run0_eq : (box17503_2_gram640_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_2_gram646_run0 := by decide +kernel

private theorem box17503_2_gram646_run : box17503_2_gram640_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_2_gram646_run0 :=
  box17503_2_gram646_run0_eq

private def box17503_2_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram646_run0 0 0 8 10 (-66392500394355) false).map Grid.toRows)
private def box17503_2_gram646_left : Option (Grid 11) := box17503_2_gram646_leftRows.map Grid.ofRows
private theorem box17503_2_gram646_left_eq : splitChild? row17503Orientation.signs box17503_2_gram646_run0 0 0 8 10 (-66392500394355) false = box17503_2_gram646_left := by decide +kernel

private def box17503_2_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram646_run0 0 0 8 10 (-66392500394355) true).map Grid.toRows)
private def box17503_2_gram646_right : Option (Grid 11) := box17503_2_gram646_rightRows.map Grid.ofRows
private theorem box17503_2_gram646_right_eq : splitChild? row17503Orientation.signs box17503_2_gram646_run0 0 0 8 10 (-66392500394355) true = box17503_2_gram646_right := by decide +kernel

private theorem box17503_2_gram647_run : box17503_2_gram646_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram646_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram646_left

private def box17503_2_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram646_left 0 0 1 8 (70627492183612) false).map Grid.toRows)
private def box17503_2_gram647_left : Option (Grid 11) := box17503_2_gram647_leftRows.map Grid.ofRows
private theorem box17503_2_gram647_left_eq : splitChild? row17503Orientation.signs box17503_2_gram646_left 0 0 1 8 (70627492183612) false = box17503_2_gram647_left := by decide +kernel

private def box17503_2_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram646_left 0 0 1 8 (70627492183612) true).map Grid.toRows)
private def box17503_2_gram647_right : Option (Grid 11) := box17503_2_gram647_rightRows.map Grid.ofRows
private theorem box17503_2_gram647_right_eq : splitChild? row17503Orientation.signs box17503_2_gram646_left 0 0 1 8 (70627492183612) true = box17503_2_gram647_right := by decide +kernel

private def box17503_2_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram647_left.bind (run row17503Orientation.signs 8 0xa2404298a285928595434381408184a054a082a042a0a250431053a850a840a1a3819381a0818031))).map Grid.toRows)
private def box17503_2_gram648_run0 : Option (Grid 11) := box17503_2_gram648_run0Rows.map Grid.ofRows
private theorem box17503_2_gram648_run0_eq : (box17503_2_gram647_left.bind (run row17503Orientation.signs 8 0xa2404298a285928595434381408184a054a082a042a0a250431053a850a840a1a3819381a0818031)) = box17503_2_gram648_run0 := by decide +kernel

private def box17503_2_gram648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram648_run0.bind (run row17503Orientation.signs 8 0xa2404298a285928595434381408184a054a082a042a0a250))).map Grid.toRows)
private def box17503_2_gram648_run8 : Option (Grid 11) := box17503_2_gram648_run8Rows.map Grid.ofRows
private theorem box17503_2_gram648_run8_eq : (box17503_2_gram648_run0.bind (run row17503Orientation.signs 8 0xa2404298a285928595434381408184a054a082a042a0a250)) = box17503_2_gram648_run8 := by decide +kernel

private def box17503_2_gram648_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram648_run8.bind (run row17503Orientation.signs 4 0xa2404298a2859285))).map Grid.toRows)
private def box17503_2_gram648_run16 : Option (Grid 11) := box17503_2_gram648_run16Rows.map Grid.ofRows
private theorem box17503_2_gram648_run16_eq : (box17503_2_gram648_run8.bind (run row17503Orientation.signs 4 0xa2404298a2859285)) = box17503_2_gram648_run16 := by decide +kernel

private theorem box17503_2_gram648_run : box17503_2_gram647_left.bind (run row17503Orientation.signs 20 0xa2404298a285928595434381408184a054a082a042a0a250431053a850a840a1a3819381a0818031) = box17503_2_gram648_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa2404298a285928595434381408184a054a082a042a0a250431053a850a840a1a3819381a0818031 box17503_2_gram648_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa2404298a285928595434381408184a054a082a042a0a250 box17503_2_gram648_run8_eq (box17503_2_gram648_run16_eq))

def box17503_2_gram648 : Tree 11 := .close 20 0xa2404298a285928595434381408184a054a082a042a0a250431053a850a840a1a3819381a0818031
private theorem box17503_2_gram648_checked : box17503_2_gram648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram647_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram648_run (by decide +kernel)

private def box17503_2_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram647_right.bind (run row17503Orientation.signs 8 0x938142a04310a28591844381408184a082a0a2856052408184a082a0a25050a8a08140818031))).map Grid.toRows)
private def box17503_2_gram649_run0 : Option (Grid 11) := box17503_2_gram649_run0Rows.map Grid.ofRows
private theorem box17503_2_gram649_run0_eq : (box17503_2_gram647_right.bind (run row17503Orientation.signs 8 0x938142a04310a28591844381408184a082a0a2856052408184a082a0a25050a8a08140818031)) = box17503_2_gram649_run0 := by decide +kernel

private def box17503_2_gram649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram649_run0.bind (run row17503Orientation.signs 8 0x938142a04310a28591844381408184a082a0a2856052))).map Grid.toRows)
private def box17503_2_gram649_run8 : Option (Grid 11) := box17503_2_gram649_run8Rows.map Grid.ofRows
private theorem box17503_2_gram649_run8_eq : (box17503_2_gram649_run0.bind (run row17503Orientation.signs 8 0x938142a04310a28591844381408184a082a0a2856052)) = box17503_2_gram649_run8 := by decide +kernel

private def box17503_2_gram649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram649_run8.bind (run row17503Orientation.signs 3 0x938142a04310))).map Grid.toRows)
private def box17503_2_gram649_run16 : Option (Grid 11) := box17503_2_gram649_run16Rows.map Grid.ofRows
private theorem box17503_2_gram649_run16_eq : (box17503_2_gram649_run8.bind (run row17503Orientation.signs 3 0x938142a04310)) = box17503_2_gram649_run16 := by decide +kernel

private theorem box17503_2_gram649_run : box17503_2_gram647_right.bind (run row17503Orientation.signs 19 0x938142a04310a28591844381408184a082a0a2856052408184a082a0a25050a8a08140818031) = box17503_2_gram649_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x938142a04310a28591844381408184a082a0a2856052408184a082a0a25050a8a08140818031 box17503_2_gram649_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x938142a04310a28591844381408184a082a0a2856052 box17503_2_gram649_run8_eq (box17503_2_gram649_run16_eq))

private def box17503_2_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram649_run16 0 0 1 10 (182595846254938) false).map Grid.toRows)
private def box17503_2_gram649_left : Option (Grid 11) := box17503_2_gram649_leftRows.map Grid.ofRows
private theorem box17503_2_gram649_left_eq : splitChild? row17503Orientation.signs box17503_2_gram649_run16 0 0 1 10 (182595846254938) false = box17503_2_gram649_left := by decide +kernel

private def box17503_2_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram649_run16 0 0 1 10 (182595846254938) true).map Grid.toRows)
private def box17503_2_gram649_right : Option (Grid 11) := box17503_2_gram649_rightRows.map Grid.ofRows
private theorem box17503_2_gram649_right_eq : splitChild? row17503Orientation.signs box17503_2_gram649_run16 0 0 1 10 (182595846254938) true = box17503_2_gram649_right := by decide +kernel

private def box17503_2_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram649_left.bind (run row17503Orientation.signs 8 0xa2404298a28592a1a98184a082a0918484a140a1a08121a0))).map Grid.toRows)
private def box17503_2_gram650_run0 : Option (Grid 11) := box17503_2_gram650_run0Rows.map Grid.ofRows
private theorem box17503_2_gram650_run0_eq : (box17503_2_gram649_left.bind (run row17503Orientation.signs 8 0xa2404298a28592a1a98184a082a0918484a140a1a08121a0)) = box17503_2_gram650_run0 := by decide +kernel

private def box17503_2_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram650_run0.bind (run row17503Orientation.signs 4 0xa2404298a28592a1))).map Grid.toRows)
private def box17503_2_gram650_run8 : Option (Grid 11) := box17503_2_gram650_run8Rows.map Grid.ofRows
private theorem box17503_2_gram650_run8_eq : (box17503_2_gram650_run0.bind (run row17503Orientation.signs 4 0xa2404298a28592a1)) = box17503_2_gram650_run8 := by decide +kernel

private theorem box17503_2_gram650_run : box17503_2_gram649_left.bind (run row17503Orientation.signs 12 0xa2404298a28592a1a98184a082a0918484a140a1a08121a0) = box17503_2_gram650_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa2404298a28592a1a98184a082a0918484a140a1a08121a0 box17503_2_gram650_run0_eq (box17503_2_gram650_run8_eq)

def box17503_2_gram650 : Tree 11 := .close 12 0xa2404298a28592a1a98184a082a0918484a140a1a08121a0
private theorem box17503_2_gram650_checked : box17503_2_gram650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram649_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram650_run (by decide +kernel)

private def box17503_2_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram649_right.bind (run row17503Orientation.signs 8 0xa142213032a993a8429692a3a94393a29381a980324064204296a285928591849543906243819081904184a054a082a042a032a06420a310431053a850a840a1a341a041))).map Grid.toRows)
private def box17503_2_gram651_run0 : Option (Grid 11) := box17503_2_gram651_run0Rows.map Grid.ofRows
private theorem box17503_2_gram651_run0_eq : (box17503_2_gram649_right.bind (run row17503Orientation.signs 8 0xa142213032a993a8429692a3a94393a29381a980324064204296a285928591849543906243819081904184a054a082a042a032a06420a310431053a850a840a1a341a041)) = box17503_2_gram651_run0 := by decide +kernel

private def box17503_2_gram651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram651_run0.bind (run row17503Orientation.signs 8 0xa142213032a993a8429692a3a94393a29381a980324064204296a285928591849543906243819081904184a054a082a042a032a0))).map Grid.toRows)
private def box17503_2_gram651_run8 : Option (Grid 11) := box17503_2_gram651_run8Rows.map Grid.ofRows
private theorem box17503_2_gram651_run8_eq : (box17503_2_gram651_run0.bind (run row17503Orientation.signs 8 0xa142213032a993a8429692a3a94393a29381a980324064204296a285928591849543906243819081904184a054a082a042a032a0)) = box17503_2_gram651_run8 := by decide +kernel

private def box17503_2_gram651_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram651_run8.bind (run row17503Orientation.signs 8 0xa142213032a993a8429692a3a94393a29381a980324064204296a2859285918495439062))).map Grid.toRows)
private def box17503_2_gram651_run16 : Option (Grid 11) := box17503_2_gram651_run16Rows.map Grid.ofRows
private theorem box17503_2_gram651_run16_eq : (box17503_2_gram651_run8.bind (run row17503Orientation.signs 8 0xa142213032a993a8429692a3a94393a29381a980324064204296a2859285918495439062)) = box17503_2_gram651_run16 := by decide +kernel

private def box17503_2_gram651_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram651_run16.bind (run row17503Orientation.signs 8 0xa142213032a993a8429692a3a94393a29381a980))).map Grid.toRows)
private def box17503_2_gram651_run24 : Option (Grid 11) := box17503_2_gram651_run24Rows.map Grid.ofRows
private theorem box17503_2_gram651_run24_eq : (box17503_2_gram651_run16.bind (run row17503Orientation.signs 8 0xa142213032a993a8429692a3a94393a29381a980)) = box17503_2_gram651_run24 := by decide +kernel

private def box17503_2_gram651_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram651_run24.bind (run row17503Orientation.signs 2 0xa1422130))).map Grid.toRows)
private def box17503_2_gram651_run32 : Option (Grid 11) := box17503_2_gram651_run32Rows.map Grid.ofRows
private theorem box17503_2_gram651_run32_eq : (box17503_2_gram651_run24.bind (run row17503Orientation.signs 2 0xa1422130)) = box17503_2_gram651_run32 := by decide +kernel

private theorem box17503_2_gram651_run : box17503_2_gram649_right.bind (run row17503Orientation.signs 34 0xa142213032a993a8429692a3a94393a29381a980324064204296a285928591849543906243819081904184a054a082a042a032a06420a310431053a850a840a1a341a041) = box17503_2_gram651_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa142213032a993a8429692a3a94393a29381a980324064204296a285928591849543906243819081904184a054a082a042a032a06420a310431053a850a840a1a341a041 box17503_2_gram651_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa142213032a993a8429692a3a94393a29381a980324064204296a285928591849543906243819081904184a054a082a042a032a0 box17503_2_gram651_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa142213032a993a8429692a3a94393a29381a980324064204296a2859285918495439062 box17503_2_gram651_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa142213032a993a8429692a3a94393a29381a980 box17503_2_gram651_run24_eq (box17503_2_gram651_run32_eq))))

def box17503_2_gram651 : Tree 11 := .close 34 0xa142213032a993a8429692a3a94393a29381a980324064204296a285928591849543906243819081904184a054a082a042a032a06420a310431053a850a840a1a341a041
private theorem box17503_2_gram651_checked : box17503_2_gram651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram649_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram651_run (by decide +kernel)

def box17503_2_gram649 : Tree 11 := .split 19 0x938142a04310a28591844381408184a082a0a2856052408184a082a0a25050a8a08140818031 1 10 (182595846254938) box17503_2_gram650 box17503_2_gram651
private theorem box17503_2_gram649_checked : box17503_2_gram649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram647_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram649_run box17503_2_gram649_left_eq box17503_2_gram649_right_eq box17503_2_gram650_checked box17503_2_gram651_checked

def box17503_2_gram647 : Tree 11 := .split 0 0x0 1 8 (70627492183612) box17503_2_gram648 box17503_2_gram649
private theorem box17503_2_gram647_checked : box17503_2_gram647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram646_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram647_run box17503_2_gram647_left_eq box17503_2_gram647_right_eq box17503_2_gram648_checked box17503_2_gram649_checked

private def box17503_2_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram646_right.bind (run row17503Orientation.signs 8 0x90629042603292819231403182a042a021a0a240324043104298928593849184908495438431403184a054a04310a28593819031403182a042a053a8a285938491846052438184a082a0a250a310431050a840a1a081))).map Grid.toRows)
private def box17503_2_gram652_run0 : Option (Grid 11) := box17503_2_gram652_run0Rows.map Grid.ofRows
private theorem box17503_2_gram652_run0_eq : (box17503_2_gram646_right.bind (run row17503Orientation.signs 8 0x90629042603292819231403182a042a021a0a240324043104298928593849184908495438431403184a054a04310a28593819031403182a042a053a8a285938491846052438184a082a0a250a310431050a840a1a081)) = box17503_2_gram652_run0 := by decide +kernel

private def box17503_2_gram652_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram652_run0.bind (run row17503Orientation.signs 8 0x90629042603292819231403182a042a021a0a240324043104298928593849184908495438431403184a054a04310a28593819031403182a042a053a8a2859384918460524381))).map Grid.toRows)
private def box17503_2_gram652_run8 : Option (Grid 11) := box17503_2_gram652_run8Rows.map Grid.ofRows
private theorem box17503_2_gram652_run8_eq : (box17503_2_gram652_run0.bind (run row17503Orientation.signs 8 0x90629042603292819231403182a042a021a0a240324043104298928593849184908495438431403184a054a04310a28593819031403182a042a053a8a2859384918460524381)) = box17503_2_gram652_run8 := by decide +kernel

private def box17503_2_gram652_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram652_run8.bind (run row17503Orientation.signs 8 0x90629042603292819231403182a042a021a0a240324043104298928593849184908495438431403184a054a04310a285938190314031))).map Grid.toRows)
private def box17503_2_gram652_run16 : Option (Grid 11) := box17503_2_gram652_run16Rows.map Grid.ofRows
private theorem box17503_2_gram652_run16_eq : (box17503_2_gram652_run8.bind (run row17503Orientation.signs 8 0x90629042603292819231403182a042a021a0a240324043104298928593849184908495438431403184a054a04310a285938190314031)) = box17503_2_gram652_run16 := by decide +kernel

private def box17503_2_gram652_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram652_run16.bind (run row17503Orientation.signs 8 0x90629042603292819231403182a042a021a0a240324043104298928593849184908495438431))).map Grid.toRows)
private def box17503_2_gram652_run24 : Option (Grid 11) := box17503_2_gram652_run24Rows.map Grid.ofRows
private theorem box17503_2_gram652_run24_eq : (box17503_2_gram652_run16.bind (run row17503Orientation.signs 8 0x90629042603292819231403182a042a021a0a240324043104298928593849184908495438431)) = box17503_2_gram652_run24 := by decide +kernel

private def box17503_2_gram652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram652_run24.bind (run row17503Orientation.signs 8 0x90629042603292819231403182a042a021a0a2403240))).map Grid.toRows)
private def box17503_2_gram652_run32 : Option (Grid 11) := box17503_2_gram652_run32Rows.map Grid.ofRows
private theorem box17503_2_gram652_run32_eq : (box17503_2_gram652_run24.bind (run row17503Orientation.signs 8 0x90629042603292819231403182a042a021a0a2403240)) = box17503_2_gram652_run32 := by decide +kernel

private def box17503_2_gram652_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram652_run32.bind (run row17503Orientation.signs 3 0x906290426032))).map Grid.toRows)
private def box17503_2_gram652_run40 : Option (Grid 11) := box17503_2_gram652_run40Rows.map Grid.ofRows
private theorem box17503_2_gram652_run40_eq : (box17503_2_gram652_run32.bind (run row17503Orientation.signs 3 0x906290426032)) = box17503_2_gram652_run40 := by decide +kernel

private theorem box17503_2_gram652_run : box17503_2_gram646_right.bind (run row17503Orientation.signs 43 0x90629042603292819231403182a042a021a0a240324043104298928593849184908495438431403184a054a04310a28593819031403182a042a053a8a285938491846052438184a082a0a250a310431050a840a1a081) = box17503_2_gram652_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x90629042603292819231403182a042a021a0a240324043104298928593849184908495438431403184a054a04310a28593819031403182a042a053a8a285938491846052438184a082a0a250a310431050a840a1a081 box17503_2_gram652_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x90629042603292819231403182a042a021a0a240324043104298928593849184908495438431403184a054a04310a28593819031403182a042a053a8a2859384918460524381 box17503_2_gram652_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x90629042603292819231403182a042a021a0a240324043104298928593849184908495438431403184a054a04310a285938190314031 box17503_2_gram652_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x90629042603292819231403182a042a021a0a240324043104298928593849184908495438431 box17503_2_gram652_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x90629042603292819231403182a042a021a0a2403240 box17503_2_gram652_run32_eq (box17503_2_gram652_run40_eq)))))

def box17503_2_gram652 : Tree 11 := .close 43 0x90629042603292819231403182a042a021a0a240324043104298928593849184908495438431403184a054a04310a28593819031403182a042a053a8a285938491846052438184a082a0a250a310431050a840a1a081
private theorem box17503_2_gram652_checked : box17503_2_gram652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram646_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram652_run (by decide +kernel)

def box17503_2_gram646 : Tree 11 := .split 1 0xa041 8 10 (-66392500394355) box17503_2_gram647 box17503_2_gram652
private theorem box17503_2_gram646_checked : box17503_2_gram646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram640_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram646_run box17503_2_gram646_left_eq box17503_2_gram646_right_eq box17503_2_gram647_checked box17503_2_gram652_checked

def box17503_2_gram640 : Tree 11 := .split 1 0x8031 1 10 (169684363381540) box17503_2_gram641 box17503_2_gram646
private theorem box17503_2_gram640_checked : box17503_2_gram640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram638_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram640_run box17503_2_gram640_left_eq box17503_2_gram640_right_eq box17503_2_gram641_checked box17503_2_gram646_checked

def box17503_2_gram638 : Tree 11 := .split 0 0x0 1 8 (45651524794667) box17503_2_gram639 box17503_2_gram640
private theorem box17503_2_gram638_checked : box17503_2_gram638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram637_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram638_run box17503_2_gram638_left_eq box17503_2_gram638_right_eq box17503_2_gram639_checked box17503_2_gram640_checked

private theorem box17503_2_gram653_run : box17503_2_gram637_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram637_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram637_right

private def box17503_2_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram637_right 0 0 1 8 (45651524794667) false).map Grid.toRows)
private def box17503_2_gram653_left : Option (Grid 11) := box17503_2_gram653_leftRows.map Grid.ofRows
private theorem box17503_2_gram653_left_eq : splitChild? row17503Orientation.signs box17503_2_gram637_right 0 0 1 8 (45651524794667) false = box17503_2_gram653_left := by decide +kernel

private def box17503_2_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram637_right 0 0 1 8 (45651524794667) true).map Grid.toRows)
private def box17503_2_gram653_right : Option (Grid 11) := box17503_2_gram653_rightRows.map Grid.ofRows
private theorem box17503_2_gram653_right_eq : splitChild? row17503Orientation.signs box17503_2_gram637_right 0 0 1 8 (45651524794667) true = box17503_2_gram653_right := by decide +kernel

private def box17503_2_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram653_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081))).map Grid.toRows)
private def box17503_2_gram654_run0 : Option (Grid 11) := box17503_2_gram654_run0Rows.map Grid.ofRows
private theorem box17503_2_gram654_run0_eq : (box17503_2_gram653_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081)) = box17503_2_gram654_run0 := by decide +kernel

private theorem box17503_2_gram654_run : box17503_2_gram653_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081) = box17503_2_gram654_run0 :=
  box17503_2_gram654_run0_eq

def box17503_2_gram654 : Tree 11 := .close 4 0xa180a14040a1a081
private theorem box17503_2_gram654_checked : box17503_2_gram654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram653_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram654_run (by decide +kernel)

private def box17503_2_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram653_right.bind (run row17503Orientation.signs 8 0x8041403184a04381a081a041804184a0a180a1404310a0418041403184a0a18043104381408184a040a1a0818031))).map Grid.toRows)
private def box17503_2_gram655_run0 : Option (Grid 11) := box17503_2_gram655_run0Rows.map Grid.ofRows
private theorem box17503_2_gram655_run0_eq : (box17503_2_gram653_right.bind (run row17503Orientation.signs 8 0x8041403184a04381a081a041804184a0a180a1404310a0418041403184a0a18043104381408184a040a1a0818031)) = box17503_2_gram655_run0 := by decide +kernel

private def box17503_2_gram655_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram655_run0.bind (run row17503Orientation.signs 8 0x8041403184a04381a081a041804184a0a180a1404310a0418041403184a0))).map Grid.toRows)
private def box17503_2_gram655_run8 : Option (Grid 11) := box17503_2_gram655_run8Rows.map Grid.ofRows
private theorem box17503_2_gram655_run8_eq : (box17503_2_gram655_run0.bind (run row17503Orientation.signs 8 0x8041403184a04381a081a041804184a0a180a1404310a0418041403184a0)) = box17503_2_gram655_run8 := by decide +kernel

private def box17503_2_gram655_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram655_run8.bind (run row17503Orientation.signs 7 0x8041403184a04381a081a0418041))).map Grid.toRows)
private def box17503_2_gram655_run16 : Option (Grid 11) := box17503_2_gram655_run16Rows.map Grid.ofRows
private theorem box17503_2_gram655_run16_eq : (box17503_2_gram655_run8.bind (run row17503Orientation.signs 7 0x8041403184a04381a081a0418041)) = box17503_2_gram655_run16 := by decide +kernel

private theorem box17503_2_gram655_run : box17503_2_gram653_right.bind (run row17503Orientation.signs 23 0x8041403184a04381a081a041804184a0a180a1404310a0418041403184a0a18043104381408184a040a1a0818031) = box17503_2_gram655_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8041403184a04381a081a041804184a0a180a1404310a0418041403184a0a18043104381408184a040a1a0818031 box17503_2_gram655_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8041403184a04381a081a041804184a0a180a1404310a0418041403184a0 box17503_2_gram655_run8_eq (box17503_2_gram655_run16_eq))

def box17503_2_gram655 : Tree 11 := .close 23 0x8041403184a04381a081a041804184a0a180a1404310a0418041403184a0a18043104381408184a040a1a0818031
private theorem box17503_2_gram655_checked : box17503_2_gram655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram653_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram655_run (by decide +kernel)

def box17503_2_gram653 : Tree 11 := .split 0 0x0 1 8 (45651524794667) box17503_2_gram654 box17503_2_gram655
private theorem box17503_2_gram653_checked : box17503_2_gram653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram637_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram653_run box17503_2_gram653_left_eq box17503_2_gram653_right_eq box17503_2_gram654_checked box17503_2_gram655_checked

def box17503_2_gram637 : Tree 11 := .split 2 0x91a4a041 8 10 (-40569534647558) box17503_2_gram638 box17503_2_gram653
private theorem box17503_2_gram637_checked : box17503_2_gram637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram625_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram637_run box17503_2_gram637_left_eq box17503_2_gram637_right_eq box17503_2_gram638_checked box17503_2_gram653_checked

def box17503_2_gram625 : Tree 11 := .split 1 0x8731 1 10 (143861397634743) box17503_2_gram626 box17503_2_gram637
theorem box17503_2_gram625_checked : box17503_2_gram625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram624_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram625_run box17503_2_gram625_left_eq box17503_2_gram625_right_eq box17503_2_gram626_checked box17503_2_gram637_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
