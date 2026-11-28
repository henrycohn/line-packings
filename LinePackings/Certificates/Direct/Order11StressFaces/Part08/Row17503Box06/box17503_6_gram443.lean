module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram442_left.bind (run row17503Orientation.signs 5 0x91a44031438170818731))).map Grid.toRows)
private def box17503_6_gram443_run0 : Option (Grid 11) := box17503_6_gram443_run0Rows.map Grid.ofRows
private theorem box17503_6_gram443_run0_eq : (box17503_6_gram442_left.bind (run row17503Orientation.signs 5 0x91a44031438170818731)) = box17503_6_gram443_run0 := by decide +kernel

private theorem box17503_6_gram443_run : box17503_6_gram442_left.bind (run row17503Orientation.signs 5 0x91a44031438170818731) = box17503_6_gram443_run0 :=
  box17503_6_gram443_run0_eq

private def box17503_6_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram443_run0 0 0 1 10 (171787356780042) false).map Grid.toRows)
private def box17503_6_gram443_left : Option (Grid 11) := box17503_6_gram443_leftRows.map Grid.ofRows
private theorem box17503_6_gram443_left_eq : splitChild? row17503Orientation.signs box17503_6_gram443_run0 0 0 1 10 (171787356780042) false = box17503_6_gram443_left := by decide +kernel

private def box17503_6_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram443_run0 0 0 1 10 (171787356780042) true).map Grid.toRows)
private def box17503_6_gram443_right : Option (Grid 11) := box17503_6_gram443_rightRows.map Grid.ofRows
private theorem box17503_6_gram443_right_eq : splitChild? row17503Orientation.signs box17503_6_gram443_run0 0 0 1 10 (171787356780042) true = box17503_6_gram443_right := by decide +kernel

private def box17503_6_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram443_left.bind (run row17503Orientation.signs 6 0x90414031431091a484a1a071))).map Grid.toRows)
private def box17503_6_gram444_run0 : Option (Grid 11) := box17503_6_gram444_run0Rows.map Grid.ofRows
private theorem box17503_6_gram444_run0_eq : (box17503_6_gram443_left.bind (run row17503Orientation.signs 6 0x90414031431091a484a1a071)) = box17503_6_gram444_run0 := by decide +kernel

private theorem box17503_6_gram444_run : box17503_6_gram443_left.bind (run row17503Orientation.signs 6 0x90414031431091a484a1a071) = box17503_6_gram444_run0 :=
  box17503_6_gram444_run0_eq

private def box17503_6_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram444_run0 0 0 8 10 (-120908491555489) false).map Grid.toRows)
private def box17503_6_gram444_left : Option (Grid 11) := box17503_6_gram444_leftRows.map Grid.ofRows
private theorem box17503_6_gram444_left_eq : splitChild? row17503Orientation.signs box17503_6_gram444_run0 0 0 8 10 (-120908491555489) false = box17503_6_gram444_left := by decide +kernel

private def box17503_6_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram444_run0 0 0 8 10 (-120908491555489) true).map Grid.toRows)
private def box17503_6_gram444_right : Option (Grid 11) := box17503_6_gram444_rightRows.map Grid.ofRows
private theorem box17503_6_gram444_right_eq : splitChild? row17503Orientation.signs box17503_6_gram444_run0 0 0 8 10 (-120908491555489) true = box17503_6_gram444_right := by decide +kernel

private def box17503_6_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram444_left.bind (run row17503Orientation.signs 6 0x431084314031431082a5a285))).map Grid.toRows)
private def box17503_6_gram445_run0 : Option (Grid 11) := box17503_6_gram445_run0Rows.map Grid.ofRows
private theorem box17503_6_gram445_run0_eq : (box17503_6_gram444_left.bind (run row17503Orientation.signs 6 0x431084314031431082a5a285)) = box17503_6_gram445_run0 := by decide +kernel

private theorem box17503_6_gram445_run : box17503_6_gram444_left.bind (run row17503Orientation.signs 6 0x431084314031431082a5a285) = box17503_6_gram445_run0 :=
  box17503_6_gram445_run0_eq

private def box17503_6_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram445_run0 0 0 1 8 (24721068510642) false).map Grid.toRows)
private def box17503_6_gram445_left : Option (Grid 11) := box17503_6_gram445_leftRows.map Grid.ofRows
private theorem box17503_6_gram445_left_eq : splitChild? row17503Orientation.signs box17503_6_gram445_run0 0 0 1 8 (24721068510642) false = box17503_6_gram445_left := by decide +kernel

private def box17503_6_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram445_run0 0 0 1 8 (24721068510642) true).map Grid.toRows)
private def box17503_6_gram445_right : Option (Grid 11) := box17503_6_gram445_rightRows.map Grid.ofRows
private theorem box17503_6_gram445_right_eq : splitChild? row17503Orientation.signs box17503_6_gram445_run0 0 0 1 8 (24721068510642) true = box17503_6_gram445_right := by decide +kernel

private def box17503_6_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram445_left.bind (run row17503Orientation.signs 8 0x843184a0431080a1a081408180418431))).map Grid.toRows)
private def box17503_6_gram446_run0 : Option (Grid 11) := box17503_6_gram446_run0Rows.map Grid.ofRows
private theorem box17503_6_gram446_run0_eq : (box17503_6_gram445_left.bind (run row17503Orientation.signs 8 0x843184a0431080a1a081408180418431)) = box17503_6_gram446_run0 := by decide +kernel

private theorem box17503_6_gram446_run : box17503_6_gram445_left.bind (run row17503Orientation.signs 8 0x843184a0431080a1a081408180418431) = box17503_6_gram446_run0 :=
  box17503_6_gram446_run0_eq

def box17503_6_gram446 : Tree 11 := .close 8 0x843184a0431080a1a081408180418431
private theorem box17503_6_gram446_checked : box17503_6_gram446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram445_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram446_run (by decide +kernel)

private def box17503_6_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram445_right.bind (run row17503Orientation.signs 8 0xa940a9209076a28592a4908460524281408184a082a042a0a98050a89781a081408180312180))).map Grid.toRows)
private def box17503_6_gram447_run0 : Option (Grid 11) := box17503_6_gram447_run0Rows.map Grid.ofRows
private theorem box17503_6_gram447_run0_eq : (box17503_6_gram445_right.bind (run row17503Orientation.signs 8 0xa940a9209076a28592a4908460524281408184a082a042a0a98050a89781a081408180312180)) = box17503_6_gram447_run0 := by decide +kernel

private def box17503_6_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram447_run0.bind (run row17503Orientation.signs 8 0xa940a9209076a28592a4908460524281408184a082a0))).map Grid.toRows)
private def box17503_6_gram447_run8 : Option (Grid 11) := box17503_6_gram447_run8Rows.map Grid.ofRows
private theorem box17503_6_gram447_run8_eq : (box17503_6_gram447_run0.bind (run row17503Orientation.signs 8 0xa940a9209076a28592a4908460524281408184a082a0)) = box17503_6_gram447_run8 := by decide +kernel

private def box17503_6_gram447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram447_run8.bind (run row17503Orientation.signs 3 0xa940a9209076))).map Grid.toRows)
private def box17503_6_gram447_run16 : Option (Grid 11) := box17503_6_gram447_run16Rows.map Grid.ofRows
private theorem box17503_6_gram447_run16_eq : (box17503_6_gram447_run8.bind (run row17503Orientation.signs 3 0xa940a9209076)) = box17503_6_gram447_run16 := by decide +kernel

private theorem box17503_6_gram447_run : box17503_6_gram445_right.bind (run row17503Orientation.signs 19 0xa940a9209076a28592a4908460524281408184a082a042a0a98050a89781a081408180312180) = box17503_6_gram447_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa940a9209076a28592a4908460524281408184a082a042a0a98050a89781a081408180312180 box17503_6_gram447_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa940a9209076a28592a4908460524281408184a082a0 box17503_6_gram447_run8_eq (box17503_6_gram447_run16_eq))

def box17503_6_gram447 : Tree 11 := .close 19 0xa940a9209076a28592a4908460524281408184a082a042a0a98050a89781a081408180312180
private theorem box17503_6_gram447_checked : box17503_6_gram447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram445_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram447_run (by decide +kernel)

def box17503_6_gram445 : Tree 11 := .split 6 0x431084314031431082a5a285 1 8 (24721068510642) box17503_6_gram446 box17503_6_gram447
private theorem box17503_6_gram445_checked : box17503_6_gram445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram444_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram445_run box17503_6_gram445_left_eq box17503_6_gram445_right_eq box17503_6_gram446_checked box17503_6_gram447_checked

private def box17503_6_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram444_right.bind (run row17503Orientation.signs 8 0x43104098907670a47483605297814381a08140818041843184a081a0a140431050a880a140a1a081))).map Grid.toRows)
private def box17503_6_gram448_run0 : Option (Grid 11) := box17503_6_gram448_run0Rows.map Grid.ofRows
private theorem box17503_6_gram448_run0_eq : (box17503_6_gram444_right.bind (run row17503Orientation.signs 8 0x43104098907670a47483605297814381a08140818041843184a081a0a140431050a880a140a1a081)) = box17503_6_gram448_run0 := by decide +kernel

private def box17503_6_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram448_run0.bind (run row17503Orientation.signs 8 0x43104098907670a47483605297814381a081408180418431))).map Grid.toRows)
private def box17503_6_gram448_run8 : Option (Grid 11) := box17503_6_gram448_run8Rows.map Grid.ofRows
private theorem box17503_6_gram448_run8_eq : (box17503_6_gram448_run0.bind (run row17503Orientation.signs 8 0x43104098907670a47483605297814381a081408180418431)) = box17503_6_gram448_run8 := by decide +kernel

private def box17503_6_gram448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram448_run8.bind (run row17503Orientation.signs 4 0x43104098907670a4))).map Grid.toRows)
private def box17503_6_gram448_run16 : Option (Grid 11) := box17503_6_gram448_run16Rows.map Grid.ofRows
private theorem box17503_6_gram448_run16_eq : (box17503_6_gram448_run8.bind (run row17503Orientation.signs 4 0x43104098907670a4)) = box17503_6_gram448_run16 := by decide +kernel

private theorem box17503_6_gram448_run : box17503_6_gram444_right.bind (run row17503Orientation.signs 20 0x43104098907670a47483605297814381a08140818041843184a081a0a140431050a880a140a1a081) = box17503_6_gram448_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x43104098907670a47483605297814381a08140818041843184a081a0a140431050a880a140a1a081 box17503_6_gram448_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x43104098907670a47483605297814381a081408180418431 box17503_6_gram448_run8_eq (box17503_6_gram448_run16_eq))

def box17503_6_gram448 : Tree 11 := .close 20 0x43104098907670a47483605297814381a08140818041843184a081a0a140431050a880a140a1a081
private theorem box17503_6_gram448_checked : box17503_6_gram448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram444_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram448_run (by decide +kernel)

def box17503_6_gram444 : Tree 11 := .split 6 0x90414031431091a484a1a071 8 10 (-120908491555489) box17503_6_gram445 box17503_6_gram448
private theorem box17503_6_gram444_checked : box17503_6_gram444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram443_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram444_run box17503_6_gram444_left_eq box17503_6_gram444_right_eq box17503_6_gram445_checked box17503_6_gram448_checked

private def box17503_6_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram443_right.bind (run row17503Orientation.signs 8 0x90418431431091a44031a9804310a071a341a041904140314310))).map Grid.toRows)
private def box17503_6_gram449_run0 : Option (Grid 11) := box17503_6_gram449_run0Rows.map Grid.ofRows
private theorem box17503_6_gram449_run0_eq : (box17503_6_gram443_right.bind (run row17503Orientation.signs 8 0x90418431431091a44031a9804310a071a341a041904140314310)) = box17503_6_gram449_run0 := by decide +kernel

private def box17503_6_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram449_run0.bind (run row17503Orientation.signs 5 0x90418431431091a44031))).map Grid.toRows)
private def box17503_6_gram449_run8 : Option (Grid 11) := box17503_6_gram449_run8Rows.map Grid.ofRows
private theorem box17503_6_gram449_run8_eq : (box17503_6_gram449_run0.bind (run row17503Orientation.signs 5 0x90418431431091a44031)) = box17503_6_gram449_run8 := by decide +kernel

private theorem box17503_6_gram449_run : box17503_6_gram443_right.bind (run row17503Orientation.signs 13 0x90418431431091a44031a9804310a071a341a041904140314310) = box17503_6_gram449_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x90418431431091a44031a9804310a071a341a041904140314310 box17503_6_gram449_run0_eq (box17503_6_gram449_run8_eq)

private def box17503_6_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram449_run8 0 0 8 10 (-120908491555489) false).map Grid.toRows)
private def box17503_6_gram449_left : Option (Grid 11) := box17503_6_gram449_leftRows.map Grid.ofRows
private theorem box17503_6_gram449_left_eq : splitChild? row17503Orientation.signs box17503_6_gram449_run8 0 0 8 10 (-120908491555489) false = box17503_6_gram449_left := by decide +kernel

private def box17503_6_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram449_run8 0 0 8 10 (-120908491555489) true).map Grid.toRows)
private def box17503_6_gram449_right : Option (Grid 11) := box17503_6_gram449_rightRows.map Grid.ofRows
private theorem box17503_6_gram449_right_eq : splitChild? row17503Orientation.signs box17503_6_gram449_run8 0 0 8 10 (-120908491555489) true = box17503_6_gram449_right := by decide +kernel

private def box17503_6_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram449_left.bind (run row17503Orientation.signs 8 0x908191a46194a9805073908175a853a882a5a28591a4a980))).map Grid.toRows)
private def box17503_6_gram450_run0 : Option (Grid 11) := box17503_6_gram450_run0Rows.map Grid.ofRows
private theorem box17503_6_gram450_run0_eq : (box17503_6_gram449_left.bind (run row17503Orientation.signs 8 0x908191a46194a9805073908175a853a882a5a28591a4a980)) = box17503_6_gram450_run0 := by decide +kernel

private def box17503_6_gram450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram450_run0.bind (run row17503Orientation.signs 4 0x908191a46194a980))).map Grid.toRows)
private def box17503_6_gram450_run8 : Option (Grid 11) := box17503_6_gram450_run8Rows.map Grid.ofRows
private theorem box17503_6_gram450_run8_eq : (box17503_6_gram450_run0.bind (run row17503Orientation.signs 4 0x908191a46194a980)) = box17503_6_gram450_run8 := by decide +kernel

private theorem box17503_6_gram450_run : box17503_6_gram449_left.bind (run row17503Orientation.signs 12 0x908191a46194a9805073908175a853a882a5a28591a4a980) = box17503_6_gram450_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x908191a46194a9805073908175a853a882a5a28591a4a980 box17503_6_gram450_run0_eq (box17503_6_gram450_run8_eq)

private def box17503_6_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram450_run8 0 0 1 8 (24721068510642) false).map Grid.toRows)
private def box17503_6_gram450_left : Option (Grid 11) := box17503_6_gram450_leftRows.map Grid.ofRows
private theorem box17503_6_gram450_left_eq : splitChild? row17503Orientation.signs box17503_6_gram450_run8 0 0 1 8 (24721068510642) false = box17503_6_gram450_left := by decide +kernel

private def box17503_6_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram450_run8 0 0 1 8 (24721068510642) true).map Grid.toRows)
private def box17503_6_gram450_right : Option (Grid 11) := box17503_6_gram450_rightRows.map Grid.ofRows
private theorem box17503_6_gram450_right_eq : splitChild? row17503Orientation.signs box17503_6_gram450_run8 0 0 1 8 (24721068510642) true = box17503_6_gram450_right := by decide +kernel

private def box17503_6_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram450_left.bind (run row17503Orientation.signs 6 0x10838041403184a04381a081))).map Grid.toRows)
private def box17503_6_gram451_run0 : Option (Grid 11) := box17503_6_gram451_run0Rows.map Grid.ofRows
private theorem box17503_6_gram451_run0_eq : (box17503_6_gram450_left.bind (run row17503Orientation.signs 6 0x10838041403184a04381a081)) = box17503_6_gram451_run0 := by decide +kernel

private theorem box17503_6_gram451_run : box17503_6_gram450_left.bind (run row17503Orientation.signs 6 0x10838041403184a04381a081) = box17503_6_gram451_run0 :=
  box17503_6_gram451_run0_eq

def box17503_6_gram451 : Tree 11 := .close 6 0x10838041403184a04381a081
private theorem box17503_6_gram451_checked : box17503_6_gram451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram450_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram451_run (by decide +kernel)

private def box17503_6_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram450_right.bind (run row17503Orientation.signs 8 0x8420841042964096609490626052928190814081843184a082a042a06480431050a891a46084a2536052a081408186719271a0718431a980218061204310321050a891a49781a3819081708140818031a9802180))).map Grid.toRows)
private def box17503_6_gram452_run0 : Option (Grid 11) := box17503_6_gram452_run0Rows.map Grid.ofRows
private theorem box17503_6_gram452_run0_eq : (box17503_6_gram450_right.bind (run row17503Orientation.signs 8 0x8420841042964096609490626052928190814081843184a082a042a06480431050a891a46084a2536052a081408186719271a0718431a980218061204310321050a891a49781a3819081708140818031a9802180)) = box17503_6_gram452_run0 := by decide +kernel

private def box17503_6_gram452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram452_run0.bind (run row17503Orientation.signs 8 0x8420841042964096609490626052928190814081843184a082a042a06480431050a891a46084a2536052a081408186719271a0718431a980218061204310321050a891a4))).map Grid.toRows)
private def box17503_6_gram452_run8 : Option (Grid 11) := box17503_6_gram452_run8Rows.map Grid.ofRows
private theorem box17503_6_gram452_run8_eq : (box17503_6_gram452_run0.bind (run row17503Orientation.signs 8 0x8420841042964096609490626052928190814081843184a082a042a06480431050a891a46084a2536052a081408186719271a0718431a980218061204310321050a891a4)) = box17503_6_gram452_run8 := by decide +kernel

private def box17503_6_gram452_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram452_run8.bind (run row17503Orientation.signs 8 0x8420841042964096609490626052928190814081843184a082a042a06480431050a891a46084a2536052a081408186719271a071))).map Grid.toRows)
private def box17503_6_gram452_run16 : Option (Grid 11) := box17503_6_gram452_run16Rows.map Grid.ofRows
private theorem box17503_6_gram452_run16_eq : (box17503_6_gram452_run8.bind (run row17503Orientation.signs 8 0x8420841042964096609490626052928190814081843184a082a042a06480431050a891a46084a2536052a081408186719271a071)) = box17503_6_gram452_run16 := by decide +kernel

private def box17503_6_gram452_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram452_run16.bind (run row17503Orientation.signs 8 0x8420841042964096609490626052928190814081843184a082a042a06480431050a891a4))).map Grid.toRows)
private def box17503_6_gram452_run24 : Option (Grid 11) := box17503_6_gram452_run24Rows.map Grid.ofRows
private theorem box17503_6_gram452_run24_eq : (box17503_6_gram452_run16.bind (run row17503Orientation.signs 8 0x8420841042964096609490626052928190814081843184a082a042a06480431050a891a4)) = box17503_6_gram452_run24 := by decide +kernel

private def box17503_6_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram452_run24.bind (run row17503Orientation.signs 8 0x8420841042964096609490626052928190814081))).map Grid.toRows)
private def box17503_6_gram452_run32 : Option (Grid 11) := box17503_6_gram452_run32Rows.map Grid.ofRows
private theorem box17503_6_gram452_run32_eq : (box17503_6_gram452_run24.bind (run row17503Orientation.signs 8 0x8420841042964096609490626052928190814081)) = box17503_6_gram452_run32 := by decide +kernel

private def box17503_6_gram452_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram452_run32.bind (run row17503Orientation.signs 2 0x84208410))).map Grid.toRows)
private def box17503_6_gram452_run40 : Option (Grid 11) := box17503_6_gram452_run40Rows.map Grid.ofRows
private theorem box17503_6_gram452_run40_eq : (box17503_6_gram452_run32.bind (run row17503Orientation.signs 2 0x84208410)) = box17503_6_gram452_run40 := by decide +kernel

private theorem box17503_6_gram452_run : box17503_6_gram450_right.bind (run row17503Orientation.signs 42 0x8420841042964096609490626052928190814081843184a082a042a06480431050a891a46084a2536052a081408186719271a0718431a980218061204310321050a891a49781a3819081708140818031a9802180) = box17503_6_gram452_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x8420841042964096609490626052928190814081843184a082a042a06480431050a891a46084a2536052a081408186719271a0718431a980218061204310321050a891a49781a3819081708140818031a9802180 box17503_6_gram452_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x8420841042964096609490626052928190814081843184a082a042a06480431050a891a46084a2536052a081408186719271a0718431a980218061204310321050a891a4 box17503_6_gram452_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x8420841042964096609490626052928190814081843184a082a042a06480431050a891a46084a2536052a081408186719271a071 box17503_6_gram452_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x8420841042964096609490626052928190814081843184a082a042a06480431050a891a4 box17503_6_gram452_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x8420841042964096609490626052928190814081 box17503_6_gram452_run32_eq (box17503_6_gram452_run40_eq)))))

def box17503_6_gram452 : Tree 11 := .close 42 0x8420841042964096609490626052928190814081843184a082a042a06480431050a891a46084a2536052a081408186719271a0718431a980218061204310321050a891a49781a3819081708140818031a9802180
private theorem box17503_6_gram452_checked : box17503_6_gram452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram450_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram452_run (by decide +kernel)

def box17503_6_gram450 : Tree 11 := .split 12 0x908191a46194a9805073908175a853a882a5a28591a4a980 1 8 (24721068510642) box17503_6_gram451 box17503_6_gram452
private theorem box17503_6_gram450_checked : box17503_6_gram450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram449_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram450_run box17503_6_gram450_left_eq box17503_6_gram450_right_eq box17503_6_gram451_checked box17503_6_gram452_checked

private def box17503_6_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram449_right.bind (run row17503Orientation.signs 8 0x908290628291928190816081867180419231403184a082a021a06120a28561949384918482a3a25360524381a0818041843184a032a0a250a310431053a850a840a1a081))).map Grid.toRows)
private def box17503_6_gram453_run0 : Option (Grid 11) := box17503_6_gram453_run0Rows.map Grid.ofRows
private theorem box17503_6_gram453_run0_eq : (box17503_6_gram449_right.bind (run row17503Orientation.signs 8 0x908290628291928190816081867180419231403184a082a021a06120a28561949384918482a3a25360524381a0818041843184a032a0a250a310431053a850a840a1a081)) = box17503_6_gram453_run0 := by decide +kernel

private def box17503_6_gram453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram453_run0.bind (run row17503Orientation.signs 8 0x908290628291928190816081867180419231403184a082a021a06120a28561949384918482a3a25360524381a0818041843184a0))).map Grid.toRows)
private def box17503_6_gram453_run8 : Option (Grid 11) := box17503_6_gram453_run8Rows.map Grid.ofRows
private theorem box17503_6_gram453_run8_eq : (box17503_6_gram453_run0.bind (run row17503Orientation.signs 8 0x908290628291928190816081867180419231403184a082a021a06120a28561949384918482a3a25360524381a0818041843184a0)) = box17503_6_gram453_run8 := by decide +kernel

private def box17503_6_gram453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram453_run8.bind (run row17503Orientation.signs 8 0x908290628291928190816081867180419231403184a082a021a06120a285619493849184))).map Grid.toRows)
private def box17503_6_gram453_run16 : Option (Grid 11) := box17503_6_gram453_run16Rows.map Grid.ofRows
private theorem box17503_6_gram453_run16_eq : (box17503_6_gram453_run8.bind (run row17503Orientation.signs 8 0x908290628291928190816081867180419231403184a082a021a06120a285619493849184)) = box17503_6_gram453_run16 := by decide +kernel

private def box17503_6_gram453_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram453_run16.bind (run row17503Orientation.signs 8 0x9082906282919281908160818671804192314031))).map Grid.toRows)
private def box17503_6_gram453_run24 : Option (Grid 11) := box17503_6_gram453_run24Rows.map Grid.ofRows
private theorem box17503_6_gram453_run24_eq : (box17503_6_gram453_run16.bind (run row17503Orientation.signs 8 0x9082906282919281908160818671804192314031)) = box17503_6_gram453_run24 := by decide +kernel

private def box17503_6_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram453_run24.bind (run row17503Orientation.signs 2 0x90829062))).map Grid.toRows)
private def box17503_6_gram453_run32 : Option (Grid 11) := box17503_6_gram453_run32Rows.map Grid.ofRows
private theorem box17503_6_gram453_run32_eq : (box17503_6_gram453_run24.bind (run row17503Orientation.signs 2 0x90829062)) = box17503_6_gram453_run32 := by decide +kernel

private theorem box17503_6_gram453_run : box17503_6_gram449_right.bind (run row17503Orientation.signs 34 0x908290628291928190816081867180419231403184a082a021a06120a28561949384918482a3a25360524381a0818041843184a032a0a250a310431053a850a840a1a081) = box17503_6_gram453_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x908290628291928190816081867180419231403184a082a021a06120a28561949384918482a3a25360524381a0818041843184a032a0a250a310431053a850a840a1a081 box17503_6_gram453_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x908290628291928190816081867180419231403184a082a021a06120a28561949384918482a3a25360524381a0818041843184a0 box17503_6_gram453_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x908290628291928190816081867180419231403184a082a021a06120a285619493849184 box17503_6_gram453_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9082906282919281908160818671804192314031 box17503_6_gram453_run24_eq (box17503_6_gram453_run32_eq))))

def box17503_6_gram453 : Tree 11 := .close 34 0x908290628291928190816081867180419231403184a082a021a06120a28561949384918482a3a25360524381a0818041843184a032a0a250a310431053a850a840a1a081
private theorem box17503_6_gram453_checked : box17503_6_gram453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram449_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram453_run (by decide +kernel)

def box17503_6_gram449 : Tree 11 := .split 13 0x90418431431091a44031a9804310a071a341a041904140314310 8 10 (-120908491555489) box17503_6_gram450 box17503_6_gram453
private theorem box17503_6_gram449_checked : box17503_6_gram449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram443_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram449_run box17503_6_gram449_left_eq box17503_6_gram449_right_eq box17503_6_gram450_checked box17503_6_gram453_checked

def box17503_6_gram443 : Tree 11 := .split 5 0x91a44031438170818731 1 10 (171787356780042) box17503_6_gram444 box17503_6_gram449
theorem box17503_6_gram443_checked : box17503_6_gram443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram442_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram443_run box17503_6_gram443_left_eq box17503_6_gram443_right_eq box17503_6_gram444_checked box17503_6_gram449_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
