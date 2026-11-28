module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box14.Bounds

/-! # Gram checks for row 26397 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26397_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram26_right.bind (run row26397Orientation.signs 1 0x7042))).map Grid.toRows)
private def box26397_14_gram36_run0 : Option (Grid 12) := box26397_14_gram36_run0Rows.map Grid.ofRows
private theorem box26397_14_gram36_run0_eq : (box26397_14_gram26_right.bind (run row26397Orientation.signs 1 0x7042)) = box26397_14_gram36_run0 := by decide +kernel

private theorem box26397_14_gram36_run : box26397_14_gram26_right.bind (run row26397Orientation.signs 1 0x7042) = box26397_14_gram36_run0 :=
  box26397_14_gram36_run0_eq

private def box26397_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram36_run0 0 0 2 4 (-120745120905452) false).map Grid.toRows)
private def box26397_14_gram36_left : Option (Grid 12) := box26397_14_gram36_leftRows.map Grid.ofRows
private theorem box26397_14_gram36_left_eq : splitChild? row26397Orientation.signs box26397_14_gram36_run0 0 0 2 4 (-120745120905452) false = box26397_14_gram36_left := by decide +kernel

private def box26397_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram36_run0 0 0 2 4 (-120745120905452) true).map Grid.toRows)
private def box26397_14_gram36_right : Option (Grid 12) := box26397_14_gram36_rightRows.map Grid.ofRows
private theorem box26397_14_gram36_right_eq : splitChild? row26397Orientation.signs box26397_14_gram36_run0 0 0 2 4 (-120745120905452) true = box26397_14_gram36_right := by decide +kernel

private def box26397_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram36_left.bind (run row26397Orientation.signs 18 0xb964b476b47171949140a0429042a43291326340a2976394967492747642604232402140))).map Grid.toRows)
private def box26397_14_gram37_run0 : Option (Grid 12) := box26397_14_gram37_run0Rows.map Grid.ofRows
private theorem box26397_14_gram37_run0_eq : (box26397_14_gram36_left.bind (run row26397Orientation.signs 18 0xb964b476b47171949140a0429042a43291326340a2976394967492747642604232402140)) = box26397_14_gram37_run0 := by decide +kernel

private theorem box26397_14_gram37_run : box26397_14_gram36_left.bind (run row26397Orientation.signs 18 0xb964b476b47171949140a0429042a43291326340a2976394967492747642604232402140) = box26397_14_gram37_run0 :=
  box26397_14_gram37_run0_eq

private def box26397_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram37_run0 0 0 4 7 (-85200568347397) false).map Grid.toRows)
private def box26397_14_gram37_left : Option (Grid 12) := box26397_14_gram37_leftRows.map Grid.ofRows
private theorem box26397_14_gram37_left_eq : splitChild? row26397Orientation.signs box26397_14_gram37_run0 0 0 4 7 (-85200568347397) false = box26397_14_gram37_left := by decide +kernel

private def box26397_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram37_run0 0 0 4 7 (-85200568347397) true).map Grid.toRows)
private def box26397_14_gram37_right : Option (Grid 12) := box26397_14_gram37_rightRows.map Grid.ofRows
private theorem box26397_14_gram37_right_eq : splitChild? row26397Orientation.signs box26397_14_gram37_run0 0 0 4 7 (-85200568347397) true = box26397_14_gram37_right := by decide +kernel

private def box26397_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram37_left.bind (run row26397Orientation.signs 32 0x60b9b0a9b9a898b760b790b470b4b9749674a09398a2a04276b1a2b1a0b1b4718271b761b261b951b041a3219540541061b7a29771b6a1b5b1a5a132a7b1a2b150b1b261b041ba97a297a1b5b1a5a132a2b1a761b261a6b8b9a8ba97a1b5b1a586719841b9a8ba97b176a1b5a78491746174b043a132713298415021a4b8b9a898b7ba97b387b9a5ba74b97491747364a29352939042713254919841a490914084b7b47663947194a7849674b2749274b0749074736476427042))).map Grid.toRows)
private def box26397_14_gram38_run0 : Option (Grid 12) := box26397_14_gram38_run0Rows.map Grid.ofRows
private theorem box26397_14_gram38_run0_eq : (box26397_14_gram37_left.bind (run row26397Orientation.signs 32 0x60b9b0a9b9a898b760b790b470b4b9749674a09398a2a04276b1a2b1a0b1b4718271b761b261b951b041a3219540541061b7a29771b6a1b5b1a5a132a7b1a2b150b1b261b041ba97a297a1b5b1a5a132a2b1a761b261a6b8b9a8ba97a1b5b1a586719841b9a8ba97b176a1b5a78491746174b043a132713298415021a4b8b9a898b7ba97b387b9a5ba74b97491747364a29352939042713254919841a490914084b7b47663947194a7849674b2749274b0749074736476427042)) = box26397_14_gram38_run0 := by decide +kernel

private def box26397_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram38_run0.bind (run row26397Orientation.signs 32 0x60b9b0a9b9a898b760b790b470b4b9749674a09398a2a04276b1a2b1a0b1b4718271b761b261b951b041a3219540541061b7a29771b6a1b5b1a5a132a7b1a2b150b1b261b041ba97a297a1b5b1a5a132a2b1a761b261a6b8b9a8ba97a1b5b1a586719841b9a8ba97b176a1b5a78491746174b043a13271329841))).map Grid.toRows)
private def box26397_14_gram38_run32 : Option (Grid 12) := box26397_14_gram38_run32Rows.map Grid.ofRows
private theorem box26397_14_gram38_run32_eq : (box26397_14_gram38_run0.bind (run row26397Orientation.signs 32 0x60b9b0a9b9a898b760b790b470b4b9749674a09398a2a04276b1a2b1a0b1b4718271b761b261b951b041a3219540541061b7a29771b6a1b5b1a5a132a7b1a2b150b1b261b041ba97a297a1b5b1a5a132a2b1a761b261a6b8b9a8ba97a1b5b1a586719841b9a8ba97b176a1b5a78491746174b043a13271329841)) = box26397_14_gram38_run32 := by decide +kernel

private def box26397_14_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram38_run32.bind (run row26397Orientation.signs 29 0x60b9b0a9b9a898b760b790b470b4b9749674a09398a2a04276b1a2b1a0b1b4718271b761b261b951b041a3219540541061b7a29771b6a1b5b1a5))).map Grid.toRows)
private def box26397_14_gram38_run64 : Option (Grid 12) := box26397_14_gram38_run64Rows.map Grid.ofRows
private theorem box26397_14_gram38_run64_eq : (box26397_14_gram38_run32.bind (run row26397Orientation.signs 29 0x60b9b0a9b9a898b760b790b470b4b9749674a09398a2a04276b1a2b1a0b1b4718271b761b261b951b041a3219540541061b7a29771b6a1b5b1a5)) = box26397_14_gram38_run64 := by decide +kernel

private theorem box26397_14_gram38_run : box26397_14_gram37_left.bind (run row26397Orientation.signs 93 0x60b9b0a9b9a898b760b790b470b4b9749674a09398a2a04276b1a2b1a0b1b4718271b761b261b951b041a3219540541061b7a29771b6a1b5b1a5a132a7b1a2b150b1b261b041ba97a297a1b5b1a5a132a2b1a761b261a6b8b9a8ba97a1b5b1a586719841b9a8ba97b176a1b5a78491746174b043a132713298415021a4b8b9a898b7ba97b387b9a5ba74b97491747364a29352939042713254919841a490914084b7b47663947194a7849674b2749274b0749074736476427042) = box26397_14_gram38_run64 :=
  run_from_eq row26397Orientation.signs 32 61 0x60b9b0a9b9a898b760b790b470b4b9749674a09398a2a04276b1a2b1a0b1b4718271b761b261b951b041a3219540541061b7a29771b6a1b5b1a5a132a7b1a2b150b1b261b041ba97a297a1b5b1a5a132a2b1a761b261a6b8b9a8ba97a1b5b1a586719841b9a8ba97b176a1b5a78491746174b043a132713298415021a4b8b9a898b7ba97b387b9a5ba74b97491747364a29352939042713254919841a490914084b7b47663947194a7849674b2749274b0749074736476427042 box26397_14_gram38_run0_eq (run_from_eq row26397Orientation.signs 32 29 0x60b9b0a9b9a898b760b790b470b4b9749674a09398a2a04276b1a2b1a0b1b4718271b761b261b951b041a3219540541061b7a29771b6a1b5b1a5a132a7b1a2b150b1b261b041ba97a297a1b5b1a5a132a2b1a761b261a6b8b9a8ba97a1b5b1a586719841b9a8ba97b176a1b5a78491746174b043a13271329841 box26397_14_gram38_run32_eq (box26397_14_gram38_run64_eq))

def box26397_14_gram38 : Tree 12 := .close 93 0x60b9b0a9b9a898b760b790b470b4b9749674a09398a2a04276b1a2b1a0b1b4718271b761b261b951b041a3219540541061b7a29771b6a1b5b1a5a132a7b1a2b150b1b261b041ba97a297a1b5b1a5a132a2b1a761b261a6b8b9a8ba97a1b5b1a586719841b9a8ba97b176a1b5a78491746174b043a132713298415021a4b8b9a898b7ba97b387b9a5ba74b97491747364a29352939042713254919841a490914084b7b47663947194a7849674b2749274b0749074736476427042
private theorem box26397_14_gram38_checked : box26397_14_gram38.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram38_run (by decide +kernel)

private def box26397_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram37_right.bind (run row26397Orientation.signs 19 0xba97b9a8ba97b9a898b7ba74b97498747364a49084b7a697b476639471949674907476427042))).map Grid.toRows)
private def box26397_14_gram39_run0 : Option (Grid 12) := box26397_14_gram39_run0Rows.map Grid.ofRows
private theorem box26397_14_gram39_run0_eq : (box26397_14_gram37_right.bind (run row26397Orientation.signs 19 0xba97b9a8ba97b9a898b7ba74b97498747364a49084b7a697b476639471949674907476427042)) = box26397_14_gram39_run0 := by decide +kernel

private theorem box26397_14_gram39_run : box26397_14_gram37_right.bind (run row26397Orientation.signs 19 0xba97b9a8ba97b9a898b7ba74b97498747364a49084b7a697b476639471949674907476427042) = box26397_14_gram39_run0 :=
  box26397_14_gram39_run0_eq

private def box26397_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram39_run0 0 0 2 4 (-128487783958173) false).map Grid.toRows)
private def box26397_14_gram39_left : Option (Grid 12) := box26397_14_gram39_leftRows.map Grid.ofRows
private theorem box26397_14_gram39_left_eq : splitChild? row26397Orientation.signs box26397_14_gram39_run0 0 0 2 4 (-128487783958173) false = box26397_14_gram39_left := by decide +kernel

private def box26397_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram39_run0 0 0 2 4 (-128487783958173) true).map Grid.toRows)
private def box26397_14_gram39_right : Option (Grid 12) := box26397_14_gram39_rightRows.map Grid.ofRows
private theorem box26397_14_gram39_right_eq : splitChild? row26397Orientation.signs box26397_14_gram39_run0 0 0 2 4 (-128487783958173) true = box26397_14_gram39_right := by decide +kernel

private def box26397_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram39_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_14_gram40_run0 : Option (Grid 12) := box26397_14_gram40_run0Rows.map Grid.ofRows
private theorem box26397_14_gram40_run0_eq : (box26397_14_gram39_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_14_gram40_run0 := by decide +kernel

private theorem box26397_14_gram40_run : box26397_14_gram39_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_14_gram40_run0 :=
  box26397_14_gram40_run0_eq

def box26397_14_gram40 : Tree 12 := .close 1 0x4120
private theorem box26397_14_gram40_checked : box26397_14_gram40.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram40_run (by decide +kernel)

private def box26397_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram39_right.bind (run row26397Orientation.signs 32 0x21a3a283a382a2b1b2a18271b261ba51a321ba97a29771b6a1b5b1a5a132a761a261a6b8b9a898b7ba97a297b176a1b5b9746174a7b3ba93b3428132713286718297b387b476b276b176b274927461747364a693a2937642713232402140))).map Grid.toRows)
private def box26397_14_gram41_run0 : Option (Grid 12) := box26397_14_gram41_run0Rows.map Grid.ofRows
private theorem box26397_14_gram41_run0_eq : (box26397_14_gram39_right.bind (run row26397Orientation.signs 32 0x21a3a283a382a2b1b2a18271b261ba51a321ba97a29771b6a1b5b1a5a132a761a261a6b8b9a898b7ba97a297b176a1b5b9746174a7b3ba93b3428132713286718297b387b476b276b176b274927461747364a693a2937642713232402140)) = box26397_14_gram41_run0 := by decide +kernel

private def box26397_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram41_run0.bind (run row26397Orientation.signs 15 0x21a3a283a382a2b1b2a18271b261ba51a321ba97a29771b6a1b5b1a5a132))).map Grid.toRows)
private def box26397_14_gram41_run32 : Option (Grid 12) := box26397_14_gram41_run32Rows.map Grid.ofRows
private theorem box26397_14_gram41_run32_eq : (box26397_14_gram41_run0.bind (run row26397Orientation.signs 15 0x21a3a283a382a2b1b2a18271b261ba51a321ba97a29771b6a1b5b1a5a132)) = box26397_14_gram41_run32 := by decide +kernel

private theorem box26397_14_gram41_run : box26397_14_gram39_right.bind (run row26397Orientation.signs 47 0x21a3a283a382a2b1b2a18271b261ba51a321ba97a29771b6a1b5b1a5a132a761a261a6b8b9a898b7ba97a297b176a1b5b9746174a7b3ba93b3428132713286718297b387b476b276b176b274927461747364a693a2937642713232402140) = box26397_14_gram41_run32 :=
  run_from_eq row26397Orientation.signs 32 15 0x21a3a283a382a2b1b2a18271b261ba51a321ba97a29771b6a1b5b1a5a132a761a261a6b8b9a898b7ba97a297b176a1b5b9746174a7b3ba93b3428132713286718297b387b476b276b176b274927461747364a693a2937642713232402140 box26397_14_gram41_run0_eq (box26397_14_gram41_run32_eq)

def box26397_14_gram41 : Tree 12 := .close 47 0x21a3a283a382a2b1b2a18271b261ba51a321ba97a29771b6a1b5b1a5a132a761a261a6b8b9a898b7ba97a297b176a1b5b9746174a7b3ba93b3428132713286718297b387b476b276b176b274927461747364a693a2937642713232402140
private theorem box26397_14_gram41_checked : box26397_14_gram41.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram41_run (by decide +kernel)

def box26397_14_gram39 : Tree 12 := .split 19 0xba97b9a8ba97b9a898b7ba74b97498747364a49084b7a697b476639471949674907476427042 2 4 (-128487783958173) box26397_14_gram40 box26397_14_gram41
private theorem box26397_14_gram39_checked : box26397_14_gram39.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram39_run box26397_14_gram39_left_eq box26397_14_gram39_right_eq box26397_14_gram40_checked box26397_14_gram41_checked

def box26397_14_gram37 : Tree 12 := .split 18 0xb964b476b47171949140a0429042a43291326340a2976394967492747642604232402140 4 7 (-85200568347397) box26397_14_gram38 box26397_14_gram39
private theorem box26397_14_gram37_checked : box26397_14_gram37.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram37_run box26397_14_gram37_left_eq box26397_14_gram37_right_eq box26397_14_gram38_checked box26397_14_gram39_checked

private def box26397_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram36_right.bind (run row26397Orientation.signs 2 0x91329274))).map Grid.toRows)
private def box26397_14_gram42_run0 : Option (Grid 12) := box26397_14_gram42_run0Rows.map Grid.ofRows
private theorem box26397_14_gram42_run0_eq : (box26397_14_gram36_right.bind (run row26397Orientation.signs 2 0x91329274)) = box26397_14_gram42_run0 := by decide +kernel

private theorem box26397_14_gram42_run : box26397_14_gram36_right.bind (run row26397Orientation.signs 2 0x91329274) = box26397_14_gram42_run0 :=
  box26397_14_gram42_run0_eq

private def box26397_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram42_run0 0 0 4 7 (-85200568347397) false).map Grid.toRows)
private def box26397_14_gram42_left : Option (Grid 12) := box26397_14_gram42_leftRows.map Grid.ofRows
private theorem box26397_14_gram42_left_eq : splitChild? row26397Orientation.signs box26397_14_gram42_run0 0 0 4 7 (-85200568347397) false = box26397_14_gram42_left := by decide +kernel

private def box26397_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram42_run0 0 0 4 7 (-85200568347397) true).map Grid.toRows)
private def box26397_14_gram42_right : Option (Grid 12) := box26397_14_gram42_rightRows.map Grid.ofRows
private theorem box26397_14_gram42_right_eq : splitChild? row26397Orientation.signs box26397_14_gram42_run0 0 0 4 7 (-85200568347397) true = box26397_14_gram42_right := by decide +kernel

private def box26397_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram42_left.bind (run row26397Orientation.signs 14 0xb942b4767094b96290429132b47163947194a7849674927471647642))).map Grid.toRows)
private def box26397_14_gram43_run0 : Option (Grid 12) := box26397_14_gram43_run0Rows.map Grid.ofRows
private theorem box26397_14_gram43_run0_eq : (box26397_14_gram42_left.bind (run row26397Orientation.signs 14 0xb942b4767094b96290429132b47163947194a7849674927471647642)) = box26397_14_gram43_run0 := by decide +kernel

private theorem box26397_14_gram43_run : box26397_14_gram42_left.bind (run row26397Orientation.signs 14 0xb942b4767094b96290429132b47163947194a7849674927471647642) = box26397_14_gram43_run0 :=
  box26397_14_gram43_run0_eq

private def box26397_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram43_run0 0 0 2 4 (-113002457852731) false).map Grid.toRows)
private def box26397_14_gram43_left : Option (Grid 12) := box26397_14_gram43_leftRows.map Grid.ofRows
private theorem box26397_14_gram43_left_eq : splitChild? row26397Orientation.signs box26397_14_gram43_run0 0 0 2 4 (-113002457852731) false = box26397_14_gram43_left := by decide +kernel

private def box26397_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram43_run0 0 0 2 4 (-113002457852731) true).map Grid.toRows)
private def box26397_14_gram43_right : Option (Grid 12) := box26397_14_gram43_rightRows.map Grid.ofRows
private theorem box26397_14_gram43_right_eq : splitChild? row26397Orientation.signs box26397_14_gram43_run0 0 0 2 4 (-113002457852731) true = box26397_14_gram43_right := by decide +kernel

private def box26397_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram43_left.bind (run row26397Orientation.signs 32 0xb2a1b261ba512140b176a1b5b1a5a2932143a1327132a2613240a6b8b176a1b573643264a2938671a26163406140ba97b1763264a69360426340714061407130b9a8a7846072704298419140a4b898b7ba97b9a57094b974ba73b342904284b7a697b387b476b2762194b2749274736476422140))).map Grid.toRows)
private def box26397_14_gram44_run0 : Option (Grid 12) := box26397_14_gram44_run0Rows.map Grid.ofRows
private theorem box26397_14_gram44_run0_eq : (box26397_14_gram43_left.bind (run row26397Orientation.signs 32 0xb2a1b261ba512140b176a1b5b1a5a2932143a1327132a2613240a6b8b176a1b573643264a2938671a26163406140ba97b1763264a69360426340714061407130b9a8a7846072704298419140a4b898b7ba97b9a57094b974ba73b342904284b7a697b387b476b2762194b2749274736476422140)) = box26397_14_gram44_run0 := by decide +kernel

private def box26397_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram44_run0.bind (run row26397Orientation.signs 26 0xb2a1b261ba512140b176a1b5b1a5a2932143a1327132a2613240a6b8b176a1b573643264a2938671a26163406140ba97b1763264))).map Grid.toRows)
private def box26397_14_gram44_run32 : Option (Grid 12) := box26397_14_gram44_run32Rows.map Grid.ofRows
private theorem box26397_14_gram44_run32_eq : (box26397_14_gram44_run0.bind (run row26397Orientation.signs 26 0xb2a1b261ba512140b176a1b5b1a5a2932143a1327132a2613240a6b8b176a1b573643264a2938671a26163406140ba97b1763264)) = box26397_14_gram44_run32 := by decide +kernel

private theorem box26397_14_gram44_run : box26397_14_gram43_left.bind (run row26397Orientation.signs 58 0xb2a1b261ba512140b176a1b5b1a5a2932143a1327132a2613240a6b8b176a1b573643264a2938671a26163406140ba97b1763264a69360426340714061407130b9a8a7846072704298419140a4b898b7ba97b9a57094b974ba73b342904284b7a697b387b476b2762194b2749274736476422140) = box26397_14_gram44_run32 :=
  run_from_eq row26397Orientation.signs 32 26 0xb2a1b261ba512140b176a1b5b1a5a2932143a1327132a2613240a6b8b176a1b573643264a2938671a26163406140ba97b1763264a69360426340714061407130b9a8a7846072704298419140a4b898b7ba97b9a57094b974ba73b342904284b7a697b387b476b2762194b2749274736476422140 box26397_14_gram44_run0_eq (box26397_14_gram44_run32_eq)

def box26397_14_gram44 : Tree 12 := .close 58 0xb2a1b261ba512140b176a1b5b1a5a2932143a1327132a2613240a6b8b176a1b573643264a2938671a26163406140ba97b1763264a69360426340714061407130b9a8a7846072704298419140a4b898b7ba97b9a57094b974ba73b342904284b7a697b387b476b2762194b2749274736476422140
private theorem box26397_14_gram44_checked : box26397_14_gram44.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram44_run (by decide +kernel)

private def box26397_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram43_right.bind (run row26397Orientation.signs 32 0x60a9a6b8a094a043a042a43286716140a4b8ba97b9a5b974ba73b34273429042604295328432847182713240714071203210a297b476b27621949674b2749274607276427042))).map Grid.toRows)
private def box26397_14_gram45_run0 : Option (Grid 12) := box26397_14_gram45_run0Rows.map Grid.ofRows
private theorem box26397_14_gram45_run0_eq : (box26397_14_gram43_right.bind (run row26397Orientation.signs 32 0x60a9a6b8a094a043a042a43286716140a4b8ba97b9a5b974ba73b34273429042604295328432847182713240714071203210a297b476b27621949674b2749274607276427042)) = box26397_14_gram45_run0 := by decide +kernel

private def box26397_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram45_run0.bind (run row26397Orientation.signs 3 0x60a9a6b8a094))).map Grid.toRows)
private def box26397_14_gram45_run32 : Option (Grid 12) := box26397_14_gram45_run32Rows.map Grid.ofRows
private theorem box26397_14_gram45_run32_eq : (box26397_14_gram45_run0.bind (run row26397Orientation.signs 3 0x60a9a6b8a094)) = box26397_14_gram45_run32 := by decide +kernel

private theorem box26397_14_gram45_run : box26397_14_gram43_right.bind (run row26397Orientation.signs 35 0x60a9a6b8a094a043a042a43286716140a4b8ba97b9a5b974ba73b34273429042604295328432847182713240714071203210a297b476b27621949674b2749274607276427042) = box26397_14_gram45_run32 :=
  run_from_eq row26397Orientation.signs 32 3 0x60a9a6b8a094a043a042a43286716140a4b8ba97b9a5b974ba73b34273429042604295328432847182713240714071203210a297b476b27621949674b2749274607276427042 box26397_14_gram45_run0_eq (box26397_14_gram45_run32_eq)

def box26397_14_gram45 : Tree 12 := .close 35 0x60a9a6b8a094a043a042a43286716140a4b8ba97b9a5b974ba73b34273429042604295328432847182713240714071203210a297b476b27621949674b2749274607276427042
private theorem box26397_14_gram45_checked : box26397_14_gram45.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram45_run (by decide +kernel)

def box26397_14_gram43 : Tree 12 := .split 14 0xb942b4767094b96290429132b47163947194a7849674927471647642 2 4 (-113002457852731) box26397_14_gram44 box26397_14_gram45
private theorem box26397_14_gram43_checked : box26397_14_gram43.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram43_run box26397_14_gram43_left_eq box26397_14_gram43_right_eq box26397_14_gram44_checked box26397_14_gram45_checked

private def box26397_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram42_right.bind (run row26397Orientation.signs 13 0xb942b4767094b9629042b4716340639471949674927471647642))).map Grid.toRows)
private def box26397_14_gram46_run0 : Option (Grid 12) := box26397_14_gram46_run0Rows.map Grid.ofRows
private theorem box26397_14_gram46_run0_eq : (box26397_14_gram42_right.bind (run row26397Orientation.signs 13 0xb942b4767094b9629042b4716340639471949674927471647642)) = box26397_14_gram46_run0 := by decide +kernel

private theorem box26397_14_gram46_run : box26397_14_gram42_right.bind (run row26397Orientation.signs 13 0xb942b4767094b9629042b4716340639471949674927471647642) = box26397_14_gram46_run0 :=
  box26397_14_gram46_run0_eq

private def box26397_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram46_run0 0 0 2 4 (-113002457852731) false).map Grid.toRows)
private def box26397_14_gram46_left : Option (Grid 12) := box26397_14_gram46_leftRows.map Grid.ofRows
private theorem box26397_14_gram46_left_eq : splitChild? row26397Orientation.signs box26397_14_gram46_run0 0 0 2 4 (-113002457852731) false = box26397_14_gram46_left := by decide +kernel

private def box26397_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram46_run0 0 0 2 4 (-113002457852731) true).map Grid.toRows)
private def box26397_14_gram46_right : Option (Grid 12) := box26397_14_gram46_rightRows.map Grid.ofRows
private theorem box26397_14_gram46_right_eq : splitChild? row26397Orientation.signs box26397_14_gram46_run0 0 0 2 4 (-113002457852731) true = box26397_14_gram46_right := by decide +kernel

private def box26397_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram46_left.bind (run row26397Orientation.signs 26 0xb9a8ba74a490a793a042a43298b7a297b974987490747364a793904284b7b4766394709496749274736476429042913232402140))).map Grid.toRows)
private def box26397_14_gram47_run0 : Option (Grid 12) := box26397_14_gram47_run0Rows.map Grid.ofRows
private theorem box26397_14_gram47_run0_eq : (box26397_14_gram46_left.bind (run row26397Orientation.signs 26 0xb9a8ba74a490a793a042a43298b7a297b974987490747364a793904284b7b4766394709496749274736476429042913232402140)) = box26397_14_gram47_run0 := by decide +kernel

private theorem box26397_14_gram47_run : box26397_14_gram46_left.bind (run row26397Orientation.signs 26 0xb9a8ba74a490a793a042a43298b7a297b974987490747364a793904284b7b4766394709496749274736476429042913232402140) = box26397_14_gram47_run0 :=
  box26397_14_gram47_run0_eq

private def box26397_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram47_run0 0 0 4 7 (-79558347738528) false).map Grid.toRows)
private def box26397_14_gram47_left : Option (Grid 12) := box26397_14_gram47_leftRows.map Grid.ofRows
private theorem box26397_14_gram47_left_eq : splitChild? row26397Orientation.signs box26397_14_gram47_run0 0 0 4 7 (-79558347738528) false = box26397_14_gram47_left := by decide +kernel

private def box26397_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram47_run0 0 0 4 7 (-79558347738528) true).map Grid.toRows)
private def box26397_14_gram47_right : Option (Grid 12) := box26397_14_gram47_rightRows.map Grid.ofRows
private theorem box26397_14_gram47_right_eq : splitChild? row26397Orientation.signs box26397_14_gram47_run0 0 0 4 7 (-79558347738528) true = box26397_14_gram47_right := by decide +kernel

private def box26397_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram47_left.bind (run row26397Orientation.signs 32 0xa1b6b176a1b5b1a5b1746174a132a2b1b26132907140ba97a697a297b176a1b5b1a5b174617490747042a7617140a6b8ba978697a1b570b4a793b041b9a898b7ba97b176b1a5a194a784b974987461747364b043713263409140a4b8b9a898b784b7ba97b387b476639421946094b97498749674b2749274907473647642))).map Grid.toRows)
private def box26397_14_gram48_run0 : Option (Grid 12) := box26397_14_gram48_run0Rows.map Grid.ofRows
private theorem box26397_14_gram48_run0_eq : (box26397_14_gram47_left.bind (run row26397Orientation.signs 32 0xa1b6b176a1b5b1a5b1746174a132a2b1b26132907140ba97a697a297b176a1b5b1a5b174617490747042a7617140a6b8ba978697a1b570b4a793b041b9a898b7ba97b176b1a5a194a784b974987461747364b043713263409140a4b8b9a898b784b7ba97b387b476639421946094b97498749674b2749274907473647642)) = box26397_14_gram48_run0 := by decide +kernel

private def box26397_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram48_run0.bind (run row26397Orientation.signs 31 0xa1b6b176a1b5b1a5b1746174a132a2b1b26132907140ba97a697a297b176a1b5b1a5b174617490747042a7617140a6b8ba978697a1b570b4a793b041b9a8))).map Grid.toRows)
private def box26397_14_gram48_run32 : Option (Grid 12) := box26397_14_gram48_run32Rows.map Grid.ofRows
private theorem box26397_14_gram48_run32_eq : (box26397_14_gram48_run0.bind (run row26397Orientation.signs 31 0xa1b6b176a1b5b1a5b1746174a132a2b1b26132907140ba97a697a297b176a1b5b1a5b174617490747042a7617140a6b8ba978697a1b570b4a793b041b9a8)) = box26397_14_gram48_run32 := by decide +kernel

private theorem box26397_14_gram48_run : box26397_14_gram47_left.bind (run row26397Orientation.signs 63 0xa1b6b176a1b5b1a5b1746174a132a2b1b26132907140ba97a697a297b176a1b5b1a5b174617490747042a7617140a6b8ba978697a1b570b4a793b041b9a898b7ba97b176b1a5a194a784b974987461747364b043713263409140a4b8b9a898b784b7ba97b387b476639421946094b97498749674b2749274907473647642) = box26397_14_gram48_run32 :=
  run_from_eq row26397Orientation.signs 32 31 0xa1b6b176a1b5b1a5b1746174a132a2b1b26132907140ba97a697a297b176a1b5b1a5b174617490747042a7617140a6b8ba978697a1b570b4a793b041b9a898b7ba97b176b1a5a194a784b974987461747364b043713263409140a4b8b9a898b784b7ba97b387b476639421946094b97498749674b2749274907473647642 box26397_14_gram48_run0_eq (box26397_14_gram48_run32_eq)

def box26397_14_gram48 : Tree 12 := .close 63 0xa1b6b176a1b5b1a5b1746174a132a2b1b26132907140ba97a697a297b176a1b5b1a5b174617490747042a7617140a6b8ba978697a1b570b4a793b041b9a898b7ba97b176b1a5a194a784b974987461747364b043713263409140a4b8b9a898b784b7ba97b387b476639421946094b97498749674b2749274907473647642
private theorem box26397_14_gram48_checked : box26397_14_gram48.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram48_run (by decide +kernel)

private def box26397_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram47_right.bind (run row26397Orientation.signs 32 0xb951b96095609140b176617490746072704265b150b1b041b1407140b1a570b4a132b041ba97a297b176a1b5b1a56174a793b043a132b9a898b7ba97a1b57194b974b0747364a793a293509363409140b9a898b7ba97a297b387b476639421946094b974987496749274907473647642))).map Grid.toRows)
private def box26397_14_gram49_run0 : Option (Grid 12) := box26397_14_gram49_run0Rows.map Grid.ofRows
private theorem box26397_14_gram49_run0_eq : (box26397_14_gram47_right.bind (run row26397Orientation.signs 32 0xb951b96095609140b176617490746072704265b150b1b041b1407140b1a570b4a132b041ba97a297b176a1b5b1a56174a793b043a132b9a898b7ba97a1b57194b974b0747364a793a293509363409140b9a898b7ba97a297b387b476639421946094b974987496749274907473647642)) = box26397_14_gram49_run0 := by decide +kernel

private def box26397_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram49_run0.bind (run row26397Orientation.signs 24 0xb951b96095609140b176617490746072704265b150b1b041b1407140b1a570b4a132b041ba97a297b176a1b5b1a56174))).map Grid.toRows)
private def box26397_14_gram49_run32 : Option (Grid 12) := box26397_14_gram49_run32Rows.map Grid.ofRows
private theorem box26397_14_gram49_run32_eq : (box26397_14_gram49_run0.bind (run row26397Orientation.signs 24 0xb951b96095609140b176617490746072704265b150b1b041b1407140b1a570b4a132b041ba97a297b176a1b5b1a56174)) = box26397_14_gram49_run32 := by decide +kernel

private theorem box26397_14_gram49_run : box26397_14_gram47_right.bind (run row26397Orientation.signs 56 0xb951b96095609140b176617490746072704265b150b1b041b1407140b1a570b4a132b041ba97a297b176a1b5b1a56174a793b043a132b9a898b7ba97a1b57194b974b0747364a793a293509363409140b9a898b7ba97a297b387b476639421946094b974987496749274907473647642) = box26397_14_gram49_run32 :=
  run_from_eq row26397Orientation.signs 32 24 0xb951b96095609140b176617490746072704265b150b1b041b1407140b1a570b4a132b041ba97a297b176a1b5b1a56174a793b043a132b9a898b7ba97a1b57194b974b0747364a793a293509363409140b9a898b7ba97a297b387b476639421946094b974987496749274907473647642 box26397_14_gram49_run0_eq (box26397_14_gram49_run32_eq)

def box26397_14_gram49 : Tree 12 := .close 56 0xb951b96095609140b176617490746072704265b150b1b041b1407140b1a570b4a132b041ba97a297b176a1b5b1a56174a793b043a132b9a898b7ba97a1b57194b974b0747364a793a293509363409140b9a898b7ba97a297b387b476639421946094b974987496749274907473647642
private theorem box26397_14_gram49_checked : box26397_14_gram49.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram49_run (by decide +kernel)

def box26397_14_gram47 : Tree 12 := .split 26 0xb9a8ba74a490a793a042a43298b7a297b974987490747364a793904284b7b4766394709496749274736476429042913232402140 4 7 (-79558347738528) box26397_14_gram48 box26397_14_gram49
private theorem box26397_14_gram47_checked : box26397_14_gram47.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram47_run box26397_14_gram47_left_eq box26397_14_gram47_right_eq box26397_14_gram48_checked box26397_14_gram49_checked

private def box26397_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram46_right.bind (run row26397Orientation.signs 32 0xa1b5a1949174ba93b960a4b8b9a8b376b176b084ba74987493647364a79380439832843284718271a490b34073406340324071406140a04270426042a43232907130a297b387b07490747364709260929042967492747642))).map Grid.toRows)
private def box26397_14_gram50_run0 : Option (Grid 12) := box26397_14_gram50_run0Rows.map Grid.ofRows
private theorem box26397_14_gram50_run0_eq : (box26397_14_gram46_right.bind (run row26397Orientation.signs 32 0xa1b5a1949174ba93b960a4b8b9a8b376b176b084ba74987493647364a79380439832843284718271a490b34073406340324071406140a04270426042a43232907130a297b387b07490747364709260929042967492747642)) = box26397_14_gram50_run0 := by decide +kernel

private def box26397_14_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram50_run0.bind (run row26397Orientation.signs 12 0xa1b5a1949174ba93b960a4b8b9a8b376b176b084ba749874))).map Grid.toRows)
private def box26397_14_gram50_run32 : Option (Grid 12) := box26397_14_gram50_run32Rows.map Grid.ofRows
private theorem box26397_14_gram50_run32_eq : (box26397_14_gram50_run0.bind (run row26397Orientation.signs 12 0xa1b5a1949174ba93b960a4b8b9a8b376b176b084ba749874)) = box26397_14_gram50_run32 := by decide +kernel

private theorem box26397_14_gram50_run : box26397_14_gram46_right.bind (run row26397Orientation.signs 44 0xa1b5a1949174ba93b960a4b8b9a8b376b176b084ba74987493647364a79380439832843284718271a490b34073406340324071406140a04270426042a43232907130a297b387b07490747364709260929042967492747642) = box26397_14_gram50_run32 :=
  run_from_eq row26397Orientation.signs 32 12 0xa1b5a1949174ba93b960a4b8b9a8b376b176b084ba74987493647364a79380439832843284718271a490b34073406340324071406140a04270426042a43232907130a297b387b07490747364709260929042967492747642 box26397_14_gram50_run0_eq (box26397_14_gram50_run32_eq)

def box26397_14_gram50 : Tree 12 := .close 44 0xa1b5a1949174ba93b960a4b8b9a8b376b176b084ba74987493647364a79380439832843284718271a490b34073406340324071406140a04270426042a43232907130a297b387b07490747364709260929042967492747642
private theorem box26397_14_gram50_checked : box26397_14_gram50.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram50_run (by decide +kernel)

def box26397_14_gram46 : Tree 12 := .split 13 0xb942b4767094b9629042b4716340639471949674927471647642 2 4 (-113002457852731) box26397_14_gram47 box26397_14_gram50
private theorem box26397_14_gram46_checked : box26397_14_gram46.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram46_run box26397_14_gram46_left_eq box26397_14_gram46_right_eq box26397_14_gram47_checked box26397_14_gram50_checked

def box26397_14_gram42 : Tree 12 := .split 2 0x91329274 4 7 (-85200568347397) box26397_14_gram43 box26397_14_gram46
private theorem box26397_14_gram42_checked : box26397_14_gram42.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram42_run box26397_14_gram42_left_eq box26397_14_gram42_right_eq box26397_14_gram43_checked box26397_14_gram46_checked

def box26397_14_gram36 : Tree 12 := .split 1 0x7042 2 4 (-120745120905452) box26397_14_gram37 box26397_14_gram42
theorem box26397_14_gram36_checked : box26397_14_gram36.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram36_run box26397_14_gram36_left_eq box26397_14_gram36_right_eq box26397_14_gram37_checked box26397_14_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
