module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17457 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17457_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17457Pattern row17457Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box17457_5_start : Option (Grid 12) := box17457_5_startRows.map Grid.ofRows
private theorem box17457_5_start_eq : (some (angleStart row17457Pattern row17457Cuts (205635062673177, 206004498580110))) = box17457_5_start := by decide +kernel

private def box17457_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_start.bind (run row17457Orientation.signs 3 0x6394a0944391))).map Grid.toRows)
private def box17457_5_gram0_run0 : Option (Grid 12) := box17457_5_gram0_run0Rows.map Grid.ofRows
private theorem box17457_5_gram0_run0_eq : (box17457_5_start.bind (run row17457Orientation.signs 3 0x6394a0944391)) = box17457_5_gram0_run0 := by decide +kernel

private theorem box17457_5_gram0_run : box17457_5_start.bind (run row17457Orientation.signs 3 0x6394a0944391) = box17457_5_gram0_run0 :=
  box17457_5_gram0_run0_eq

private def box17457_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram0_run0 0 0 3 5 (-112494026408898) false).map Grid.toRows)
private def box17457_5_gram0_left : Option (Grid 12) := box17457_5_gram0_leftRows.map Grid.ofRows
private theorem box17457_5_gram0_left_eq : splitChild? row17457Orientation.signs box17457_5_gram0_run0 0 0 3 5 (-112494026408898) false = box17457_5_gram0_left := by decide +kernel

private def box17457_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram0_run0 0 0 3 5 (-112494026408898) true).map Grid.toRows)
private def box17457_5_gram0_right : Option (Grid 12) := box17457_5_gram0_rightRows.map Grid.ofRows
private theorem box17457_5_gram0_right_eq : splitChild? row17457Orientation.signs box17457_5_gram0_run0 0 0 3 5 (-112494026408898) true = box17457_5_gram0_right := by decide +kernel

private def box17457_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram0_left.bind (run row17457Orientation.signs 32 0x504387b27052803280914031432053b8b5439143504332414031b321b2412130432032414031214021304320324140314021213043203241403121304320324140312130432032414031213032a5ba754375a3544253b5437352))).map Grid.toRows)
private def box17457_5_gram1_run0 : Option (Grid 12) := box17457_5_gram1_run0Rows.map Grid.ofRows
private theorem box17457_5_gram1_run0_eq : (box17457_5_gram0_left.bind (run row17457Orientation.signs 32 0x504387b27052803280914031432053b8b5439143504332414031b321b2412130432032414031214021304320324140314021213043203241403121304320324140312130432032414031213032a5ba754375a3544253b5437352)) = box17457_5_gram1_run0 := by decide +kernel

private def box17457_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram1_run0.bind (run row17457Orientation.signs 13 0x504387b27052803280914031432053b8b5439143504332414031))).map Grid.toRows)
private def box17457_5_gram1_run32 : Option (Grid 12) := box17457_5_gram1_run32Rows.map Grid.ofRows
private theorem box17457_5_gram1_run32_eq : (box17457_5_gram1_run0.bind (run row17457Orientation.signs 13 0x504387b27052803280914031432053b8b5439143504332414031)) = box17457_5_gram1_run32 := by decide +kernel

private theorem box17457_5_gram1_run : box17457_5_gram0_left.bind (run row17457Orientation.signs 45 0x504387b27052803280914031432053b8b5439143504332414031b321b2412130432032414031214021304320324140314021213043203241403121304320324140312130432032414031213032a5ba754375a3544253b5437352) = box17457_5_gram1_run32 :=
  run_from_eq row17457Orientation.signs 32 13 0x504387b27052803280914031432053b8b5439143504332414031b321b2412130432032414031214021304320324140314021213043203241403121304320324140312130432032414031213032a5ba754375a3544253b5437352 box17457_5_gram1_run0_eq (box17457_5_gram1_run32_eq)

private def box17457_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram1_run32 0 0 0 5 (77834797463731) false).map Grid.toRows)
private def box17457_5_gram1_left : Option (Grid 12) := box17457_5_gram1_leftRows.map Grid.ofRows
private theorem box17457_5_gram1_left_eq : splitChild? row17457Orientation.signs box17457_5_gram1_run32 0 0 0 5 (77834797463731) false = box17457_5_gram1_left := by decide +kernel

private def box17457_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram1_run32 0 0 0 5 (77834797463731) true).map Grid.toRows)
private def box17457_5_gram1_right : Option (Grid 12) := box17457_5_gram1_rightRows.map Grid.ofRows
private theorem box17457_5_gram1_right_eq : splitChild? row17457Orientation.signs box17457_5_gram1_run32 0 0 0 5 (77834797463731) true = box17457_5_gram1_right := by decide +kernel

private def box17457_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram1_left.bind (run row17457Orientation.signs 29 0x876287b186b1b68186b0b68076507150615051306520b6a786957065b0546193985340538672536250626052b642659076506340652064209810))).map Grid.toRows)
private def box17457_5_gram2_run0 : Option (Grid 12) := box17457_5_gram2_run0Rows.map Grid.ofRows
private theorem box17457_5_gram2_run0_eq : (box17457_5_gram1_left.bind (run row17457Orientation.signs 29 0x876287b186b1b68186b0b68076507150615051306520b6a786957065b0546193985340538672536250626052b642659076506340652064209810)) = box17457_5_gram2_run0 := by decide +kernel

private theorem box17457_5_gram2_run : box17457_5_gram1_left.bind (run row17457Orientation.signs 29 0x876287b186b1b68186b0b68076507150615051306520b6a786957065b0546193985340538672536250626052b642659076506340652064209810) = box17457_5_gram2_run0 :=
  box17457_5_gram2_run0_eq

def box17457_5_gram2 : Tree 12 := .close 29 0x876287b186b1b68186b0b68076507150615051306520b6a786957065b0546193985340538672536250626052b642659076506340652064209810
private theorem box17457_5_gram2_checked : box17457_5_gram2.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box17457_5_gram2_run (by decide +kernel)

private def box17457_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram1_right.bind (run row17457Orientation.signs 4 0x4052403143504250))).map Grid.toRows)
private def box17457_5_gram3_run0 : Option (Grid 12) := box17457_5_gram3_run0Rows.map Grid.ofRows
private theorem box17457_5_gram3_run0_eq : (box17457_5_gram1_right.bind (run row17457Orientation.signs 4 0x4052403143504250)) = box17457_5_gram3_run0 := by decide +kernel

private theorem box17457_5_gram3_run : box17457_5_gram1_right.bind (run row17457Orientation.signs 4 0x4052403143504250) = box17457_5_gram3_run0 :=
  box17457_5_gram3_run0_eq

def box17457_5_gram3 : Tree 12 := .close 4 0x4052403143504250
private theorem box17457_5_gram3_checked : box17457_5_gram3.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box17457_5_gram3_run (by decide +kernel)

def box17457_5_gram1 : Tree 12 := .split 45 0x504387b27052803280914031432053b8b5439143504332414031b321b2412130432032414031214021304320324140314021213043203241403121304320324140312130432032414031213032a5ba754375a3544253b5437352 0 5 (77834797463731) box17457_5_gram2 box17457_5_gram3
private theorem box17457_5_gram1_checked : box17457_5_gram1.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box17457_5_gram1_run box17457_5_gram1_left_eq box17457_5_gram1_right_eq box17457_5_gram2_checked box17457_5_gram3_checked

private theorem box17457_5_gram4_run : box17457_5_gram0_right.bind (run row17457Orientation.signs 0 0x0) = box17457_5_gram0_right :=
  run_from_zero row17457Orientation.signs 0 box17457_5_gram0_right

private def box17457_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram0_right 0 0 0 5 (113273392249174) false).map Grid.toRows)
private def box17457_5_gram4_left : Option (Grid 12) := box17457_5_gram4_leftRows.map Grid.ofRows
private theorem box17457_5_gram4_left_eq : splitChild? row17457Orientation.signs box17457_5_gram0_right 0 0 0 5 (113273392249174) false = box17457_5_gram4_left := by decide +kernel

private def box17457_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram0_right 0 0 0 5 (113273392249174) true).map Grid.toRows)
private def box17457_5_gram4_right : Option (Grid 12) := box17457_5_gram4_rightRows.map Grid.ofRows
private theorem box17457_5_gram4_right_eq : splitChild? row17457Orientation.signs box17457_5_gram0_right 0 0 0 5 (113273392249174) true = box17457_5_gram4_right := by decide +kernel

private def box17457_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram4_left.bind (run row17457Orientation.signs 1 0x7052))).map Grid.toRows)
private def box17457_5_gram5_run0 : Option (Grid 12) := box17457_5_gram5_run0Rows.map Grid.ofRows
private theorem box17457_5_gram5_run0_eq : (box17457_5_gram4_left.bind (run row17457Orientation.signs 1 0x7052)) = box17457_5_gram5_run0 := by decide +kernel

private theorem box17457_5_gram5_run : box17457_5_gram4_left.bind (run row17457Orientation.signs 1 0x7052) = box17457_5_gram5_run0 :=
  box17457_5_gram5_run0_eq

private def box17457_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram5_run0 0 0 3 5 (-65738790323292) false).map Grid.toRows)
private def box17457_5_gram5_left : Option (Grid 12) := box17457_5_gram5_leftRows.map Grid.ofRows
private theorem box17457_5_gram5_left_eq : splitChild? row17457Orientation.signs box17457_5_gram5_run0 0 0 3 5 (-65738790323292) false = box17457_5_gram5_left := by decide +kernel

private def box17457_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram5_run0 0 0 3 5 (-65738790323292) true).map Grid.toRows)
private def box17457_5_gram5_right : Option (Grid 12) := box17457_5_gram5_rightRows.map Grid.ofRows
private theorem box17457_5_gram5_right_eq : splitChild? row17457Orientation.signs box17457_5_gram5_run0 0 0 3 5 (-65738790323292) true = box17457_5_gram5_right := by decide +kernel

private theorem box17457_5_gram6_run : box17457_5_gram5_left.bind (run row17457Orientation.signs 0 0x0) = box17457_5_gram5_left :=
  run_from_zero row17457Orientation.signs 0 box17457_5_gram5_left

private def box17457_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram5_left 0 0 0 5 (68390735821246) false).map Grid.toRows)
private def box17457_5_gram6_left : Option (Grid 12) := box17457_5_gram6_leftRows.map Grid.ofRows
private theorem box17457_5_gram6_left_eq : splitChild? row17457Orientation.signs box17457_5_gram5_left 0 0 0 5 (68390735821246) false = box17457_5_gram6_left := by decide +kernel

private def box17457_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram5_left 0 0 0 5 (68390735821246) true).map Grid.toRows)
private def box17457_5_gram6_right : Option (Grid 12) := box17457_5_gram6_rightRows.map Grid.ofRows
private theorem box17457_5_gram6_right_eq : splitChild? row17457Orientation.signs box17457_5_gram5_left 0 0 0 5 (68390735821246) true = box17457_5_gram6_right := by decide +kernel

private def box17457_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram6_left.bind (run row17457Orientation.signs 2 0x60526590))).map Grid.toRows)
private def box17457_5_gram7_run0 : Option (Grid 12) := box17457_5_gram7_run0Rows.map Grid.ofRows
private theorem box17457_5_gram7_run0_eq : (box17457_5_gram6_left.bind (run row17457Orientation.signs 2 0x60526590)) = box17457_5_gram7_run0 := by decide +kernel

private theorem box17457_5_gram7_run : box17457_5_gram6_left.bind (run row17457Orientation.signs 2 0x60526590) = box17457_5_gram7_run0 :=
  box17457_5_gram7_run0_eq

def box17457_5_gram7 : Tree 12 := .close 2 0x60526590
private theorem box17457_5_gram7_checked : box17457_5_gram7.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box17457_5_gram7_run (by decide +kernel)

private def box17457_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram6_right.bind (run row17457Orientation.signs 2 0x76506590))).map Grid.toRows)
private def box17457_5_gram8_run0 : Option (Grid 12) := box17457_5_gram8_run0Rows.map Grid.ofRows
private theorem box17457_5_gram8_run0_eq : (box17457_5_gram6_right.bind (run row17457Orientation.signs 2 0x76506590)) = box17457_5_gram8_run0 := by decide +kernel

private theorem box17457_5_gram8_run : box17457_5_gram6_right.bind (run row17457Orientation.signs 2 0x76506590) = box17457_5_gram8_run0 :=
  box17457_5_gram8_run0_eq

private def box17457_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram8_run0 0 0 3 5 (-89116408366095) false).map Grid.toRows)
private def box17457_5_gram8_left : Option (Grid 12) := box17457_5_gram8_leftRows.map Grid.ofRows
private theorem box17457_5_gram8_left_eq : splitChild? row17457Orientation.signs box17457_5_gram8_run0 0 0 3 5 (-89116408366095) false = box17457_5_gram8_left := by decide +kernel

private def box17457_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram8_run0 0 0 3 5 (-89116408366095) true).map Grid.toRows)
private def box17457_5_gram8_right : Option (Grid 12) := box17457_5_gram8_rightRows.map Grid.ofRows
private theorem box17457_5_gram8_right_eq : splitChild? row17457Orientation.signs box17457_5_gram8_run0 0 0 3 5 (-89116408366095) true = box17457_5_gram8_right := by decide +kernel

private def box17457_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram8_left.bind (run row17457Orientation.signs 30 0x879597a5a985a875a8b497629281849021309143403132404310403142504310403132804310ba42403143108695b9859853425380534053b5434031))).map Grid.toRows)
private def box17457_5_gram9_run0 : Option (Grid 12) := box17457_5_gram9_run0Rows.map Grid.ofRows
private theorem box17457_5_gram9_run0_eq : (box17457_5_gram8_left.bind (run row17457Orientation.signs 30 0x879597a5a985a875a8b497629281849021309143403132404310403142504310403132804310ba42403143108695b9859853425380534053b5434031)) = box17457_5_gram9_run0 := by decide +kernel

private theorem box17457_5_gram9_run : box17457_5_gram8_left.bind (run row17457Orientation.signs 30 0x879597a5a985a875a8b497629281849021309143403132404310403142504310403132804310ba42403143108695b9859853425380534053b5434031) = box17457_5_gram9_run0 :=
  box17457_5_gram9_run0_eq

private def box17457_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram9_run0 0 0 0 5 (90832064035210) false).map Grid.toRows)
private def box17457_5_gram9_left : Option (Grid 12) := box17457_5_gram9_leftRows.map Grid.ofRows
private theorem box17457_5_gram9_left_eq : splitChild? row17457Orientation.signs box17457_5_gram9_run0 0 0 0 5 (90832064035210) false = box17457_5_gram9_left := by decide +kernel

private def box17457_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram9_run0 0 0 0 5 (90832064035210) true).map Grid.toRows)
private def box17457_5_gram9_right : Option (Grid 12) := box17457_5_gram9_rightRows.map Grid.ofRows
private theorem box17457_5_gram9_right_eq : splitChild? row17457Orientation.signs box17457_5_gram9_run0 0 0 0 5 (90832064035210) true = box17457_5_gram9_right := by decide +kernel

private def box17457_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram9_left.bind (run row17457Orientation.signs 11 0x867287b1715086957062765065207065605265905130))).map Grid.toRows)
private def box17457_5_gram10_run0 : Option (Grid 12) := box17457_5_gram10_run0Rows.map Grid.ofRows
private theorem box17457_5_gram10_run0_eq : (box17457_5_gram9_left.bind (run row17457Orientation.signs 11 0x867287b1715086957062765065207065605265905130)) = box17457_5_gram10_run0 := by decide +kernel

private theorem box17457_5_gram10_run : box17457_5_gram9_left.bind (run row17457Orientation.signs 11 0x867287b1715086957062765065207065605265905130) = box17457_5_gram10_run0 :=
  box17457_5_gram10_run0_eq

def box17457_5_gram10 : Tree 12 := .close 11 0x867287b1715086957062765065207065605265905130
private theorem box17457_5_gram10_checked : box17457_5_gram10.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box17457_5_gram10_run (by decide +kernel)

private def box17457_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram9_right.bind (run row17457Orientation.signs 32 0xb590b960b560652060b8b6a7b096b094b943904376a2b672b64286328091b981b281ba51b2414031b32186906490918042502150324021404310b287a29687958295a9859485a875a8b451b4b0548493805340539143904387b297624052ba428091b581b2819281b2414031765043504250215051306520))).map Grid.toRows)
private def box17457_5_gram11_run0 : Option (Grid 12) := box17457_5_gram11_run0Rows.map Grid.ofRows
private theorem box17457_5_gram11_run0_eq : (box17457_5_gram9_right.bind (run row17457Orientation.signs 32 0xb590b960b560652060b8b6a7b096b094b943904376a2b672b64286328091b981b281ba51b2414031b32186906490918042502150324021404310b287a29687958295a9859485a875a8b451b4b0548493805340539143904387b297624052ba428091b581b2819281b2414031765043504250215051306520)) = box17457_5_gram11_run0 := by decide +kernel

private def box17457_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram11_run0.bind (run row17457Orientation.signs 28 0xb590b960b560652060b8b6a7b096b094b943904376a2b672b64286328091b981b281ba51b2414031b3218690649091804250215032402140))).map Grid.toRows)
private def box17457_5_gram11_run32 : Option (Grid 12) := box17457_5_gram11_run32Rows.map Grid.ofRows
private theorem box17457_5_gram11_run32_eq : (box17457_5_gram11_run0.bind (run row17457Orientation.signs 28 0xb590b960b560652060b8b6a7b096b094b943904376a2b672b64286328091b981b281ba51b2414031b3218690649091804250215032402140)) = box17457_5_gram11_run32 := by decide +kernel

private theorem box17457_5_gram11_run : box17457_5_gram9_right.bind (run row17457Orientation.signs 60 0xb590b960b560652060b8b6a7b096b094b943904376a2b672b64286328091b981b281ba51b2414031b32186906490918042502150324021404310b287a29687958295a9859485a875a8b451b4b0548493805340539143904387b297624052ba428091b581b2819281b2414031765043504250215051306520) = box17457_5_gram11_run32 :=
  run_from_eq row17457Orientation.signs 32 28 0xb590b960b560652060b8b6a7b096b094b943904376a2b672b64286328091b981b281ba51b2414031b32186906490918042502150324021404310b287a29687958295a9859485a875a8b451b4b0548493805340539143904387b297624052ba428091b581b2819281b2414031765043504250215051306520 box17457_5_gram11_run0_eq (box17457_5_gram11_run32_eq)

def box17457_5_gram11 : Tree 12 := .close 60 0xb590b960b560652060b8b6a7b096b094b943904376a2b672b64286328091b981b281ba51b2414031b32186906490918042502150324021404310b287a29687958295a9859485a875a8b451b4b0548493805340539143904387b297624052ba428091b581b2819281b2414031765043504250215051306520
private theorem box17457_5_gram11_checked : box17457_5_gram11.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box17457_5_gram11_run (by decide +kernel)

def box17457_5_gram9 : Tree 12 := .split 30 0x879597a5a985a875a8b497629281849021309143403132404310403142504310403132804310ba42403143108695b9859853425380534053b5434031 0 5 (90832064035210) box17457_5_gram10 box17457_5_gram11
private theorem box17457_5_gram9_checked : box17457_5_gram9.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box17457_5_gram9_run box17457_5_gram9_left_eq box17457_5_gram9_right_eq box17457_5_gram10_checked box17457_5_gram11_checked

private def box17457_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram8_right.bind (run row17457Orientation.signs 1 0x9853))).map Grid.toRows)
private def box17457_5_gram12_run0 : Option (Grid 12) := box17457_5_gram12_run0Rows.map Grid.ofRows
private theorem box17457_5_gram12_run0_eq : (box17457_5_gram8_right.bind (run row17457Orientation.signs 1 0x9853)) = box17457_5_gram12_run0 := by decide +kernel

private theorem box17457_5_gram12_run : box17457_5_gram8_right.bind (run row17457Orientation.signs 1 0x9853) = box17457_5_gram12_run0 :=
  box17457_5_gram12_run0_eq

private def box17457_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram12_run0 0 0 0 5 (90832064035210) false).map Grid.toRows)
private def box17457_5_gram12_left : Option (Grid 12) := box17457_5_gram12_leftRows.map Grid.ofRows
private theorem box17457_5_gram12_left_eq : splitChild? row17457Orientation.signs box17457_5_gram12_run0 0 0 0 5 (90832064035210) false = box17457_5_gram12_left := by decide +kernel

private def box17457_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram12_run0 0 0 0 5 (90832064035210) true).map Grid.toRows)
private def box17457_5_gram12_right : Option (Grid 12) := box17457_5_gram12_rightRows.map Grid.ofRows
private theorem box17457_5_gram12_right_eq : splitChild? row17457Orientation.signs box17457_5_gram12_run0 0 0 0 5 (90832064035210) true = box17457_5_gram12_right := by decide +kernel

private def box17457_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram12_left.bind (run row17457Orientation.signs 27 0xa065a094403143216590a96042502130a075908380537562706260528032403165907650652032108095706590536052659021505130))).map Grid.toRows)
private def box17457_5_gram13_run0 : Option (Grid 12) := box17457_5_gram13_run0Rows.map Grid.ofRows
private theorem box17457_5_gram13_run0_eq : (box17457_5_gram12_left.bind (run row17457Orientation.signs 27 0xa065a094403143216590a96042502130a075908380537562706260528032403165907650652032108095706590536052659021505130)) = box17457_5_gram13_run0 := by decide +kernel

private theorem box17457_5_gram13_run : box17457_5_gram12_left.bind (run row17457Orientation.signs 27 0xa065a094403143216590a96042502130a075908380537562706260528032403165907650652032108095706590536052659021505130) = box17457_5_gram13_run0 :=
  box17457_5_gram13_run0_eq

def box17457_5_gram13 : Tree 12 := .close 27 0xa065a094403143216590a96042502130a075908380537562706260528032403165907650652032108095706590536052659021505130
private theorem box17457_5_gram13_checked : box17457_5_gram13.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box17457_5_gram13_run (by decide +kernel)

private def box17457_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram12_right.bind (run row17457Orientation.signs 9 0x403191434310403143104053403176506520))).map Grid.toRows)
private def box17457_5_gram14_run0 : Option (Grid 12) := box17457_5_gram14_run0Rows.map Grid.ofRows
private theorem box17457_5_gram14_run0_eq : (box17457_5_gram12_right.bind (run row17457Orientation.signs 9 0x403191434310403143104053403176506520)) = box17457_5_gram14_run0 := by decide +kernel

private theorem box17457_5_gram14_run : box17457_5_gram12_right.bind (run row17457Orientation.signs 9 0x403191434310403143104053403176506520) = box17457_5_gram14_run0 :=
  box17457_5_gram14_run0_eq

private def box17457_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram14_run0 0 0 3 5 (-77427599344694) false).map Grid.toRows)
private def box17457_5_gram14_left : Option (Grid 12) := box17457_5_gram14_leftRows.map Grid.ofRows
private theorem box17457_5_gram14_left_eq : splitChild? row17457Orientation.signs box17457_5_gram14_run0 0 0 3 5 (-77427599344694) false = box17457_5_gram14_left := by decide +kernel

private def box17457_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram14_run0 0 0 3 5 (-77427599344694) true).map Grid.toRows)
private def box17457_5_gram14_right : Option (Grid 12) := box17457_5_gram14_rightRows.map Grid.ofRows
private theorem box17457_5_gram14_right_eq : splitChild? row17457Orientation.signs box17457_5_gram14_run0 0 0 3 5 (-77427599344694) true = box17457_5_gram14_right := by decide +kernel

private def box17457_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram14_left.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a0949043ba82b981b2814031ba90a8909180a960431082b7b287a296a9859485a975a875a8b4b094845392539143904387b28762ba428091b981b281a0414031869032404310b2878795829594858193845392539143904387b276a2a1829762a062b28140319180425032404310b287a29697a58295a9859485a875a8b4819384539253914387b28762ba428091b281403191804250215032404310b28782958193519392539143809192814031849091804250324043108695b985b0549853425380534053b5439143809140314350425021505130))).map Grid.toRows)
private def box17457_5_gram15_run0 : Option (Grid 12) := box17457_5_gram15_run0Rows.map Grid.ofRows
private theorem box17457_5_gram15_run0_eq : (box17457_5_gram14_left.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a0949043ba82b981b2814031ba90a8909180a960431082b7b287a296a9859485a975a875a8b4b094845392539143904387b28762ba428091b981b281a0414031869032404310b2878795829594858193845392539143904387b276a2a1829762a062b28140319180425032404310b287a29697a58295a9859485a875a8b4819384539253914387b28762ba428091b281403191804250215032404310b28782958193519392539143809192814031849091804250324043108695b985b0549853425380534053b5439143809140314350425021505130)) = box17457_5_gram15_run0 := by decide +kernel

private def box17457_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram15_run0.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a0949043ba82b981b2814031ba90a8909180a960431082b7b287a296a9859485a975a875a8b4b094845392539143904387b28762ba428091b981b281a0414031869032404310b2878795829594858193845392539143904387b276a2a1829762a062b28140319180425032404310b287a29697a58295a9859485a875a8b4819384539253914387b28762ba428091b281403191804250))).map Grid.toRows)
private def box17457_5_gram15_run32 : Option (Grid 12) := box17457_5_gram15_run32Rows.map Grid.ofRows
private theorem box17457_5_gram15_run32_eq : (box17457_5_gram15_run0.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a0949043ba82b981b2814031ba90a8909180a960431082b7b287a296a9859485a975a875a8b4b094845392539143904387b28762ba428091b981b281a0414031869032404310b2878795829594858193845392539143904387b276a2a1829762a062b28140319180425032404310b287a29697a58295a9859485a875a8b4819384539253914387b28762ba428091b281403191804250)) = box17457_5_gram15_run32 := by decide +kernel

private def box17457_5_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram15_run32.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a0949043ba82b981b2814031ba90a8909180a960431082b7b287a296a9859485a975a875a8b4b094845392539143904387b28762ba428091b981b281a0414031869032404310b2878795829594858193845392539143))).map Grid.toRows)
private def box17457_5_gram15_run64 : Option (Grid 12) := box17457_5_gram15_run64Rows.map Grid.ofRows
private theorem box17457_5_gram15_run64_eq : (box17457_5_gram15_run32.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a0949043ba82b981b2814031ba90a8909180a960431082b7b287a296a9859485a975a875a8b4b094845392539143904387b28762ba428091b981b281a0414031869032404310b2878795829594858193845392539143)) = box17457_5_gram15_run64 := by decide +kernel

private def box17457_5_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram15_run64.bind (run row17457Orientation.signs 14 0xa096a9b4b9a4a0949043ba82b981b2814031ba90a8909180a9604310))).map Grid.toRows)
private def box17457_5_gram15_run96 : Option (Grid 12) := box17457_5_gram15_run96Rows.map Grid.ofRows
private theorem box17457_5_gram15_run96_eq : (box17457_5_gram15_run64.bind (run row17457Orientation.signs 14 0xa096a9b4b9a4a0949043ba82b981b2814031ba90a8909180a9604310)) = box17457_5_gram15_run96 := by decide +kernel

private theorem box17457_5_gram15_run : box17457_5_gram14_left.bind (run row17457Orientation.signs 110 0xa096a9b4b9a4a0949043ba82b981b2814031ba90a8909180a960431082b7b287a296a9859485a975a875a8b4b094845392539143904387b28762ba428091b981b281a0414031869032404310b2878795829594858193845392539143904387b276a2a1829762a062b28140319180425032404310b287a29697a58295a9859485a875a8b4819384539253914387b28762ba428091b281403191804250215032404310b28782958193519392539143809192814031849091804250324043108695b985b0549853425380534053b5439143809140314350425021505130) = box17457_5_gram15_run96 :=
  run_from_eq row17457Orientation.signs 32 78 0xa096a9b4b9a4a0949043ba82b981b2814031ba90a8909180a960431082b7b287a296a9859485a975a875a8b4b094845392539143904387b28762ba428091b981b281a0414031869032404310b2878795829594858193845392539143904387b276a2a1829762a062b28140319180425032404310b287a29697a58295a9859485a875a8b4819384539253914387b28762ba428091b281403191804250215032404310b28782958193519392539143809192814031849091804250324043108695b985b0549853425380534053b5439143809140314350425021505130 box17457_5_gram15_run0_eq (run_from_eq row17457Orientation.signs 32 46 0xa096a9b4b9a4a0949043ba82b981b2814031ba90a8909180a960431082b7b287a296a9859485a975a875a8b4b094845392539143904387b28762ba428091b981b281a0414031869032404310b2878795829594858193845392539143904387b276a2a1829762a062b28140319180425032404310b287a29697a58295a9859485a875a8b4819384539253914387b28762ba428091b281403191804250 box17457_5_gram15_run32_eq (run_from_eq row17457Orientation.signs 32 14 0xa096a9b4b9a4a0949043ba82b981b2814031ba90a8909180a960431082b7b287a296a9859485a975a875a8b4b094845392539143904387b28762ba428091b981b281a0414031869032404310b2878795829594858193845392539143 box17457_5_gram15_run64_eq (box17457_5_gram15_run96_eq)))

def box17457_5_gram15 : Tree 12 := .close 110 0xa096a9b4b9a4a0949043ba82b981b2814031ba90a8909180a960431082b7b287a296a9859485a975a875a8b4b094845392539143904387b28762ba428091b981b281a0414031869032404310b2878795829594858193845392539143904387b276a2a1829762a062b28140319180425032404310b287a29697a58295a9859485a875a8b4819384539253914387b28762ba428091b281403191804250215032404310b28782958193519392539143809192814031849091804250324043108695b985b0549853425380534053b5439143809140314350425021505130
private theorem box17457_5_gram15_checked : box17457_5_gram15.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box17457_5_gram15_run (by decide +kernel)

private def box17457_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram14_right.bind (run row17457Orientation.signs 21 0x82b7b28182b78762b2818690765021308295706592839253659032503210869598539053805321505130))).map Grid.toRows)
private def box17457_5_gram16_run0 : Option (Grid 12) := box17457_5_gram16_run0Rows.map Grid.ofRows
private theorem box17457_5_gram16_run0_eq : (box17457_5_gram14_right.bind (run row17457Orientation.signs 21 0x82b7b28182b78762b2818690765021308295706592839253659032503210869598539053805321505130)) = box17457_5_gram16_run0 := by decide +kernel

private theorem box17457_5_gram16_run : box17457_5_gram14_right.bind (run row17457Orientation.signs 21 0x82b7b28182b78762b2818690765021308295706592839253659032503210869598539053805321505130) = box17457_5_gram16_run0 :=
  box17457_5_gram16_run0_eq

def box17457_5_gram16 : Tree 12 := .close 21 0x82b7b28182b78762b2818690765021308295706592839253659032503210869598539053805321505130
private theorem box17457_5_gram16_checked : box17457_5_gram16.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box17457_5_gram16_run (by decide +kernel)

def box17457_5_gram14 : Tree 12 := .split 9 0x403191434310403143104053403176506520 3 5 (-77427599344694) box17457_5_gram15 box17457_5_gram16
private theorem box17457_5_gram14_checked : box17457_5_gram14.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box17457_5_gram14_run box17457_5_gram14_left_eq box17457_5_gram14_right_eq box17457_5_gram15_checked box17457_5_gram16_checked

def box17457_5_gram12 : Tree 12 := .split 1 0x9853 0 5 (90832064035210) box17457_5_gram13 box17457_5_gram14
private theorem box17457_5_gram12_checked : box17457_5_gram12.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box17457_5_gram12_run box17457_5_gram12_left_eq box17457_5_gram12_right_eq box17457_5_gram13_checked box17457_5_gram14_checked

def box17457_5_gram8 : Tree 12 := .split 2 0x76506590 3 5 (-89116408366095) box17457_5_gram9 box17457_5_gram12
private theorem box17457_5_gram8_checked : box17457_5_gram8.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box17457_5_gram8_run box17457_5_gram8_left_eq box17457_5_gram8_right_eq box17457_5_gram9_checked box17457_5_gram12_checked

def box17457_5_gram6 : Tree 12 := .split 0 0x0 0 5 (68390735821246) box17457_5_gram7 box17457_5_gram8
private theorem box17457_5_gram6_checked : box17457_5_gram6.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box17457_5_gram6_run box17457_5_gram6_left_eq box17457_5_gram6_right_eq box17457_5_gram7_checked box17457_5_gram8_checked

private def box17457_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram5_right.bind (run row17457Orientation.signs 10 0x5398985353989853539898535398985353989853))).map Grid.toRows)
private def box17457_5_gram17_run0 : Option (Grid 12) := box17457_5_gram17_run0Rows.map Grid.ofRows
private theorem box17457_5_gram17_run0_eq : (box17457_5_gram5_right.bind (run row17457Orientation.signs 10 0x5398985353989853539898535398985353989853)) = box17457_5_gram17_run0 := by decide +kernel

private theorem box17457_5_gram17_run : box17457_5_gram5_right.bind (run row17457Orientation.signs 10 0x5398985353989853539898535398985353989853) = box17457_5_gram17_run0 :=
  box17457_5_gram17_run0_eq

private def box17457_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram17_run0 0 0 0 5 (68390735821246) false).map Grid.toRows)
private def box17457_5_gram17_left : Option (Grid 12) := box17457_5_gram17_leftRows.map Grid.ofRows
private theorem box17457_5_gram17_left_eq : splitChild? row17457Orientation.signs box17457_5_gram17_run0 0 0 0 5 (68390735821246) false = box17457_5_gram17_left := by decide +kernel

private def box17457_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram17_run0 0 0 0 5 (68390735821246) true).map Grid.toRows)
private def box17457_5_gram17_right : Option (Grid 12) := box17457_5_gram17_rightRows.map Grid.ofRows
private theorem box17457_5_gram17_right_eq : splitChild? row17457Orientation.signs box17457_5_gram17_run0 0 0 0 5 (68390735821246) true = box17457_5_gram17_right := by decide +kernel

private def box17457_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram17_left.bind (run row17457Orientation.signs 2 0x60526590))).map Grid.toRows)
private def box17457_5_gram18_run0 : Option (Grid 12) := box17457_5_gram18_run0Rows.map Grid.ofRows
private theorem box17457_5_gram18_run0_eq : (box17457_5_gram17_left.bind (run row17457Orientation.signs 2 0x60526590)) = box17457_5_gram18_run0 := by decide +kernel

private theorem box17457_5_gram18_run : box17457_5_gram17_left.bind (run row17457Orientation.signs 2 0x60526590) = box17457_5_gram18_run0 :=
  box17457_5_gram18_run0_eq

def box17457_5_gram18 : Tree 12 := .close 2 0x60526590
private theorem box17457_5_gram18_checked : box17457_5_gram18.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box17457_5_gram18_run (by decide +kernel)

private def box17457_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram17_right.bind (run row17457Orientation.signs 32 0xb287829570659253905387b287628690765032105398b287876260528690765021307120321092659853659021303210539886958095985390538053215051306520))).map Grid.toRows)
private def box17457_5_gram19_run0 : Option (Grid 12) := box17457_5_gram19_run0Rows.map Grid.ofRows
private theorem box17457_5_gram19_run0_eq : (box17457_5_gram17_right.bind (run row17457Orientation.signs 32 0xb287829570659253905387b287628690765032105398b287876260528690765021307120321092659853659021303210539886958095985390538053215051306520)) = box17457_5_gram19_run0 := by decide +kernel

private def box17457_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram19_run0.bind (run row17457Orientation.signs 1 0xb287))).map Grid.toRows)
private def box17457_5_gram19_run32 : Option (Grid 12) := box17457_5_gram19_run32Rows.map Grid.ofRows
private theorem box17457_5_gram19_run32_eq : (box17457_5_gram19_run0.bind (run row17457Orientation.signs 1 0xb287)) = box17457_5_gram19_run32 := by decide +kernel

private theorem box17457_5_gram19_run : box17457_5_gram17_right.bind (run row17457Orientation.signs 33 0xb287829570659253905387b287628690765032105398b287876260528690765021307120321092659853659021303210539886958095985390538053215051306520) = box17457_5_gram19_run32 :=
  run_from_eq row17457Orientation.signs 32 1 0xb287829570659253905387b287628690765032105398b287876260528690765021307120321092659853659021303210539886958095985390538053215051306520 box17457_5_gram19_run0_eq (box17457_5_gram19_run32_eq)

private def box17457_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram19_run32 0 0 0 5 (90832064035210) false).map Grid.toRows)
private def box17457_5_gram19_left : Option (Grid 12) := box17457_5_gram19_leftRows.map Grid.ofRows
private theorem box17457_5_gram19_left_eq : splitChild? row17457Orientation.signs box17457_5_gram19_run32 0 0 0 5 (90832064035210) false = box17457_5_gram19_left := by decide +kernel

private def box17457_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram19_run32 0 0 0 5 (90832064035210) true).map Grid.toRows)
private def box17457_5_gram19_right : Option (Grid 12) := box17457_5_gram19_rightRows.map Grid.ofRows
private theorem box17457_5_gram19_right_eq : splitChild? row17457Orientation.signs box17457_5_gram19_run32 0 0 0 5 (90832064035210) true = box17457_5_gram19_right := by decide +kernel

private def box17457_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram19_left.bind (run row17457Orientation.signs 10 0x507676a560a5a075756270626052659076506520))).map Grid.toRows)
private def box17457_5_gram20_run0 : Option (Grid 12) := box17457_5_gram20_run0Rows.map Grid.ofRows
private theorem box17457_5_gram20_run0_eq : (box17457_5_gram19_left.bind (run row17457Orientation.signs 10 0x507676a560a5a075756270626052659076506520)) = box17457_5_gram20_run0 := by decide +kernel

private theorem box17457_5_gram20_run : box17457_5_gram19_left.bind (run row17457Orientation.signs 10 0x507676a560a5a075756270626052659076506520) = box17457_5_gram20_run0 :=
  box17457_5_gram20_run0_eq

def box17457_5_gram20 : Tree 12 := .close 10 0x507676a560a5a075756270626052659076506520
private theorem box17457_5_gram20_checked : box17457_5_gram20.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box17457_5_gram20_run (by decide +kernel)

private def box17457_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram19_right.bind (run row17457Orientation.signs 12 0x876287b186907650715081309083805387b2718221505130))).map Grid.toRows)
private def box17457_5_gram21_run0 : Option (Grid 12) := box17457_5_gram21_run0Rows.map Grid.ofRows
private theorem box17457_5_gram21_run0_eq : (box17457_5_gram19_right.bind (run row17457Orientation.signs 12 0x876287b186907650715081309083805387b2718221505130)) = box17457_5_gram21_run0 := by decide +kernel

private theorem box17457_5_gram21_run : box17457_5_gram19_right.bind (run row17457Orientation.signs 12 0x876287b186907650715081309083805387b2718221505130) = box17457_5_gram21_run0 :=
  box17457_5_gram21_run0_eq

def box17457_5_gram21 : Tree 12 := .close 12 0x876287b186907650715081309083805387b2718221505130
private theorem box17457_5_gram21_checked : box17457_5_gram21.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box17457_5_gram21_run (by decide +kernel)

def box17457_5_gram19 : Tree 12 := .split 33 0xb287829570659253905387b287628690765032105398b287876260528690765021307120321092659853659021303210539886958095985390538053215051306520 0 5 (90832064035210) box17457_5_gram20 box17457_5_gram21
private theorem box17457_5_gram19_checked : box17457_5_gram19.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box17457_5_gram19_run box17457_5_gram19_left_eq box17457_5_gram19_right_eq box17457_5_gram20_checked box17457_5_gram21_checked

def box17457_5_gram17 : Tree 12 := .split 10 0x5398985353989853539898535398985353989853 0 5 (68390735821246) box17457_5_gram18 box17457_5_gram19
private theorem box17457_5_gram17_checked : box17457_5_gram17.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box17457_5_gram17_run box17457_5_gram17_left_eq box17457_5_gram17_right_eq box17457_5_gram18_checked box17457_5_gram19_checked

def box17457_5_gram5 : Tree 12 := .split 1 0x7052 3 5 (-65738790323292) box17457_5_gram6 box17457_5_gram17
private theorem box17457_5_gram5_checked : box17457_5_gram5.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box17457_5_gram5_run box17457_5_gram5_left_eq box17457_5_gram5_right_eq box17457_5_gram6_checked box17457_5_gram17_checked

private theorem box17457_5_gram22_run : box17457_5_gram4_right.bind (run row17457Orientation.signs 0 0x0) = box17457_5_gram4_right :=
  run_from_zero row17457Orientation.signs 0 box17457_5_gram4_right

private def box17457_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram4_right 0 0 3 5 (-65738790323292) false).map Grid.toRows)
private def box17457_5_gram22_left : Option (Grid 12) := box17457_5_gram22_leftRows.map Grid.ofRows
private theorem box17457_5_gram22_left_eq : splitChild? row17457Orientation.signs box17457_5_gram4_right 0 0 3 5 (-65738790323292) false = box17457_5_gram22_left := by decide +kernel

private def box17457_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram4_right 0 0 3 5 (-65738790323292) true).map Grid.toRows)
private def box17457_5_gram22_right : Option (Grid 12) := box17457_5_gram22_rightRows.map Grid.ofRows
private theorem box17457_5_gram22_right_eq : splitChild? row17457Orientation.signs box17457_5_gram4_right 0 0 3 5 (-65738790323292) true = box17457_5_gram22_right := by decide +kernel

private def box17457_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram22_left.bind (run row17457Orientation.signs 32 0xb2878295904387b28132b281a041403142502150924032405140214051304310a094a15450434031425051305310431090435043403153104310403151404310b28740314310504340314310a35498534253405373524031))).map Grid.toRows)
private def box17457_5_gram23_run0 : Option (Grid 12) := box17457_5_gram23_run0Rows.map Grid.ofRows
private theorem box17457_5_gram23_run0_eq : (box17457_5_gram22_left.bind (run row17457Orientation.signs 32 0xb2878295904387b28132b281a041403142502150924032405140214051304310a094a15450434031425051305310431090435043403153104310403151404310b28740314310504340314310a35498534253405373524031)) = box17457_5_gram23_run0 := by decide +kernel

private def box17457_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram23_run0.bind (run row17457Orientation.signs 12 0xb2878295904387b28132b281a04140314250215092403240))).map Grid.toRows)
private def box17457_5_gram23_run32 : Option (Grid 12) := box17457_5_gram23_run32Rows.map Grid.ofRows
private theorem box17457_5_gram23_run32_eq : (box17457_5_gram23_run0.bind (run row17457Orientation.signs 12 0xb2878295904387b28132b281a04140314250215092403240)) = box17457_5_gram23_run32 := by decide +kernel

private theorem box17457_5_gram23_run : box17457_5_gram22_left.bind (run row17457Orientation.signs 44 0xb2878295904387b28132b281a041403142502150924032405140214051304310a094a15450434031425051305310431090435043403153104310403151404310b28740314310504340314310a35498534253405373524031) = box17457_5_gram23_run32 :=
  run_from_eq row17457Orientation.signs 32 12 0xb2878295904387b28132b281a041403142502150924032405140214051304310a094a15450434031425051305310431090435043403153104310403151404310b28740314310504340314310a35498534253405373524031 box17457_5_gram23_run0_eq (box17457_5_gram23_run32_eq)

private def box17457_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram23_run32 0 0 0 5 (127844079449295) false).map Grid.toRows)
private def box17457_5_gram23_left : Option (Grid 12) := box17457_5_gram23_leftRows.map Grid.ofRows
private theorem box17457_5_gram23_left_eq : splitChild? row17457Orientation.signs box17457_5_gram23_run32 0 0 0 5 (127844079449295) false = box17457_5_gram23_left := by decide +kernel

private def box17457_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_5_gram23_run32 0 0 0 5 (127844079449295) true).map Grid.toRows)
private def box17457_5_gram23_right : Option (Grid 12) := box17457_5_gram23_rightRows.map Grid.ofRows
private theorem box17457_5_gram23_right_eq : splitChild? row17457Orientation.signs box17457_5_gram23_run32 0 0 0 5 (127844079449295) true = box17457_5_gram23_right := by decide +kernel

private def box17457_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram23_left.bind (run row17457Orientation.signs 32 0x32a4a394a273a382738287b1a9607150a840324051407120a29673a570a58295a985a8b4a394a094a893845392538053904387b27052ba4284328132b2814031a960a950a35092504250215032402140513053104310))).map Grid.toRows)
private def box17457_5_gram24_run0 : Option (Grid 12) := box17457_5_gram24_run0Rows.map Grid.ofRows
private theorem box17457_5_gram24_run0_eq : (box17457_5_gram23_left.bind (run row17457Orientation.signs 32 0x32a4a394a273a382738287b1a9607150a840324051407120a29673a570a58295a985a8b4a394a094a893845392538053904387b27052ba4284328132b2814031a960a950a35092504250215032402140513053104310)) = box17457_5_gram24_run0 := by decide +kernel

private def box17457_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram24_run0.bind (run row17457Orientation.signs 11 0x32a4a394a273a382738287b1a9607150a84032405140))).map Grid.toRows)
private def box17457_5_gram24_run32 : Option (Grid 12) := box17457_5_gram24_run32Rows.map Grid.ofRows
private theorem box17457_5_gram24_run32_eq : (box17457_5_gram24_run0.bind (run row17457Orientation.signs 11 0x32a4a394a273a382738287b1a9607150a84032405140)) = box17457_5_gram24_run32 := by decide +kernel

private theorem box17457_5_gram24_run : box17457_5_gram23_left.bind (run row17457Orientation.signs 43 0x32a4a394a273a382738287b1a9607150a840324051407120a29673a570a58295a985a8b4a394a094a893845392538053904387b27052ba4284328132b2814031a960a950a35092504250215032402140513053104310) = box17457_5_gram24_run32 :=
  run_from_eq row17457Orientation.signs 32 11 0x32a4a394a273a382738287b1a9607150a840324051407120a29673a570a58295a985a8b4a394a094a893845392538053904387b27052ba4284328132b2814031a960a950a35092504250215032402140513053104310 box17457_5_gram24_run0_eq (box17457_5_gram24_run32_eq)

def box17457_5_gram24 : Tree 12 := .close 43 0x32a4a394a273a382738287b1a9607150a840324051407120a29673a570a58295a985a8b4a394a094a893845392538053904387b27052ba4284328132b2814031a960a950a35092504250215032402140513053104310
private theorem box17457_5_gram24_checked : box17457_5_gram24.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box17457_5_gram24_run (by decide +kernel)

private def box17457_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram23_right.bind (run row17457Orientation.signs 1 0x4350))).map Grid.toRows)
private def box17457_5_gram25_run0 : Option (Grid 12) := box17457_5_gram25_run0Rows.map Grid.ofRows
private theorem box17457_5_gram25_run0_eq : (box17457_5_gram23_right.bind (run row17457Orientation.signs 1 0x4350)) = box17457_5_gram25_run0 := by decide +kernel

private theorem box17457_5_gram25_run : box17457_5_gram23_right.bind (run row17457Orientation.signs 1 0x4350) = box17457_5_gram25_run0 :=
  box17457_5_gram25_run0_eq

def box17457_5_gram25 : Tree 12 := .close 1 0x4350
private theorem box17457_5_gram25_checked : box17457_5_gram25.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box17457_5_gram25_run (by decide +kernel)

def box17457_5_gram23 : Tree 12 := .split 44 0xb2878295904387b28132b281a041403142502150924032405140214051304310a094a15450434031425051305310431090435043403153104310403151404310b28740314310504340314310a35498534253405373524031 0 5 (127844079449295) box17457_5_gram24 box17457_5_gram25
private theorem box17457_5_gram23_checked : box17457_5_gram23.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box17457_5_gram23_run box17457_5_gram23_left_eq box17457_5_gram23_right_eq box17457_5_gram24_checked box17457_5_gram25_checked

private def box17457_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram22_right.bind (run row17457Orientation.signs 32 0x94a6a9b4ba42b981b281a28164909180218082959485a8b48193985384539253425380539143ba428091b2819281903140319180218032404310539898534253805340539143403184904250431053985098b9858193985380534053809140313280918043105398985380534053b5434031539898539143))).map Grid.toRows)
private def box17457_5_gram26_run0 : Option (Grid 12) := box17457_5_gram26_run0Rows.map Grid.ofRows
private theorem box17457_5_gram26_run0_eq : (box17457_5_gram22_right.bind (run row17457Orientation.signs 32 0x94a6a9b4ba42b981b281a28164909180218082959485a8b48193985384539253425380539143ba428091b2819281903140319180218032404310539898534253805340539143403184904250431053985098b9858193985380534053809140313280918043105398985380534053b5434031539898539143)) = box17457_5_gram26_run0 := by decide +kernel

private def box17457_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_5_gram26_run0.bind (run row17457Orientation.signs 28 0x94a6a9b4ba42b981b281a28164909180218082959485a8b48193985384539253425380539143ba428091b281928190314031918021803240))).map Grid.toRows)
private def box17457_5_gram26_run32 : Option (Grid 12) := box17457_5_gram26_run32Rows.map Grid.ofRows
private theorem box17457_5_gram26_run32_eq : (box17457_5_gram26_run0.bind (run row17457Orientation.signs 28 0x94a6a9b4ba42b981b281a28164909180218082959485a8b48193985384539253425380539143ba428091b281928190314031918021803240)) = box17457_5_gram26_run32 := by decide +kernel

private theorem box17457_5_gram26_run : box17457_5_gram22_right.bind (run row17457Orientation.signs 60 0x94a6a9b4ba42b981b281a28164909180218082959485a8b48193985384539253425380539143ba428091b2819281903140319180218032404310539898534253805340539143403184904250431053985098b9858193985380534053809140313280918043105398985380534053b5434031539898539143) = box17457_5_gram26_run32 :=
  run_from_eq row17457Orientation.signs 32 28 0x94a6a9b4ba42b981b281a28164909180218082959485a8b48193985384539253425380539143ba428091b2819281903140319180218032404310539898534253805340539143403184904250431053985098b9858193985380534053809140313280918043105398985380534053b5434031539898539143 box17457_5_gram26_run0_eq (box17457_5_gram26_run32_eq)

def box17457_5_gram26 : Tree 12 := .close 60 0x94a6a9b4ba42b981b281a28164909180218082959485a8b48193985384539253425380539143ba428091b2819281903140319180218032404310539898534253805340539143403184904250431053985098b9858193985380534053809140313280918043105398985380534053b5434031539898539143
private theorem box17457_5_gram26_checked : box17457_5_gram26.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box17457_5_gram26_run (by decide +kernel)

def box17457_5_gram22 : Tree 12 := .split 0 0x0 3 5 (-65738790323292) box17457_5_gram23 box17457_5_gram26
private theorem box17457_5_gram22_checked : box17457_5_gram22.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box17457_5_gram22_run box17457_5_gram22_left_eq box17457_5_gram22_right_eq box17457_5_gram23_checked box17457_5_gram26_checked

def box17457_5_gram4 : Tree 12 := .split 0 0x0 0 5 (113273392249174) box17457_5_gram5 box17457_5_gram22
private theorem box17457_5_gram4_checked : box17457_5_gram4.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box17457_5_gram4_run box17457_5_gram4_left_eq box17457_5_gram4_right_eq box17457_5_gram5_checked box17457_5_gram22_checked

def box17457_5_gram0 : Tree 12 := .split 3 0x6394a0944391 3 5 (-112494026408898) box17457_5_gram1 box17457_5_gram4
private theorem box17457_5_gram0_checked : box17457_5_gram0.checkToFrom row17457Orientation.signs (fun _ => false) box17457_5_start = true :=
  Tree.checkToFrom_split_eq box17457_5_gram0_run box17457_5_gram0_left_eq box17457_5_gram0_right_eq box17457_5_gram1_checked box17457_5_gram4_checked

def box17457_5 : CoherenceTree 12 := .box box17457_5_gram0

theorem box17457_5_checked : box17457_5.withAngles row17457Pattern row17457Orientation.signs row17457Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17457Pattern) (s := row17457Orientation.signs) (cuts := row17457Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box17457_5_gram0)
    box17457_5_start_eq box17457_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
