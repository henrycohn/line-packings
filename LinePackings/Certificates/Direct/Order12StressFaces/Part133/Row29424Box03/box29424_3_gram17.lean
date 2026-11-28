module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box03.Bounds

/-! # Gram checks for row 29424 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29424_3_gram17_run : box29424_3_gram7_right.bind (run row29424Orientation.signs 0 0x0) = box29424_3_gram7_right :=
  run_from_zero row29424Orientation.signs 0 box29424_3_gram7_right

private def box29424_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram7_right 0 0 2 4 (-140895477128840) false).map Grid.toRows)
private def box29424_3_gram17_left : Option (Grid 12) := box29424_3_gram17_leftRows.map Grid.ofRows
private theorem box29424_3_gram17_left_eq : splitChild? row29424Orientation.signs box29424_3_gram7_right 0 0 2 4 (-140895477128840) false = box29424_3_gram17_left := by decide +kernel

private def box29424_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram7_right 0 0 2 4 (-140895477128840) true).map Grid.toRows)
private def box29424_3_gram17_right : Option (Grid 12) := box29424_3_gram17_rightRows.map Grid.ofRows
private theorem box29424_3_gram17_right_eq : splitChild? row29424Orientation.signs box29424_3_gram7_right 0 0 2 4 (-140895477128840) true = box29424_3_gram17_right := by decide +kernel

private def box29424_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram17_left.bind (run row29424Orientation.signs 32 0x21b552a3a273a392a382b162b2919281b261a398a297b196b165528461842174978286728472874281429732913296816581928154714231a9219621762173408140714021303210a2872174978286728472837270628742764260429132928152614231734081407140614081302130832032102174876484728372607287627062764260424231324021408420))).map Grid.toRows)
private def box29424_3_gram18_run0 : Option (Grid 12) := box29424_3_gram18_run0Rows.map Grid.ofRows
private theorem box29424_3_gram18_run0_eq : (box29424_3_gram17_left.bind (run row29424Orientation.signs 32 0x21b552a3a273a392a382b162b2919281b261a398a297b196b165528461842174978286728472874281429732913296816581928154714231a9219621762173408140714021303210a2872174978286728472837270628742764260429132928152614231734081407140614081302130832032102174876484728372607287627062764260424231324021408420)) = box29424_3_gram18_run0 := by decide +kernel

private def box29424_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram18_run0.bind (run row29424Orientation.signs 32 0x21b552a3a273a392a382b162b2919281b261a398a297b196b165528461842174978286728472874281429732913296816581928154714231a9219621762173408140714021303210a28721749782))).map Grid.toRows)
private def box29424_3_gram18_run32 : Option (Grid 12) := box29424_3_gram18_run32Rows.map Grid.ofRows
private theorem box29424_3_gram18_run32_eq : (box29424_3_gram18_run0.bind (run row29424Orientation.signs 32 0x21b552a3a273a392a382b162b2919281b261a398a297b196b165528461842174978286728472874281429732913296816581928154714231a9219621762173408140714021303210a28721749782)) = box29424_3_gram18_run32 := by decide +kernel

private def box29424_3_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram18_run32.bind (run row29424Orientation.signs 7 0x21b552a3a273a392a382b162b291))).map Grid.toRows)
private def box29424_3_gram18_run64 : Option (Grid 12) := box29424_3_gram18_run64Rows.map Grid.ofRows
private theorem box29424_3_gram18_run64_eq : (box29424_3_gram18_run32.bind (run row29424Orientation.signs 7 0x21b552a3a273a392a382b162b291)) = box29424_3_gram18_run64 := by decide +kernel

private theorem box29424_3_gram18_run : box29424_3_gram17_left.bind (run row29424Orientation.signs 71 0x21b552a3a273a392a382b162b2919281b261a398a297b196b165528461842174978286728472874281429732913296816581928154714231a9219621762173408140714021303210a2872174978286728472837270628742764260429132928152614231734081407140614081302130832032102174876484728372607287627062764260424231324021408420) = box29424_3_gram18_run64 :=
  run_from_eq row29424Orientation.signs 32 39 0x21b552a3a273a392a382b162b2919281b261a398a297b196b165528461842174978286728472874281429732913296816581928154714231a9219621762173408140714021303210a2872174978286728472837270628742764260429132928152614231734081407140614081302130832032102174876484728372607287627062764260424231324021408420 box29424_3_gram18_run0_eq (run_from_eq row29424Orientation.signs 32 7 0x21b552a3a273a392a382b162b2919281b261a398a297b196b165528461842174978286728472874281429732913296816581928154714231a9219621762173408140714021303210a28721749782 box29424_3_gram18_run32_eq (box29424_3_gram18_run64_eq))

def box29424_3_gram18 : Tree 12 := .close 71 0x21b552a3a273a392a382b162b2919281b261a398a297b196b165528461842174978286728472874281429732913296816581928154714231a9219621762173408140714021303210a2872174978286728472837270628742764260429132928152614231734081407140614081302130832032102174876484728372607287627062764260424231324021408420
private theorem box29424_3_gram18_checked : box29424_3_gram18.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box29424_3_gram18_run (by decide +kernel)

private def box29424_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram17_right.bind (run row29424Orientation.signs 2 0x60747642))).map Grid.toRows)
private def box29424_3_gram19_run0 : Option (Grid 12) := box29424_3_gram19_run0Rows.map Grid.ofRows
private theorem box29424_3_gram19_run0_eq : (box29424_3_gram17_right.bind (run row29424Orientation.signs 2 0x60747642)) = box29424_3_gram19_run0 := by decide +kernel

private theorem box29424_3_gram19_run : box29424_3_gram17_right.bind (run row29424Orientation.signs 2 0x60747642) = box29424_3_gram19_run0 :=
  box29424_3_gram19_run0_eq

private def box29424_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram19_run0 0 0 0 8 (182452321017470) false).map Grid.toRows)
private def box29424_3_gram19_left : Option (Grid 12) := box29424_3_gram19_leftRows.map Grid.ofRows
private theorem box29424_3_gram19_left_eq : splitChild? row29424Orientation.signs box29424_3_gram19_run0 0 0 0 8 (182452321017470) false = box29424_3_gram19_left := by decide +kernel

private def box29424_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram19_run0 0 0 0 8 (182452321017470) true).map Grid.toRows)
private def box29424_3_gram19_right : Option (Grid 12) := box29424_3_gram19_rightRows.map Grid.ofRows
private theorem box29424_3_gram19_right_eq : splitChild? row29424Orientation.signs box29424_3_gram19_run0 0 0 0 8 (182452321017470) true = box29424_3_gram19_right := by decide +kernel

private def box29424_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram19_left.bind (run row29424Orientation.signs 32 0x70828472874071408430b165617421748370734070828341814071408730708284728341874073407082847287408130708284728341874081408130708284728740847287608420))).map Grid.toRows)
private def box29424_3_gram20_run0 : Option (Grid 12) := box29424_3_gram20_run0Rows.map Grid.ofRows
private theorem box29424_3_gram20_run0_eq : (box29424_3_gram19_left.bind (run row29424Orientation.signs 32 0x70828472874071408430b165617421748370734070828341814071408730708284728341874073407082847287408130708284728341874081408130708284728740847287608420)) = box29424_3_gram20_run0 := by decide +kernel

private def box29424_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram20_run0.bind (run row29424Orientation.signs 4 0x7082847287407140))).map Grid.toRows)
private def box29424_3_gram20_run32 : Option (Grid 12) := box29424_3_gram20_run32Rows.map Grid.ofRows
private theorem box29424_3_gram20_run32_eq : (box29424_3_gram20_run0.bind (run row29424Orientation.signs 4 0x7082847287407140)) = box29424_3_gram20_run32 := by decide +kernel

private theorem box29424_3_gram20_run : box29424_3_gram19_left.bind (run row29424Orientation.signs 36 0x70828472874071408430b165617421748370734070828341814071408730708284728341874073407082847287408130708284728341874081408130708284728740847287608420) = box29424_3_gram20_run32 :=
  run_from_eq row29424Orientation.signs 32 4 0x70828472874071408430b165617421748370734070828341814071408730708284728341874073407082847287408130708284728341874081408130708284728740847287608420 box29424_3_gram20_run0_eq (box29424_3_gram20_run32_eq)

private def box29424_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram20_run32 0 0 2 4 (-121279228397986) false).map Grid.toRows)
private def box29424_3_gram20_left : Option (Grid 12) := box29424_3_gram20_leftRows.map Grid.ofRows
private theorem box29424_3_gram20_left_eq : splitChild? row29424Orientation.signs box29424_3_gram20_run32 0 0 2 4 (-121279228397986) false = box29424_3_gram20_left := by decide +kernel

private def box29424_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram20_run32 0 0 2 4 (-121279228397986) true).map Grid.toRows)
private def box29424_3_gram20_right : Option (Grid 12) := box29424_3_gram20_rightRows.map Grid.ofRows
private theorem box29424_3_gram20_right_eq : splitChild? row29424Orientation.signs box29424_3_gram20_run32 0 0 2 4 (-121279228397986) true = box29424_3_gram20_right := by decide +kernel

private def box29424_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram20_left.bind (run row29424Orientation.signs 32 0x75a885a787a58561756175a885a765b18561756186218740b16561742174b1927532913265b1b291b2617140b16552b3b392b19265b1b2919281b2615261b16561742174b1927062913265b19281b261327073407140b396b165617421746074b1927062913265b196819281b2617140b1656584617421746074b19270629132928154718561b2618621632132707340634081407140b16565846174217460748472716270627642604291329281324081408420))).map Grid.toRows)
private def box29424_3_gram21_run0 : Option (Grid 12) := box29424_3_gram21_run0Rows.map Grid.ofRows
private theorem box29424_3_gram21_run0_eq : (box29424_3_gram20_left.bind (run row29424Orientation.signs 32 0x75a885a787a58561756175a885a765b18561756186218740b16561742174b1927532913265b1b291b2617140b16552b3b392b19265b1b2919281b2615261b16561742174b1927062913265b19281b261327073407140b396b165617421746074b1927062913265b196819281b2617140b1656584617421746074b19270629132928154718561b2618621632132707340634081407140b16565846174217460748472716270627642604291329281324081408420)) = box29424_3_gram21_run0 := by decide +kernel

private def box29424_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram21_run0.bind (run row29424Orientation.signs 32 0x75a885a787a58561756175a885a765b18561756186218740b16561742174b1927532913265b1b291b2617140b16552b3b392b19265b1b2919281b2615261b16561742174b1927062913265b19281b261327073407140b396b165617421746074b1927062913265b196819281b2617140b1656584))).map Grid.toRows)
private def box29424_3_gram21_run32 : Option (Grid 12) := box29424_3_gram21_run32Rows.map Grid.ofRows
private theorem box29424_3_gram21_run32_eq : (box29424_3_gram21_run0.bind (run row29424Orientation.signs 32 0x75a885a787a58561756175a885a765b18561756186218740b16561742174b1927532913265b1b291b2617140b16552b3b392b19265b1b2919281b2615261b16561742174b1927062913265b19281b261327073407140b396b165617421746074b1927062913265b196819281b2617140b1656584)) = box29424_3_gram21_run32 := by decide +kernel

private def box29424_3_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram21_run32.bind (run row29424Orientation.signs 26 0x75a885a787a58561756175a885a765b18561756186218740b16561742174b1927532913265b1b291b2617140b16552b3b392b192))).map Grid.toRows)
private def box29424_3_gram21_run64 : Option (Grid 12) := box29424_3_gram21_run64Rows.map Grid.ofRows
private theorem box29424_3_gram21_run64_eq : (box29424_3_gram21_run32.bind (run row29424Orientation.signs 26 0x75a885a787a58561756175a885a765b18561756186218740b16561742174b1927532913265b1b291b2617140b16552b3b392b192)) = box29424_3_gram21_run64 := by decide +kernel

private theorem box29424_3_gram21_run : box29424_3_gram20_left.bind (run row29424Orientation.signs 90 0x75a885a787a58561756175a885a765b18561756186218740b16561742174b1927532913265b1b291b2617140b16552b3b392b19265b1b2919281b2615261b16561742174b1927062913265b19281b261327073407140b396b165617421746074b1927062913265b196819281b2617140b1656584617421746074b19270629132928154718561b2618621632132707340634081407140b16565846174217460748472716270627642604291329281324081408420) = box29424_3_gram21_run64 :=
  run_from_eq row29424Orientation.signs 32 58 0x75a885a787a58561756175a885a765b18561756186218740b16561742174b1927532913265b1b291b2617140b16552b3b392b19265b1b2919281b2615261b16561742174b1927062913265b19281b261327073407140b396b165617421746074b1927062913265b196819281b2617140b1656584617421746074b19270629132928154718561b2618621632132707340634081407140b16565846174217460748472716270627642604291329281324081408420 box29424_3_gram21_run0_eq (run_from_eq row29424Orientation.signs 32 26 0x75a885a787a58561756175a885a765b18561756186218740b16561742174b1927532913265b1b291b2617140b16552b3b392b19265b1b2919281b2615261b16561742174b1927062913265b19281b261327073407140b396b165617421746074b1927062913265b196819281b2617140b1656584 box29424_3_gram21_run32_eq (box29424_3_gram21_run64_eq))

def box29424_3_gram21 : Tree 12 := .close 90 0x75a885a787a58561756175a885a765b18561756186218740b16561742174b1927532913265b1b291b2617140b16552b3b392b19265b1b2919281b2615261b16561742174b1927062913265b19281b261327073407140b396b165617421746074b1927062913265b196819281b2617140b1656584617421746074b19270629132928154718561b2618621632132707340634081407140b16565846174217460748472716270627642604291329281324081408420
private theorem box29424_3_gram21_checked : box29424_3_gram21.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box29424_3_gram21_run (by decide +kernel)

private def box29424_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram20_right.bind (run row29424Orientation.signs 32 0x816585a465b3b392b291928154615361b2616321a4708430813021308320a09885a7b165617475b365b3b763b392b192a0829082b76287329132903265b192815471b26175418621b3216321324071403210b1656584a2846174b19270627642604291329281b26132416021814021408420))).map Grid.toRows)
private def box29424_3_gram22_run0 : Option (Grid 12) := box29424_3_gram22_run0Rows.map Grid.ofRows
private theorem box29424_3_gram22_run0_eq : (box29424_3_gram20_right.bind (run row29424Orientation.signs 32 0x816585a465b3b392b291928154615361b2616321a4708430813021308320a09885a7b165617475b365b3b763b392b192a0829082b76287329132903265b192815471b26175418621b3216321324071403210b1656584a2846174b19270627642604291329281b26132416021814021408420)) = box29424_3_gram22_run0 := by decide +kernel

private def box29424_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram22_run0.bind (run row29424Orientation.signs 25 0x816585a465b3b392b291928154615361b2616321a4708430813021308320a09885a7b165617475b365b3b763b392b192a082))).map Grid.toRows)
private def box29424_3_gram22_run32 : Option (Grid 12) := box29424_3_gram22_run32Rows.map Grid.ofRows
private theorem box29424_3_gram22_run32_eq : (box29424_3_gram22_run0.bind (run row29424Orientation.signs 25 0x816585a465b3b392b291928154615361b2616321a4708430813021308320a09885a7b165617475b365b3b763b392b192a082)) = box29424_3_gram22_run32 := by decide +kernel

private theorem box29424_3_gram22_run : box29424_3_gram20_right.bind (run row29424Orientation.signs 57 0x816585a465b3b392b291928154615361b2616321a4708430813021308320a09885a7b165617475b365b3b763b392b192a0829082b76287329132903265b192815471b26175418621b3216321324071403210b1656584a2846174b19270627642604291329281b26132416021814021408420) = box29424_3_gram22_run32 :=
  run_from_eq row29424Orientation.signs 32 25 0x816585a465b3b392b291928154615361b2616321a4708430813021308320a09885a7b165617475b365b3b763b392b192a0829082b76287329132903265b192815471b26175418621b3216321324071403210b1656584a2846174b19270627642604291329281b26132416021814021408420 box29424_3_gram22_run0_eq (box29424_3_gram22_run32_eq)

def box29424_3_gram22 : Tree 12 := .close 57 0x816585a465b3b392b291928154615361b2616321a4708430813021308320a09885a7b165617475b365b3b763b392b192a0829082b76287329132903265b192815471b26175418621b3216321324071403210b1656584a2846174b19270627642604291329281b26132416021814021408420
private theorem box29424_3_gram22_checked : box29424_3_gram22.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box29424_3_gram22_run (by decide +kernel)

def box29424_3_gram20 : Tree 12 := .split 36 0x70828472874071408430b165617421748370734070828341814071408730708284728341874073407082847287408130708284728341874081408130708284728740847287608420 2 4 (-121279228397986) box29424_3_gram21 box29424_3_gram22
private theorem box29424_3_gram20_checked : box29424_3_gram20.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box29424_3_gram20_run box29424_3_gram20_left_eq box29424_3_gram20_right_eq box29424_3_gram21_checked box29424_3_gram22_checked

private def box29424_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram19_right.bind (run row29424Orientation.signs 4 0x8472873081308320))).map Grid.toRows)
private def box29424_3_gram23_run0 : Option (Grid 12) := box29424_3_gram23_run0Rows.map Grid.ofRows
private theorem box29424_3_gram23_run0_eq : (box29424_3_gram19_right.bind (run row29424Orientation.signs 4 0x8472873081308320)) = box29424_3_gram23_run0 := by decide +kernel

private theorem box29424_3_gram23_run : box29424_3_gram19_right.bind (run row29424Orientation.signs 4 0x8472873081308320) = box29424_3_gram23_run0 :=
  box29424_3_gram23_run0_eq

private def box29424_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram23_run0 0 0 2 4 (-121279228397986) false).map Grid.toRows)
private def box29424_3_gram23_left : Option (Grid 12) := box29424_3_gram23_leftRows.map Grid.ofRows
private theorem box29424_3_gram23_left_eq : splitChild? row29424Orientation.signs box29424_3_gram23_run0 0 0 2 4 (-121279228397986) false = box29424_3_gram23_left := by decide +kernel

private def box29424_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram23_run0 0 0 2 4 (-121279228397986) true).map Grid.toRows)
private def box29424_3_gram23_right : Option (Grid 12) := box29424_3_gram23_rightRows.map Grid.ofRows
private theorem box29424_3_gram23_right_eq : splitChild? row29424Orientation.signs box29424_3_gram23_run0 0 0 2 4 (-121279228397986) true = box29424_3_gram23_right := by decide +kernel

private def box29424_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram23_left.bind (run row29424Orientation.signs 18 0x832163408140813084727062876186218321814061742174607484727162764232408420))).map Grid.toRows)
private def box29424_3_gram24_run0 : Option (Grid 12) := box29424_3_gram24_run0Rows.map Grid.ofRows
private theorem box29424_3_gram24_run0_eq : (box29424_3_gram23_left.bind (run row29424Orientation.signs 18 0x832163408140813084727062876186218321814061742174607484727162764232408420)) = box29424_3_gram24_run0 := by decide +kernel

private theorem box29424_3_gram24_run : box29424_3_gram23_left.bind (run row29424Orientation.signs 18 0x832163408140813084727062876186218321814061742174607484727162764232408420) = box29424_3_gram24_run0 :=
  box29424_3_gram24_run0_eq

private def box29424_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram24_run0 0 0 0 8 (193858973891857) false).map Grid.toRows)
private def box29424_3_gram24_left : Option (Grid 12) := box29424_3_gram24_leftRows.map Grid.ofRows
private theorem box29424_3_gram24_left_eq : splitChild? row29424Orientation.signs box29424_3_gram24_run0 0 0 0 8 (193858973891857) false = box29424_3_gram24_left := by decide +kernel

private def box29424_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram24_run0 0 0 0 8 (193858973891857) true).map Grid.toRows)
private def box29424_3_gram24_right : Option (Grid 12) := box29424_3_gram24_rightRows.map Grid.ofRows
private theorem box29424_3_gram24_right_eq : splitChild? row29424Orientation.signs box29424_3_gram24_run0 0 0 0 8 (193858973891857) true = box29424_3_gram24_right := by decide +kernel

private def box29424_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram24_left.bind (run row29424Orientation.signs 32 0x52b975a885a7b1655273b19265b185617561b261b751952152b975a885a7b165b19265b1b29185617561b261952152b9b1655273b19265b1b2917561b2619521b1655273b19265b1b29192818761b2618621b165b192753265b1b261b16552b3b392b192913265b1b2919281b2615261814084308130b1658392b192913265b1b2919281b2618130b1658392b19265b1b261b396b165b192913265b1b29196819281b2618621814084308130b1658392b192913265b1b2919281b26163218130b196b16561742174839291329681658192817340714070829132928186213280834081408130))).map Grid.toRows)
private def box29424_3_gram25_run0 : Option (Grid 12) := box29424_3_gram25_run0Rows.map Grid.ofRows
private theorem box29424_3_gram25_run0_eq : (box29424_3_gram24_left.bind (run row29424Orientation.signs 32 0x52b975a885a7b1655273b19265b185617561b261b751952152b975a885a7b165b19265b1b29185617561b261952152b9b1655273b19265b1b2917561b2619521b1655273b19265b1b29192818761b2618621b165b192753265b1b261b16552b3b392b192913265b1b2919281b2615261814084308130b1658392b192913265b1b2919281b2618130b1658392b19265b1b261b396b165b192913265b1b29196819281b2618621814084308130b1658392b192913265b1b2919281b26163218130b196b16561742174839291329681658192817340714070829132928186213280834081408130)) = box29424_3_gram25_run0 := by decide +kernel

private def box29424_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram25_run0.bind (run row29424Orientation.signs 32 0x52b975a885a7b1655273b19265b185617561b261b751952152b975a885a7b165b19265b1b29185617561b261952152b9b1655273b19265b1b2917561b2619521b1655273b19265b1b29192818761b2618621b165b192753265b1b261b16552b3b392b192913265b1b2919281b2615261814084308130b1658392b192913265b1b2919281b2618130b1658392b19265b1b261b396b165b192913265b1b29196819281b2618621))).map Grid.toRows)
private def box29424_3_gram25_run32 : Option (Grid 12) := box29424_3_gram25_run32Rows.map Grid.ofRows
private theorem box29424_3_gram25_run32_eq : (box29424_3_gram25_run0.bind (run row29424Orientation.signs 32 0x52b975a885a7b1655273b19265b185617561b261b751952152b975a885a7b165b19265b1b29185617561b261952152b9b1655273b19265b1b2917561b2619521b1655273b19265b1b29192818761b2618621b165b192753265b1b261b16552b3b392b192913265b1b2919281b2615261814084308130b1658392b192913265b1b2919281b2618130b1658392b19265b1b261b396b165b192913265b1b29196819281b2618621)) = box29424_3_gram25_run32 := by decide +kernel

private def box29424_3_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram25_run32.bind (run row29424Orientation.signs 32 0x52b975a885a7b1655273b19265b185617561b261b751952152b975a885a7b165b19265b1b29185617561b261952152b9b1655273b19265b1b2917561b2619521b1655273b19265b1b29192818761b2618621b165b192753265b1b261b16552b3b392b1929132))).map Grid.toRows)
private def box29424_3_gram25_run64 : Option (Grid 12) := box29424_3_gram25_run64Rows.map Grid.ofRows
private theorem box29424_3_gram25_run64_eq : (box29424_3_gram25_run32.bind (run row29424Orientation.signs 32 0x52b975a885a7b1655273b19265b185617561b261b751952152b975a885a7b165b19265b1b29185617561b261952152b9b1655273b19265b1b2917561b2619521b1655273b19265b1b29192818761b2618621b165b192753265b1b261b16552b3b392b1929132)) = box29424_3_gram25_run64 := by decide +kernel

private def box29424_3_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram25_run64.bind (run row29424Orientation.signs 19 0x52b975a885a7b1655273b19265b185617561b261b751952152b975a885a7b165b19265b1b291))).map Grid.toRows)
private def box29424_3_gram25_run96 : Option (Grid 12) := box29424_3_gram25_run96Rows.map Grid.ofRows
private theorem box29424_3_gram25_run96_eq : (box29424_3_gram25_run64.bind (run row29424Orientation.signs 19 0x52b975a885a7b1655273b19265b185617561b261b751952152b975a885a7b165b19265b1b291)) = box29424_3_gram25_run96 := by decide +kernel

private theorem box29424_3_gram25_run : box29424_3_gram24_left.bind (run row29424Orientation.signs 115 0x52b975a885a7b1655273b19265b185617561b261b751952152b975a885a7b165b19265b1b29185617561b261952152b9b1655273b19265b1b2917561b2619521b1655273b19265b1b29192818761b2618621b165b192753265b1b261b16552b3b392b192913265b1b2919281b2615261814084308130b1658392b192913265b1b2919281b2618130b1658392b19265b1b261b396b165b192913265b1b29196819281b2618621814084308130b1658392b192913265b1b2919281b26163218130b196b16561742174839291329681658192817340714070829132928186213280834081408130) = box29424_3_gram25_run96 :=
  run_from_eq row29424Orientation.signs 32 83 0x52b975a885a7b1655273b19265b185617561b261b751952152b975a885a7b165b19265b1b29185617561b261952152b9b1655273b19265b1b2917561b2619521b1655273b19265b1b29192818761b2618621b165b192753265b1b261b16552b3b392b192913265b1b2919281b2615261814084308130b1658392b192913265b1b2919281b2618130b1658392b19265b1b261b396b165b192913265b1b29196819281b2618621814084308130b1658392b192913265b1b2919281b26163218130b196b16561742174839291329681658192817340714070829132928186213280834081408130 box29424_3_gram25_run0_eq (run_from_eq row29424Orientation.signs 32 51 0x52b975a885a7b1655273b19265b185617561b261b751952152b975a885a7b165b19265b1b29185617561b261952152b9b1655273b19265b1b2917561b2619521b1655273b19265b1b29192818761b2618621b165b192753265b1b261b16552b3b392b192913265b1b2919281b2615261814084308130b1658392b192913265b1b2919281b2618130b1658392b19265b1b261b396b165b192913265b1b29196819281b2618621 box29424_3_gram25_run32_eq (run_from_eq row29424Orientation.signs 32 19 0x52b975a885a7b1655273b19265b185617561b261b751952152b975a885a7b165b19265b1b29185617561b261952152b9b1655273b19265b1b2917561b2619521b1655273b19265b1b29192818761b2618621b165b192753265b1b261b16552b3b392b1929132 box29424_3_gram25_run64_eq (box29424_3_gram25_run96_eq)))

private def box29424_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram25_run96 0 0 2 4 (-131087352763413) false).map Grid.toRows)
private def box29424_3_gram25_left : Option (Grid 12) := box29424_3_gram25_leftRows.map Grid.ofRows
private theorem box29424_3_gram25_left_eq : splitChild? row29424Orientation.signs box29424_3_gram25_run96 0 0 2 4 (-131087352763413) false = box29424_3_gram25_left := by decide +kernel

private def box29424_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram25_run96 0 0 2 4 (-131087352763413) true).map Grid.toRows)
private def box29424_3_gram25_right : Option (Grid 12) := box29424_3_gram25_rightRows.map Grid.ofRows
private theorem box29424_3_gram25_right_eq : splitChild? row29424Orientation.signs box29424_3_gram25_run96 0 0 2 4 (-131087352763413) true = box29424_3_gram25_right := by decide +kernel

private def box29424_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram25_left.bind (run row29424Orientation.signs 15 0x75a885a787a575b3b753b392b76287427642928185615321324081408420))).map Grid.toRows)
private def box29424_3_gram26_run0 : Option (Grid 12) := box29424_3_gram26_run0Rows.map Grid.ofRows
private theorem box29424_3_gram26_run0_eq : (box29424_3_gram25_left.bind (run row29424Orientation.signs 15 0x75a885a787a575b3b753b392b76287427642928185615321324081408420)) = box29424_3_gram26_run0 := by decide +kernel

private theorem box29424_3_gram26_run : box29424_3_gram25_left.bind (run row29424Orientation.signs 15 0x75a885a787a575b3b753b392b76287427642928185615321324081408420) = box29424_3_gram26_run0 :=
  box29424_3_gram26_run0_eq

def box29424_3_gram26 : Tree 12 := .close 15 0x75a885a787a575b3b753b392b76287427642928185615321324081408420
private theorem box29424_3_gram26_checked : box29424_3_gram26.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box29424_3_gram26_run (by decide +kernel)

private def box29424_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram25_right.bind (run row29424Orientation.signs 17 0xb17575b3b753b392b192b762716276429132b2919281b26132415321814021408420))).map Grid.toRows)
private def box29424_3_gram27_run0 : Option (Grid 12) := box29424_3_gram27_run0Rows.map Grid.ofRows
private theorem box29424_3_gram27_run0_eq : (box29424_3_gram25_right.bind (run row29424Orientation.signs 17 0xb17575b3b753b392b192b762716276429132b2919281b26132415321814021408420)) = box29424_3_gram27_run0 := by decide +kernel

private theorem box29424_3_gram27_run : box29424_3_gram25_right.bind (run row29424Orientation.signs 17 0xb17575b3b753b392b192b762716276429132b2919281b26132415321814021408420) = box29424_3_gram27_run0 :=
  box29424_3_gram27_run0_eq

def box29424_3_gram27 : Tree 12 := .close 17 0xb17575b3b753b392b192b762716276429132b2919281b26132415321814021408420
private theorem box29424_3_gram27_checked : box29424_3_gram27.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box29424_3_gram27_run (by decide +kernel)

def box29424_3_gram25 : Tree 12 := .split 115 0x52b975a885a7b1655273b19265b185617561b261b751952152b975a885a7b165b19265b1b29185617561b261952152b9b1655273b19265b1b2917561b2619521b1655273b19265b1b29192818761b2618621b165b192753265b1b261b16552b3b392b192913265b1b2919281b2615261814084308130b1658392b192913265b1b2919281b2618130b1658392b19265b1b261b396b165b192913265b1b29196819281b2618621814084308130b1658392b192913265b1b2919281b26163218130b196b16561742174839291329681658192817340714070829132928186213280834081408130 2 4 (-131087352763413) box29424_3_gram26 box29424_3_gram27
private theorem box29424_3_gram25_checked : box29424_3_gram25.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box29424_3_gram25_run box29424_3_gram25_left_eq box29424_3_gram25_right_eq box29424_3_gram26_checked box29424_3_gram27_checked

private def box29424_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram24_right.bind (run row29424Orientation.signs 12 0x978290828742968192819132928186218340814084308130))).map Grid.toRows)
private def box29424_3_gram28_run0 : Option (Grid 12) := box29424_3_gram28_run0Rows.map Grid.ofRows
private theorem box29424_3_gram28_run0_eq : (box29424_3_gram24_right.bind (run row29424Orientation.signs 12 0x978290828742968192819132928186218340814084308130)) = box29424_3_gram28_run0 := by decide +kernel

private theorem box29424_3_gram28_run : box29424_3_gram24_right.bind (run row29424Orientation.signs 12 0x978290828742968192819132928186218340814084308130) = box29424_3_gram28_run0 :=
  box29424_3_gram28_run0_eq

private def box29424_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram28_run0 0 0 2 4 (-131087352763413) false).map Grid.toRows)
private def box29424_3_gram28_left : Option (Grid 12) := box29424_3_gram28_leftRows.map Grid.ofRows
private theorem box29424_3_gram28_left_eq : splitChild? row29424Orientation.signs box29424_3_gram28_run0 0 0 2 4 (-131087352763413) false = box29424_3_gram28_left := by decide +kernel

private def box29424_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_3_gram28_run0 0 0 2 4 (-131087352763413) true).map Grid.toRows)
private def box29424_3_gram28_right : Option (Grid 12) := box29424_3_gram28_rightRows.map Grid.ofRows
private theorem box29424_3_gram28_right_eq : splitChild? row29424Orientation.signs box29424_3_gram28_run0 0 0 2 4 (-131087352763413) true = box29424_3_gram28_right := by decide +kernel

private def box29424_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram28_left.bind (run row29424Orientation.signs 32 0xa651a67065b8a198a09885a775b375639043b392b76265b1b891b2919281a971b861b261b751a18661742174b192a98297829082a67297428742913294819281b26181407140943084308130a287b396b165a6846584617421749083839286728472716270628742764260429132632132408420))).map Grid.toRows)
private def box29424_3_gram29_run0 : Option (Grid 12) := box29424_3_gram29_run0Rows.map Grid.ofRows
private theorem box29424_3_gram29_run0_eq : (box29424_3_gram28_left.bind (run row29424Orientation.signs 32 0xa651a67065b8a198a09885a775b375639043b392b76265b1b891b2919281a971b861b261b751a18661742174b192a98297829082a67297428742913294819281b26181407140943084308130a287b396b165a6846584617421749083839286728472716270628742764260429132632132408420)) = box29424_3_gram29_run0 := by decide +kernel

private def box29424_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram29_run0.bind (run row29424Orientation.signs 26 0xa651a67065b8a198a09885a775b375639043b392b76265b1b891b2919281a971b861b261b751a18661742174b192a98297829082))).map Grid.toRows)
private def box29424_3_gram29_run32 : Option (Grid 12) := box29424_3_gram29_run32Rows.map Grid.ofRows
private theorem box29424_3_gram29_run32_eq : (box29424_3_gram29_run0.bind (run row29424Orientation.signs 26 0xa651a67065b8a198a09885a775b375639043b392b76265b1b891b2919281a971b861b261b751a18661742174b192a98297829082)) = box29424_3_gram29_run32 := by decide +kernel

private theorem box29424_3_gram29_run : box29424_3_gram28_left.bind (run row29424Orientation.signs 58 0xa651a67065b8a198a09885a775b375639043b392b76265b1b891b2919281a971b861b261b751a18661742174b192a98297829082a67297428742913294819281b26181407140943084308130a287b396b165a6846584617421749083839286728472716270628742764260429132632132408420) = box29424_3_gram29_run32 :=
  run_from_eq row29424Orientation.signs 32 26 0xa651a67065b8a198a09885a775b375639043b392b76265b1b891b2919281a971b861b261b751a18661742174b192a98297829082a67297428742913294819281b26181407140943084308130a287b396b165a6846584617421749083839286728472716270628742764260429132632132408420 box29424_3_gram29_run0_eq (box29424_3_gram29_run32_eq)

def box29424_3_gram29 : Tree 12 := .close 58 0xa651a67065b8a198a09885a775b375639043b392b76265b1b891b2919281a971b861b261b751a18661742174b192a98297829082a67297428742913294819281b26181407140943084308130a287b396b165a6846584617421749083839286728472716270628742764260429132632132408420
private theorem box29424_3_gram29_checked : box29424_3_gram29.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box29424_3_gram29_run (by decide +kernel)

private def box29424_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram28_right.bind (run row29424Orientation.signs 8 0x92303298908292818340814021408420))).map Grid.toRows)
private def box29424_3_gram30_run0 : Option (Grid 12) := box29424_3_gram30_run0Rows.map Grid.ofRows
private theorem box29424_3_gram30_run0_eq : (box29424_3_gram28_right.bind (run row29424Orientation.signs 8 0x92303298908292818340814021408420)) = box29424_3_gram30_run0 := by decide +kernel

private theorem box29424_3_gram30_run : box29424_3_gram28_right.bind (run row29424Orientation.signs 8 0x92303298908292818340814021408420) = box29424_3_gram30_run0 :=
  box29424_3_gram30_run0_eq

def box29424_3_gram30 : Tree 12 := .close 8 0x92303298908292818340814021408420
private theorem box29424_3_gram30_checked : box29424_3_gram30.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box29424_3_gram30_run (by decide +kernel)

def box29424_3_gram28 : Tree 12 := .split 12 0x978290828742968192819132928186218340814084308130 2 4 (-131087352763413) box29424_3_gram29 box29424_3_gram30
private theorem box29424_3_gram28_checked : box29424_3_gram28.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box29424_3_gram28_run box29424_3_gram28_left_eq box29424_3_gram28_right_eq box29424_3_gram29_checked box29424_3_gram30_checked

def box29424_3_gram24 : Tree 12 := .split 18 0x832163408140813084727062876186218321814061742174607484727162764232408420 0 8 (193858973891857) box29424_3_gram25 box29424_3_gram28
private theorem box29424_3_gram24_checked : box29424_3_gram24.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box29424_3_gram24_run box29424_3_gram24_left_eq box29424_3_gram24_right_eq box29424_3_gram25_checked box29424_3_gram28_checked

private def box29424_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram23_right.bind (run row29424Orientation.signs 22 0x9281923081302130832091439082803292819421324094308130321090829032928183413241814021408420))).map Grid.toRows)
private def box29424_3_gram31_run0 : Option (Grid 12) := box29424_3_gram31_run0Rows.map Grid.ofRows
private theorem box29424_3_gram31_run0_eq : (box29424_3_gram23_right.bind (run row29424Orientation.signs 22 0x9281923081302130832091439082803292819421324094308130321090829032928183413241814021408420)) = box29424_3_gram31_run0 := by decide +kernel

private theorem box29424_3_gram31_run : box29424_3_gram23_right.bind (run row29424Orientation.signs 22 0x9281923081302130832091439082803292819421324094308130321090829032928183413241814021408420) = box29424_3_gram31_run0 :=
  box29424_3_gram31_run0_eq

def box29424_3_gram31 : Tree 12 := .close 22 0x9281923081302130832091439082803292819421324094308130321090829032928183413241814021408420
private theorem box29424_3_gram31_checked : box29424_3_gram31.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box29424_3_gram31_run (by decide +kernel)

def box29424_3_gram23 : Tree 12 := .split 4 0x8472873081308320 2 4 (-121279228397986) box29424_3_gram24 box29424_3_gram31
private theorem box29424_3_gram23_checked : box29424_3_gram23.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box29424_3_gram23_run box29424_3_gram23_left_eq box29424_3_gram23_right_eq box29424_3_gram24_checked box29424_3_gram31_checked

def box29424_3_gram19 : Tree 12 := .split 2 0x60747642 0 8 (182452321017470) box29424_3_gram20 box29424_3_gram23
private theorem box29424_3_gram19_checked : box29424_3_gram19.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box29424_3_gram19_run box29424_3_gram19_left_eq box29424_3_gram19_right_eq box29424_3_gram20_checked box29424_3_gram23_checked

def box29424_3_gram17 : Tree 12 := .split 0 0x0 2 4 (-140895477128840) box29424_3_gram18 box29424_3_gram19
theorem box29424_3_gram17_checked : box29424_3_gram17.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box29424_3_gram17_run box29424_3_gram17_left_eq box29424_3_gram17_right_eq box29424_3_gram18_checked box29424_3_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
