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
private theorem box17503_15_gram2531_run : box17503_15_gram2530_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2530_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2530_left

private def box17503_15_gram2531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2530_left 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram2531_left : Option (Grid 11) := box17503_15_gram2531_leftRows.map Grid.ofRows
private theorem box17503_15_gram2531_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2530_left 0 0 1 8 (129488755795221) false = box17503_15_gram2531_left := by decide +kernel

private def box17503_15_gram2531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2530_left 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram2531_right : Option (Grid 11) := box17503_15_gram2531_rightRows.map Grid.ofRows
private theorem box17503_15_gram2531_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2530_left 0 0 1 8 (129488755795221) true = box17503_15_gram2531_right := by decide +kernel

private def box17503_15_gram2532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2531_left.bind (run row17503Orientation.signs 8 0x51a490419184408184a051a840a1a0818031))).map Grid.toRows)
private def box17503_15_gram2532_run0 : Option (Grid 11) := box17503_15_gram2532_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2532_run0_eq : (box17503_15_gram2531_left.bind (run row17503Orientation.signs 8 0x51a490419184408184a051a840a1a0818031)) = box17503_15_gram2532_run0 := by decide +kernel

private def box17503_15_gram2532_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2532_run0.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_15_gram2532_run8 : Option (Grid 11) := box17503_15_gram2532_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2532_run8_eq : (box17503_15_gram2532_run0.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_15_gram2532_run8 := by decide +kernel

private theorem box17503_15_gram2532_run : box17503_15_gram2531_left.bind (run row17503Orientation.signs 9 0x51a490419184408184a051a840a1a0818031) = box17503_15_gram2532_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51a490419184408184a051a840a1a0818031 box17503_15_gram2532_run0_eq (box17503_15_gram2532_run8_eq)

private def box17503_15_gram2532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2532_run8 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram2532_left : Option (Grid 11) := box17503_15_gram2532_leftRows.map Grid.ofRows
private theorem box17503_15_gram2532_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2532_run8 0 0 1 10 (164259653656738) false = box17503_15_gram2532_left := by decide +kernel

private def box17503_15_gram2532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2532_run8 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram2532_right : Option (Grid 11) := box17503_15_gram2532_rightRows.map Grid.ofRows
private theorem box17503_15_gram2532_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2532_run8 0 0 1 10 (164259653656738) true = box17503_15_gram2532_right := by decide +kernel

private def box17503_15_gram2533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2532_left.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920a285924395829052923182a042a032404298a2859582923182a042a032a021a0a28582a0a28582a0a28582a09580a285a9819381908182a091844381a25184a0a310431051a850a851a454a140a1a081))).map Grid.toRows)
private def box17503_15_gram2533_run0 : Option (Grid 11) := box17503_15_gram2533_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2533_run0_eq : (box17503_15_gram2532_left.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920a285924395829052923182a042a032404298a2859582923182a042a032a021a0a28582a0a28582a0a28582a09580a285a9819381908182a091844381a25184a0a310431051a850a851a454a140a1a081)) = box17503_15_gram2533_run0 := by decide +kernel

private def box17503_15_gram2533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2533_run0.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920a285924395829052923182a042a032404298a2859582923182a042a032a021a0a28582a0a28582a0a28582a09580a285a9819381908182a091844381a25184a0))).map Grid.toRows)
private def box17503_15_gram2533_run8 : Option (Grid 11) := box17503_15_gram2533_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2533_run8_eq : (box17503_15_gram2533_run0.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920a285924395829052923182a042a032404298a2859582923182a042a032a021a0a28582a0a28582a0a28582a09580a285a9819381908182a091844381a25184a0)) = box17503_15_gram2533_run8 := by decide +kernel

private def box17503_15_gram2533_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2533_run8.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920a285924395829052923182a042a032404298a2859582923182a042a032a021a0a28582a0a28582a0a28582a09580a285))).map Grid.toRows)
private def box17503_15_gram2533_run16 : Option (Grid 11) := box17503_15_gram2533_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2533_run16_eq : (box17503_15_gram2533_run8.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920a285924395829052923182a042a032404298a2859582923182a042a032a021a0a28582a0a28582a0a28582a09580a285)) = box17503_15_gram2533_run16 := by decide +kernel

private def box17503_15_gram2533_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2533_run16.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920a285924395829052923182a042a032404298a2859582923182a042a032a021a0))).map Grid.toRows)
private def box17503_15_gram2533_run24 : Option (Grid 11) := box17503_15_gram2533_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2533_run24_eq : (box17503_15_gram2533_run16.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920a285924395829052923182a042a032404298a2859582923182a042a032a021a0)) = box17503_15_gram2533_run24 := by decide +kernel

private def box17503_15_gram2533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2533_run24.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920a285924395829052923182a042a03240))).map Grid.toRows)
private def box17503_15_gram2533_run32 : Option (Grid 11) := box17503_15_gram2533_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2533_run32_eq : (box17503_15_gram2533_run24.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920a285924395829052923182a042a03240)) = box17503_15_gram2533_run32 := by decide +kernel

private def box17503_15_gram2533_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2533_run32.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920))).map Grid.toRows)
private def box17503_15_gram2533_run40 : Option (Grid 11) := box17503_15_gram2533_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2533_run40_eq : (box17503_15_gram2533_run32.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920)) = box17503_15_gram2533_run40 := by decide +kernel

private def box17503_15_gram2533_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2533_run40.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a091a4a9819381))).map Grid.toRows)
private def box17503_15_gram2533_run48 : Option (Grid 11) := box17503_15_gram2533_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2533_run48_eq : (box17503_15_gram2533_run40.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a091a4a9819381)) = box17503_15_gram2533_run48 := by decide +kernel

private def box17503_15_gram2533_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2533_run48.bind (run row17503Orientation.signs 2 0x312021a4))).map Grid.toRows)
private def box17503_15_gram2533_run56 : Option (Grid 11) := box17503_15_gram2533_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2533_run56_eq : (box17503_15_gram2533_run48.bind (run row17503Orientation.signs 2 0x312021a4)) = box17503_15_gram2533_run56 := by decide +kernel

private theorem box17503_15_gram2533_run : box17503_15_gram2532_left.bind (run row17503Orientation.signs 58 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920a285924395829052923182a042a032404298a2859582923182a042a032a021a0a28582a0a28582a0a28582a09580a285a9819381908182a091844381a25184a0a310431051a850a851a454a140a1a081) = box17503_15_gram2533_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920a285924395829052923182a042a032404298a2859582923182a042a032a021a0a28582a0a28582a0a28582a09580a285a9819381908182a091844381a25184a0a310431051a850a851a454a140a1a081 box17503_15_gram2533_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920a285924395829052923182a042a032404298a2859582923182a042a032a021a0a28582a0a28582a0a28582a09580a285a9819381908182a091844381a25184a0 box17503_15_gram2533_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920a285924395829052923182a042a032404298a2859582923182a042a032a021a0a28582a0a28582a0a28582a09580a285 box17503_15_gram2533_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920a285924395829052923182a042a032404298a2859582923182a042a032a021a0 box17503_15_gram2533_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920a285924395829052923182a042a03240 box17503_15_gram2533_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920 box17503_15_gram2533_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x312021a4329442939381923142a091a4a9819381 box17503_15_gram2533_run48_eq (box17503_15_gram2533_run56_eq)))))))

def box17503_15_gram2533 : Tree 11 := .close 58 0x312021a4329442939381923142a091a4a98193813240a9204298a28591a4905282a0a920a285924395829052923182a042a032404298a2859582923182a042a032a021a0a28582a0a28582a0a28582a09580a285a9819381908182a091844381a25184a0a310431051a850a851a454a140a1a081
private theorem box17503_15_gram2533_checked : box17503_15_gram2533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2532_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2533_run (by decide +kernel)

private def box17503_15_gram2534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2532_right.bind (run row17503Orientation.signs 2 0x40a1a041))).map Grid.toRows)
private def box17503_15_gram2534_run0 : Option (Grid 11) := box17503_15_gram2534_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2534_run0_eq : (box17503_15_gram2532_right.bind (run row17503Orientation.signs 2 0x40a1a041)) = box17503_15_gram2534_run0 := by decide +kernel

private theorem box17503_15_gram2534_run : box17503_15_gram2532_right.bind (run row17503Orientation.signs 2 0x40a1a041) = box17503_15_gram2534_run0 :=
  box17503_15_gram2534_run0_eq

private def box17503_15_gram2534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2534_run0 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram2534_left : Option (Grid 11) := box17503_15_gram2534_leftRows.map Grid.ofRows
private theorem box17503_15_gram2534_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2534_run0 0 0 8 10 (-41473249224938) false = box17503_15_gram2534_left := by decide +kernel

private def box17503_15_gram2534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2534_run0 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram2534_right : Option (Grid 11) := box17503_15_gram2534_rightRows.map Grid.ofRows
private theorem box17503_15_gram2534_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2534_run0 0 0 8 10 (-41473249224938) true = box17503_15_gram2534_right := by decide +kernel

private def box17503_15_gram2535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2534_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a4905221a0a920a2859285905282a0a285928582a09580a285a981908182a0a25095a850a8918484a0))).map Grid.toRows)
private def box17503_15_gram2535_run0 : Option (Grid 11) := box17503_15_gram2535_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2535_run0_eq : (box17503_15_gram2534_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a4905221a0a920a2859285905282a0a285928582a09580a285a981908182a0a25095a850a8918484a0)) = box17503_15_gram2535_run0 := by decide +kernel

private def box17503_15_gram2535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2535_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a4905221a0a920a2859285905282a0a285928582a09580a285))).map Grid.toRows)
private def box17503_15_gram2535_run8 : Option (Grid 11) := box17503_15_gram2535_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2535_run8_eq : (box17503_15_gram2535_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a4905221a0a920a2859285905282a0a285928582a09580a285)) = box17503_15_gram2535_run8 := by decide +kernel

private def box17503_15_gram2535_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2535_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a4905221a0a920a285))).map Grid.toRows)
private def box17503_15_gram2535_run16 : Option (Grid 11) := box17503_15_gram2535_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2535_run16_eq : (box17503_15_gram2535_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a4905221a0a920a285)) = box17503_15_gram2535_run16 := by decide +kernel

private def box17503_15_gram2535_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2535_run16.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_15_gram2535_run24 : Option (Grid 11) := box17503_15_gram2535_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2535_run24_eq : (box17503_15_gram2535_run16.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_15_gram2535_run24 := by decide +kernel

private theorem box17503_15_gram2535_run : box17503_15_gram2534_left.bind (run row17503Orientation.signs 27 0x809490a2905292a1a941918091a4905221a0a920a2859285905282a0a285928582a09580a285a981908182a0a25095a850a8918484a0) = box17503_15_gram2535_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x809490a2905292a1a941918091a4905221a0a920a2859285905282a0a285928582a09580a285a981908182a0a25095a850a8918484a0 box17503_15_gram2535_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a1a941918091a4905221a0a920a2859285905282a0a285928582a09580a285 box17503_15_gram2535_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a1a941918091a4905221a0a920a285 box17503_15_gram2535_run16_eq (box17503_15_gram2535_run24_eq)))

def box17503_15_gram2535 : Tree 11 := .close 27 0x809490a2905292a1a941918091a4905221a0a920a2859285905282a0a285928582a09580a285a981908182a0a25095a850a8918484a0
private theorem box17503_15_gram2535_checked : box17503_15_gram2535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2534_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2535_run (by decide +kernel)

private def box17503_15_gram2536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2534_right.bind (run row17503Orientation.signs 8 0x4310409890529231403121a09580324093a84298a285a943a98193819081923182a0a28591849381438184a082a042a032a0a250a310431095a850a8918440a1a08184a0))).map Grid.toRows)
private def box17503_15_gram2536_run0 : Option (Grid 11) := box17503_15_gram2536_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2536_run0_eq : (box17503_15_gram2534_right.bind (run row17503Orientation.signs 8 0x4310409890529231403121a09580324093a84298a285a943a98193819081923182a0a28591849381438184a082a042a032a0a250a310431095a850a8918440a1a08184a0)) = box17503_15_gram2536_run0 := by decide +kernel

private def box17503_15_gram2536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2536_run0.bind (run row17503Orientation.signs 8 0x4310409890529231403121a09580324093a84298a285a943a98193819081923182a0a28591849381438184a082a042a032a0a250))).map Grid.toRows)
private def box17503_15_gram2536_run8 : Option (Grid 11) := box17503_15_gram2536_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2536_run8_eq : (box17503_15_gram2536_run0.bind (run row17503Orientation.signs 8 0x4310409890529231403121a09580324093a84298a285a943a98193819081923182a0a28591849381438184a082a042a032a0a250)) = box17503_15_gram2536_run8 := by decide +kernel

private def box17503_15_gram2536_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2536_run8.bind (run row17503Orientation.signs 8 0x4310409890529231403121a09580324093a84298a285a943a98193819081923182a0a285))).map Grid.toRows)
private def box17503_15_gram2536_run16 : Option (Grid 11) := box17503_15_gram2536_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2536_run16_eq : (box17503_15_gram2536_run8.bind (run row17503Orientation.signs 8 0x4310409890529231403121a09580324093a84298a285a943a98193819081923182a0a285)) = box17503_15_gram2536_run16 := by decide +kernel

private def box17503_15_gram2536_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2536_run16.bind (run row17503Orientation.signs 8 0x4310409890529231403121a09580324093a84298))).map Grid.toRows)
private def box17503_15_gram2536_run24 : Option (Grid 11) := box17503_15_gram2536_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2536_run24_eq : (box17503_15_gram2536_run16.bind (run row17503Orientation.signs 8 0x4310409890529231403121a09580324093a84298)) = box17503_15_gram2536_run24 := by decide +kernel

private def box17503_15_gram2536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2536_run24.bind (run row17503Orientation.signs 2 0x43104098))).map Grid.toRows)
private def box17503_15_gram2536_run32 : Option (Grid 11) := box17503_15_gram2536_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2536_run32_eq : (box17503_15_gram2536_run24.bind (run row17503Orientation.signs 2 0x43104098)) = box17503_15_gram2536_run32 := by decide +kernel

private theorem box17503_15_gram2536_run : box17503_15_gram2534_right.bind (run row17503Orientation.signs 34 0x4310409890529231403121a09580324093a84298a285a943a98193819081923182a0a28591849381438184a082a042a032a0a250a310431095a850a8918440a1a08184a0) = box17503_15_gram2536_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x4310409890529231403121a09580324093a84298a285a943a98193819081923182a0a28591849381438184a082a042a032a0a250a310431095a850a8918440a1a08184a0 box17503_15_gram2536_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x4310409890529231403121a09580324093a84298a285a943a98193819081923182a0a28591849381438184a082a042a032a0a250 box17503_15_gram2536_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x4310409890529231403121a09580324093a84298a285a943a98193819081923182a0a285 box17503_15_gram2536_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x4310409890529231403121a09580324093a84298 box17503_15_gram2536_run24_eq (box17503_15_gram2536_run32_eq))))

def box17503_15_gram2536 : Tree 11 := .close 34 0x4310409890529231403121a09580324093a84298a285a943a98193819081923182a0a28591849381438184a082a042a032a0a250a310431095a850a8918440a1a08184a0
private theorem box17503_15_gram2536_checked : box17503_15_gram2536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2534_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2536_run (by decide +kernel)

def box17503_15_gram2534 : Tree 11 := .split 2 0x40a1a041 8 10 (-41473249224938) box17503_15_gram2535 box17503_15_gram2536
private theorem box17503_15_gram2534_checked : box17503_15_gram2534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2532_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2534_run box17503_15_gram2534_left_eq box17503_15_gram2534_right_eq box17503_15_gram2535_checked box17503_15_gram2536_checked

def box17503_15_gram2532 : Tree 11 := .split 9 0x51a490419184408184a051a840a1a0818031 1 10 (164259653656738) box17503_15_gram2533 box17503_15_gram2534
private theorem box17503_15_gram2532_checked : box17503_15_gram2532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2531_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2532_run box17503_15_gram2532_left_eq box17503_15_gram2532_right_eq box17503_15_gram2533_checked box17503_15_gram2534_checked

private def box17503_15_gram2537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2531_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram2537_run0 : Option (Grid 11) := box17503_15_gram2537_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2537_run0_eq : (box17503_15_gram2531_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram2537_run0 := by decide +kernel

private theorem box17503_15_gram2537_run : box17503_15_gram2531_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram2537_run0 :=
  box17503_15_gram2537_run0_eq

private def box17503_15_gram2537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2537_run0 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram2537_left : Option (Grid 11) := box17503_15_gram2537_leftRows.map Grid.ofRows
private theorem box17503_15_gram2537_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2537_run0 0 0 1 10 (164259653656738) false = box17503_15_gram2537_left := by decide +kernel

private def box17503_15_gram2537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2537_run0 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram2537_right : Option (Grid 11) := box17503_15_gram2537_rightRows.map Grid.ofRows
private theorem box17503_15_gram2537_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2537_run0 0 0 1 10 (164259653656738) true = box17503_15_gram2537_right := by decide +kernel

private def box17503_15_gram2538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2537_left.bind (run row17503Orientation.signs 3 0x51a440a1a081))).map Grid.toRows)
private def box17503_15_gram2538_run0 : Option (Grid 11) := box17503_15_gram2538_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2538_run0_eq : (box17503_15_gram2537_left.bind (run row17503Orientation.signs 3 0x51a440a1a081)) = box17503_15_gram2538_run0 := by decide +kernel

private theorem box17503_15_gram2538_run : box17503_15_gram2537_left.bind (run row17503Orientation.signs 3 0x51a440a1a081) = box17503_15_gram2538_run0 :=
  box17503_15_gram2538_run0_eq

private def box17503_15_gram2538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2538_run0 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram2538_left : Option (Grid 11) := box17503_15_gram2538_leftRows.map Grid.ofRows
private theorem box17503_15_gram2538_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2538_run0 0 0 8 10 (-41473249224938) false = box17503_15_gram2538_left := by decide +kernel

private def box17503_15_gram2538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2538_run0 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram2538_right : Option (Grid 11) := box17503_15_gram2538_rightRows.map Grid.ofRows
private theorem box17503_15_gram2538_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2538_run0 0 0 8 10 (-41473249224938) true = box17503_15_gram2538_right := by decide +kernel

private def box17503_15_gram2539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2538_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285904182a0a28582a091a4a25195a851a8))).map Grid.toRows)
private def box17503_15_gram2539_run0 : Option (Grid 11) := box17503_15_gram2539_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2539_run0_eq : (box17503_15_gram2538_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285904182a0a28582a091a4a25195a851a8)) = box17503_15_gram2539_run0 := by decide +kernel

private def box17503_15_gram2539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2539_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram2539_run8 : Option (Grid 11) := box17503_15_gram2539_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2539_run8_eq : (box17503_15_gram2539_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_15_gram2539_run8 := by decide +kernel

private def box17503_15_gram2539_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2539_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram2539_run16 : Option (Grid 11) := box17503_15_gram2539_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2539_run16_eq : (box17503_15_gram2539_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram2539_run16 := by decide +kernel

private theorem box17503_15_gram2539_run : box17503_15_gram2538_left.bind (run row17503Orientation.signs 17 0xa28582a0a28582a0a28582a0a28582a0a285904182a0a28582a091a4a25195a851a8) = box17503_15_gram2539_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a285904182a0a28582a091a4a25195a851a8 box17503_15_gram2539_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_15_gram2539_run8_eq (box17503_15_gram2539_run16_eq))

private def box17503_15_gram2539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2539_run16 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2539_left : Option (Grid 11) := box17503_15_gram2539_leftRows.map Grid.ofRows
private theorem box17503_15_gram2539_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2539_run16 0 0 1 8 (141423225660397) false = box17503_15_gram2539_left := by decide +kernel

private def box17503_15_gram2539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2539_run16 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2539_right : Option (Grid 11) := box17503_15_gram2539_rightRows.map Grid.ofRows
private theorem box17503_15_gram2539_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2539_run16 0 0 1 8 (141423225660397) true = box17503_15_gram2539_right := by decide +kernel

private def box17503_15_gram2540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2539_left.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a041a980918021404098a2859582905282a042a0a28592859184954354a193814381908184a082a053a851a850a8a2859184908484a140a1a381a081803182a0))).map Grid.toRows)
private def box17503_15_gram2540_run0 : Option (Grid 11) := box17503_15_gram2540_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2540_run0_eq : (box17503_15_gram2539_left.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a041a980918021404098a2859582905282a042a0a28592859184954354a193814381908184a082a053a851a850a8a2859184908484a140a1a381a081803182a0)) = box17503_15_gram2540_run0 := by decide +kernel

private def box17503_15_gram2540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2540_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a041a980918021404098a2859582905282a042a0a28592859184954354a193814381908184a082a053a851a850a8a285))).map Grid.toRows)
private def box17503_15_gram2540_run8 : Option (Grid 11) := box17503_15_gram2540_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2540_run8_eq : (box17503_15_gram2540_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a041a980918021404098a2859582905282a042a0a28592859184954354a193814381908184a082a053a851a850a8a285)) = box17503_15_gram2540_run8 := by decide +kernel

private def box17503_15_gram2540_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2540_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a041a980918021404098a2859582905282a042a0a28592859184954354a19381))).map Grid.toRows)
private def box17503_15_gram2540_run16 : Option (Grid 11) := box17503_15_gram2540_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2540_run16_eq : (box17503_15_gram2540_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a041a980918021404098a2859582905282a042a0a28592859184954354a19381)) = box17503_15_gram2540_run16 := by decide +kernel

private def box17503_15_gram2540_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2540_run16.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a041a980918021404098a28595829052))).map Grid.toRows)
private def box17503_15_gram2540_run24 : Option (Grid 11) := box17503_15_gram2540_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2540_run24_eq : (box17503_15_gram2540_run16.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a041a980918021404098a28595829052)) = box17503_15_gram2540_run24 := by decide +kernel

private def box17503_15_gram2540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2540_run24.bind (run row17503Orientation.signs 6 0x905295a192a190a150a1a941))).map Grid.toRows)
private def box17503_15_gram2540_run32 : Option (Grid 11) := box17503_15_gram2540_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2540_run32_eq : (box17503_15_gram2540_run24.bind (run row17503Orientation.signs 6 0x905295a192a190a150a1a941)) = box17503_15_gram2540_run32 := by decide +kernel

private theorem box17503_15_gram2540_run : box17503_15_gram2539_left.bind (run row17503Orientation.signs 38 0x905295a192a190a150a1a941a041a980918021404098a2859582905282a042a0a28592859184954354a193814381908184a082a053a851a850a8a2859184908484a140a1a381a081803182a0) = box17503_15_gram2540_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x905295a192a190a150a1a941a041a980918021404098a2859582905282a042a0a28592859184954354a193814381908184a082a053a851a850a8a2859184908484a140a1a381a081803182a0 box17503_15_gram2540_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x905295a192a190a150a1a941a041a980918021404098a2859582905282a042a0a28592859184954354a193814381908184a082a053a851a850a8a285 box17503_15_gram2540_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x905295a192a190a150a1a941a041a980918021404098a2859582905282a042a0a28592859184954354a19381 box17503_15_gram2540_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x905295a192a190a150a1a941a041a980918021404098a28595829052 box17503_15_gram2540_run24_eq (box17503_15_gram2540_run32_eq))))

def box17503_15_gram2540 : Tree 11 := .close 38 0x905295a192a190a150a1a941a041a980918021404098a2859582905282a042a0a28592859184954354a193814381908184a082a053a851a850a8a2859184908484a140a1a381a081803182a0
private theorem box17503_15_gram2540_checked : box17503_15_gram2540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2539_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2540_run (by decide +kernel)

private def box17503_15_gram2541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2539_right.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9439543438121a08490a980a285905282a093a892a8a2859285a943954354a1a98193814381408182a053a851a850a8a2859184908484a1a381a081803182a0))).map Grid.toRows)
private def box17503_15_gram2541_run0 : Option (Grid 11) := box17503_15_gram2541_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2541_run0_eq : (box17503_15_gram2539_right.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9439543438121a08490a980a285905282a093a892a8a2859285a943954354a1a98193814381408182a053a851a850a8a2859184908484a1a381a081803182a0)) = box17503_15_gram2541_run0 := by decide +kernel

private def box17503_15_gram2541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2541_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9439543438121a08490a980a285905282a093a892a8a2859285a943954354a1a98193814381408182a053a851a850a8))).map Grid.toRows)
private def box17503_15_gram2541_run8 : Option (Grid 11) := box17503_15_gram2541_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2541_run8_eq : (box17503_15_gram2541_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9439543438121a08490a980a285905282a093a892a8a2859285a943954354a1a98193814381408182a053a851a850a8)) = box17503_15_gram2541_run8 := by decide +kernel

private def box17503_15_gram2541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2541_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9439543438121a08490a980a285905282a093a892a8a2859285a943954354a1))).map Grid.toRows)
private def box17503_15_gram2541_run16 : Option (Grid 11) := box17503_15_gram2541_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2541_run16_eq : (box17503_15_gram2541_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9439543438121a08490a980a285905282a093a892a8a2859285a943954354a1)) = box17503_15_gram2541_run16 := by decide +kernel

private def box17503_15_gram2541_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2541_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9439543438121a08490a980a2859052))).map Grid.toRows)
private def box17503_15_gram2541_run24 : Option (Grid 11) := box17503_15_gram2541_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2541_run24_eq : (box17503_15_gram2541_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9439543438121a08490a980a2859052)) = box17503_15_gram2541_run24 := by decide +kernel

private def box17503_15_gram2541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2541_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4))).map Grid.toRows)
private def box17503_15_gram2541_run32 : Option (Grid 11) := box17503_15_gram2541_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2541_run32_eq : (box17503_15_gram2541_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4)) = box17503_15_gram2541_run32 := by decide +kernel

private theorem box17503_15_gram2541_run : box17503_15_gram2539_right.bind (run row17503Orientation.signs 40 0x321032a921a993a892a8a298928591a4a9439543438121a08490a980a285905282a093a892a8a2859285a943954354a1a98193814381408182a053a851a850a8a2859184908484a1a381a081803182a0) = box17503_15_gram2541_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x321032a921a993a892a8a298928591a4a9439543438121a08490a980a285905282a093a892a8a2859285a943954354a1a98193814381408182a053a851a850a8a2859184908484a1a381a081803182a0 box17503_15_gram2541_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a921a993a892a8a298928591a4a9439543438121a08490a980a285905282a093a892a8a2859285a943954354a1a98193814381408182a053a851a850a8 box17503_15_gram2541_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a921a993a892a8a298928591a4a9439543438121a08490a980a285905282a093a892a8a2859285a943954354a1 box17503_15_gram2541_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a993a892a8a298928591a4a9439543438121a08490a980a2859052 box17503_15_gram2541_run24_eq (box17503_15_gram2541_run32_eq))))

def box17503_15_gram2541 : Tree 11 := .close 40 0x321032a921a993a892a8a298928591a4a9439543438121a08490a980a285905282a093a892a8a2859285a943954354a1a98193814381408182a053a851a850a8a2859184908484a1a381a081803182a0
private theorem box17503_15_gram2541_checked : box17503_15_gram2541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2539_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2541_run (by decide +kernel)

def box17503_15_gram2539 : Tree 11 := .split 17 0xa28582a0a28582a0a28582a0a28582a0a285904182a0a28582a091a4a25195a851a8 1 8 (141423225660397) box17503_15_gram2540 box17503_15_gram2541
private theorem box17503_15_gram2539_checked : box17503_15_gram2539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2538_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2539_run box17503_15_gram2539_left_eq box17503_15_gram2539_right_eq box17503_15_gram2540_checked box17503_15_gram2541_checked

private def box17503_15_gram2542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2538_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a251904195a851a840a1a081))).map Grid.toRows)
private def box17503_15_gram2542_run0 : Option (Grid 11) := box17503_15_gram2542_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2542_run0_eq : (box17503_15_gram2538_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a251904195a851a840a1a081)) = box17503_15_gram2542_run0 := by decide +kernel

private def box17503_15_gram2542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2542_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram2542_run8 : Option (Grid 11) := box17503_15_gram2542_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2542_run8_eq : (box17503_15_gram2542_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_15_gram2542_run8 := by decide +kernel

private def box17503_15_gram2542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2542_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram2542_run16 : Option (Grid 11) := box17503_15_gram2542_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2542_run16_eq : (box17503_15_gram2542_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_15_gram2542_run16 := by decide +kernel

private theorem box17503_15_gram2542_run : box17503_15_gram2538_right.bind (run row17503Orientation.signs 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a251904195a851a840a1a081) = box17503_15_gram2542_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a251904195a851a840a1a081 box17503_15_gram2542_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_15_gram2542_run8_eq (box17503_15_gram2542_run16_eq))

private def box17503_15_gram2542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2542_run16 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2542_left : Option (Grid 11) := box17503_15_gram2542_leftRows.map Grid.ofRows
private theorem box17503_15_gram2542_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2542_run16 0 0 1 8 (141423225660397) false = box17503_15_gram2542_left := by decide +kernel

private def box17503_15_gram2542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2542_run16 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2542_right : Option (Grid 11) := box17503_15_gram2542_rightRows.map Grid.ofRows
private theorem box17503_15_gram2542_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2542_run16 0 0 1 8 (141423225660397) true = box17503_15_gram2542_right := by decide +kernel

private def box17503_15_gram2543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2542_left.bind (run row17503Orientation.signs 8 0x809490a29052a941923121a09580918032404298a2859184905293819081923184a082a021a032404298a285928591849084954354a193814381408184a082a042a053a851a850a8a285918484a140a1a381a081803182a0))).map Grid.toRows)
private def box17503_15_gram2543_run0 : Option (Grid 11) := box17503_15_gram2543_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2543_run0_eq : (box17503_15_gram2542_left.bind (run row17503Orientation.signs 8 0x809490a29052a941923121a09580918032404298a2859184905293819081923184a082a021a032404298a285928591849084954354a193814381408184a082a042a053a851a850a8a285918484a140a1a381a081803182a0)) = box17503_15_gram2543_run0 := by decide +kernel

private def box17503_15_gram2543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2543_run0.bind (run row17503Orientation.signs 8 0x809490a29052a941923121a09580918032404298a2859184905293819081923184a082a021a032404298a285928591849084954354a193814381408184a082a042a053a851a850a8))).map Grid.toRows)
private def box17503_15_gram2543_run8 : Option (Grid 11) := box17503_15_gram2543_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2543_run8_eq : (box17503_15_gram2543_run0.bind (run row17503Orientation.signs 8 0x809490a29052a941923121a09580918032404298a2859184905293819081923184a082a021a032404298a285928591849084954354a193814381408184a082a042a053a851a850a8)) = box17503_15_gram2543_run8 := by decide +kernel

private def box17503_15_gram2543_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2543_run8.bind (run row17503Orientation.signs 8 0x809490a29052a941923121a09580918032404298a2859184905293819081923184a082a021a032404298a285928591849084954354a19381))).map Grid.toRows)
private def box17503_15_gram2543_run16 : Option (Grid 11) := box17503_15_gram2543_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2543_run16_eq : (box17503_15_gram2543_run8.bind (run row17503Orientation.signs 8 0x809490a29052a941923121a09580918032404298a2859184905293819081923184a082a021a032404298a285928591849084954354a19381)) = box17503_15_gram2543_run16 := by decide +kernel

private def box17503_15_gram2543_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2543_run16.bind (run row17503Orientation.signs 8 0x809490a29052a941923121a09580918032404298a2859184905293819081923184a082a021a03240))).map Grid.toRows)
private def box17503_15_gram2543_run24 : Option (Grid 11) := box17503_15_gram2543_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2543_run24_eq : (box17503_15_gram2543_run16.bind (run row17503Orientation.signs 8 0x809490a29052a941923121a09580918032404298a2859184905293819081923184a082a021a03240)) = box17503_15_gram2543_run24 := by decide +kernel

private def box17503_15_gram2543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2543_run24.bind (run row17503Orientation.signs 8 0x809490a29052a941923121a09580918032404298a2859184))).map Grid.toRows)
private def box17503_15_gram2543_run32 : Option (Grid 11) := box17503_15_gram2543_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2543_run32_eq : (box17503_15_gram2543_run24.bind (run row17503Orientation.signs 8 0x809490a29052a941923121a09580918032404298a2859184)) = box17503_15_gram2543_run32 := by decide +kernel

private def box17503_15_gram2543_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2543_run32.bind (run row17503Orientation.signs 4 0x809490a29052a941))).map Grid.toRows)
private def box17503_15_gram2543_run40 : Option (Grid 11) := box17503_15_gram2543_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2543_run40_eq : (box17503_15_gram2543_run32.bind (run row17503Orientation.signs 4 0x809490a29052a941)) = box17503_15_gram2543_run40 := by decide +kernel

private theorem box17503_15_gram2543_run : box17503_15_gram2542_left.bind (run row17503Orientation.signs 44 0x809490a29052a941923121a09580918032404298a2859184905293819081923184a082a021a032404298a285928591849084954354a193814381408184a082a042a053a851a850a8a285918484a140a1a381a081803182a0) = box17503_15_gram2543_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x809490a29052a941923121a09580918032404298a2859184905293819081923184a082a021a032404298a285928591849084954354a193814381408184a082a042a053a851a850a8a285918484a140a1a381a081803182a0 box17503_15_gram2543_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x809490a29052a941923121a09580918032404298a2859184905293819081923184a082a021a032404298a285928591849084954354a193814381408184a082a042a053a851a850a8 box17503_15_gram2543_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x809490a29052a941923121a09580918032404298a2859184905293819081923184a082a021a032404298a285928591849084954354a19381 box17503_15_gram2543_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a29052a941923121a09580918032404298a2859184905293819081923184a082a021a03240 box17503_15_gram2543_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a29052a941923121a09580918032404298a2859184 box17503_15_gram2543_run32_eq (box17503_15_gram2543_run40_eq)))))

def box17503_15_gram2543 : Tree 11 := .close 44 0x809490a29052a941923121a09580918032404298a2859184905293819081923184a082a021a032404298a285928591849084954354a193814381408184a082a042a053a851a850a8a285918484a140a1a381a081803182a0
private theorem box17503_15_gram2543_checked : box17503_15_gram2543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2542_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2543_run (by decide +kernel)

private def box17503_15_gram2544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2542_right.bind (run row17503Orientation.signs 8 0xa2859381438182a053a851a8a285918484a1a381a081803182a0))).map Grid.toRows)
private def box17503_15_gram2544_run0 : Option (Grid 11) := box17503_15_gram2544_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2544_run0_eq : (box17503_15_gram2542_right.bind (run row17503Orientation.signs 8 0xa2859381438182a053a851a8a285918484a1a381a081803182a0)) = box17503_15_gram2544_run0 := by decide +kernel

private def box17503_15_gram2544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2544_run0.bind (run row17503Orientation.signs 5 0xa2859381438182a053a8))).map Grid.toRows)
private def box17503_15_gram2544_run8 : Option (Grid 11) := box17503_15_gram2544_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2544_run8_eq : (box17503_15_gram2544_run0.bind (run row17503Orientation.signs 5 0xa2859381438182a053a8)) = box17503_15_gram2544_run8 := by decide +kernel

private theorem box17503_15_gram2544_run : box17503_15_gram2542_right.bind (run row17503Orientation.signs 13 0xa2859381438182a053a851a8a285918484a1a381a081803182a0) = box17503_15_gram2544_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa2859381438182a053a851a8a285918484a1a381a081803182a0 box17503_15_gram2544_run0_eq (box17503_15_gram2544_run8_eq)

private def box17503_15_gram2544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2544_run8 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2544_left : Option (Grid 11) := box17503_15_gram2544_leftRows.map Grid.ofRows
private theorem box17503_15_gram2544_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2544_run8 0 0 1 10 (158120333435148) false = box17503_15_gram2544_left := by decide +kernel

private def box17503_15_gram2544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2544_run8 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2544_right : Option (Grid 11) := box17503_15_gram2544_rightRows.map Grid.ofRows
private theorem box17503_15_gram2544_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2544_run8 0 0 1 10 (158120333435148) true = box17503_15_gram2544_right := by decide +kernel

private def box17503_15_gram2545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2544_left.bind (run row17503Orientation.signs 8 0x40988094905292a8a2859285a943954354a1438182a093a853a851a850a8a28584a140a1a981a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2545_run0 : Option (Grid 11) := box17503_15_gram2545_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2545_run0_eq : (box17503_15_gram2544_left.bind (run row17503Orientation.signs 8 0x40988094905292a8a2859285a943954354a1438182a093a853a851a850a8a28584a140a1a981a381a08182a0)) = box17503_15_gram2545_run0 := by decide +kernel

private def box17503_15_gram2545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2545_run0.bind (run row17503Orientation.signs 8 0x40988094905292a8a2859285a943954354a1438182a093a853a851a8))).map Grid.toRows)
private def box17503_15_gram2545_run8 : Option (Grid 11) := box17503_15_gram2545_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2545_run8_eq : (box17503_15_gram2545_run0.bind (run row17503Orientation.signs 8 0x40988094905292a8a2859285a943954354a1438182a093a853a851a8)) = box17503_15_gram2545_run8 := by decide +kernel

private def box17503_15_gram2545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2545_run8.bind (run row17503Orientation.signs 6 0x40988094905292a8a2859285))).map Grid.toRows)
private def box17503_15_gram2545_run16 : Option (Grid 11) := box17503_15_gram2545_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2545_run16_eq : (box17503_15_gram2545_run8.bind (run row17503Orientation.signs 6 0x40988094905292a8a2859285)) = box17503_15_gram2545_run16 := by decide +kernel

private theorem box17503_15_gram2545_run : box17503_15_gram2544_left.bind (run row17503Orientation.signs 22 0x40988094905292a8a2859285a943954354a1438182a093a853a851a850a8a28584a140a1a981a381a08182a0) = box17503_15_gram2545_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x40988094905292a8a2859285a943954354a1438182a093a853a851a850a8a28584a140a1a981a381a08182a0 box17503_15_gram2545_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x40988094905292a8a2859285a943954354a1438182a093a853a851a8 box17503_15_gram2545_run8_eq (box17503_15_gram2545_run16_eq))

def box17503_15_gram2545 : Tree 11 := .close 22 0x40988094905292a8a2859285a943954354a1438182a093a853a851a850a8a28584a140a1a981a381a08182a0
private theorem box17503_15_gram2545_checked : box17503_15_gram2545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2544_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2545_run (by decide +kernel)

private def box17503_15_gram2546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2544_right.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a94092a890a84098a285a9439543905254a1438182a093a853a892a851a850a8a28592859184a943954384a154a140a1a981a381a04182a0))).map Grid.toRows)
private def box17503_15_gram2546_run0 : Option (Grid 11) := box17503_15_gram2546_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2546_run0_eq : (box17503_15_gram2544_right.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a94092a890a84098a285a9439543905254a1438182a093a853a892a851a850a8a28592859184a943954384a154a140a1a981a381a04182a0)) = box17503_15_gram2546_run0 := by decide +kernel

private def box17503_15_gram2546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2546_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a94092a890a84098a285a9439543905254a1438182a093a853a892a851a850a8a28592859184a943))).map Grid.toRows)
private def box17503_15_gram2546_run8 : Option (Grid 11) := box17503_15_gram2546_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2546_run8_eq : (box17503_15_gram2546_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a94092a890a84098a285a9439543905254a1438182a093a853a892a851a850a8a28592859184a943)) = box17503_15_gram2546_run8 := by decide +kernel

private def box17503_15_gram2546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2546_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a94092a890a84098a285a9439543905254a1438182a093a8))).map Grid.toRows)
private def box17503_15_gram2546_run16 : Option (Grid 11) := box17503_15_gram2546_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2546_run16_eq : (box17503_15_gram2546_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a94092a890a84098a285a9439543905254a1438182a093a8)) = box17503_15_gram2546_run16 := by decide +kernel

private def box17503_15_gram2546_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2546_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a94092a890a84098))).map Grid.toRows)
private def box17503_15_gram2546_run24 : Option (Grid 11) := box17503_15_gram2546_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2546_run24_eq : (box17503_15_gram2546_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a94092a890a84098)) = box17503_15_gram2546_run24 := by decide +kernel

private def box17503_15_gram2546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2546_run24.bind (run row17503Orientation.signs 2 0x905290a1))).map Grid.toRows)
private def box17503_15_gram2546_run32 : Option (Grid 11) := box17503_15_gram2546_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2546_run32_eq : (box17503_15_gram2546_run24.bind (run row17503Orientation.signs 2 0x905290a1)) = box17503_15_gram2546_run32 := by decide +kernel

private theorem box17503_15_gram2546_run : box17503_15_gram2544_right.bind (run row17503Orientation.signs 34 0x905290a150a1a041a9809580a94092a890a84098a285a9439543905254a1438182a093a853a892a851a850a8a28592859184a943954384a154a140a1a981a381a04182a0) = box17503_15_gram2546_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x905290a150a1a041a9809580a94092a890a84098a285a9439543905254a1438182a093a853a892a851a850a8a28592859184a943954384a154a140a1a981a381a04182a0 box17503_15_gram2546_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x905290a150a1a041a9809580a94092a890a84098a285a9439543905254a1438182a093a853a892a851a850a8a28592859184a943 box17503_15_gram2546_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x905290a150a1a041a9809580a94092a890a84098a285a9439543905254a1438182a093a8 box17503_15_gram2546_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x905290a150a1a041a9809580a94092a890a84098 box17503_15_gram2546_run24_eq (box17503_15_gram2546_run32_eq))))

def box17503_15_gram2546 : Tree 11 := .close 34 0x905290a150a1a041a9809580a94092a890a84098a285a9439543905254a1438182a093a853a892a851a850a8a28592859184a943954384a154a140a1a981a381a04182a0
private theorem box17503_15_gram2546_checked : box17503_15_gram2546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2544_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2546_run (by decide +kernel)

def box17503_15_gram2544 : Tree 11 := .split 13 0xa2859381438182a053a851a8a285918484a1a381a081803182a0 1 10 (158120333435148) box17503_15_gram2545 box17503_15_gram2546
private theorem box17503_15_gram2544_checked : box17503_15_gram2544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2542_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2544_run box17503_15_gram2544_left_eq box17503_15_gram2544_right_eq box17503_15_gram2545_checked box17503_15_gram2546_checked

def box17503_15_gram2542 : Tree 11 := .split 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a251904195a851a840a1a081 1 8 (141423225660397) box17503_15_gram2543 box17503_15_gram2544
private theorem box17503_15_gram2542_checked : box17503_15_gram2542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2538_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2542_run box17503_15_gram2542_left_eq box17503_15_gram2542_right_eq box17503_15_gram2543_checked box17503_15_gram2544_checked

def box17503_15_gram2538 : Tree 11 := .split 3 0x51a440a1a081 8 10 (-41473249224938) box17503_15_gram2539 box17503_15_gram2542
private theorem box17503_15_gram2538_checked : box17503_15_gram2538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2537_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2538_run box17503_15_gram2538_left_eq box17503_15_gram2538_right_eq box17503_15_gram2539_checked box17503_15_gram2542_checked

private def box17503_15_gram2547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2537_right.bind (run row17503Orientation.signs 3 0x51a440a1a041))).map Grid.toRows)
private def box17503_15_gram2547_run0 : Option (Grid 11) := box17503_15_gram2547_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2547_run0_eq : (box17503_15_gram2537_right.bind (run row17503Orientation.signs 3 0x51a440a1a041)) = box17503_15_gram2547_run0 := by decide +kernel

private theorem box17503_15_gram2547_run : box17503_15_gram2537_right.bind (run row17503Orientation.signs 3 0x51a440a1a041) = box17503_15_gram2547_run0 :=
  box17503_15_gram2547_run0_eq

private def box17503_15_gram2547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2547_run0 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram2547_left : Option (Grid 11) := box17503_15_gram2547_leftRows.map Grid.ofRows
private theorem box17503_15_gram2547_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2547_run0 0 0 8 10 (-41473249224938) false = box17503_15_gram2547_left := by decide +kernel

private def box17503_15_gram2547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2547_run0 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram2547_right : Option (Grid 11) := box17503_15_gram2547_rightRows.map Grid.ofRows
private theorem box17503_15_gram2547_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2547_run0 0 0 8 10 (-41473249224938) true = box17503_15_gram2547_right := by decide +kernel

private def box17503_15_gram2548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2547_left.bind (run row17503Orientation.signs 2 0x904195a8))).map Grid.toRows)
private def box17503_15_gram2548_run0 : Option (Grid 11) := box17503_15_gram2548_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2548_run0_eq : (box17503_15_gram2547_left.bind (run row17503Orientation.signs 2 0x904195a8)) = box17503_15_gram2548_run0 := by decide +kernel

private theorem box17503_15_gram2548_run : box17503_15_gram2547_left.bind (run row17503Orientation.signs 2 0x904195a8) = box17503_15_gram2548_run0 :=
  box17503_15_gram2548_run0_eq

private def box17503_15_gram2548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2548_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2548_left : Option (Grid 11) := box17503_15_gram2548_leftRows.map Grid.ofRows
private theorem box17503_15_gram2548_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2548_run0 0 0 1 8 (141423225660397) false = box17503_15_gram2548_left := by decide +kernel

private def box17503_15_gram2548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2548_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2548_right : Option (Grid 11) := box17503_15_gram2548_rightRows.map Grid.ofRows
private theorem box17503_15_gram2548_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2548_run0 0 0 1 8 (141423225660397) true = box17503_15_gram2548_right := by decide +kernel

private def box17503_15_gram2549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2548_left.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928582a0a285a943954382a093a8a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2549_run0 : Option (Grid 11) := box17503_15_gram2549_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2549_run0_eq : (box17503_15_gram2548_left.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928582a0a285a943954382a093a8a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031)) = box17503_15_gram2549_run0 := by decide +kernel

private def box17503_15_gram2549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2549_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928582a0a285a943954382a093a8a94354a1a981938143814081a2512150))).map Grid.toRows)
private def box17503_15_gram2549_run8 : Option (Grid 11) := box17503_15_gram2549_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2549_run8_eq : (box17503_15_gram2549_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928582a0a285a943954382a093a8a94354a1a981938143814081a2512150)) = box17503_15_gram2549_run8 := by decide +kernel

private def box17503_15_gram2549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2549_run8.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928582a0a285a943954382a093a8))).map Grid.toRows)
private def box17503_15_gram2549_run16 : Option (Grid 11) := box17503_15_gram2549_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2549_run16_eq : (box17503_15_gram2549_run8.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928582a0a285a943954382a093a8)) = box17503_15_gram2549_run16 := by decide +kernel

private def box17503_15_gram2549_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2549_run16.bind (run row17503Orientation.signs 4 0x43104098905292a8))).map Grid.toRows)
private def box17503_15_gram2549_run24 : Option (Grid 11) := box17503_15_gram2549_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2549_run24_eq : (box17503_15_gram2549_run16.bind (run row17503Orientation.signs 4 0x43104098905292a8)) = box17503_15_gram2549_run24 := by decide +kernel

private theorem box17503_15_gram2549_run : box17503_15_gram2548_left.bind (run row17503Orientation.signs 28 0x43104098905292a8a285928582a0a285a943954382a093a8a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031) = box17503_15_gram2549_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x43104098905292a8a285928582a0a285a943954382a093a8a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031 box17503_15_gram2549_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x43104098905292a8a285928582a0a285a943954382a093a8a94354a1a981938143814081a2512150 box17503_15_gram2549_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x43104098905292a8a285928582a0a285a943954382a093a8 box17503_15_gram2549_run16_eq (box17503_15_gram2549_run24_eq)))

def box17503_15_gram2549 : Tree 11 := .close 28 0x43104098905292a8a285928582a0a285a943954382a093a8a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031
private theorem box17503_15_gram2549_checked : box17503_15_gram2549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2548_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2549_run (by decide +kernel)

private def box17503_15_gram2550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2548_right.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a94343818490a980905221a092a8a28582a0a285928582a093a890a8a285a943954382a093a8a94354a1a981938143814081a25153a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2550_run0 : Option (Grid 11) := box17503_15_gram2550_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2550_run0_eq : (box17503_15_gram2548_right.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a94343818490a980905221a092a8a28582a0a285928582a093a890a8a285a943954382a093a8a94354a1a981938143814081a25153a851a850a8918484a1a381a0818031)) = box17503_15_gram2550_run0 := by decide +kernel

private def box17503_15_gram2550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2550_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a94343818490a980905221a092a8a28582a0a285928582a093a890a8a285a943954382a093a8a94354a1a981938143814081a251))).map Grid.toRows)
private def box17503_15_gram2550_run8 : Option (Grid 11) := box17503_15_gram2550_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2550_run8_eq : (box17503_15_gram2550_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a94343818490a980905221a092a8a28582a0a285928582a093a890a8a285a943954382a093a8a94354a1a981938143814081a251)) = box17503_15_gram2550_run8 := by decide +kernel

private def box17503_15_gram2550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2550_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a94343818490a980905221a092a8a28582a0a285928582a093a890a8a285a943954382a0))).map Grid.toRows)
private def box17503_15_gram2550_run16 : Option (Grid 11) := box17503_15_gram2550_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2550_run16_eq : (box17503_15_gram2550_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a94343818490a980905221a092a8a28582a0a285928582a093a890a8a285a943954382a0)) = box17503_15_gram2550_run16 := by decide +kernel

private def box17503_15_gram2550_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2550_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a94343818490a980905221a092a8a28582a0a285))).map Grid.toRows)
private def box17503_15_gram2550_run24 : Option (Grid 11) := box17503_15_gram2550_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2550_run24_eq : (box17503_15_gram2550_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a94343818490a980905221a092a8a28582a0a285)) = box17503_15_gram2550_run24 := by decide +kernel

private def box17503_15_gram2550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2550_run24.bind (run row17503Orientation.signs 7 0x321032a921a993a891a4a9434381))).map Grid.toRows)
private def box17503_15_gram2550_run32 : Option (Grid 11) := box17503_15_gram2550_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2550_run32_eq : (box17503_15_gram2550_run24.bind (run row17503Orientation.signs 7 0x321032a921a993a891a4a9434381)) = box17503_15_gram2550_run32 := by decide +kernel

private theorem box17503_15_gram2550_run : box17503_15_gram2548_right.bind (run row17503Orientation.signs 39 0x321032a921a993a891a4a94343818490a980905221a092a8a28582a0a285928582a093a890a8a285a943954382a093a8a94354a1a981938143814081a25153a851a850a8918484a1a381a0818031) = box17503_15_gram2550_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x321032a921a993a891a4a94343818490a980905221a092a8a28582a0a285928582a093a890a8a285a943954382a093a8a94354a1a981938143814081a25153a851a850a8918484a1a381a0818031 box17503_15_gram2550_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a921a993a891a4a94343818490a980905221a092a8a28582a0a285928582a093a890a8a285a943954382a093a8a94354a1a981938143814081a251 box17503_15_gram2550_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921a993a891a4a94343818490a980905221a092a8a28582a0a285928582a093a890a8a285a943954382a0 box17503_15_gram2550_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a993a891a4a94343818490a980905221a092a8a28582a0a285 box17503_15_gram2550_run24_eq (box17503_15_gram2550_run32_eq))))

def box17503_15_gram2550 : Tree 11 := .close 39 0x321032a921a993a891a4a94343818490a980905221a092a8a28582a0a285928582a093a890a8a285a943954382a093a8a94354a1a981938143814081a25153a851a850a8918484a1a381a0818031
private theorem box17503_15_gram2550_checked : box17503_15_gram2550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2548_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2550_run (by decide +kernel)

def box17503_15_gram2548 : Tree 11 := .split 2 0x904195a8 1 8 (141423225660397) box17503_15_gram2549 box17503_15_gram2550
private theorem box17503_15_gram2548_checked : box17503_15_gram2548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2547_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2548_run box17503_15_gram2548_left_eq box17503_15_gram2548_right_eq box17503_15_gram2549_checked box17503_15_gram2550_checked

private def box17503_15_gram2551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2547_right.bind (run row17503Orientation.signs 2 0x904195a8))).map Grid.toRows)
private def box17503_15_gram2551_run0 : Option (Grid 11) := box17503_15_gram2551_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2551_run0_eq : (box17503_15_gram2547_right.bind (run row17503Orientation.signs 2 0x904195a8)) = box17503_15_gram2551_run0 := by decide +kernel

private theorem box17503_15_gram2551_run : box17503_15_gram2547_right.bind (run row17503Orientation.signs 2 0x904195a8) = box17503_15_gram2551_run0 :=
  box17503_15_gram2551_run0_eq

private def box17503_15_gram2551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2551_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2551_left : Option (Grid 11) := box17503_15_gram2551_leftRows.map Grid.ofRows
private theorem box17503_15_gram2551_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2551_run0 0 0 1 8 (141423225660397) false = box17503_15_gram2551_left := by decide +kernel

private def box17503_15_gram2551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2551_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2551_right : Option (Grid 11) := box17503_15_gram2551_rightRows.map Grid.ofRows
private theorem box17503_15_gram2551_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2551_run0 0 0 1 8 (141423225660397) true = box17503_15_gram2551_right := by decide +kernel

private def box17503_15_gram2552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2551_left.bind (run row17503Orientation.signs 8 0x42a0a28582a0a28582a0a28582a093814381a25184a0215053a851a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2552_run0 : Option (Grid 11) := box17503_15_gram2552_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2552_run0_eq : (box17503_15_gram2551_left.bind (run row17503Orientation.signs 8 0x42a0a28582a0a28582a0a28582a093814381a25184a0215053a851a850a8918484a140a1a381a0818031)) = box17503_15_gram2552_run0 := by decide +kernel

private def box17503_15_gram2552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2552_run0.bind (run row17503Orientation.signs 8 0x42a0a28582a0a28582a0a28582a093814381a25184a0215053a8))).map Grid.toRows)
private def box17503_15_gram2552_run8 : Option (Grid 11) := box17503_15_gram2552_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2552_run8_eq : (box17503_15_gram2552_run0.bind (run row17503Orientation.signs 8 0x42a0a28582a0a28582a0a28582a093814381a25184a0215053a8)) = box17503_15_gram2552_run8 := by decide +kernel

private def box17503_15_gram2552_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2552_run8.bind (run row17503Orientation.signs 5 0x42a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram2552_run16 : Option (Grid 11) := box17503_15_gram2552_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2552_run16_eq : (box17503_15_gram2552_run8.bind (run row17503Orientation.signs 5 0x42a0a28582a0a28582a0)) = box17503_15_gram2552_run16 := by decide +kernel

private theorem box17503_15_gram2552_run : box17503_15_gram2551_left.bind (run row17503Orientation.signs 21 0x42a0a28582a0a28582a0a28582a093814381a25184a0215053a851a850a8918484a140a1a381a0818031) = box17503_15_gram2552_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x42a0a28582a0a28582a0a28582a093814381a25184a0215053a851a850a8918484a140a1a381a0818031 box17503_15_gram2552_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x42a0a28582a0a28582a0a28582a093814381a25184a0215053a8 box17503_15_gram2552_run8_eq (box17503_15_gram2552_run16_eq))

private def box17503_15_gram2552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2552_run16 0 0 1 10 (170398973878328) false).map Grid.toRows)
private def box17503_15_gram2552_left : Option (Grid 11) := box17503_15_gram2552_leftRows.map Grid.ofRows
private theorem box17503_15_gram2552_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2552_run16 0 0 1 10 (170398973878328) false = box17503_15_gram2552_left := by decide +kernel

private def box17503_15_gram2552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2552_run16 0 0 1 10 (170398973878328) true).map Grid.toRows)
private def box17503_15_gram2552_right : Option (Grid 11) := box17503_15_gram2552_rightRows.map Grid.ofRows
private theorem box17503_15_gram2552_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2552_run16 0 0 1 10 (170398973878328) true = box17503_15_gram2552_right := by decide +kernel

private def box17503_15_gram2553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2552_left.bind (run row17503Orientation.signs 8 0x80949052923121a03240431093a850a8429892859184a943954384a154a140a1a981a381a081))).map Grid.toRows)
private def box17503_15_gram2553_run0 : Option (Grid 11) := box17503_15_gram2553_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2553_run0_eq : (box17503_15_gram2552_left.bind (run row17503Orientation.signs 8 0x80949052923121a03240431093a850a8429892859184a943954384a154a140a1a981a381a081)) = box17503_15_gram2553_run0 := by decide +kernel

private def box17503_15_gram2553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2553_run0.bind (run row17503Orientation.signs 8 0x80949052923121a03240431093a850a8429892859184))).map Grid.toRows)
private def box17503_15_gram2553_run8 : Option (Grid 11) := box17503_15_gram2553_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2553_run8_eq : (box17503_15_gram2553_run0.bind (run row17503Orientation.signs 8 0x80949052923121a03240431093a850a8429892859184)) = box17503_15_gram2553_run8 := by decide +kernel

private def box17503_15_gram2553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2553_run8.bind (run row17503Orientation.signs 3 0x809490529231))).map Grid.toRows)
private def box17503_15_gram2553_run16 : Option (Grid 11) := box17503_15_gram2553_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2553_run16_eq : (box17503_15_gram2553_run8.bind (run row17503Orientation.signs 3 0x809490529231)) = box17503_15_gram2553_run16 := by decide +kernel

private theorem box17503_15_gram2553_run : box17503_15_gram2552_left.bind (run row17503Orientation.signs 19 0x80949052923121a03240431093a850a8429892859184a943954384a154a140a1a981a381a081) = box17503_15_gram2553_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x80949052923121a03240431093a850a8429892859184a943954384a154a140a1a981a381a081 box17503_15_gram2553_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x80949052923121a03240431093a850a8429892859184 box17503_15_gram2553_run8_eq (box17503_15_gram2553_run16_eq))

def box17503_15_gram2553 : Tree 11 := .close 19 0x80949052923121a03240431093a850a8429892859184a943954384a154a140a1a981a381a081
private theorem box17503_15_gram2553_checked : box17503_15_gram2553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2552_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2553_run (by decide +kernel)

private def box17503_15_gram2554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2552_right.bind (run row17503Orientation.signs 8 0x8094905292a850a89285a943954384a154a140a1a981a381a041))).map Grid.toRows)
private def box17503_15_gram2554_run0 : Option (Grid 11) := box17503_15_gram2554_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2554_run0_eq : (box17503_15_gram2552_right.bind (run row17503Orientation.signs 8 0x8094905292a850a89285a943954384a154a140a1a981a381a041)) = box17503_15_gram2554_run0 := by decide +kernel

private def box17503_15_gram2554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2554_run0.bind (run row17503Orientation.signs 5 0x8094905292a850a89285))).map Grid.toRows)
private def box17503_15_gram2554_run8 : Option (Grid 11) := box17503_15_gram2554_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2554_run8_eq : (box17503_15_gram2554_run0.bind (run row17503Orientation.signs 5 0x8094905292a850a89285)) = box17503_15_gram2554_run8 := by decide +kernel

private theorem box17503_15_gram2554_run : box17503_15_gram2552_right.bind (run row17503Orientation.signs 13 0x8094905292a850a89285a943954384a154a140a1a981a381a041) = box17503_15_gram2554_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8094905292a850a89285a943954384a154a140a1a981a381a041 box17503_15_gram2554_run0_eq (box17503_15_gram2554_run8_eq)

def box17503_15_gram2554 : Tree 11 := .close 13 0x8094905292a850a89285a943954384a154a140a1a981a381a041
private theorem box17503_15_gram2554_checked : box17503_15_gram2554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2552_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2554_run (by decide +kernel)

def box17503_15_gram2552 : Tree 11 := .split 21 0x42a0a28582a0a28582a0a28582a093814381a25184a0215053a851a850a8918484a140a1a381a0818031 1 10 (170398973878328) box17503_15_gram2553 box17503_15_gram2554
private theorem box17503_15_gram2552_checked : box17503_15_gram2552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2551_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2552_run box17503_15_gram2552_left_eq box17503_15_gram2552_right_eq box17503_15_gram2553_checked box17503_15_gram2554_checked

private def box17503_15_gram2555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2551_right.bind (run row17503Orientation.signs 8 0x905295a192a1a94190319180213091a891a490819031a98091a49052a980328092a8a285905282a092a8a285928582a0a28582a0a285a943954382a093a8a285a94382a093a854a1a98193814381a251215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2555_run0 : Option (Grid 11) := box17503_15_gram2555_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2555_run0_eq : (box17503_15_gram2551_right.bind (run row17503Orientation.signs 8 0x905295a192a1a94190319180213091a891a490819031a98091a49052a980328092a8a285905282a092a8a285928582a0a28582a0a285a943954382a093a8a285a94382a093a854a1a98193814381a251215053a851a850a8918484a1a381a0818031)) = box17503_15_gram2555_run0 := by decide +kernel

private def box17503_15_gram2555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2555_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a94190319180213091a891a490819031a98091a49052a980328092a8a285905282a092a8a285928582a0a28582a0a285a943954382a093a8a285a94382a093a854a1a98193814381a2512150))).map Grid.toRows)
private def box17503_15_gram2555_run8 : Option (Grid 11) := box17503_15_gram2555_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2555_run8_eq : (box17503_15_gram2555_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a94190319180213091a891a490819031a98091a49052a980328092a8a285905282a092a8a285928582a0a28582a0a285a943954382a093a8a285a94382a093a854a1a98193814381a2512150)) = box17503_15_gram2555_run8 := by decide +kernel

private def box17503_15_gram2555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2555_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a94190319180213091a891a490819031a98091a49052a980328092a8a285905282a092a8a285928582a0a28582a0a285a943954382a093a8a285a943))).map Grid.toRows)
private def box17503_15_gram2555_run16 : Option (Grid 11) := box17503_15_gram2555_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2555_run16_eq : (box17503_15_gram2555_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a94190319180213091a891a490819031a98091a49052a980328092a8a285905282a092a8a285928582a0a28582a0a285a943954382a093a8a285a943)) = box17503_15_gram2555_run16 := by decide +kernel

private def box17503_15_gram2555_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2555_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a94190319180213091a891a490819031a98091a49052a980328092a8a285905282a092a8a285928582a0a285))).map Grid.toRows)
private def box17503_15_gram2555_run24 : Option (Grid 11) := box17503_15_gram2555_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2555_run24_eq : (box17503_15_gram2555_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a94190319180213091a891a490819031a98091a49052a980328092a8a285905282a092a8a285928582a0a285)) = box17503_15_gram2555_run24 := by decide +kernel

private def box17503_15_gram2555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2555_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a94190319180213091a891a490819031a98091a49052a980328092a8))).map Grid.toRows)
private def box17503_15_gram2555_run32 : Option (Grid 11) := box17503_15_gram2555_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2555_run32_eq : (box17503_15_gram2555_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a94190319180213091a891a490819031a98091a49052a980328092a8)) = box17503_15_gram2555_run32 := by decide +kernel

private def box17503_15_gram2555_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2555_run32.bind (run row17503Orientation.signs 8 0x905295a192a1a94190319180213091a891a4))).map Grid.toRows)
private def box17503_15_gram2555_run40 : Option (Grid 11) := box17503_15_gram2555_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2555_run40_eq : (box17503_15_gram2555_run32.bind (run row17503Orientation.signs 8 0x905295a192a1a94190319180213091a891a4)) = box17503_15_gram2555_run40 := by decide +kernel

private def box17503_15_gram2555_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2555_run40.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_15_gram2555_run48 : Option (Grid 11) := box17503_15_gram2555_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2555_run48_eq : (box17503_15_gram2555_run40.bind (run row17503Orientation.signs 1 0x9052)) = box17503_15_gram2555_run48 := by decide +kernel

private theorem box17503_15_gram2555_run : box17503_15_gram2551_right.bind (run row17503Orientation.signs 49 0x905295a192a1a94190319180213091a891a490819031a98091a49052a980328092a8a285905282a092a8a285928582a0a28582a0a285a943954382a093a8a285a94382a093a854a1a98193814381a251215053a851a850a8918484a1a381a0818031) = box17503_15_gram2555_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x905295a192a1a94190319180213091a891a490819031a98091a49052a980328092a8a285905282a092a8a285928582a0a28582a0a285a943954382a093a8a285a94382a093a854a1a98193814381a251215053a851a850a8918484a1a381a0818031 box17503_15_gram2555_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x905295a192a1a94190319180213091a891a490819031a98091a49052a980328092a8a285905282a092a8a285928582a0a28582a0a285a943954382a093a8a285a94382a093a854a1a98193814381a2512150 box17503_15_gram2555_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x905295a192a1a94190319180213091a891a490819031a98091a49052a980328092a8a285905282a092a8a285928582a0a28582a0a285a943954382a093a8a285a943 box17503_15_gram2555_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x905295a192a1a94190319180213091a891a490819031a98091a49052a980328092a8a285905282a092a8a285928582a0a285 box17503_15_gram2555_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x905295a192a1a94190319180213091a891a490819031a98091a49052a980328092a8 box17503_15_gram2555_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x905295a192a1a94190319180213091a891a4 box17503_15_gram2555_run40_eq (box17503_15_gram2555_run48_eq))))))

def box17503_15_gram2555 : Tree 11 := .close 49 0x905295a192a1a94190319180213091a891a490819031a98091a49052a980328092a8a285905282a092a8a285928582a0a28582a0a285a943954382a093a8a285a94382a093a854a1a98193814381a251215053a851a850a8918484a1a381a0818031
private theorem box17503_15_gram2555_checked : box17503_15_gram2555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2551_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2555_run (by decide +kernel)

def box17503_15_gram2551 : Tree 11 := .split 2 0x904195a8 1 8 (141423225660397) box17503_15_gram2552 box17503_15_gram2555
private theorem box17503_15_gram2551_checked : box17503_15_gram2551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2547_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2551_run box17503_15_gram2551_left_eq box17503_15_gram2551_right_eq box17503_15_gram2552_checked box17503_15_gram2555_checked

def box17503_15_gram2547 : Tree 11 := .split 3 0x51a440a1a041 8 10 (-41473249224938) box17503_15_gram2548 box17503_15_gram2551
private theorem box17503_15_gram2547_checked : box17503_15_gram2547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2537_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2547_run box17503_15_gram2547_left_eq box17503_15_gram2547_right_eq box17503_15_gram2548_checked box17503_15_gram2551_checked

def box17503_15_gram2537 : Tree 11 := .split 1 0x8031 1 10 (164259653656738) box17503_15_gram2538 box17503_15_gram2547
private theorem box17503_15_gram2537_checked : box17503_15_gram2537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2531_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2537_run box17503_15_gram2537_left_eq box17503_15_gram2537_right_eq box17503_15_gram2538_checked box17503_15_gram2547_checked

def box17503_15_gram2531 : Tree 11 := .split 0 0x0 1 8 (129488755795221) box17503_15_gram2532 box17503_15_gram2537
theorem box17503_15_gram2531_checked : box17503_15_gram2531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2530_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2531_run box17503_15_gram2531_left_eq box17503_15_gram2531_right_eq box17503_15_gram2532_checked box17503_15_gram2537_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
