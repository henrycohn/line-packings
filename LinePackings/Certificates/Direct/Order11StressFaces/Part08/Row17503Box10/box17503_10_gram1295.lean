module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_10_gram1295_run : box17503_10_gram1294_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1294_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1294_left

private def box17503_10_gram1295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1294_left 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1295_left : Option (Grid 11) := box17503_10_gram1295_leftRows.map Grid.ofRows
private theorem box17503_10_gram1295_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1294_left 0 0 8 10 (-86218335450391) false = box17503_10_gram1295_left := by decide +kernel

private def box17503_10_gram1295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1294_left 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1295_right : Option (Grid 11) := box17503_10_gram1295_rightRows.map Grid.ofRows
private theorem box17503_10_gram1295_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1294_left 0 0 8 10 (-86218335450391) true = box17503_10_gram1295_right := by decide +kernel

private def box17503_10_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1295_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_10_gram1296_run0 : Option (Grid 11) := box17503_10_gram1296_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1296_run0_eq : (box17503_10_gram1295_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_10_gram1296_run0 := by decide +kernel

private theorem box17503_10_gram1296_run : box17503_10_gram1295_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_10_gram1296_run0 :=
  box17503_10_gram1296_run0_eq

private def box17503_10_gram1296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1296_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1296_left : Option (Grid 11) := box17503_10_gram1296_leftRows.map Grid.ofRows
private theorem box17503_10_gram1296_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1296_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1296_left := by decide +kernel

private def box17503_10_gram1296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1296_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1296_right : Option (Grid 11) := box17503_10_gram1296_rightRows.map Grid.ofRows
private theorem box17503_10_gram1296_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1296_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1296_right := by decide +kernel

private def box17503_10_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1296_left.bind (run row17503Orientation.signs 8 0x409890a2905292a1a941918091a2905292a1908121a0a28582a0a25121a0a9439543904354a143814081a251215053a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1297_run0 : Option (Grid 11) := box17503_10_gram1297_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1297_run0_eq : (box17503_10_gram1296_left.bind (run row17503Orientation.signs 8 0x409890a2905292a1a941918091a2905292a1908121a0a28582a0a25121a0a9439543904354a143814081a251215053a851a850a884a1a3819381a0818031)) = box17503_10_gram1297_run0 := by decide +kernel

private def box17503_10_gram1297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1297_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a941918091a2905292a1908121a0a28582a0a25121a0a9439543904354a143814081a2512150))).map Grid.toRows)
private def box17503_10_gram1297_run8 : Option (Grid 11) := box17503_10_gram1297_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1297_run8_eq : (box17503_10_gram1297_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a941918091a2905292a1908121a0a28582a0a25121a0a9439543904354a143814081a2512150)) = box17503_10_gram1297_run8 := by decide +kernel

private def box17503_10_gram1297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1297_run8.bind (run row17503Orientation.signs 8 0x409890a2905292a1a941918091a2905292a1908121a0a28582a0a25121a0))).map Grid.toRows)
private def box17503_10_gram1297_run16 : Option (Grid 11) := box17503_10_gram1297_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1297_run16_eq : (box17503_10_gram1297_run8.bind (run row17503Orientation.signs 8 0x409890a2905292a1a941918091a2905292a1908121a0a28582a0a25121a0)) = box17503_10_gram1297_run16 := by decide +kernel

private def box17503_10_gram1297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1297_run16.bind (run row17503Orientation.signs 7 0x409890a2905292a1a941918091a2))).map Grid.toRows)
private def box17503_10_gram1297_run24 : Option (Grid 11) := box17503_10_gram1297_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1297_run24_eq : (box17503_10_gram1297_run16.bind (run row17503Orientation.signs 7 0x409890a2905292a1a941918091a2)) = box17503_10_gram1297_run24 := by decide +kernel

private theorem box17503_10_gram1297_run : box17503_10_gram1296_left.bind (run row17503Orientation.signs 31 0x409890a2905292a1a941918091a2905292a1908121a0a28582a0a25121a0a9439543904354a143814081a251215053a851a850a884a1a3819381a0818031) = box17503_10_gram1297_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x409890a2905292a1a941918091a2905292a1908121a0a28582a0a25121a0a9439543904354a143814081a251215053a851a850a884a1a3819381a0818031 box17503_10_gram1297_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x409890a2905292a1a941918091a2905292a1908121a0a28582a0a25121a0a9439543904354a143814081a2512150 box17503_10_gram1297_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x409890a2905292a1a941918091a2905292a1908121a0a28582a0a25121a0 box17503_10_gram1297_run16_eq (box17503_10_gram1297_run24_eq)))

def box17503_10_gram1297 : Tree 11 := .close 31 0x409890a2905292a1a941918091a2905292a1908121a0a28582a0a25121a0a9439543904354a143814081a251215053a851a850a884a1a3819381a0818031
private theorem box17503_10_gram1297_checked : box17503_10_gram1297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1296_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1297_run (by decide +kernel)

private def box17503_10_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1296_right.bind (run row17503Orientation.signs 8 0x954354a1938143819081903153a891a851a8a3818031))).map Grid.toRows)
private def box17503_10_gram1298_run0 : Option (Grid 11) := box17503_10_gram1298_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1298_run0_eq : (box17503_10_gram1296_right.bind (run row17503Orientation.signs 8 0x954354a1938143819081903153a891a851a8a3818031)) = box17503_10_gram1298_run0 := by decide +kernel

private def box17503_10_gram1298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1298_run0.bind (run row17503Orientation.signs 3 0x954354a19381))).map Grid.toRows)
private def box17503_10_gram1298_run8 : Option (Grid 11) := box17503_10_gram1298_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1298_run8_eq : (box17503_10_gram1298_run0.bind (run row17503Orientation.signs 3 0x954354a19381)) = box17503_10_gram1298_run8 := by decide +kernel

private theorem box17503_10_gram1298_run : box17503_10_gram1296_right.bind (run row17503Orientation.signs 11 0x954354a1938143819081903153a891a851a8a3818031) = box17503_10_gram1298_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x954354a1938143819081903153a891a851a8a3818031 box17503_10_gram1298_run0_eq (box17503_10_gram1298_run8_eq)

private def box17503_10_gram1298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1298_run8 0 0 1 10 (130056968752688) false).map Grid.toRows)
private def box17503_10_gram1298_left : Option (Grid 11) := box17503_10_gram1298_leftRows.map Grid.ofRows
private theorem box17503_10_gram1298_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1298_run8 0 0 1 10 (130056968752688) false = box17503_10_gram1298_left := by decide +kernel

private def box17503_10_gram1298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1298_run8 0 0 1 10 (130056968752688) true).map Grid.toRows)
private def box17503_10_gram1298_right : Option (Grid 11) := box17503_10_gram1298_rightRows.map Grid.ofRows
private theorem box17503_10_gram1298_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1298_run8 0 0 1 10 (130056968752688) true = box17503_10_gram1298_right := by decide +kernel

private def box17503_10_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1298_left.bind (run row17503Orientation.signs 8 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081a251a94121a0918095a8905292a1a251a94121a0918095a8a943905292a19081a25121a0918095a893a8a943905292a1a25182a021a095a893a8a94360524381a25121a051a850a884a1a381a081a251))).map Grid.toRows)
private def box17503_10_gram1299_run0 : Option (Grid 11) := box17503_10_gram1299_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1299_run0_eq : (box17503_10_gram1298_left.bind (run row17503Orientation.signs 8 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081a251a94121a0918095a8905292a1a251a94121a0918095a8a943905292a19081a25121a0918095a893a8a943905292a1a25182a021a095a893a8a94360524381a25121a051a850a884a1a381a081a251)) = box17503_10_gram1299_run0 := by decide +kernel

private def box17503_10_gram1299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1299_run0.bind (run row17503Orientation.signs 8 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081a251a94121a0918095a8905292a1a251a94121a0918095a8a943905292a19081a25121a0918095a893a8a943905292a1a25182a021a095a893a8a94360524381))).map Grid.toRows)
private def box17503_10_gram1299_run8 : Option (Grid 11) := box17503_10_gram1299_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1299_run8_eq : (box17503_10_gram1299_run0.bind (run row17503Orientation.signs 8 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081a251a94121a0918095a8905292a1a251a94121a0918095a8a943905292a19081a25121a0918095a893a8a943905292a1a25182a021a095a893a8a94360524381)) = box17503_10_gram1299_run8 := by decide +kernel

private def box17503_10_gram1299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1299_run8.bind (run row17503Orientation.signs 8 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081a251a94121a0918095a8905292a1a251a94121a0918095a8a943905292a19081a25121a0918095a893a8a943905292a1))).map Grid.toRows)
private def box17503_10_gram1299_run16 : Option (Grid 11) := box17503_10_gram1299_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1299_run16_eq : (box17503_10_gram1299_run8.bind (run row17503Orientation.signs 8 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081a251a94121a0918095a8905292a1a251a94121a0918095a8a943905292a19081a25121a0918095a893a8a943905292a1)) = box17503_10_gram1299_run16 := by decide +kernel

private def box17503_10_gram1299_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1299_run16.bind (run row17503Orientation.signs 8 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081a251a94121a0918095a8905292a1a251a94121a0918095a8a943905292a19081))).map Grid.toRows)
private def box17503_10_gram1299_run24 : Option (Grid 11) := box17503_10_gram1299_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1299_run24_eq : (box17503_10_gram1299_run16.bind (run row17503Orientation.signs 8 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081a251a94121a0918095a8905292a1a251a94121a0918095a8a943905292a19081)) = box17503_10_gram1299_run24 := by decide +kernel

private def box17503_10_gram1299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1299_run24.bind (run row17503Orientation.signs 8 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081a251a94121a0918095a8905292a1a251))).map Grid.toRows)
private def box17503_10_gram1299_run32 : Option (Grid 11) := box17503_10_gram1299_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1299_run32_eq : (box17503_10_gram1299_run24.bind (run row17503Orientation.signs 8 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081a251a94121a0918095a8905292a1a251)) = box17503_10_gram1299_run32 := by decide +kernel

private def box17503_10_gram1299_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1299_run32.bind (run row17503Orientation.signs 8 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081))).map Grid.toRows)
private def box17503_10_gram1299_run40 : Option (Grid 11) := box17503_10_gram1299_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1299_run40_eq : (box17503_10_gram1299_run32.bind (run row17503Orientation.signs 8 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081)) = box17503_10_gram1299_run40 := by decide +kernel

private def box17503_10_gram1299_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1299_run40.bind (run row17503Orientation.signs 8 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a89052))).map Grid.toRows)
private def box17503_10_gram1299_run48 : Option (Grid 11) := box17503_10_gram1299_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1299_run48_eq : (box17503_10_gram1299_run40.bind (run row17503Orientation.signs 8 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a89052)) = box17503_10_gram1299_run48 := by decide +kernel

private def box17503_10_gram1299_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1299_run48.bind (run row17503Orientation.signs 8 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295))).map Grid.toRows)
private def box17503_10_gram1299_run56 : Option (Grid 11) := box17503_10_gram1299_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1299_run56_eq : (box17503_10_gram1299_run48.bind (run row17503Orientation.signs 8 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295)) = box17503_10_gram1299_run56 := by decide +kernel

private def box17503_10_gram1299_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1299_run56.bind (run row17503Orientation.signs 8 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a251))).map Grid.toRows)
private def box17503_10_gram1299_run64 : Option (Grid 11) := box17503_10_gram1299_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1299_run64_eq : (box17503_10_gram1299_run56.bind (run row17503Orientation.signs 8 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a251)) = box17503_10_gram1299_run64 := by decide +kernel

private def box17503_10_gram1299_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1299_run64.bind (run row17503Orientation.signs 8 0x2176619464536372615254a17261725165219180213061203210))).map Grid.toRows)
private def box17503_10_gram1299_run72 : Option (Grid 11) := box17503_10_gram1299_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1299_run72_eq : (box17503_10_gram1299_run64.bind (run row17503Orientation.signs 8 0x2176619464536372615254a17261725165219180213061203210)) = box17503_10_gram1299_run72 := by decide +kernel

private def box17503_10_gram1299_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1299_run72.bind (run row17503Orientation.signs 5 0x21766194645363726152))).map Grid.toRows)
private def box17503_10_gram1299_run80 : Option (Grid 11) := box17503_10_gram1299_run80Rows.map Grid.ofRows
private theorem box17503_10_gram1299_run80_eq : (box17503_10_gram1299_run72.bind (run row17503Orientation.signs 5 0x21766194645363726152)) = box17503_10_gram1299_run80 := by decide +kernel

private theorem box17503_10_gram1299_run : box17503_10_gram1298_left.bind (run row17503Orientation.signs 85 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081a251a94121a0918095a8905292a1a251a94121a0918095a8a943905292a19081a25121a0918095a893a8a943905292a1a25182a021a095a893a8a94360524381a25121a051a850a884a1a381a081a251) = box17503_10_gram1299_run80 :=
  run_from_eq row17503Orientation.signs 8 77 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081a251a94121a0918095a8905292a1a251a94121a0918095a8a943905292a19081a25121a0918095a893a8a943905292a1a25182a021a095a893a8a94360524381a25121a051a850a884a1a381a081a251 box17503_10_gram1299_run0_eq (run_from_eq row17503Orientation.signs 8 69 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081a251a94121a0918095a8905292a1a251a94121a0918095a8a943905292a19081a25121a0918095a893a8a943905292a1a25182a021a095a893a8a94360524381 box17503_10_gram1299_run8_eq (run_from_eq row17503Orientation.signs 8 61 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081a251a94121a0918095a8905292a1a251a94121a0918095a8a943905292a19081a25121a0918095a893a8a943905292a1 box17503_10_gram1299_run16_eq (run_from_eq row17503Orientation.signs 8 53 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081a251a94121a0918095a8905292a1a251a94121a0918095a8a943905292a19081 box17503_10_gram1299_run24_eq (run_from_eq row17503Orientation.signs 8 45 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081a251a94121a0918095a8905292a1a251 box17503_10_gram1299_run32_eq (run_from_eq row17503Orientation.signs 8 37 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081 box17503_10_gram1299_run40_eq (run_from_eq row17503Orientation.signs 8 29 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a89052 box17503_10_gram1299_run48_eq (run_from_eq row17503Orientation.signs 8 21 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295 box17503_10_gram1299_run56_eq (run_from_eq row17503Orientation.signs 8 13 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a251 box17503_10_gram1299_run64_eq (run_from_eq row17503Orientation.signs 8 5 0x2176619464536372615254a17261725165219180213061203210 box17503_10_gram1299_run72_eq (box17503_10_gram1299_run80_eq))))))))))

def box17503_10_gram1299 : Tree 11 := .close 85 0x2176619464536372615254a1726172516521918021306120321032a8829561946592905275a192a1a2512130321064a995a832a8519872968295a941918095a89052a941918095a8905292a1a94121a0918095a8905292a19081a251a94121a0918095a8905292a1a251a94121a0918095a8a943905292a19081a25121a0918095a893a8a943905292a1a25182a021a095a893a8a94360524381a25121a051a850a884a1a381a081a251
private theorem box17503_10_gram1299_checked : box17503_10_gram1299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1298_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1299_run (by decide +kernel)

private def box17503_10_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1298_right.bind (run row17503Orientation.signs 8 0x4381a25191a851a891a484a1a081a031))).map Grid.toRows)
private def box17503_10_gram1300_run0 : Option (Grid 11) := box17503_10_gram1300_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1300_run0_eq : (box17503_10_gram1298_right.bind (run row17503Orientation.signs 8 0x4381a25191a851a891a484a1a081a031)) = box17503_10_gram1300_run0 := by decide +kernel

private theorem box17503_10_gram1300_run : box17503_10_gram1298_right.bind (run row17503Orientation.signs 8 0x4381a25191a851a891a484a1a081a031) = box17503_10_gram1300_run0 :=
  box17503_10_gram1300_run0_eq

private def box17503_10_gram1300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1300_run0 0 0 8 10 (-92480997350719) false).map Grid.toRows)
private def box17503_10_gram1300_left : Option (Grid 11) := box17503_10_gram1300_leftRows.map Grid.ofRows
private theorem box17503_10_gram1300_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1300_run0 0 0 8 10 (-92480997350719) false = box17503_10_gram1300_left := by decide +kernel

private def box17503_10_gram1300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1300_run0 0 0 8 10 (-92480997350719) true).map Grid.toRows)
private def box17503_10_gram1300_right : Option (Grid 11) := box17503_10_gram1300_rightRows.map Grid.ofRows
private theorem box17503_10_gram1300_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1300_run0 0 0 8 10 (-92480997350719) true = box17503_10_gram1300_right := by decide +kernel

private def box17503_10_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1300_left.bind (run row17503Orientation.signs 8 0x609464536592609263729052605292a190816571a2717261a2517251502121306120321032a8729682a582956194605297a175a154a192a1a25121a064a995a851a850a87183a94387a140a1a3819381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram1301_run0 : Option (Grid 11) := box17503_10_gram1301_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1301_run0_eq : (box17503_10_gram1300_left.bind (run row17503Orientation.signs 8 0x609464536592609263729052605292a190816571a2717261a2517251502121306120321032a8729682a582956194605297a175a154a192a1a25121a064a995a851a850a87183a94387a140a1a3819381a081a25121a0)) = box17503_10_gram1301_run0 := by decide +kernel

private def box17503_10_gram1301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1301_run0.bind (run row17503Orientation.signs 8 0x609464536592609263729052605292a190816571a2717261a2517251502121306120321032a8729682a582956194605297a175a154a192a1a25121a064a995a851a850a87183))).map Grid.toRows)
private def box17503_10_gram1301_run8 : Option (Grid 11) := box17503_10_gram1301_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1301_run8_eq : (box17503_10_gram1301_run0.bind (run row17503Orientation.signs 8 0x609464536592609263729052605292a190816571a2717261a2517251502121306120321032a8729682a582956194605297a175a154a192a1a25121a064a995a851a850a87183)) = box17503_10_gram1301_run8 := by decide +kernel

private def box17503_10_gram1301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1301_run8.bind (run row17503Orientation.signs 8 0x609464536592609263729052605292a190816571a2717261a2517251502121306120321032a8729682a582956194605297a175a154a1))).map Grid.toRows)
private def box17503_10_gram1301_run16 : Option (Grid 11) := box17503_10_gram1301_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1301_run16_eq : (box17503_10_gram1301_run8.bind (run row17503Orientation.signs 8 0x609464536592609263729052605292a190816571a2717261a2517251502121306120321032a8729682a582956194605297a175a154a1)) = box17503_10_gram1301_run16 := by decide +kernel

private def box17503_10_gram1301_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1301_run16.bind (run row17503Orientation.signs 8 0x609464536592609263729052605292a190816571a2717261a2517251502121306120321032a8))).map Grid.toRows)
private def box17503_10_gram1301_run24 : Option (Grid 11) := box17503_10_gram1301_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1301_run24_eq : (box17503_10_gram1301_run16.bind (run row17503Orientation.signs 8 0x609464536592609263729052605292a190816571a2717261a2517251502121306120321032a8)) = box17503_10_gram1301_run24 := by decide +kernel

private def box17503_10_gram1301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1301_run24.bind (run row17503Orientation.signs 8 0x609464536592609263729052605292a190816571a271))).map Grid.toRows)
private def box17503_10_gram1301_run32 : Option (Grid 11) := box17503_10_gram1301_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1301_run32_eq : (box17503_10_gram1301_run24.bind (run row17503Orientation.signs 8 0x609464536592609263729052605292a190816571a271)) = box17503_10_gram1301_run32 := by decide +kernel

private def box17503_10_gram1301_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1301_run32.bind (run row17503Orientation.signs 3 0x609464536592))).map Grid.toRows)
private def box17503_10_gram1301_run40 : Option (Grid 11) := box17503_10_gram1301_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1301_run40_eq : (box17503_10_gram1301_run32.bind (run row17503Orientation.signs 3 0x609464536592)) = box17503_10_gram1301_run40 := by decide +kernel

private theorem box17503_10_gram1301_run : box17503_10_gram1300_left.bind (run row17503Orientation.signs 43 0x609464536592609263729052605292a190816571a2717261a2517251502121306120321032a8729682a582956194605297a175a154a192a1a25121a064a995a851a850a87183a94387a140a1a3819381a081a25121a0) = box17503_10_gram1301_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x609464536592609263729052605292a190816571a2717261a2517251502121306120321032a8729682a582956194605297a175a154a192a1a25121a064a995a851a850a87183a94387a140a1a3819381a081a25121a0 box17503_10_gram1301_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x609464536592609263729052605292a190816571a2717261a2517251502121306120321032a8729682a582956194605297a175a154a192a1a25121a064a995a851a850a87183 box17503_10_gram1301_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x609464536592609263729052605292a190816571a2717261a2517251502121306120321032a8729682a582956194605297a175a154a1 box17503_10_gram1301_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x609464536592609263729052605292a190816571a2717261a2517251502121306120321032a8 box17503_10_gram1301_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x609464536592609263729052605292a190816571a271 box17503_10_gram1301_run32_eq (box17503_10_gram1301_run40_eq)))))

def box17503_10_gram1301 : Tree 11 := .close 43 0x609464536592609263729052605292a190816571a2717261a2517251502121306120321032a8729682a582956194605297a175a154a192a1a25121a064a995a851a850a87183a94387a140a1a3819381a081a25121a0
private theorem box17503_10_gram1301_checked : box17503_10_gram1301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1300_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1301_run (by decide +kernel)

private def box17503_10_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1300_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321093a832a8829592a14381a25182a021a095a851a850a8a94384a140a1a3819381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram1302_run0 : Option (Grid 11) := box17503_10_gram1302_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1302_run0_eq : (box17503_10_gram1300_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321093a832a8829592a14381a25182a021a095a851a850a8a94384a140a1a3819381a081a25121a0)) = box17503_10_gram1302_run0 := by decide +kernel

private def box17503_10_gram1302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1302_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321093a832a8829592a14381a25182a021a095a851a850a8))).map Grid.toRows)
private def box17503_10_gram1302_run8 : Option (Grid 11) := box17503_10_gram1302_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1302_run8_eq : (box17503_10_gram1302_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321093a832a8829592a14381a25182a021a095a851a850a8)) = box17503_10_gram1302_run8 := by decide +kernel

private def box17503_10_gram1302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1302_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321093a832a88295))).map Grid.toRows)
private def box17503_10_gram1302_run16 : Option (Grid 11) := box17503_10_gram1302_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1302_run16_eq : (box17503_10_gram1302_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321093a832a88295)) = box17503_10_gram1302_run16 := by decide +kernel

private def box17503_10_gram1302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1302_run16.bind (run row17503Orientation.signs 3 0x809440939052))).map Grid.toRows)
private def box17503_10_gram1302_run24 : Option (Grid 11) := box17503_10_gram1302_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1302_run24_eq : (box17503_10_gram1302_run16.bind (run row17503Orientation.signs 3 0x809440939052)) = box17503_10_gram1302_run24 := by decide +kernel

private theorem box17503_10_gram1302_run : box17503_10_gram1300_right.bind (run row17503Orientation.signs 27 0x80944093905292a1a25150212130321093a832a8829592a14381a25182a021a095a851a850a8a94384a140a1a3819381a081a25121a0) = box17503_10_gram1302_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x80944093905292a1a25150212130321093a832a8829592a14381a25182a021a095a851a850a8a94384a140a1a3819381a081a25121a0 box17503_10_gram1302_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x80944093905292a1a25150212130321093a832a8829592a14381a25182a021a095a851a850a8 box17503_10_gram1302_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x80944093905292a1a25150212130321093a832a88295 box17503_10_gram1302_run16_eq (box17503_10_gram1302_run24_eq)))

def box17503_10_gram1302 : Tree 11 := .close 27 0x80944093905292a1a25150212130321093a832a8829592a14381a25182a021a095a851a850a8a94384a140a1a3819381a081a25121a0
private theorem box17503_10_gram1302_checked : box17503_10_gram1302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1300_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1302_run (by decide +kernel)

def box17503_10_gram1300 : Tree 11 := .split 8 0x4381a25191a851a891a484a1a081a031 8 10 (-92480997350719) box17503_10_gram1301 box17503_10_gram1302
private theorem box17503_10_gram1300_checked : box17503_10_gram1300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1298_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1300_run box17503_10_gram1300_left_eq box17503_10_gram1300_right_eq box17503_10_gram1301_checked box17503_10_gram1302_checked

def box17503_10_gram1298 : Tree 11 := .split 11 0x954354a1938143819081903153a891a851a8a3818031 1 10 (130056968752688) box17503_10_gram1299 box17503_10_gram1300
private theorem box17503_10_gram1298_checked : box17503_10_gram1298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1296_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1298_run box17503_10_gram1298_left_eq box17503_10_gram1298_right_eq box17503_10_gram1299_checked box17503_10_gram1300_checked

def box17503_10_gram1296 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (162490318342379) box17503_10_gram1297 box17503_10_gram1298
private theorem box17503_10_gram1296_checked : box17503_10_gram1296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1295_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1296_run box17503_10_gram1296_left_eq box17503_10_gram1296_right_eq box17503_10_gram1297_checked box17503_10_gram1298_checked

private def box17503_10_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1295_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8))).map Grid.toRows)
private def box17503_10_gram1303_run0 : Option (Grid 11) := box17503_10_gram1303_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1303_run0_eq : (box17503_10_gram1295_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8)) = box17503_10_gram1303_run0 := by decide +kernel

private theorem box17503_10_gram1303_run : box17503_10_gram1295_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8) = box17503_10_gram1303_run0 :=
  box17503_10_gram1303_run0_eq

private def box17503_10_gram1303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1303_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1303_left : Option (Grid 11) := box17503_10_gram1303_leftRows.map Grid.ofRows
private theorem box17503_10_gram1303_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1303_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1303_left := by decide +kernel

private def box17503_10_gram1303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1303_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1303_right : Option (Grid 11) := box17503_10_gram1303_rightRows.map Grid.ofRows
private theorem box17503_10_gram1303_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1303_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1303_right := by decide +kernel

private def box17503_10_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1303_left.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954382a0a28554a1a98193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1304_run0 : Option (Grid 11) := box17503_10_gram1304_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1304_run0_eq : (box17503_10_gram1303_left.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954382a0a28554a1a98193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_10_gram1304_run0 := by decide +kernel

private def box17503_10_gram1304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1304_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954382a0a28554a1a98193814381408182a0))).map Grid.toRows)
private def box17503_10_gram1304_run8 : Option (Grid 11) := box17503_10_gram1304_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1304_run8_eq : (box17503_10_gram1304_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954382a0a28554a1a98193814381408182a0)) = box17503_10_gram1304_run8 := by decide +kernel

private def box17503_10_gram1304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1304_run8.bind (run row17503Orientation.signs 7 0x809490a29052a2859285a9439543))).map Grid.toRows)
private def box17503_10_gram1304_run16 : Option (Grid 11) := box17503_10_gram1304_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1304_run16_eq : (box17503_10_gram1304_run8.bind (run row17503Orientation.signs 7 0x809490a29052a2859285a9439543)) = box17503_10_gram1304_run16 := by decide +kernel

private theorem box17503_10_gram1304_run : box17503_10_gram1303_left.bind (run row17503Orientation.signs 23 0x809490a29052a2859285a943954382a0a28554a1a98193814381408182a053a851a850a8918484a1a381a0818031) = box17503_10_gram1304_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a29052a2859285a943954382a0a28554a1a98193814381408182a053a851a850a8918484a1a381a0818031 box17503_10_gram1304_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a29052a2859285a943954382a0a28554a1a98193814381408182a0 box17503_10_gram1304_run8_eq (box17503_10_gram1304_run16_eq))

def box17503_10_gram1304 : Tree 11 := .close 23 0x809490a29052a2859285a943954382a0a28554a1a98193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_10_gram1304_checked : box17503_10_gram1304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1303_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1304_run (by decide +kernel)

private def box17503_10_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1303_right.bind (run row17503Orientation.signs 8 0x93a8a285a94393a8a943954354a1438182a053a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_10_gram1305_run0 : Option (Grid 11) := box17503_10_gram1305_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1305_run0_eq : (box17503_10_gram1303_right.bind (run row17503Orientation.signs 8 0x93a8a285a94393a8a943954354a1438182a053a884a1a981a381a0818031)) = box17503_10_gram1305_run0 := by decide +kernel

private def box17503_10_gram1305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1305_run0.bind (run row17503Orientation.signs 7 0x93a8a285a94393a8a943954354a1))).map Grid.toRows)
private def box17503_10_gram1305_run8 : Option (Grid 11) := box17503_10_gram1305_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1305_run8_eq : (box17503_10_gram1305_run0.bind (run row17503Orientation.signs 7 0x93a8a285a94393a8a943954354a1)) = box17503_10_gram1305_run8 := by decide +kernel

private theorem box17503_10_gram1305_run : box17503_10_gram1303_right.bind (run row17503Orientation.signs 15 0x93a8a285a94393a8a943954354a1438182a053a884a1a981a381a0818031) = box17503_10_gram1305_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a8a285a94393a8a943954354a1438182a053a884a1a981a381a0818031 box17503_10_gram1305_run0_eq (box17503_10_gram1305_run8_eq)

private def box17503_10_gram1305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1305_run8 0 0 8 10 (-79955673550063) false).map Grid.toRows)
private def box17503_10_gram1305_left : Option (Grid 11) := box17503_10_gram1305_leftRows.map Grid.ofRows
private theorem box17503_10_gram1305_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1305_run8 0 0 8 10 (-79955673550063) false = box17503_10_gram1305_left := by decide +kernel

private def box17503_10_gram1305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1305_run8 0 0 8 10 (-79955673550063) true).map Grid.toRows)
private def box17503_10_gram1305_right : Option (Grid 11) := box17503_10_gram1305_rightRows.map Grid.ofRows
private theorem box17503_10_gram1305_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1305_run8 0 0 8 10 (-79955673550063) true = box17503_10_gram1305_right := by decide +kernel

private def box17503_10_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1305_left.bind (run row17503Orientation.signs 8 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a2514251a941849091802130321032a993a842988295905292a1a94191802130321095a832a88295a9439043905221a095a893a8a2859285a943438182a095a893a891a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1306_run0 : Option (Grid 11) := box17503_10_gram1306_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1306_run0_eq : (box17503_10_gram1305_left.bind (run row17503Orientation.signs 8 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a2514251a941849091802130321032a993a842988295905292a1a94191802130321095a832a88295a9439043905221a095a893a8a2859285a943438182a095a893a891a851a850a8a94384a140a1a381a081)) = box17503_10_gram1306_run0 := by decide +kernel

private def box17503_10_gram1306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1306_run0.bind (run row17503Orientation.signs 8 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a2514251a941849091802130321032a993a842988295905292a1a94191802130321095a832a88295a9439043905221a095a893a8a2859285a943438182a095a893a8))).map Grid.toRows)
private def box17503_10_gram1306_run8 : Option (Grid 11) := box17503_10_gram1306_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1306_run8_eq : (box17503_10_gram1306_run0.bind (run row17503Orientation.signs 8 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a2514251a941849091802130321032a993a842988295905292a1a94191802130321095a832a88295a9439043905221a095a893a8a2859285a943438182a095a893a8)) = box17503_10_gram1306_run8 := by decide +kernel

private def box17503_10_gram1306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1306_run8.bind (run row17503Orientation.signs 8 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a2514251a941849091802130321032a993a842988295905292a1a94191802130321095a832a88295a9439043905221a095a8))).map Grid.toRows)
private def box17503_10_gram1306_run16 : Option (Grid 11) := box17503_10_gram1306_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1306_run16_eq : (box17503_10_gram1306_run8.bind (run row17503Orientation.signs 8 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a2514251a941849091802130321032a993a842988295905292a1a94191802130321095a832a88295a9439043905221a095a8)) = box17503_10_gram1306_run16 := by decide +kernel

private def box17503_10_gram1306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1306_run16.bind (run row17503Orientation.signs 8 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a2514251a941849091802130321032a993a842988295905292a1a941918021303210))).map Grid.toRows)
private def box17503_10_gram1306_run24 : Option (Grid 11) := box17503_10_gram1306_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1306_run24_eq : (box17503_10_gram1306_run16.bind (run row17503Orientation.signs 8 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a2514251a941849091802130321032a993a842988295905292a1a941918021303210)) = box17503_10_gram1306_run24 := by decide +kernel

private def box17503_10_gram1306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1306_run24.bind (run row17503Orientation.signs 8 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a2514251a941849091802130321032a993a8))).map Grid.toRows)
private def box17503_10_gram1306_run32 : Option (Grid 11) := box17503_10_gram1306_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1306_run32_eq : (box17503_10_gram1306_run24.bind (run row17503Orientation.signs 8 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a2514251a941849091802130321032a993a8)) = box17503_10_gram1306_run32 := by decide +kernel

private def box17503_10_gram1306_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1306_run32.bind (run row17503Orientation.signs 8 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a251))).map Grid.toRows)
private def box17503_10_gram1306_run40 : Option (Grid 11) := box17503_10_gram1306_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1306_run40_eq : (box17503_10_gram1306_run32.bind (run row17503Orientation.signs 8 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a251)) = box17503_10_gram1306_run40 := by decide +kernel

private def box17503_10_gram1306_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1306_run40.bind (run row17503Orientation.signs 8 0xa932a2913281a341a921a980a280914021304310321082a993a8))).map Grid.toRows)
private def box17503_10_gram1306_run48 : Option (Grid 11) := box17503_10_gram1306_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1306_run48_eq : (box17503_10_gram1306_run40.bind (run row17503Orientation.signs 8 0xa932a2913281a341a921a980a280914021304310321082a993a8)) = box17503_10_gram1306_run48 := by decide +kernel

private def box17503_10_gram1306_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1306_run48.bind (run row17503Orientation.signs 5 0xa932a2913281a341a921))).map Grid.toRows)
private def box17503_10_gram1306_run56 : Option (Grid 11) := box17503_10_gram1306_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1306_run56_eq : (box17503_10_gram1306_run48.bind (run row17503Orientation.signs 5 0xa932a2913281a341a921)) = box17503_10_gram1306_run56 := by decide +kernel

private theorem box17503_10_gram1306_run : box17503_10_gram1305_left.bind (run row17503Orientation.signs 61 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a2514251a941849091802130321032a993a842988295905292a1a94191802130321095a832a88295a9439043905221a095a893a8a2859285a943438182a095a893a891a851a850a8a94384a140a1a381a081) = box17503_10_gram1306_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a2514251a941849091802130321032a993a842988295905292a1a94191802130321095a832a88295a9439043905221a095a893a8a2859285a943438182a095a893a891a851a850a8a94384a140a1a381a081 box17503_10_gram1306_run0_eq (run_from_eq row17503Orientation.signs 8 45 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a2514251a941849091802130321032a993a842988295905292a1a94191802130321095a832a88295a9439043905221a095a893a8a2859285a943438182a095a893a8 box17503_10_gram1306_run8_eq (run_from_eq row17503Orientation.signs 8 37 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a2514251a941849091802130321032a993a842988295905292a1a94191802130321095a832a88295a9439043905221a095a8 box17503_10_gram1306_run16_eq (run_from_eq row17503Orientation.signs 8 29 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a2514251a941849091802130321032a993a842988295905292a1a941918021303210 box17503_10_gram1306_run24_eq (run_from_eq row17503Orientation.signs 8 21 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a2514251a941849091802130321032a993a8 box17503_10_gram1306_run32_eq (run_from_eq row17503Orientation.signs 8 13 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a251 box17503_10_gram1306_run40_eq (run_from_eq row17503Orientation.signs 8 5 0xa932a2913281a341a921a980a280914021304310321082a993a8 box17503_10_gram1306_run48_eq (box17503_10_gram1306_run56_eq)))))))

def box17503_10_gram1306 : Tree 11 := .close 61 0xa932a2913281a341a921a980a280914021304310321082a993a84098329490a2905292a142a14381a2514251a941849091802130321032a993a842988295905292a1a94191802130321095a832a88295a9439043905221a095a893a8a2859285a943438182a095a893a891a851a850a8a94384a140a1a381a081
private theorem box17503_10_gram1306_checked : box17503_10_gram1306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1305_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1306_run (by decide +kernel)

private def box17503_10_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1305_right.bind (run row17503Orientation.signs 8 0x409890a29052a2859285a94382a095a893a850a8a285a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_10_gram1307_run0 : Option (Grid 11) := box17503_10_gram1307_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1307_run0_eq : (box17503_10_gram1305_right.bind (run row17503Orientation.signs 8 0x409890a29052a2859285a94382a095a893a850a8a285a94384a140a1a381a08182a0)) = box17503_10_gram1307_run0 := by decide +kernel

private def box17503_10_gram1307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1307_run0.bind (run row17503Orientation.signs 8 0x409890a29052a2859285a94382a095a893a8))).map Grid.toRows)
private def box17503_10_gram1307_run8 : Option (Grid 11) := box17503_10_gram1307_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1307_run8_eq : (box17503_10_gram1307_run0.bind (run row17503Orientation.signs 8 0x409890a29052a2859285a94382a095a893a8)) = box17503_10_gram1307_run8 := by decide +kernel

private def box17503_10_gram1307_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1307_run8.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_10_gram1307_run16 : Option (Grid 11) := box17503_10_gram1307_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1307_run16_eq : (box17503_10_gram1307_run8.bind (run row17503Orientation.signs 1 0x4098)) = box17503_10_gram1307_run16 := by decide +kernel

private theorem box17503_10_gram1307_run : box17503_10_gram1305_right.bind (run row17503Orientation.signs 17 0x409890a29052a2859285a94382a095a893a850a8a285a94384a140a1a381a08182a0) = box17503_10_gram1307_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x409890a29052a2859285a94382a095a893a850a8a285a94384a140a1a381a08182a0 box17503_10_gram1307_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x409890a29052a2859285a94382a095a893a8 box17503_10_gram1307_run8_eq (box17503_10_gram1307_run16_eq))

def box17503_10_gram1307 : Tree 11 := .close 17 0x409890a29052a2859285a94382a095a893a850a8a285a94384a140a1a381a08182a0
private theorem box17503_10_gram1307_checked : box17503_10_gram1307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1305_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1307_run (by decide +kernel)

def box17503_10_gram1305 : Tree 11 := .split 15 0x93a8a285a94393a8a943954354a1438182a053a884a1a981a381a0818031 8 10 (-79955673550063) box17503_10_gram1306 box17503_10_gram1307
private theorem box17503_10_gram1305_checked : box17503_10_gram1305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1303_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1305_run box17503_10_gram1305_left_eq box17503_10_gram1305_right_eq box17503_10_gram1306_checked box17503_10_gram1307_checked

def box17503_10_gram1303 : Tree 11 := .split 5 0x90319381a25191a851a8 1 8 (162490318342379) box17503_10_gram1304 box17503_10_gram1305
private theorem box17503_10_gram1303_checked : box17503_10_gram1303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1295_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1303_run box17503_10_gram1303_left_eq box17503_10_gram1303_right_eq box17503_10_gram1304_checked box17503_10_gram1305_checked

def box17503_10_gram1295 : Tree 11 := .split 0 0x0 8 10 (-86218335450391) box17503_10_gram1296 box17503_10_gram1303
theorem box17503_10_gram1295_checked : box17503_10_gram1295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1294_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1295_run box17503_10_gram1295_left_eq box17503_10_gram1295_right_eq box17503_10_gram1296_checked box17503_10_gram1303_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
