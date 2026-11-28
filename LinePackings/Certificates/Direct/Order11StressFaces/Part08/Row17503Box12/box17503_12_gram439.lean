module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram438_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_12_gram439_run0 : Option (Grid 11) := box17503_12_gram439_run0Rows.map Grid.ofRows
private theorem box17503_12_gram439_run0_eq : (box17503_12_gram438_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_12_gram439_run0 := by decide +kernel

private theorem box17503_12_gram439_run : box17503_12_gram438_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_12_gram439_run0 :=
  box17503_12_gram439_run0_eq

private def box17503_12_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram439_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram439_left : Option (Grid 11) := box17503_12_gram439_leftRows.map Grid.ofRows
private theorem box17503_12_gram439_left_eq : splitChild? row17503Orientation.signs box17503_12_gram439_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram439_left := by decide +kernel

private def box17503_12_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram439_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram439_right : Option (Grid 11) := box17503_12_gram439_rightRows.map Grid.ofRows
private theorem box17503_12_gram439_right_eq : splitChild? row17503Orientation.signs box17503_12_gram439_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram439_right := by decide +kernel

private def box17503_12_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram439_left.bind (run row17503Orientation.signs 8 0x90a1a341a04140314381a941904191a8a28584a140a1a081))).map Grid.toRows)
private def box17503_12_gram440_run0 : Option (Grid 11) := box17503_12_gram440_run0Rows.map Grid.ofRows
private theorem box17503_12_gram440_run0_eq : (box17503_12_gram439_left.bind (run row17503Orientation.signs 8 0x90a1a341a04140314381a941904191a8a28584a140a1a081)) = box17503_12_gram440_run0 := by decide +kernel

private def box17503_12_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram440_run0.bind (run row17503Orientation.signs 4 0x90a1a341a0414031))).map Grid.toRows)
private def box17503_12_gram440_run8 : Option (Grid 11) := box17503_12_gram440_run8Rows.map Grid.ofRows
private theorem box17503_12_gram440_run8_eq : (box17503_12_gram440_run0.bind (run row17503Orientation.signs 4 0x90a1a341a0414031)) = box17503_12_gram440_run8 := by decide +kernel

private theorem box17503_12_gram440_run : box17503_12_gram439_left.bind (run row17503Orientation.signs 12 0x90a1a341a04140314381a941904191a8a28584a140a1a081) = box17503_12_gram440_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x90a1a341a04140314381a941904191a8a28584a140a1a081 box17503_12_gram440_run0_eq (box17503_12_gram440_run8_eq)

private def box17503_12_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram440_run8 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram440_left : Option (Grid 11) := box17503_12_gram440_leftRows.map Grid.ofRows
private theorem box17503_12_gram440_left_eq : splitChild? row17503Orientation.signs box17503_12_gram440_run8 0 0 1 8 (187740317091245) false = box17503_12_gram440_left := by decide +kernel

private def box17503_12_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram440_run8 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram440_right : Option (Grid 11) := box17503_12_gram440_rightRows.map Grid.ofRows
private theorem box17503_12_gram440_right_eq : splitChild? row17503Orientation.signs box17503_12_gram440_run8 0 0 1 8 (187740317091245) true = box17503_12_gram440_right := by decide +kernel

private def box17503_12_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram440_left.bind (run row17503Orientation.signs 4 0x512050a8a0818031))).map Grid.toRows)
private def box17503_12_gram441_run0 : Option (Grid 11) := box17503_12_gram441_run0Rows.map Grid.ofRows
private theorem box17503_12_gram441_run0_eq : (box17503_12_gram440_left.bind (run row17503Orientation.signs 4 0x512050a8a0818031)) = box17503_12_gram441_run0 := by decide +kernel

private theorem box17503_12_gram441_run : box17503_12_gram440_left.bind (run row17503Orientation.signs 4 0x512050a8a0818031) = box17503_12_gram441_run0 :=
  box17503_12_gram441_run0_eq

private def box17503_12_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram441_run0 0 0 1 10 (81748122988006) false).map Grid.toRows)
private def box17503_12_gram441_left : Option (Grid 11) := box17503_12_gram441_leftRows.map Grid.ofRows
private theorem box17503_12_gram441_left_eq : splitChild? row17503Orientation.signs box17503_12_gram441_run0 0 0 1 10 (81748122988006) false = box17503_12_gram441_left := by decide +kernel

private def box17503_12_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram441_run0 0 0 1 10 (81748122988006) true).map Grid.toRows)
private def box17503_12_gram441_right : Option (Grid 11) := box17503_12_gram441_rightRows.map Grid.ofRows
private theorem box17503_12_gram441_right_eq : splitChild? row17503Orientation.signs box17503_12_gram441_run0 0 0 1 10 (81748122988006) true = box17503_12_gram441_right := by decide +kernel

private def box17503_12_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram441_left.bind (run row17503Orientation.signs 8 0x7296927692a1a251725121a097a175a1a251a94121a051a8918484a1a081))).map Grid.toRows)
private def box17503_12_gram442_run0 : Option (Grid 11) := box17503_12_gram442_run0Rows.map Grid.ofRows
private theorem box17503_12_gram442_run0_eq : (box17503_12_gram441_left.bind (run row17503Orientation.signs 8 0x7296927692a1a251725121a097a175a1a251a94121a051a8918484a1a081)) = box17503_12_gram442_run0 := by decide +kernel

private def box17503_12_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram442_run0.bind (run row17503Orientation.signs 7 0x7296927692a1a251725121a097a1))).map Grid.toRows)
private def box17503_12_gram442_run8 : Option (Grid 11) := box17503_12_gram442_run8Rows.map Grid.ofRows
private theorem box17503_12_gram442_run8_eq : (box17503_12_gram442_run0.bind (run row17503Orientation.signs 7 0x7296927692a1a251725121a097a1)) = box17503_12_gram442_run8 := by decide +kernel

private theorem box17503_12_gram442_run : box17503_12_gram441_left.bind (run row17503Orientation.signs 15 0x7296927692a1a251725121a097a175a1a251a94121a051a8918484a1a081) = box17503_12_gram442_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x7296927692a1a251725121a097a175a1a251a94121a051a8918484a1a081 box17503_12_gram442_run0_eq (box17503_12_gram442_run8_eq)

def box17503_12_gram442 : Tree 11 := .close 15 0x7296927692a1a251725121a097a175a1a251a94121a051a8918484a1a081
private theorem box17503_12_gram442_checked : box17503_12_gram442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram441_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram442_run (by decide +kernel)

private def box17503_12_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram441_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a075a1a25151a897a1a94121a0512091a850a8918484a1a081))).map Grid.toRows)
private def box17503_12_gram443_run0 : Option (Grid 11) := box17503_12_gram443_run0Rows.map Grid.ofRows
private theorem box17503_12_gram443_run0_eq : (box17503_12_gram441_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a075a1a25151a897a1a94121a0512091a850a8918484a1a081)) = box17503_12_gram443_run0 := by decide +kernel

private def box17503_12_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram443_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a075a1a25151a897a1))).map Grid.toRows)
private def box17503_12_gram443_run8 : Option (Grid 11) := box17503_12_gram443_run8Rows.map Grid.ofRows
private theorem box17503_12_gram443_run8_eq : (box17503_12_gram443_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a075a1a25151a897a1)) = box17503_12_gram443_run8 := by decide +kernel

private def box17503_12_gram443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram443_run8.bind (run row17503Orientation.signs 5 0xa52121a05120a21021a9))).map Grid.toRows)
private def box17503_12_gram443_run16 : Option (Grid 11) := box17503_12_gram443_run16Rows.map Grid.ofRows
private theorem box17503_12_gram443_run16_eq : (box17503_12_gram443_run8.bind (run row17503Orientation.signs 5 0xa52121a05120a21021a9)) = box17503_12_gram443_run16 := by decide +kernel

private theorem box17503_12_gram443_run : box17503_12_gram441_right.bind (run row17503Orientation.signs 21 0xa52121a05120a21021a99276a251725121a075a1a25151a897a1a94121a0512091a850a8918484a1a081) = box17503_12_gram443_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa52121a05120a21021a99276a251725121a075a1a25151a897a1a94121a0512091a850a8918484a1a081 box17503_12_gram443_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa52121a05120a21021a99276a251725121a075a1a25151a897a1 box17503_12_gram443_run8_eq (box17503_12_gram443_run16_eq))

def box17503_12_gram443 : Tree 11 := .close 21 0xa52121a05120a21021a99276a251725121a075a1a25151a897a1a94121a0512091a850a8918484a1a081
private theorem box17503_12_gram443_checked : box17503_12_gram443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram441_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram443_run (by decide +kernel)

def box17503_12_gram441 : Tree 11 := .split 4 0x512050a8a0818031 1 10 (81748122988006) box17503_12_gram442 box17503_12_gram443
private theorem box17503_12_gram441_checked : box17503_12_gram441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram440_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram441_run box17503_12_gram441_left_eq box17503_12_gram441_right_eq box17503_12_gram442_checked box17503_12_gram443_checked

private def box17503_12_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram440_right.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8938484a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_12_gram444_run0 : Option (Grid 11) := box17503_12_gram444_run0Rows.map Grid.ofRows
private theorem box17503_12_gram444_run0_eq : (box17503_12_gram440_right.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8938484a140a1a3814381a08184318031)) = box17503_12_gram444_run0 := by decide +kernel

private def box17503_12_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram444_run0.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8))).map Grid.toRows)
private def box17503_12_gram444_run8 : Option (Grid 11) := box17503_12_gram444_run8Rows.map Grid.ofRows
private theorem box17503_12_gram444_run8_eq : (box17503_12_gram444_run0.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8)) = box17503_12_gram444_run8 := by decide +kernel

private def box17503_12_gram444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram444_run8.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a1))).map Grid.toRows)
private def box17503_12_gram444_run16 : Option (Grid 11) := box17503_12_gram444_run16Rows.map Grid.ofRows
private theorem box17503_12_gram444_run16_eq : (box17503_12_gram444_run8.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a1)) = box17503_12_gram444_run16 := by decide +kernel

private def box17503_12_gram444_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram444_run16.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1))).map Grid.toRows)
private def box17503_12_gram444_run24 : Option (Grid 11) := box17503_12_gram444_run24Rows.map Grid.ofRows
private theorem box17503_12_gram444_run24_eq : (box17503_12_gram444_run16.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1)) = box17503_12_gram444_run24 := by decide +kernel

private def box17503_12_gram444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram444_run24.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1a25121a05198954354a1a25121a05198))).map Grid.toRows)
private def box17503_12_gram444_run32 : Option (Grid 11) := box17503_12_gram444_run32Rows.map Grid.ofRows
private theorem box17503_12_gram444_run32_eq : (box17503_12_gram444_run24.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1a25121a05198954354a1a25121a05198)) = box17503_12_gram444_run32 := by decide +kernel

private def box17503_12_gram444_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram444_run32.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1))).map Grid.toRows)
private def box17503_12_gram444_run40 : Option (Grid 11) := box17503_12_gram444_run40Rows.map Grid.ofRows
private theorem box17503_12_gram444_run40_eq : (box17503_12_gram444_run32.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1)) = box17503_12_gram444_run40 := by decide +kernel

private def box17503_12_gram444_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram444_run40.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285))).map Grid.toRows)
private def box17503_12_gram444_run48 : Option (Grid 11) := box17503_12_gram444_run48Rows.map Grid.ofRows
private theorem box17503_12_gram444_run48_eq : (box17503_12_gram444_run40.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285)) = box17503_12_gram444_run48 := by decide +kernel

private def box17503_12_gram444_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram444_run48.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a03210))).map Grid.toRows)
private def box17503_12_gram444_run56 : Option (Grid 11) := box17503_12_gram444_run56Rows.map Grid.ofRows
private theorem box17503_12_gram444_run56_eq : (box17503_12_gram444_run48.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a03210)) = box17503_12_gram444_run56 := by decide +kernel

private def box17503_12_gram444_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram444_run56.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5))).map Grid.toRows)
private def box17503_12_gram444_run64 : Option (Grid 11) := box17503_12_gram444_run64Rows.map Grid.ofRows
private theorem box17503_12_gram444_run64_eq : (box17503_12_gram444_run56.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5)) = box17503_12_gram444_run64 := by decide +kernel

private def box17503_12_gram444_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram444_run64.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1))).map Grid.toRows)
private def box17503_12_gram444_run72 : Option (Grid 11) := box17503_12_gram444_run72Rows.map Grid.ofRows
private theorem box17503_12_gram444_run72_eq : (box17503_12_gram444_run64.bind (run row17503Orientation.signs 8 0x908490a240a28492a0929052a942a04292a142a1)) = box17503_12_gram444_run72 := by decide +kernel

private def box17503_12_gram444_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram444_run72.bind (run row17503Orientation.signs 2 0x908490a2))).map Grid.toRows)
private def box17503_12_gram444_run80 : Option (Grid 11) := box17503_12_gram444_run80Rows.map Grid.ofRows
private theorem box17503_12_gram444_run80_eq : (box17503_12_gram444_run72.bind (run row17503Orientation.signs 2 0x908490a2)) = box17503_12_gram444_run80 := by decide +kernel

private theorem box17503_12_gram444_run : box17503_12_gram440_right.bind (run row17503Orientation.signs 82 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8938484a140a1a3814381a08184318031) = box17503_12_gram444_run80 :=
  run_from_eq row17503Orientation.signs 8 74 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8938484a140a1a3814381a08184318031 box17503_12_gram444_run0_eq (run_from_eq row17503Orientation.signs 8 66 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8 box17503_12_gram444_run8_eq (run_from_eq row17503Orientation.signs 8 58 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a1 box17503_12_gram444_run16_eq (run_from_eq row17503Orientation.signs 8 50 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1 box17503_12_gram444_run24_eq (run_from_eq row17503Orientation.signs 8 42 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1a25121a05198954354a1a25121a05198 box17503_12_gram444_run32_eq (run_from_eq row17503Orientation.signs 8 34 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1 box17503_12_gram444_run40_eq (run_from_eq row17503Orientation.signs 8 26 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285 box17503_12_gram444_run48_eq (run_from_eq row17503Orientation.signs 8 18 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a03210 box17503_12_gram444_run56_eq (run_from_eq row17503Orientation.signs 8 10 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5 box17503_12_gram444_run64_eq (run_from_eq row17503Orientation.signs 8 2 0x908490a240a28492a0929052a942a04292a142a1 box17503_12_gram444_run72_eq (box17503_12_gram444_run80_eq))))))))))

def box17503_12_gram444 : Tree 11 := .close 82 0x908490a240a28492a0929052a942a04292a142a1a2718240213032a842987296927682a5a28592a172a142a1a271823121a032107296a28592a1823142a021a03210a285823121a03210a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8938484a140a1a3814381a08184318031
private theorem box17503_12_gram444_checked : box17503_12_gram444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram440_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram444_run (by decide +kernel)

def box17503_12_gram440 : Tree 11 := .split 12 0x90a1a341a04140314381a941904191a8a28584a140a1a081 1 8 (187740317091245) box17503_12_gram441 box17503_12_gram444
private theorem box17503_12_gram440_checked : box17503_12_gram440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram439_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram440_run box17503_12_gram440_left_eq box17503_12_gram440_right_eq box17503_12_gram441_checked box17503_12_gram444_checked

private def box17503_12_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram439_right.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1))).map Grid.toRows)
private def box17503_12_gram445_run0 : Option (Grid 11) := box17503_12_gram445_run0Rows.map Grid.ofRows
private theorem box17503_12_gram445_run0_eq : (box17503_12_gram439_right.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1)) = box17503_12_gram445_run0 := by decide +kernel

private theorem box17503_12_gram445_run : box17503_12_gram439_right.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1) = box17503_12_gram445_run0 :=
  box17503_12_gram445_run0_eq

private def box17503_12_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram445_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram445_left : Option (Grid 11) := box17503_12_gram445_leftRows.map Grid.ofRows
private theorem box17503_12_gram445_left_eq : splitChild? row17503Orientation.signs box17503_12_gram445_run0 0 0 1 8 (187740317091245) false = box17503_12_gram445_left := by decide +kernel

private def box17503_12_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram445_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram445_right : Option (Grid 11) := box17503_12_gram445_rightRows.map Grid.ofRows
private theorem box17503_12_gram445_right_eq : splitChild? row17503Orientation.signs box17503_12_gram445_run0 0 0 1 8 (187740317091245) true = box17503_12_gram445_right := by decide +kernel

private def box17503_12_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram445_left.bind (run row17503Orientation.signs 8 0x321021a99276a285329492a142a1a251725182a021a042989276a28592a1725182a042a021a097a175a1a251a98051a893849084518390a14381a9419041215053a851a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram446_run0 : Option (Grid 11) := box17503_12_gram446_run0Rows.map Grid.ofRows
private theorem box17503_12_gram446_run0_eq : (box17503_12_gram445_left.bind (run row17503Orientation.signs 8 0x321021a99276a285329492a142a1a251725182a021a042989276a28592a1725182a042a021a097a175a1a251a98051a893849084518390a14381a9419041215053a851a850a8918484a140a1a381a0818031)) = box17503_12_gram446_run0 := by decide +kernel

private def box17503_12_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram446_run0.bind (run row17503Orientation.signs 8 0x321021a99276a285329492a142a1a251725182a021a042989276a28592a1725182a042a021a097a175a1a251a98051a893849084518390a14381a9419041215053a8))).map Grid.toRows)
private def box17503_12_gram446_run8 : Option (Grid 11) := box17503_12_gram446_run8Rows.map Grid.ofRows
private theorem box17503_12_gram446_run8_eq : (box17503_12_gram446_run0.bind (run row17503Orientation.signs 8 0x321021a99276a285329492a142a1a251725182a021a042989276a28592a1725182a042a021a097a175a1a251a98051a893849084518390a14381a9419041215053a8)) = box17503_12_gram446_run8 := by decide +kernel

private def box17503_12_gram446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram446_run8.bind (run row17503Orientation.signs 8 0x321021a99276a285329492a142a1a251725182a021a042989276a28592a1725182a042a021a097a175a1a251a98051a89384))).map Grid.toRows)
private def box17503_12_gram446_run16 : Option (Grid 11) := box17503_12_gram446_run16Rows.map Grid.ofRows
private theorem box17503_12_gram446_run16_eq : (box17503_12_gram446_run8.bind (run row17503Orientation.signs 8 0x321021a99276a285329492a142a1a251725182a021a042989276a28592a1725182a042a021a097a175a1a251a98051a89384)) = box17503_12_gram446_run16 := by decide +kernel

private def box17503_12_gram446_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram446_run16.bind (run row17503Orientation.signs 8 0x321021a99276a285329492a142a1a251725182a021a042989276a28592a1725182a0))).map Grid.toRows)
private def box17503_12_gram446_run24 : Option (Grid 11) := box17503_12_gram446_run24Rows.map Grid.ofRows
private theorem box17503_12_gram446_run24_eq : (box17503_12_gram446_run16.bind (run row17503Orientation.signs 8 0x321021a99276a285329492a142a1a251725182a021a042989276a28592a1725182a0)) = box17503_12_gram446_run24 := by decide +kernel

private def box17503_12_gram446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram446_run24.bind (run row17503Orientation.signs 8 0x321021a99276a285329492a142a1a2517251))).map Grid.toRows)
private def box17503_12_gram446_run32 : Option (Grid 11) := box17503_12_gram446_run32Rows.map Grid.ofRows
private theorem box17503_12_gram446_run32_eq : (box17503_12_gram446_run24.bind (run row17503Orientation.signs 8 0x321021a99276a285329492a142a1a2517251)) = box17503_12_gram446_run32 := by decide +kernel

private def box17503_12_gram446_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram446_run32.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_12_gram446_run40 : Option (Grid 11) := box17503_12_gram446_run40Rows.map Grid.ofRows
private theorem box17503_12_gram446_run40_eq : (box17503_12_gram446_run32.bind (run row17503Orientation.signs 1 0x3210)) = box17503_12_gram446_run40 := by decide +kernel

private theorem box17503_12_gram446_run : box17503_12_gram445_left.bind (run row17503Orientation.signs 41 0x321021a99276a285329492a142a1a251725182a021a042989276a28592a1725182a042a021a097a175a1a251a98051a893849084518390a14381a9419041215053a851a850a8918484a140a1a381a0818031) = box17503_12_gram446_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x321021a99276a285329492a142a1a251725182a021a042989276a28592a1725182a042a021a097a175a1a251a98051a893849084518390a14381a9419041215053a851a850a8918484a140a1a381a0818031 box17503_12_gram446_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x321021a99276a285329492a142a1a251725182a021a042989276a28592a1725182a042a021a097a175a1a251a98051a893849084518390a14381a9419041215053a8 box17503_12_gram446_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a99276a285329492a142a1a251725182a021a042989276a28592a1725182a042a021a097a175a1a251a98051a89384 box17503_12_gram446_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a99276a285329492a142a1a251725182a021a042989276a28592a1725182a0 box17503_12_gram446_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a99276a285329492a142a1a2517251 box17503_12_gram446_run32_eq (box17503_12_gram446_run40_eq)))))

def box17503_12_gram446 : Tree 11 := .close 41 0x321021a99276a285329492a142a1a251725182a021a042989276a28592a1725182a042a021a097a175a1a251a98051a893849084518390a14381a9419041215053a851a850a8918484a140a1a381a0818031
private theorem box17503_12_gram446_checked : box17503_12_gram446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram445_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram446_run (by decide +kernel)

private def box17503_12_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram445_right.bind (run row17503Orientation.signs 7 0x9041512050a840a1a08184318031))).map Grid.toRows)
private def box17503_12_gram447_run0 : Option (Grid 11) := box17503_12_gram447_run0Rows.map Grid.ofRows
private theorem box17503_12_gram447_run0_eq : (box17503_12_gram445_right.bind (run row17503Orientation.signs 7 0x9041512050a840a1a08184318031)) = box17503_12_gram447_run0 := by decide +kernel

private theorem box17503_12_gram447_run : box17503_12_gram445_right.bind (run row17503Orientation.signs 7 0x9041512050a840a1a08184318031) = box17503_12_gram447_run0 :=
  box17503_12_gram447_run0_eq

private def box17503_12_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram447_run0 0 0 8 10 (-106602408630173) false).map Grid.toRows)
private def box17503_12_gram447_left : Option (Grid 11) := box17503_12_gram447_leftRows.map Grid.ofRows
private theorem box17503_12_gram447_left_eq : splitChild? row17503Orientation.signs box17503_12_gram447_run0 0 0 8 10 (-106602408630173) false = box17503_12_gram447_left := by decide +kernel

private def box17503_12_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram447_run0 0 0 8 10 (-106602408630173) true).map Grid.toRows)
private def box17503_12_gram447_right : Option (Grid 11) := box17503_12_gram447_rightRows.map Grid.ofRows
private theorem box17503_12_gram447_right_eq : splitChild? row17503Orientation.signs box17503_12_gram447_run0 0 0 8 10 (-106602408630173) true = box17503_12_gram447_right := by decide +kernel

private def box17503_12_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram447_left.bind (run row17503Orientation.signs 8 0x904292a142a1a251a94190414031213051204310a2104210321021a9509840989276329491a290a2905292a142a1a2517251502121a042987296927682a592a1a2517251425121a0954375a154a1a251a041403151a897a193814381a9412150512053a891a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_12_gram448_run0 : Option (Grid 11) := box17503_12_gram448_run0Rows.map Grid.ofRows
private theorem box17503_12_gram448_run0_eq : (box17503_12_gram447_left.bind (run row17503Orientation.signs 8 0x904292a142a1a251a94190414031213051204310a2104210321021a9509840989276329491a290a2905292a142a1a2517251502121a042987296927682a592a1a2517251425121a0954375a154a1a251a041403151a897a193814381a9412150512053a891a851a850a884a1a381a081)) = box17503_12_gram448_run0 := by decide +kernel

private def box17503_12_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram448_run0.bind (run row17503Orientation.signs 8 0x904292a142a1a251a94190414031213051204310a2104210321021a9509840989276329491a290a2905292a142a1a2517251502121a042987296927682a592a1a2517251425121a0954375a154a1a251a041403151a897a193814381a9412150))).map Grid.toRows)
private def box17503_12_gram448_run8 : Option (Grid 11) := box17503_12_gram448_run8Rows.map Grid.ofRows
private theorem box17503_12_gram448_run8_eq : (box17503_12_gram448_run0.bind (run row17503Orientation.signs 8 0x904292a142a1a251a94190414031213051204310a2104210321021a9509840989276329491a290a2905292a142a1a2517251502121a042987296927682a592a1a2517251425121a0954375a154a1a251a041403151a897a193814381a9412150)) = box17503_12_gram448_run8 := by decide +kernel

private def box17503_12_gram448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram448_run8.bind (run row17503Orientation.signs 8 0x904292a142a1a251a94190414031213051204310a2104210321021a9509840989276329491a290a2905292a142a1a2517251502121a042987296927682a592a1a2517251425121a0954375a154a1a251))).map Grid.toRows)
private def box17503_12_gram448_run16 : Option (Grid 11) := box17503_12_gram448_run16Rows.map Grid.ofRows
private theorem box17503_12_gram448_run16_eq : (box17503_12_gram448_run8.bind (run row17503Orientation.signs 8 0x904292a142a1a251a94190414031213051204310a2104210321021a9509840989276329491a290a2905292a142a1a2517251502121a042987296927682a592a1a2517251425121a0954375a154a1a251)) = box17503_12_gram448_run16 := by decide +kernel

private def box17503_12_gram448_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram448_run16.bind (run row17503Orientation.signs 8 0x904292a142a1a251a94190414031213051204310a2104210321021a9509840989276329491a290a2905292a142a1a2517251502121a042987296927682a592a1))).map Grid.toRows)
private def box17503_12_gram448_run24 : Option (Grid 11) := box17503_12_gram448_run24Rows.map Grid.ofRows
private theorem box17503_12_gram448_run24_eq : (box17503_12_gram448_run16.bind (run row17503Orientation.signs 8 0x904292a142a1a251a94190414031213051204310a2104210321021a9509840989276329491a290a2905292a142a1a2517251502121a042987296927682a592a1)) = box17503_12_gram448_run24 := by decide +kernel

private def box17503_12_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram448_run24.bind (run row17503Orientation.signs 8 0x904292a142a1a251a94190414031213051204310a2104210321021a9509840989276329491a290a2905292a142a1a251))).map Grid.toRows)
private def box17503_12_gram448_run32 : Option (Grid 11) := box17503_12_gram448_run32Rows.map Grid.ofRows
private theorem box17503_12_gram448_run32_eq : (box17503_12_gram448_run24.bind (run row17503Orientation.signs 8 0x904292a142a1a251a94190414031213051204310a2104210321021a9509840989276329491a290a2905292a142a1a251)) = box17503_12_gram448_run32 := by decide +kernel

private def box17503_12_gram448_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram448_run32.bind (run row17503Orientation.signs 8 0x904292a142a1a251a94190414031213051204310a2104210321021a950984098))).map Grid.toRows)
private def box17503_12_gram448_run40 : Option (Grid 11) := box17503_12_gram448_run40Rows.map Grid.ofRows
private theorem box17503_12_gram448_run40_eq : (box17503_12_gram448_run32.bind (run row17503Orientation.signs 8 0x904292a142a1a251a94190414031213051204310a2104210321021a950984098)) = box17503_12_gram448_run40 := by decide +kernel

private def box17503_12_gram448_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram448_run40.bind (run row17503Orientation.signs 8 0x904292a142a1a251a941904140312130))).map Grid.toRows)
private def box17503_12_gram448_run48 : Option (Grid 11) := box17503_12_gram448_run48Rows.map Grid.ofRows
private theorem box17503_12_gram448_run48_eq : (box17503_12_gram448_run40.bind (run row17503Orientation.signs 8 0x904292a142a1a251a941904140312130)) = box17503_12_gram448_run48 := by decide +kernel

private theorem box17503_12_gram448_run : box17503_12_gram447_left.bind (run row17503Orientation.signs 56 0x904292a142a1a251a94190414031213051204310a2104210321021a9509840989276329491a290a2905292a142a1a2517251502121a042987296927682a592a1a2517251425121a0954375a154a1a251a041403151a897a193814381a9412150512053a891a851a850a884a1a381a081) = box17503_12_gram448_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x904292a142a1a251a94190414031213051204310a2104210321021a9509840989276329491a290a2905292a142a1a2517251502121a042987296927682a592a1a2517251425121a0954375a154a1a251a041403151a897a193814381a9412150512053a891a851a850a884a1a381a081 box17503_12_gram448_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x904292a142a1a251a94190414031213051204310a2104210321021a9509840989276329491a290a2905292a142a1a2517251502121a042987296927682a592a1a2517251425121a0954375a154a1a251a041403151a897a193814381a9412150 box17503_12_gram448_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x904292a142a1a251a94190414031213051204310a2104210321021a9509840989276329491a290a2905292a142a1a2517251502121a042987296927682a592a1a2517251425121a0954375a154a1a251 box17503_12_gram448_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x904292a142a1a251a94190414031213051204310a2104210321021a9509840989276329491a290a2905292a142a1a2517251502121a042987296927682a592a1 box17503_12_gram448_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x904292a142a1a251a94190414031213051204310a2104210321021a9509840989276329491a290a2905292a142a1a251 box17503_12_gram448_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x904292a142a1a251a94190414031213051204310a2104210321021a950984098 box17503_12_gram448_run40_eq (box17503_12_gram448_run48_eq))))))

def box17503_12_gram448 : Tree 11 := .close 56 0x904292a142a1a251a94190414031213051204310a2104210321021a9509840989276329491a290a2905292a142a1a2517251502121a042987296927682a592a1a2517251425121a0954375a154a1a251a041403151a897a193814381a9412150512053a891a851a850a884a1a381a081
private theorem box17503_12_gram448_checked : box17503_12_gram448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram447_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram448_run (by decide +kernel)

private def box17503_12_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram447_right.bind (run row17503Orientation.signs 8 0x421021a94098927690a2905292a142a1a2517251502121a09276a2517251425121a097a175a154a1a251a941215091a851a8918484a1a081))).map Grid.toRows)
private def box17503_12_gram449_run0 : Option (Grid 11) := box17503_12_gram449_run0Rows.map Grid.ofRows
private theorem box17503_12_gram449_run0_eq : (box17503_12_gram447_right.bind (run row17503Orientation.signs 8 0x421021a94098927690a2905292a142a1a2517251502121a09276a2517251425121a097a175a154a1a251a941215091a851a8918484a1a081)) = box17503_12_gram449_run0 := by decide +kernel

private def box17503_12_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram449_run0.bind (run row17503Orientation.signs 8 0x421021a94098927690a2905292a142a1a2517251502121a09276a2517251425121a097a175a154a1))).map Grid.toRows)
private def box17503_12_gram449_run8 : Option (Grid 11) := box17503_12_gram449_run8Rows.map Grid.ofRows
private theorem box17503_12_gram449_run8_eq : (box17503_12_gram449_run0.bind (run row17503Orientation.signs 8 0x421021a94098927690a2905292a142a1a2517251502121a09276a2517251425121a097a175a154a1)) = box17503_12_gram449_run8 := by decide +kernel

private def box17503_12_gram449_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram449_run8.bind (run row17503Orientation.signs 8 0x421021a94098927690a2905292a142a1a2517251502121a0))).map Grid.toRows)
private def box17503_12_gram449_run16 : Option (Grid 11) := box17503_12_gram449_run16Rows.map Grid.ofRows
private theorem box17503_12_gram449_run16_eq : (box17503_12_gram449_run8.bind (run row17503Orientation.signs 8 0x421021a94098927690a2905292a142a1a2517251502121a0)) = box17503_12_gram449_run16 := by decide +kernel

private def box17503_12_gram449_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram449_run16.bind (run row17503Orientation.signs 4 0x421021a940989276))).map Grid.toRows)
private def box17503_12_gram449_run24 : Option (Grid 11) := box17503_12_gram449_run24Rows.map Grid.ofRows
private theorem box17503_12_gram449_run24_eq : (box17503_12_gram449_run16.bind (run row17503Orientation.signs 4 0x421021a940989276)) = box17503_12_gram449_run24 := by decide +kernel

private theorem box17503_12_gram449_run : box17503_12_gram447_right.bind (run row17503Orientation.signs 28 0x421021a94098927690a2905292a142a1a2517251502121a09276a2517251425121a097a175a154a1a251a941215091a851a8918484a1a081) = box17503_12_gram449_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x421021a94098927690a2905292a142a1a2517251502121a09276a2517251425121a097a175a154a1a251a941215091a851a8918484a1a081 box17503_12_gram449_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x421021a94098927690a2905292a142a1a2517251502121a09276a2517251425121a097a175a154a1 box17503_12_gram449_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x421021a94098927690a2905292a142a1a2517251502121a0 box17503_12_gram449_run16_eq (box17503_12_gram449_run24_eq)))

def box17503_12_gram449 : Tree 11 := .close 28 0x421021a94098927690a2905292a142a1a2517251502121a09276a2517251425121a097a175a154a1a251a941215091a851a8918484a1a081
private theorem box17503_12_gram449_checked : box17503_12_gram449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram447_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram449_run (by decide +kernel)

def box17503_12_gram447 : Tree 11 := .split 7 0x9041512050a840a1a08184318031 8 10 (-106602408630173) box17503_12_gram448 box17503_12_gram449
private theorem box17503_12_gram447_checked : box17503_12_gram447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram445_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram447_run box17503_12_gram447_left_eq box17503_12_gram447_right_eq box17503_12_gram448_checked box17503_12_gram449_checked

def box17503_12_gram445 : Tree 11 := .split 5 0xa0414031438191a884a1 1 8 (187740317091245) box17503_12_gram446 box17503_12_gram447
private theorem box17503_12_gram445_checked : box17503_12_gram445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram439_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram445_run box17503_12_gram445_left_eq box17503_12_gram445_right_eq box17503_12_gram446_checked box17503_12_gram447_checked

def box17503_12_gram439 : Tree 11 := .split 2 0x40314381 8 10 (-112815980040714) box17503_12_gram440 box17503_12_gram445
theorem box17503_12_gram439_checked : box17503_12_gram439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram438_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram439_run box17503_12_gram439_left_eq box17503_12_gram439_right_eq box17503_12_gram440_checked box17503_12_gram445_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
