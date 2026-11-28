module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_4_gram59_run : box17503_4_gram25_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram25_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram25_right

private def box17503_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram25_right 0 0 1 8 (146745554032128) false).map Grid.toRows)
private def box17503_4_gram59_left : Option (Grid 11) := box17503_4_gram59_leftRows.map Grid.ofRows
private theorem box17503_4_gram59_left_eq : splitChild? row17503Orientation.signs box17503_4_gram25_right 0 0 1 8 (146745554032128) false = box17503_4_gram59_left := by decide +kernel

private def box17503_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram25_right 0 0 1 8 (146745554032128) true).map Grid.toRows)
private def box17503_4_gram59_right : Option (Grid 11) := box17503_4_gram59_rightRows.map Grid.ofRows
private theorem box17503_4_gram59_right_eq : splitChild? row17503Orientation.signs box17503_4_gram25_right 0 0 1 8 (146745554032128) true = box17503_4_gram59_right := by decide +kernel

private def box17503_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram59_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_4_gram60_run0 : Option (Grid 11) := box17503_4_gram60_run0Rows.map Grid.ofRows
private theorem box17503_4_gram60_run0_eq : (box17503_4_gram59_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_4_gram60_run0 := by decide +kernel

private theorem box17503_4_gram60_run : box17503_4_gram59_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_4_gram60_run0 :=
  box17503_4_gram60_run0_eq

private def box17503_4_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram60_run0 0 0 8 10 (-119471492268052) false).map Grid.toRows)
private def box17503_4_gram60_left : Option (Grid 11) := box17503_4_gram60_leftRows.map Grid.ofRows
private theorem box17503_4_gram60_left_eq : splitChild? row17503Orientation.signs box17503_4_gram60_run0 0 0 8 10 (-119471492268052) false = box17503_4_gram60_left := by decide +kernel

private def box17503_4_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram60_run0 0 0 8 10 (-119471492268052) true).map Grid.toRows)
private def box17503_4_gram60_right : Option (Grid 11) := box17503_4_gram60_rightRows.map Grid.ofRows
private theorem box17503_4_gram60_right_eq : splitChild? row17503Orientation.signs box17503_4_gram60_run0 0 0 8 10 (-119471492268052) true = box17503_4_gram60_right := by decide +kernel

private def box17503_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram60_left.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a0a980a187a0879276a2857083976287a192a182a172a1803121a071a881a79276a28587a3a073703282a172a1a3212130321021a8a28582a182a5a985a285))).map Grid.toRows)
private def box17503_4_gram61_run0 : Option (Grid 11) := box17503_4_gram61_run0Rows.map Grid.ofRows
private theorem box17503_4_gram61_run0_eq : (box17503_4_gram60_left.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a0a980a187a0879276a2857083976287a192a182a172a1803121a071a881a79276a28587a3a073703282a172a1a3212130321021a8a28582a182a5a985a285)) = box17503_4_gram61_run0 := by decide +kernel

private def box17503_4_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram61_run0.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a0a980a187a0879276a2857083976287a192a182a172a1803121a071a881a79276a28587a3a073703282a172a1a321))).map Grid.toRows)
private def box17503_4_gram61_run8 : Option (Grid 11) := box17503_4_gram61_run8Rows.map Grid.ofRows
private theorem box17503_4_gram61_run8_eq : (box17503_4_gram61_run0.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a0a980a187a0879276a2857083976287a192a182a172a1803121a071a881a79276a28587a3a073703282a172a1a321)) = box17503_4_gram61_run8 := by decide +kernel

private def box17503_4_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram61_run8.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a0a980a187a0879276a2857083976287a192a182a172a1803121a071a881a7))).map Grid.toRows)
private def box17503_4_gram61_run16 : Option (Grid 11) := box17503_4_gram61_run16Rows.map Grid.ofRows
private theorem box17503_4_gram61_run16_eq : (box17503_4_gram61_run8.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a0a980a187a0879276a2857083976287a192a182a172a1803121a071a881a7)) = box17503_4_gram61_run16 := by decide +kernel

private def box17503_4_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram61_run16.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a0a980a187a0879276a28570839762))).map Grid.toRows)
private def box17503_4_gram61_run24 : Option (Grid 11) := box17503_4_gram61_run24Rows.map Grid.ofRows
private theorem box17503_4_gram61_run24_eq : (box17503_4_gram61_run16.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a0a980a187a0879276a28570839762)) = box17503_4_gram61_run24 := by decide +kernel

private def box17503_4_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram61_run24.bind (run row17503Orientation.signs 4 0xa94242a1a92142a0))).map Grid.toRows)
private def box17503_4_gram61_run32 : Option (Grid 11) := box17503_4_gram61_run32Rows.map Grid.ofRows
private theorem box17503_4_gram61_run32_eq : (box17503_4_gram61_run24.bind (run row17503Orientation.signs 4 0xa94242a1a92142a0)) = box17503_4_gram61_run32 := by decide +kernel

private theorem box17503_4_gram61_run : box17503_4_gram60_left.bind (run row17503Orientation.signs 36 0xa94242a1a92142a021a0a980a187a0879276a2857083976287a192a182a172a1803121a071a881a79276a28587a3a073703282a172a1a3212130321021a8a28582a182a5a985a285) = box17503_4_gram61_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa94242a1a92142a021a0a980a187a0879276a2857083976287a192a182a172a1803121a071a881a79276a28587a3a073703282a172a1a3212130321021a8a28582a182a5a985a285 box17503_4_gram61_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa94242a1a92142a021a0a980a187a0879276a2857083976287a192a182a172a1803121a071a881a79276a28587a3a073703282a172a1a321 box17503_4_gram61_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa94242a1a92142a021a0a980a187a0879276a2857083976287a192a182a172a1803121a071a881a7 box17503_4_gram61_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa94242a1a92142a021a0a980a187a0879276a28570839762 box17503_4_gram61_run24_eq (box17503_4_gram61_run32_eq))))

def box17503_4_gram61 : Tree 11 := .close 36 0xa94242a1a92142a021a0a980a187a0879276a2857083976287a192a182a172a1803121a071a881a79276a28587a3a073703282a172a1a3212130321021a8a28582a182a5a985a285
private theorem box17503_4_gram61_checked : box17503_4_gram61.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram60_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram61_run (by decide +kernel)

private def box17503_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram60_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_4_gram62_run0 : Option (Grid 11) := box17503_4_gram62_run0Rows.map Grid.ofRows
private theorem box17503_4_gram62_run0_eq : (box17503_4_gram60_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_4_gram62_run0 := by decide +kernel

private theorem box17503_4_gram62_run : box17503_4_gram60_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_4_gram62_run0 :=
  box17503_4_gram62_run0_eq

def box17503_4_gram62 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_4_gram62_checked : box17503_4_gram62.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram60_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram62_run (by decide +kernel)

def box17503_4_gram60 : Tree 11 := .split 3 0xa041408184a1 8 10 (-119471492268052) box17503_4_gram61 box17503_4_gram62
private theorem box17503_4_gram60_checked : box17503_4_gram60.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram59_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram60_run box17503_4_gram60_left_eq box17503_4_gram60_right_eq box17503_4_gram61_checked box17503_4_gram62_checked

private def box17503_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram59_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_4_gram63_run0 : Option (Grid 11) := box17503_4_gram63_run0Rows.map Grid.ofRows
private theorem box17503_4_gram63_run0_eq : (box17503_4_gram59_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_4_gram63_run0 := by decide +kernel

private theorem box17503_4_gram63_run : box17503_4_gram59_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_4_gram63_run0 :=
  box17503_4_gram63_run0_eq

private def box17503_4_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram63_run0 0 0 8 10 (-119471492268052) false).map Grid.toRows)
private def box17503_4_gram63_left : Option (Grid 11) := box17503_4_gram63_leftRows.map Grid.ofRows
private theorem box17503_4_gram63_left_eq : splitChild? row17503Orientation.signs box17503_4_gram63_run0 0 0 8 10 (-119471492268052) false = box17503_4_gram63_left := by decide +kernel

private def box17503_4_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram63_run0 0 0 8 10 (-119471492268052) true).map Grid.toRows)
private def box17503_4_gram63_right : Option (Grid 11) := box17503_4_gram63_rightRows.map Grid.ofRows
private theorem box17503_4_gram63_right_eq : splitChild? row17503Orientation.signs box17503_4_gram63_run0 0 0 8 10 (-119471492268052) true = box17503_4_gram63_right := by decide +kernel

private def box17503_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram63_left.bind (run row17503Orientation.signs 3 0x75a853a8a285))).map Grid.toRows)
private def box17503_4_gram64_run0 : Option (Grid 11) := box17503_4_gram64_run0Rows.map Grid.ofRows
private theorem box17503_4_gram64_run0_eq : (box17503_4_gram63_left.bind (run row17503Orientation.signs 3 0x75a853a8a285)) = box17503_4_gram64_run0 := by decide +kernel

private theorem box17503_4_gram64_run : box17503_4_gram63_left.bind (run row17503Orientation.signs 3 0x75a853a8a285) = box17503_4_gram64_run0 :=
  box17503_4_gram64_run0_eq

private def box17503_4_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram64_run0 0 0 1 10 (16944069611682) false).map Grid.toRows)
private def box17503_4_gram64_left : Option (Grid 11) := box17503_4_gram64_leftRows.map Grid.ofRows
private theorem box17503_4_gram64_left_eq : splitChild? row17503Orientation.signs box17503_4_gram64_run0 0 0 1 10 (16944069611682) false = box17503_4_gram64_left := by decide +kernel

private def box17503_4_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram64_run0 0 0 1 10 (16944069611682) true).map Grid.toRows)
private def box17503_4_gram64_right : Option (Grid 11) := box17503_4_gram64_rightRows.map Grid.ofRows
private theorem box17503_4_gram64_right_eq : splitChild? row17503Orientation.signs box17503_4_gram64_run0 0 0 1 10 (16944069611682) true = box17503_4_gram64_right := by decide +kernel

private def box17503_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram64_left.bind (run row17503Orientation.signs 3 0x87a3a381a371))).map Grid.toRows)
private def box17503_4_gram65_run0 : Option (Grid 11) := box17503_4_gram65_run0Rows.map Grid.ofRows
private theorem box17503_4_gram65_run0_eq : (box17503_4_gram64_left.bind (run row17503Orientation.signs 3 0x87a3a381a371)) = box17503_4_gram65_run0 := by decide +kernel

private theorem box17503_4_gram65_run : box17503_4_gram64_left.bind (run row17503Orientation.signs 3 0x87a3a381a371) = box17503_4_gram65_run0 :=
  box17503_4_gram65_run0_eq

private def box17503_4_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram65_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram65_left : Option (Grid 11) := box17503_4_gram65_leftRows.map Grid.ofRows
private theorem box17503_4_gram65_left_eq : splitChild? row17503Orientation.signs box17503_4_gram65_run0 0 0 1 8 (171556306646228) false = box17503_4_gram65_left := by decide +kernel

private def box17503_4_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram65_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram65_right : Option (Grid 11) := box17503_4_gram65_rightRows.map Grid.ofRows
private theorem box17503_4_gram65_right_eq : splitChild? row17503Orientation.signs box17503_4_gram65_run0 0 0 1 8 (171556306646228) true = box17503_4_gram65_right := by decide +kernel

private def box17503_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram65_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a285918475837083a07387a184a182a1))).map Grid.toRows)
private def box17503_4_gram66_run0 : Option (Grid 11) := box17503_4_gram66_run0Rows.map Grid.ofRows
private theorem box17503_4_gram66_run0_eq : (box17503_4_gram65_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a285918475837083a07387a184a182a1)) = box17503_4_gram66_run0 := by decide +kernel

private def box17503_4_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram66_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087))).map Grid.toRows)
private def box17503_4_gram66_run8 : Option (Grid 11) := box17503_4_gram66_run8Rows.map Grid.ofRows
private theorem box17503_4_gram66_run8_eq : (box17503_4_gram66_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087)) = box17503_4_gram66_run8 := by decide +kernel

private def box17503_4_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram66_run8.bind (run row17503Orientation.signs 2 0x92769762))).map Grid.toRows)
private def box17503_4_gram66_run16 : Option (Grid 11) := box17503_4_gram66_run16Rows.map Grid.ofRows
private theorem box17503_4_gram66_run16_eq : (box17503_4_gram66_run8.bind (run row17503Orientation.signs 2 0x92769762)) = box17503_4_gram66_run16 := by decide +kernel

private theorem box17503_4_gram66_run : box17503_4_gram65_left.bind (run row17503Orientation.signs 18 0x9276976292a172a19781a25121a0a9805187a087a285918475837083a07387a184a182a1) = box17503_4_gram66_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9276976292a172a19781a25121a0a9805187a087a285918475837083a07387a184a182a1 box17503_4_gram66_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9276976292a172a19781a25121a0a9805187a087 box17503_4_gram66_run8_eq (box17503_4_gram66_run16_eq))

def box17503_4_gram66 : Tree 11 := .close 18 0x9276976292a172a19781a25121a0a9805187a087a285918475837083a07387a184a182a1
private theorem box17503_4_gram66_checked : box17503_4_gram66.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram65_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram66_run (by decide +kernel)

private def box17503_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram65_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a0a98051879276a07375a172a19781a251a041904140315187708387a175a1918487a3518384a1a38143818431))).map Grid.toRows)
private def box17503_4_gram67_run0 : Option (Grid 11) := box17503_4_gram67_run0Rows.map Grid.ofRows
private theorem box17503_4_gram67_run0_eq : (box17503_4_gram65_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a0a98051879276a07375a172a19781a251a041904140315187708387a175a1918487a3518384a1a38143818431)) = box17503_4_gram67_run0 := by decide +kernel

private def box17503_4_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram67_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a0a98051879276a07375a172a19781a251a041904140315187708387a1))).map Grid.toRows)
private def box17503_4_gram67_run8 : Option (Grid 11) := box17503_4_gram67_run8Rows.map Grid.ofRows
private theorem box17503_4_gram67_run8_eq : (box17503_4_gram67_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a0a98051879276a07375a172a19781a251a041904140315187708387a1)) = box17503_4_gram67_run8 := by decide +kernel

private def box17503_4_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram67_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a0a98051879276a07375a172a1))).map Grid.toRows)
private def box17503_4_gram67_run16 : Option (Grid 11) := box17503_4_gram67_run16Rows.map Grid.ofRows
private theorem box17503_4_gram67_run16_eq : (box17503_4_gram67_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a0a98051879276a07375a172a1)) = box17503_4_gram67_run16 := by decide +kernel

private def box17503_4_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram67_run16.bind (run row17503Orientation.signs 6 0x976297a192a172a1a251a921))).map Grid.toRows)
private def box17503_4_gram67_run24 : Option (Grid 11) := box17503_4_gram67_run24Rows.map Grid.ofRows
private theorem box17503_4_gram67_run24_eq : (box17503_4_gram67_run16.bind (run row17503Orientation.signs 6 0x976297a192a172a1a251a921)) = box17503_4_gram67_run24 := by decide +kernel

private theorem box17503_4_gram67_run : box17503_4_gram65_right.bind (run row17503Orientation.signs 30 0x976297a192a172a1a251a921972121a0a98051879276a07375a172a19781a251a041904140315187708387a175a1918487a3518384a1a38143818431) = box17503_4_gram67_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x976297a192a172a1a251a921972121a0a98051879276a07375a172a19781a251a041904140315187708387a175a1918487a3518384a1a38143818431 box17503_4_gram67_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x976297a192a172a1a251a921972121a0a98051879276a07375a172a19781a251a041904140315187708387a1 box17503_4_gram67_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x976297a192a172a1a251a921972121a0a98051879276a07375a172a1 box17503_4_gram67_run16_eq (box17503_4_gram67_run24_eq)))

def box17503_4_gram67 : Tree 11 := .close 30 0x976297a192a172a1a251a921972121a0a98051879276a07375a172a19781a251a041904140315187708387a175a1918487a3518384a1a38143818431
private theorem box17503_4_gram67_checked : box17503_4_gram67.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram65_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram67_run (by decide +kernel)

def box17503_4_gram65 : Tree 11 := .split 3 0x87a3a381a371 1 8 (171556306646228) box17503_4_gram66 box17503_4_gram67
private theorem box17503_4_gram65_checked : box17503_4_gram65.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram64_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram65_run box17503_4_gram65_left_eq box17503_4_gram65_right_eq box17503_4_gram66_checked box17503_4_gram67_checked

private theorem box17503_4_gram68_run : box17503_4_gram64_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram64_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram64_right

private def box17503_4_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram64_right 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram68_left : Option (Grid 11) := box17503_4_gram68_leftRows.map Grid.ofRows
private theorem box17503_4_gram68_left_eq : splitChild? row17503Orientation.signs box17503_4_gram64_right 0 0 1 8 (171556306646228) false = box17503_4_gram68_left := by decide +kernel

private def box17503_4_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram64_right 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram68_right : Option (Grid 11) := box17503_4_gram68_rightRows.map Grid.ofRows
private theorem box17503_4_gram68_right_eq : splitChild? row17503Orientation.signs box17503_4_gram64_right 0 0 1 8 (171556306646228) true = box17503_4_gram68_right := by decide +kernel

private def box17503_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram68_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a97475a174a172a197817481a2515187a087708387a175a1a081918487a35183a08384a1a3818031))).map Grid.toRows)
private def box17503_4_gram69_run0 : Option (Grid 11) := box17503_4_gram69_run0Rows.map Grid.ofRows
private theorem box17503_4_gram69_run0_eq : (box17503_4_gram68_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a97475a174a172a197817481a2515187a087708387a175a1a081918487a35183a08384a1a3818031)) = box17503_4_gram69_run0 := by decide +kernel

private def box17503_4_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram69_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a97475a174a172a197817481a2515187a087708387a175a1))).map Grid.toRows)
private def box17503_4_gram69_run8 : Option (Grid 11) := box17503_4_gram69_run8Rows.map Grid.ofRows
private theorem box17503_4_gram69_run8_eq : (box17503_4_gram69_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a97475a174a172a197817481a2515187a087708387a175a1)) = box17503_4_gram69_run8 := by decide +kernel

private def box17503_4_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram69_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a97475a174a172a1))).map Grid.toRows)
private def box17503_4_gram69_run16 : Option (Grid 11) := box17503_4_gram69_run16Rows.map Grid.ofRows
private theorem box17503_4_gram69_run16_eq : (box17503_4_gram69_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9518750879276a97475a174a172a1)) = box17503_4_gram69_run16 := by decide +kernel

private def box17503_4_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram69_run16.bind (run row17503Orientation.signs 4 0xa25121a05120a210))).map Grid.toRows)
private def box17503_4_gram69_run24 : Option (Grid 11) := box17503_4_gram69_run24Rows.map Grid.ofRows
private theorem box17503_4_gram69_run24_eq : (box17503_4_gram69_run16.bind (run row17503Orientation.signs 4 0xa25121a05120a210)) = box17503_4_gram69_run24 := by decide +kernel

private theorem box17503_4_gram69_run : box17503_4_gram68_left.bind (run row17503Orientation.signs 28 0xa25121a05120a21021a9518750879276a97475a174a172a197817481a2515187a087708387a175a1a081918487a35183a08384a1a3818031) = box17503_4_gram69_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa25121a05120a21021a9518750879276a97475a174a172a197817481a2515187a087708387a175a1a081918487a35183a08384a1a3818031 box17503_4_gram69_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa25121a05120a21021a9518750879276a97475a174a172a197817481a2515187a087708387a175a1 box17503_4_gram69_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121a05120a21021a9518750879276a97475a174a172a1 box17503_4_gram69_run16_eq (box17503_4_gram69_run24_eq)))

def box17503_4_gram69 : Tree 11 := .close 28 0xa25121a05120a21021a9518750879276a97475a174a172a197817481a2515187a087708387a175a1a081918487a35183a08384a1a3818031
private theorem box17503_4_gram69_checked : box17503_4_gram69.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram68_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram69_run (by decide +kernel)

private def box17503_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram68_right.bind (run row17503Orientation.signs 8 0x512050a8a04140314381518384a1a08184318031))).map Grid.toRows)
private def box17503_4_gram70_run0 : Option (Grid 11) := box17503_4_gram70_run0Rows.map Grid.ofRows
private theorem box17503_4_gram70_run0_eq : (box17503_4_gram68_right.bind (run row17503Orientation.signs 8 0x512050a8a04140314381518384a1a08184318031)) = box17503_4_gram70_run0 := by decide +kernel

private def box17503_4_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram70_run0.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_4_gram70_run8 : Option (Grid 11) := box17503_4_gram70_run8Rows.map Grid.ofRows
private theorem box17503_4_gram70_run8_eq : (box17503_4_gram70_run0.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_4_gram70_run8 := by decide +kernel

private theorem box17503_4_gram70_run : box17503_4_gram68_right.bind (run row17503Orientation.signs 10 0x512050a8a04140314381518384a1a08184318031) = box17503_4_gram70_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x512050a8a04140314381518384a1a08184318031 box17503_4_gram70_run0_eq (box17503_4_gram70_run8_eq)

private def box17503_4_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram70_run8 0 0 1 10 (29759997443728) false).map Grid.toRows)
private def box17503_4_gram70_left : Option (Grid 11) := box17503_4_gram70_leftRows.map Grid.ofRows
private theorem box17503_4_gram70_left_eq : splitChild? row17503Orientation.signs box17503_4_gram70_run8 0 0 1 10 (29759997443728) false = box17503_4_gram70_left := by decide +kernel

private def box17503_4_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram70_run8 0 0 1 10 (29759997443728) true).map Grid.toRows)
private def box17503_4_gram70_right : Option (Grid 11) := box17503_4_gram70_rightRows.map Grid.ofRows
private theorem box17503_4_gram70_right_eq : splitChild? row17503Orientation.signs box17503_4_gram70_run8 0 0 1 10 (29759997443728) true = box17503_4_gram70_right := by decide +kernel

private def box17503_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram70_left.bind (run row17503Orientation.signs 8 0x9142913242a1a251425121a0321021a94298927682a554a19781a251725121a05187a087708387a175a1a25151a85187a9849384918487a375a184a1a381a041))).map Grid.toRows)
private def box17503_4_gram71_run0 : Option (Grid 11) := box17503_4_gram71_run0Rows.map Grid.ofRows
private theorem box17503_4_gram71_run0_eq : (box17503_4_gram70_left.bind (run row17503Orientation.signs 8 0x9142913242a1a251425121a0321021a94298927682a554a19781a251725121a05187a087708387a175a1a25151a85187a9849384918487a375a184a1a381a041)) = box17503_4_gram71_run0 := by decide +kernel

private def box17503_4_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram71_run0.bind (run row17503Orientation.signs 8 0x9142913242a1a251425121a0321021a94298927682a554a19781a251725121a05187a087708387a175a1a25151a85187))).map Grid.toRows)
private def box17503_4_gram71_run8 : Option (Grid 11) := box17503_4_gram71_run8Rows.map Grid.ofRows
private theorem box17503_4_gram71_run8_eq : (box17503_4_gram71_run0.bind (run row17503Orientation.signs 8 0x9142913242a1a251425121a0321021a94298927682a554a19781a251725121a05187a087708387a175a1a25151a85187)) = box17503_4_gram71_run8 := by decide +kernel

private def box17503_4_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram71_run8.bind (run row17503Orientation.signs 8 0x9142913242a1a251425121a0321021a94298927682a554a19781a251725121a0))).map Grid.toRows)
private def box17503_4_gram71_run16 : Option (Grid 11) := box17503_4_gram71_run16Rows.map Grid.ofRows
private theorem box17503_4_gram71_run16_eq : (box17503_4_gram71_run8.bind (run row17503Orientation.signs 8 0x9142913242a1a251425121a0321021a94298927682a554a19781a251725121a0)) = box17503_4_gram71_run16 := by decide +kernel

private def box17503_4_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram71_run16.bind (run row17503Orientation.signs 8 0x9142913242a1a251425121a0321021a9))).map Grid.toRows)
private def box17503_4_gram71_run24 : Option (Grid 11) := box17503_4_gram71_run24Rows.map Grid.ofRows
private theorem box17503_4_gram71_run24_eq : (box17503_4_gram71_run16.bind (run row17503Orientation.signs 8 0x9142913242a1a251425121a0321021a9)) = box17503_4_gram71_run24 := by decide +kernel

private theorem box17503_4_gram71_run : box17503_4_gram70_left.bind (run row17503Orientation.signs 32 0x9142913242a1a251425121a0321021a94298927682a554a19781a251725121a05187a087708387a175a1a25151a85187a9849384918487a375a184a1a381a041) = box17503_4_gram71_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9142913242a1a251425121a0321021a94298927682a554a19781a251725121a05187a087708387a175a1a25151a85187a9849384918487a375a184a1a381a041 box17503_4_gram71_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9142913242a1a251425121a0321021a94298927682a554a19781a251725121a05187a087708387a175a1a25151a85187 box17503_4_gram71_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9142913242a1a251425121a0321021a94298927682a554a19781a251725121a0 box17503_4_gram71_run16_eq (box17503_4_gram71_run24_eq)))

def box17503_4_gram71 : Tree 11 := .close 32 0x9142913242a1a251425121a0321021a94298927682a554a19781a251725121a05187a087708387a175a1a25151a85187a9849384918487a375a184a1a381a041
private theorem box17503_4_gram71_checked : box17503_4_gram71.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram70_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram71_run (by decide +kernel)

private def box17503_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram70_right.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_4_gram72_run0 : Option (Grid 11) := box17503_4_gram72_run0Rows.map Grid.ofRows
private theorem box17503_4_gram72_run0_eq : (box17503_4_gram70_right.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_4_gram72_run0 := by decide +kernel

private theorem box17503_4_gram72_run : box17503_4_gram70_right.bind (run row17503Orientation.signs 1 0x75a1) = box17503_4_gram72_run0 :=
  box17503_4_gram72_run0_eq

private def box17503_4_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram72_run0 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram72_left : Option (Grid 11) := box17503_4_gram72_leftRows.map Grid.ofRows
private theorem box17503_4_gram72_left_eq : splitChild? row17503Orientation.signs box17503_4_gram72_run0 0 0 8 10 (-132287420100098) false = box17503_4_gram72_left := by decide +kernel

private def box17503_4_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram72_run0 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram72_right : Option (Grid 11) := box17503_4_gram72_rightRows.map Grid.ofRows
private theorem box17503_4_gram72_right_eq : splitChild? row17503Orientation.signs box17503_4_gram72_run0 0 0 8 10 (-132287420100098) true = box17503_4_gram72_right := by decide +kernel

private def box17503_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram72_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a4976274a192a17451a251725182a021a050a875a154a1a251a041403151a84381a941512050a8918484a1a081))).map Grid.toRows)
private def box17503_4_gram73_run0 : Option (Grid 11) := box17503_4_gram73_run0Rows.map Grid.ofRows
private theorem box17503_4_gram73_run0_eq : (box17503_4_gram72_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a4976274a192a17451a251725182a021a050a875a154a1a251a041403151a84381a941512050a8918484a1a081)) = box17503_4_gram73_run0 := by decide +kernel

private def box17503_4_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram73_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a4976274a192a17451a251725182a021a050a875a154a1a251a0414031))).map Grid.toRows)
private def box17503_4_gram73_run8 : Option (Grid 11) := box17503_4_gram73_run8Rows.map Grid.ofRows
private theorem box17503_4_gram73_run8_eq : (box17503_4_gram73_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a4976274a192a17451a251725182a021a050a875a154a1a251a0414031)) = box17503_4_gram73_run8 := by decide +kernel

private def box17503_4_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram73_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a4976274a192a17451a2517251))).map Grid.toRows)
private def box17503_4_gram73_run16 : Option (Grid 11) := box17503_4_gram73_run16Rows.map Grid.ofRows
private theorem box17503_4_gram73_run16_eq : (box17503_4_gram73_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a4976274a192a17451a2517251)) = box17503_4_gram73_run16 := by decide +kernel

private def box17503_4_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram73_run16.bind (run row17503Orientation.signs 4 0x8051512021a99276))).map Grid.toRows)
private def box17503_4_gram73_run24 : Option (Grid 11) := box17503_4_gram73_run24Rows.map Grid.ofRows
private theorem box17503_4_gram73_run24_eq : (box17503_4_gram73_run16.bind (run row17503Orientation.signs 4 0x8051512021a99276)) = box17503_4_gram73_run24 := by decide +kernel

private theorem box17503_4_gram73_run : box17503_4_gram72_left.bind (run row17503Orientation.signs 28 0x8051512021a99276a28597a4976274a192a17451a251725182a021a050a875a154a1a251a041403151a84381a941512050a8918484a1a081) = box17503_4_gram73_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8051512021a99276a28597a4976274a192a17451a251725182a021a050a875a154a1a251a041403151a84381a941512050a8918484a1a081 box17503_4_gram73_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8051512021a99276a28597a4976274a192a17451a251725182a021a050a875a154a1a251a0414031 box17503_4_gram73_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8051512021a99276a28597a4976274a192a17451a2517251 box17503_4_gram73_run16_eq (box17503_4_gram73_run24_eq)))

def box17503_4_gram73 : Tree 11 := .close 28 0x8051512021a99276a28597a4976274a192a17451a251725182a021a050a875a154a1a251a041403151a84381a941512050a8918484a1a081
private theorem box17503_4_gram73_checked : box17503_4_gram73.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram72_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram73_run (by decide +kernel)

private def box17503_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram72_right.bind (run row17503Orientation.signs 8 0xa21021a99276a974976274a192a197817451a251725121a05187a087708387a175a154a1a25151a85187a984918487a384a1a381))).map Grid.toRows)
private def box17503_4_gram74_run0 : Option (Grid 11) := box17503_4_gram74_run0Rows.map Grid.ofRows
private theorem box17503_4_gram74_run0_eq : (box17503_4_gram72_right.bind (run row17503Orientation.signs 8 0xa21021a99276a974976274a192a197817451a251725121a05187a087708387a175a154a1a25151a85187a984918487a384a1a381)) = box17503_4_gram74_run0 := by decide +kernel

private def box17503_4_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram74_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974976274a192a197817451a251725121a05187a087708387a175a154a1))).map Grid.toRows)
private def box17503_4_gram74_run8 : Option (Grid 11) := box17503_4_gram74_run8Rows.map Grid.ofRows
private theorem box17503_4_gram74_run8_eq : (box17503_4_gram74_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974976274a192a197817451a251725121a05187a087708387a175a154a1)) = box17503_4_gram74_run8 := by decide +kernel

private def box17503_4_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram74_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a974976274a192a197817451a251))).map Grid.toRows)
private def box17503_4_gram74_run16 : Option (Grid 11) := box17503_4_gram74_run16Rows.map Grid.ofRows
private theorem box17503_4_gram74_run16_eq : (box17503_4_gram74_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a974976274a192a197817451a251)) = box17503_4_gram74_run16 := by decide +kernel

private def box17503_4_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram74_run16.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_4_gram74_run24 : Option (Grid 11) := box17503_4_gram74_run24Rows.map Grid.ofRows
private theorem box17503_4_gram74_run24_eq : (box17503_4_gram74_run16.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_4_gram74_run24 := by decide +kernel

private theorem box17503_4_gram74_run : box17503_4_gram72_right.bind (run row17503Orientation.signs 26 0xa21021a99276a974976274a192a197817451a251725121a05187a087708387a175a154a1a25151a85187a984918487a384a1a381) = box17503_4_gram74_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa21021a99276a974976274a192a197817451a251725121a05187a087708387a175a154a1a25151a85187a984918487a384a1a381 box17503_4_gram74_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a974976274a192a197817451a251725121a05187a087708387a175a154a1 box17503_4_gram74_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a974976274a192a197817451a251 box17503_4_gram74_run16_eq (box17503_4_gram74_run24_eq)))

def box17503_4_gram74 : Tree 11 := .close 26 0xa21021a99276a974976274a192a197817451a251725121a05187a087708387a175a154a1a25151a85187a984918487a384a1a381
private theorem box17503_4_gram74_checked : box17503_4_gram74.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram72_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram74_run (by decide +kernel)

def box17503_4_gram72 : Tree 11 := .split 1 0x75a1 8 10 (-132287420100098) box17503_4_gram73 box17503_4_gram74
private theorem box17503_4_gram72_checked : box17503_4_gram72.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram70_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram72_run box17503_4_gram72_left_eq box17503_4_gram72_right_eq box17503_4_gram73_checked box17503_4_gram74_checked

def box17503_4_gram70 : Tree 11 := .split 10 0x512050a8a04140314381518384a1a08184318031 1 10 (29759997443728) box17503_4_gram71 box17503_4_gram72
private theorem box17503_4_gram70_checked : box17503_4_gram70.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram68_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram70_run box17503_4_gram70_left_eq box17503_4_gram70_right_eq box17503_4_gram71_checked box17503_4_gram72_checked

def box17503_4_gram68 : Tree 11 := .split 0 0x0 1 8 (171556306646228) box17503_4_gram69 box17503_4_gram70
private theorem box17503_4_gram68_checked : box17503_4_gram68.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram64_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram68_run box17503_4_gram68_left_eq box17503_4_gram68_right_eq box17503_4_gram69_checked box17503_4_gram70_checked

def box17503_4_gram64 : Tree 11 := .split 3 0x75a853a8a285 1 10 (16944069611682) box17503_4_gram65 box17503_4_gram68
private theorem box17503_4_gram64_checked : box17503_4_gram64.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram63_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram64_run box17503_4_gram64_left_eq box17503_4_gram64_right_eq box17503_4_gram65_checked box17503_4_gram68_checked

private def box17503_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram63_right.bind (run row17503Orientation.signs 4 0x518375a853a8a381))).map Grid.toRows)
private def box17503_4_gram75_run0 : Option (Grid 11) := box17503_4_gram75_run0Rows.map Grid.ofRows
private theorem box17503_4_gram75_run0_eq : (box17503_4_gram63_right.bind (run row17503Orientation.signs 4 0x518375a853a8a381)) = box17503_4_gram75_run0 := by decide +kernel

private theorem box17503_4_gram75_run : box17503_4_gram63_right.bind (run row17503Orientation.signs 4 0x518375a853a8a381) = box17503_4_gram75_run0 :=
  box17503_4_gram75_run0_eq

private def box17503_4_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram75_run0 0 0 1 10 (16944069611682) false).map Grid.toRows)
private def box17503_4_gram75_left : Option (Grid 11) := box17503_4_gram75_leftRows.map Grid.ofRows
private theorem box17503_4_gram75_left_eq : splitChild? row17503Orientation.signs box17503_4_gram75_run0 0 0 1 10 (16944069611682) false = box17503_4_gram75_left := by decide +kernel

private def box17503_4_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram75_run0 0 0 1 10 (16944069611682) true).map Grid.toRows)
private def box17503_4_gram75_right : Option (Grid 11) := box17503_4_gram75_rightRows.map Grid.ofRows
private theorem box17503_4_gram75_right_eq : splitChild? row17503Orientation.signs box17503_4_gram75_run0 0 0 1 10 (16944069611682) true = box17503_4_gram75_right := by decide +kernel

private def box17503_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram75_left.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a98081a7a1875187a0879276a28572859184a083708387a175a184a182a1a871a371a2519041873171a851a881a787a3a381))).map Grid.toRows)
private def box17503_4_gram76_run0 : Option (Grid 11) := box17503_4_gram76_run0Rows.map Grid.ofRows
private theorem box17503_4_gram76_run0_eq : (box17503_4_gram75_left.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a98081a7a1875187a0879276a28572859184a083708387a175a184a182a1a871a371a2519041873171a851a881a787a3a381)) = box17503_4_gram76_run0 := by decide +kernel

private def box17503_4_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram76_run0.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a98081a7a1875187a0879276a28572859184a083708387a175a184a182a1a871a371))).map Grid.toRows)
private def box17503_4_gram76_run8 : Option (Grid 11) := box17503_4_gram76_run8Rows.map Grid.ofRows
private theorem box17503_4_gram76_run8_eq : (box17503_4_gram76_run0.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a98081a7a1875187a0879276a28572859184a083708387a175a184a182a1a871a371)) = box17503_4_gram76_run8 := by decide +kernel

private def box17503_4_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram76_run8.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a98081a7a1875187a0879276a28572859184))).map Grid.toRows)
private def box17503_4_gram76_run16 : Option (Grid 11) := box17503_4_gram76_run16Rows.map Grid.ofRows
private theorem box17503_4_gram76_run16_eq : (box17503_4_gram76_run8.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a98081a7a1875187a0879276a28572859184)) = box17503_4_gram76_run16 := by decide +kernel

private def box17503_4_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram76_run16.bind (run row17503Orientation.signs 7 0x976292a172a19781a25121a0a980))).map Grid.toRows)
private def box17503_4_gram76_run24 : Option (Grid 11) := box17503_4_gram76_run24Rows.map Grid.ofRows
private theorem box17503_4_gram76_run24_eq : (box17503_4_gram76_run16.bind (run row17503Orientation.signs 7 0x976292a172a19781a25121a0a980)) = box17503_4_gram76_run24 := by decide +kernel

private theorem box17503_4_gram76_run : box17503_4_gram75_left.bind (run row17503Orientation.signs 31 0x976292a172a19781a25121a0a98081a7a1875187a0879276a28572859184a083708387a175a184a182a1a871a371a2519041873171a851a881a787a3a381) = box17503_4_gram76_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x976292a172a19781a25121a0a98081a7a1875187a0879276a28572859184a083708387a175a184a182a1a871a371a2519041873171a851a881a787a3a381 box17503_4_gram76_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x976292a172a19781a25121a0a98081a7a1875187a0879276a28572859184a083708387a175a184a182a1a871a371 box17503_4_gram76_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x976292a172a19781a25121a0a98081a7a1875187a0879276a28572859184 box17503_4_gram76_run16_eq (box17503_4_gram76_run24_eq)))

def box17503_4_gram76 : Tree 11 := .close 31 0x976292a172a19781a25121a0a98081a7a1875187a0879276a28572859184a083708387a175a184a182a1a871a371a2519041873171a851a881a787a3a381
private theorem box17503_4_gram76_checked : box17503_4_gram76.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram75_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram76_run (by decide +kernel)

private def box17503_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram75_right.bind (run row17503Orientation.signs 6 0x75a1518353a851a884a1a381))).map Grid.toRows)
private def box17503_4_gram77_run0 : Option (Grid 11) := box17503_4_gram77_run0Rows.map Grid.ofRows
private theorem box17503_4_gram77_run0_eq : (box17503_4_gram75_right.bind (run row17503Orientation.signs 6 0x75a1518353a851a884a1a381)) = box17503_4_gram77_run0 := by decide +kernel

private theorem box17503_4_gram77_run : box17503_4_gram75_right.bind (run row17503Orientation.signs 6 0x75a1518353a851a884a1a381) = box17503_4_gram77_run0 :=
  box17503_4_gram77_run0_eq

private def box17503_4_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram77_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram77_left : Option (Grid 11) := box17503_4_gram77_leftRows.map Grid.ofRows
private theorem box17503_4_gram77_left_eq : splitChild? row17503Orientation.signs box17503_4_gram77_run0 0 0 1 8 (171556306646228) false = box17503_4_gram77_left := by decide +kernel

private def box17503_4_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram77_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram77_right : Option (Grid 11) := box17503_4_gram77_rightRows.map Grid.ofRows
private theorem box17503_4_gram77_right_eq : splitChild? row17503Orientation.signs box17503_4_gram77_run0 0 0 1 8 (171556306646228) true = box17503_4_gram77_right := by decide +kernel

private def box17503_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram77_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0a980a1875187a08742969276a2857285708387a175a154a182a19781a251873171a851a887a391835183a381))).map Grid.toRows)
private def box17503_4_gram78_run0 : Option (Grid 11) := box17503_4_gram78_run0Rows.map Grid.ofRows
private theorem box17503_4_gram78_run0_eq : (box17503_4_gram77_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0a980a1875187a08742969276a2857285708387a175a154a182a19781a251873171a851a887a391835183a381)) = box17503_4_gram78_run0 := by decide +kernel

private def box17503_4_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram78_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0a980a1875187a08742969276a2857285708387a175a154a182a19781))).map Grid.toRows)
private def box17503_4_gram78_run8 : Option (Grid 11) := box17503_4_gram78_run8Rows.map Grid.ofRows
private theorem box17503_4_gram78_run8_eq : (box17503_4_gram78_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0a980a1875187a08742969276a2857285708387a175a154a182a19781)) = box17503_4_gram78_run8 := by decide +kernel

private def box17503_4_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram78_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0a980a1875187a08742969276))).map Grid.toRows)
private def box17503_4_gram78_run16 : Option (Grid 11) := box17503_4_gram78_run16Rows.map Grid.ofRows
private theorem box17503_4_gram78_run16_eq : (box17503_4_gram78_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a0a980a1875187a08742969276)) = box17503_4_gram78_run16 := by decide +kernel

private def box17503_4_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram78_run16.bind (run row17503Orientation.signs 5 0xa94292a142a1a2514251))).map Grid.toRows)
private def box17503_4_gram78_run24 : Option (Grid 11) := box17503_4_gram78_run24Rows.map Grid.ofRows
private theorem box17503_4_gram78_run24_eq : (box17503_4_gram78_run16.bind (run row17503Orientation.signs 5 0xa94292a142a1a2514251)) = box17503_4_gram78_run24 := by decide +kernel

private theorem box17503_4_gram78_run : box17503_4_gram77_left.bind (run row17503Orientation.signs 29 0xa94292a142a1a2514251a92121a0a980a1875187a08742969276a2857285708387a175a154a182a19781a251873171a851a887a391835183a381) = box17503_4_gram78_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa94292a142a1a2514251a92121a0a980a1875187a08742969276a2857285708387a175a154a182a19781a251873171a851a887a391835183a381 box17503_4_gram78_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa94292a142a1a2514251a92121a0a980a1875187a08742969276a2857285708387a175a154a182a19781 box17503_4_gram78_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa94292a142a1a2514251a92121a0a980a1875187a08742969276 box17503_4_gram78_run16_eq (box17503_4_gram78_run24_eq)))

def box17503_4_gram78 : Tree 11 := .close 29 0xa94292a142a1a2514251a92121a0a980a1875187a08742969276a2857285708387a175a154a182a19781a251873171a851a887a391835183a381
private theorem box17503_4_gram78_checked : box17503_4_gram78.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram77_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram78_run (by decide +kernel)

private def box17503_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram77_right.bind (run row17503Orientation.signs 8 0x97a4976292a1a251a92121a0a980927697a474a172a17451a251904121a05187a087708387a175a154a1a081a251a041403151a8518787a3a381438184318031))).map Grid.toRows)
private def box17503_4_gram79_run0 : Option (Grid 11) := box17503_4_gram79_run0Rows.map Grid.ofRows
private theorem box17503_4_gram79_run0_eq : (box17503_4_gram77_right.bind (run row17503Orientation.signs 8 0x97a4976292a1a251a92121a0a980927697a474a172a17451a251904121a05187a087708387a175a154a1a081a251a041403151a8518787a3a381438184318031)) = box17503_4_gram79_run0 := by decide +kernel

private def box17503_4_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram79_run0.bind (run row17503Orientation.signs 8 0x97a4976292a1a251a92121a0a980927697a474a172a17451a251904121a05187a087708387a175a154a1a081a251a041))).map Grid.toRows)
private def box17503_4_gram79_run8 : Option (Grid 11) := box17503_4_gram79_run8Rows.map Grid.ofRows
private theorem box17503_4_gram79_run8_eq : (box17503_4_gram79_run0.bind (run row17503Orientation.signs 8 0x97a4976292a1a251a92121a0a980927697a474a172a17451a251904121a05187a087708387a175a154a1a081a251a041)) = box17503_4_gram79_run8 := by decide +kernel

private def box17503_4_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram79_run8.bind (run row17503Orientation.signs 8 0x97a4976292a1a251a92121a0a980927697a474a172a17451a251904121a05187))).map Grid.toRows)
private def box17503_4_gram79_run16 : Option (Grid 11) := box17503_4_gram79_run16Rows.map Grid.ofRows
private theorem box17503_4_gram79_run16_eq : (box17503_4_gram79_run8.bind (run row17503Orientation.signs 8 0x97a4976292a1a251a92121a0a980927697a474a172a17451a251904121a05187)) = box17503_4_gram79_run16 := by decide +kernel

private def box17503_4_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram79_run16.bind (run row17503Orientation.signs 8 0x97a4976292a1a251a92121a0a9809276))).map Grid.toRows)
private def box17503_4_gram79_run24 : Option (Grid 11) := box17503_4_gram79_run24Rows.map Grid.ofRows
private theorem box17503_4_gram79_run24_eq : (box17503_4_gram79_run16.bind (run row17503Orientation.signs 8 0x97a4976292a1a251a92121a0a9809276)) = box17503_4_gram79_run24 := by decide +kernel

private theorem box17503_4_gram79_run : box17503_4_gram77_right.bind (run row17503Orientation.signs 32 0x97a4976292a1a251a92121a0a980927697a474a172a17451a251904121a05187a087708387a175a154a1a081a251a041403151a8518787a3a381438184318031) = box17503_4_gram79_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x97a4976292a1a251a92121a0a980927697a474a172a17451a251904121a05187a087708387a175a154a1a081a251a041403151a8518787a3a381438184318031 box17503_4_gram79_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x97a4976292a1a251a92121a0a980927697a474a172a17451a251904121a05187a087708387a175a154a1a081a251a041 box17503_4_gram79_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x97a4976292a1a251a92121a0a980927697a474a172a17451a251904121a05187 box17503_4_gram79_run16_eq (box17503_4_gram79_run24_eq)))

def box17503_4_gram79 : Tree 11 := .close 32 0x97a4976292a1a251a92121a0a980927697a474a172a17451a251904121a05187a087708387a175a154a1a081a251a041403151a8518787a3a381438184318031
private theorem box17503_4_gram79_checked : box17503_4_gram79.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram77_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram79_run (by decide +kernel)

def box17503_4_gram77 : Tree 11 := .split 6 0x75a1518353a851a884a1a381 1 8 (171556306646228) box17503_4_gram78 box17503_4_gram79
private theorem box17503_4_gram77_checked : box17503_4_gram77.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram75_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram77_run box17503_4_gram77_left_eq box17503_4_gram77_right_eq box17503_4_gram78_checked box17503_4_gram79_checked

def box17503_4_gram75 : Tree 11 := .split 4 0x518375a853a8a381 1 10 (16944069611682) box17503_4_gram76 box17503_4_gram77
private theorem box17503_4_gram75_checked : box17503_4_gram75.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram63_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram75_run box17503_4_gram75_left_eq box17503_4_gram75_right_eq box17503_4_gram76_checked box17503_4_gram77_checked

def box17503_4_gram63 : Tree 11 := .split 1 0x8431 8 10 (-119471492268052) box17503_4_gram64 box17503_4_gram75
private theorem box17503_4_gram63_checked : box17503_4_gram63.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram59_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram63_run box17503_4_gram63_left_eq box17503_4_gram63_right_eq box17503_4_gram64_checked box17503_4_gram75_checked

def box17503_4_gram59 : Tree 11 := .split 0 0x0 1 8 (146745554032128) box17503_4_gram60 box17503_4_gram63
theorem box17503_4_gram59_checked : box17503_4_gram59.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram59_run box17503_4_gram59_left_eq box17503_4_gram59_right_eq box17503_4_gram60_checked box17503_4_gram63_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
