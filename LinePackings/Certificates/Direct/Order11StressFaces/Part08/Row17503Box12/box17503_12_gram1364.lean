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
private theorem box17503_12_gram1364_run : box17503_12_gram1350_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1350_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1350_right

private def box17503_12_gram1364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1350_right 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1364_left : Option (Grid 11) := box17503_12_gram1364_leftRows.map Grid.ofRows
private theorem box17503_12_gram1364_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1350_right 0 0 1 8 (187740317091245) false = box17503_12_gram1364_left := by decide +kernel

private def box17503_12_gram1364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1350_right 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1364_right : Option (Grid 11) := box17503_12_gram1364_rightRows.map Grid.ofRows
private theorem box17503_12_gram1364_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1350_right 0 0 1 8 (187740317091245) true = box17503_12_gram1364_right := by decide +kernel

private def box17503_12_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1364_left.bind (run row17503Orientation.signs 4 0x9031a083a3818031))).map Grid.toRows)
private def box17503_12_gram1365_run0 : Option (Grid 11) := box17503_12_gram1365_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1365_run0_eq : (box17503_12_gram1364_left.bind (run row17503Orientation.signs 4 0x9031a083a3818031)) = box17503_12_gram1365_run0 := by decide +kernel

private theorem box17503_12_gram1365_run : box17503_12_gram1364_left.bind (run row17503Orientation.signs 4 0x9031a083a3818031) = box17503_12_gram1365_run0 :=
  box17503_12_gram1365_run0_eq

private def box17503_12_gram1365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1365_run0 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1365_left : Option (Grid 11) := box17503_12_gram1365_leftRows.map Grid.ofRows
private theorem box17503_12_gram1365_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1365_run0 0 0 1 10 (119029551451253) false = box17503_12_gram1365_left := by decide +kernel

private def box17503_12_gram1365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1365_run0 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1365_right : Option (Grid 11) := box17503_12_gram1365_rightRows.map Grid.ofRows
private theorem box17503_12_gram1365_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1365_run0 0 0 1 10 (119029551451253) true = box17503_12_gram1365_right := by decide +kernel

private def box17503_12_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1365_left.bind (run row17503Orientation.signs 8 0xa25121a093a8a943954397a1a25121a093a8a94375a154a14381a25193a853a851a8918484a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1366_run0 : Option (Grid 11) := box17503_12_gram1366_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1366_run0_eq : (box17503_12_gram1365_left.bind (run row17503Orientation.signs 8 0xa25121a093a8a943954397a1a25121a093a8a94375a154a14381a25193a853a851a8918484a1a381a081a941)) = box17503_12_gram1366_run0 := by decide +kernel

private def box17503_12_gram1366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1366_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943954397a1a25121a093a8a94375a154a14381a251))).map Grid.toRows)
private def box17503_12_gram1366_run8 : Option (Grid 11) := box17503_12_gram1366_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1366_run8_eq : (box17503_12_gram1366_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943954397a1a25121a093a8a94375a154a14381a251)) = box17503_12_gram1366_run8 := by decide +kernel

private def box17503_12_gram1366_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1366_run8.bind (run row17503Orientation.signs 6 0xa25121a093a8a943954397a1))).map Grid.toRows)
private def box17503_12_gram1366_run16 : Option (Grid 11) := box17503_12_gram1366_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1366_run16_eq : (box17503_12_gram1366_run8.bind (run row17503Orientation.signs 6 0xa25121a093a8a943954397a1)) = box17503_12_gram1366_run16 := by decide +kernel

private theorem box17503_12_gram1366_run : box17503_12_gram1365_left.bind (run row17503Orientation.signs 22 0xa25121a093a8a943954397a1a25121a093a8a94375a154a14381a25193a853a851a8918484a1a381a081a941) = box17503_12_gram1366_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa25121a093a8a943954397a1a25121a093a8a94375a154a14381a25193a853a851a8918484a1a381a081a941 box17503_12_gram1366_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa25121a093a8a943954397a1a25121a093a8a94375a154a14381a251 box17503_12_gram1366_run8_eq (box17503_12_gram1366_run16_eq))

private def box17503_12_gram1366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1366_run16 0 0 8 10 (-81748122988008) false).map Grid.toRows)
private def box17503_12_gram1366_left : Option (Grid 11) := box17503_12_gram1366_leftRows.map Grid.ofRows
private theorem box17503_12_gram1366_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1366_run16 0 0 8 10 (-81748122988008) false = box17503_12_gram1366_left := by decide +kernel

private def box17503_12_gram1366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1366_run16 0 0 8 10 (-81748122988008) true).map Grid.toRows)
private def box17503_12_gram1366_right : Option (Grid 11) := box17503_12_gram1366_rightRows.map Grid.ofRows
private theorem box17503_12_gram1366_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1366_run16 0 0 8 10 (-81748122988008) true = box17503_12_gram1366_right := by decide +kernel

private def box17503_12_gram1367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1366_left.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321032a921a993a89276a943905292a14381a2517251502121a097a895a893a891a851a850a89184908487a3a94387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1367_run0 : Option (Grid 11) := box17503_12_gram1367_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1367_run0_eq : (box17503_12_gram1366_left.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321032a921a993a89276a943905292a14381a2517251502121a097a895a893a891a851a850a89184908487a3a94387a184a140a1a381a081a25121a0)) = box17503_12_gram1367_run0 := by decide +kernel

private def box17503_12_gram1367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1367_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321032a921a993a89276a943905292a14381a2517251502121a097a895a893a891a851a850a89184908487a3))).map Grid.toRows)
private def box17503_12_gram1367_run8 : Option (Grid 11) := box17503_12_gram1367_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1367_run8_eq : (box17503_12_gram1367_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321032a921a993a89276a943905292a14381a2517251502121a097a895a893a891a851a850a89184908487a3)) = box17503_12_gram1367_run8 := by decide +kernel

private def box17503_12_gram1367_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1367_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321032a921a993a89276a943905292a14381a2517251502121a097a8))).map Grid.toRows)
private def box17503_12_gram1367_run16 : Option (Grid 11) := box17503_12_gram1367_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1367_run16_eq : (box17503_12_gram1367_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321032a921a993a89276a943905292a14381a2517251502121a097a8)) = box17503_12_gram1367_run16 := by decide +kernel

private def box17503_12_gram1367_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1367_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321032a921a993a89276a943))).map Grid.toRows)
private def box17503_12_gram1367_run24 : Option (Grid 11) := box17503_12_gram1367_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1367_run24_eq : (box17503_12_gram1367_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92191802130321032a921a993a89276a943)) = box17503_12_gram1367_run24 := by decide +kernel

private def box17503_12_gram1367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1367_run24.bind (run row17503Orientation.signs 5 0x92a1a291a251a941a921))).map Grid.toRows)
private def box17503_12_gram1367_run32 : Option (Grid 11) := box17503_12_gram1367_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1367_run32_eq : (box17503_12_gram1367_run24.bind (run row17503Orientation.signs 5 0x92a1a291a251a941a921)) = box17503_12_gram1367_run32 := by decide +kernel

private theorem box17503_12_gram1367_run : box17503_12_gram1366_left.bind (run row17503Orientation.signs 37 0x92a1a291a251a941a92191802130321032a921a993a89276a943905292a14381a2517251502121a097a895a893a891a851a850a89184908487a3a94387a184a140a1a381a081a25121a0) = box17503_12_gram1367_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x92a1a291a251a941a92191802130321032a921a993a89276a943905292a14381a2517251502121a097a895a893a891a851a850a89184908487a3a94387a184a140a1a381a081a25121a0 box17503_12_gram1367_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x92a1a291a251a941a92191802130321032a921a993a89276a943905292a14381a2517251502121a097a895a893a891a851a850a89184908487a3 box17503_12_gram1367_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x92a1a291a251a941a92191802130321032a921a993a89276a943905292a14381a2517251502121a097a8 box17503_12_gram1367_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x92a1a291a251a941a92191802130321032a921a993a89276a943 box17503_12_gram1367_run24_eq (box17503_12_gram1367_run32_eq))))

def box17503_12_gram1367 : Tree 11 := .close 37 0x92a1a291a251a941a92191802130321032a921a993a89276a943905292a14381a2517251502121a097a895a893a891a851a850a89184908487a3a94387a184a140a1a381a081a25121a0
private theorem box17503_12_gram1367_checked : box17503_12_gram1367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1366_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1367_run (by decide +kernel)

private def box17503_12_gram1368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1366_right.bind (run row17503Orientation.signs 8 0x429882a7729692768295954354a192a142a14381a2517251425121a097a893a853a851a8918487a3a94387a184a1a381a081))).map Grid.toRows)
private def box17503_12_gram1368_run0 : Option (Grid 11) := box17503_12_gram1368_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1368_run0_eq : (box17503_12_gram1366_right.bind (run row17503Orientation.signs 8 0x429882a7729692768295954354a192a142a14381a2517251425121a097a893a853a851a8918487a3a94387a184a1a381a081)) = box17503_12_gram1368_run0 := by decide +kernel

private def box17503_12_gram1368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1368_run0.bind (run row17503Orientation.signs 8 0x429882a7729692768295954354a192a142a14381a2517251425121a097a893a853a8))).map Grid.toRows)
private def box17503_12_gram1368_run8 : Option (Grid 11) := box17503_12_gram1368_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1368_run8_eq : (box17503_12_gram1368_run0.bind (run row17503Orientation.signs 8 0x429882a7729692768295954354a192a142a14381a2517251425121a097a893a853a8)) = box17503_12_gram1368_run8 := by decide +kernel

private def box17503_12_gram1368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1368_run8.bind (run row17503Orientation.signs 8 0x429882a7729692768295954354a192a142a1))).map Grid.toRows)
private def box17503_12_gram1368_run16 : Option (Grid 11) := box17503_12_gram1368_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1368_run16_eq : (box17503_12_gram1368_run8.bind (run row17503Orientation.signs 8 0x429882a7729692768295954354a192a142a1)) = box17503_12_gram1368_run16 := by decide +kernel

private def box17503_12_gram1368_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1368_run16.bind (run row17503Orientation.signs 1 0x4298))).map Grid.toRows)
private def box17503_12_gram1368_run24 : Option (Grid 11) := box17503_12_gram1368_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1368_run24_eq : (box17503_12_gram1368_run16.bind (run row17503Orientation.signs 1 0x4298)) = box17503_12_gram1368_run24 := by decide +kernel

private theorem box17503_12_gram1368_run : box17503_12_gram1366_right.bind (run row17503Orientation.signs 25 0x429882a7729692768295954354a192a142a14381a2517251425121a097a893a853a851a8918487a3a94387a184a1a381a081) = box17503_12_gram1368_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x429882a7729692768295954354a192a142a14381a2517251425121a097a893a853a851a8918487a3a94387a184a1a381a081 box17503_12_gram1368_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x429882a7729692768295954354a192a142a14381a2517251425121a097a893a853a8 box17503_12_gram1368_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x429882a7729692768295954354a192a142a1 box17503_12_gram1368_run16_eq (box17503_12_gram1368_run24_eq)))

def box17503_12_gram1368 : Tree 11 := .close 25 0x429882a7729692768295954354a192a142a14381a2517251425121a097a893a853a851a8918487a3a94387a184a1a381a081
private theorem box17503_12_gram1368_checked : box17503_12_gram1368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1366_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1368_run (by decide +kernel)

def box17503_12_gram1366 : Tree 11 := .split 22 0xa25121a093a8a943954397a1a25121a093a8a94375a154a14381a25193a853a851a8918484a1a381a081a941 8 10 (-81748122988008) box17503_12_gram1367 box17503_12_gram1368
private theorem box17503_12_gram1366_checked : box17503_12_gram1366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1365_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1366_run box17503_12_gram1366_left_eq box17503_12_gram1366_right_eq box17503_12_gram1367_checked box17503_12_gram1368_checked

private def box17503_12_gram1369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1365_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a943a25121a093a8a943954354a14381a25153a851a891a487a184a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1369_run0 : Option (Grid 11) := box17503_12_gram1369_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1369_run0_eq : (box17503_12_gram1365_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a943a25121a093a8a943954354a14381a25153a851a891a487a184a1a381a081a941)) = box17503_12_gram1369_run0 := by decide +kernel

private def box17503_12_gram1369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1369_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a943a25121a093a8a943954354a14381a251))).map Grid.toRows)
private def box17503_12_gram1369_run8 : Option (Grid 11) := box17503_12_gram1369_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1369_run8_eq : (box17503_12_gram1369_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a943a25121a093a8a943954354a14381a251)) = box17503_12_gram1369_run8 := by decide +kernel

private def box17503_12_gram1369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1369_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a943))).map Grid.toRows)
private def box17503_12_gram1369_run16 : Option (Grid 11) := box17503_12_gram1369_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1369_run16_eq : (box17503_12_gram1369_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a943)) = box17503_12_gram1369_run16 := by decide +kernel

private def box17503_12_gram1369_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1369_run16.bind (run row17503Orientation.signs 6 0xa25121a0a25121a093a8a943))).map Grid.toRows)
private def box17503_12_gram1369_run24 : Option (Grid 11) := box17503_12_gram1369_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1369_run24_eq : (box17503_12_gram1369_run16.bind (run row17503Orientation.signs 6 0xa25121a0a25121a093a8a943)) = box17503_12_gram1369_run24 := by decide +kernel

private theorem box17503_12_gram1369_run : box17503_12_gram1365_right.bind (run row17503Orientation.signs 30 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a943a25121a093a8a943954354a14381a25153a851a891a487a184a1a381a081a941) = box17503_12_gram1369_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a943a25121a093a8a943954354a14381a25153a851a891a487a184a1a381a081a941 box17503_12_gram1369_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a943a25121a093a8a943954354a14381a251 box17503_12_gram1369_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a943 box17503_12_gram1369_run16_eq (box17503_12_gram1369_run24_eq)))

private def box17503_12_gram1369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1369_run24 0 0 8 10 (-81748122988008) false).map Grid.toRows)
private def box17503_12_gram1369_left : Option (Grid 11) := box17503_12_gram1369_leftRows.map Grid.ofRows
private theorem box17503_12_gram1369_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1369_run24 0 0 8 10 (-81748122988008) false = box17503_12_gram1369_left := by decide +kernel

private def box17503_12_gram1369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1369_run24 0 0 8 10 (-81748122988008) true).map Grid.toRows)
private def box17503_12_gram1369_right : Option (Grid 11) := box17503_12_gram1369_rightRows.map Grid.ofRows
private theorem box17503_12_gram1369_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1369_run24 0 0 8 10 (-81748122988008) true = box17503_12_gram1369_right := by decide +kernel

private def box17503_12_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1369_left.bind (run row17503Orientation.signs 8 0x321021a4429392a1a2512130321032a993a8a2514251a941918021303210905292a1a251325150212130321095a8a9434381325121a093a853a891a851a850a89084a94384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1370_run0 : Option (Grid 11) := box17503_12_gram1370_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1370_run0_eq : (box17503_12_gram1369_left.bind (run row17503Orientation.signs 8 0x321021a4429392a1a2512130321032a993a8a2514251a941918021303210905292a1a251325150212130321095a8a9434381325121a093a853a891a851a850a89084a94384a140a1a381a081)) = box17503_12_gram1370_run0 := by decide +kernel

private def box17503_12_gram1370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1370_run0.bind (run row17503Orientation.signs 8 0x321021a4429392a1a2512130321032a993a8a2514251a941918021303210905292a1a251325150212130321095a8a9434381325121a093a853a891a8))).map Grid.toRows)
private def box17503_12_gram1370_run8 : Option (Grid 11) := box17503_12_gram1370_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1370_run8_eq : (box17503_12_gram1370_run0.bind (run row17503Orientation.signs 8 0x321021a4429392a1a2512130321032a993a8a2514251a941918021303210905292a1a251325150212130321095a8a9434381325121a093a853a891a8)) = box17503_12_gram1370_run8 := by decide +kernel

private def box17503_12_gram1370_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1370_run8.bind (run row17503Orientation.signs 8 0x321021a4429392a1a2512130321032a993a8a2514251a941918021303210905292a1a2513251502121303210))).map Grid.toRows)
private def box17503_12_gram1370_run16 : Option (Grid 11) := box17503_12_gram1370_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1370_run16_eq : (box17503_12_gram1370_run8.bind (run row17503Orientation.signs 8 0x321021a4429392a1a2512130321032a993a8a2514251a941918021303210905292a1a2513251502121303210)) = box17503_12_gram1370_run16 := by decide +kernel

private def box17503_12_gram1370_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1370_run16.bind (run row17503Orientation.signs 8 0x321021a4429392a1a2512130321032a993a8a2514251a94191802130))).map Grid.toRows)
private def box17503_12_gram1370_run24 : Option (Grid 11) := box17503_12_gram1370_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1370_run24_eq : (box17503_12_gram1370_run16.bind (run row17503Orientation.signs 8 0x321021a4429392a1a2512130321032a993a8a2514251a94191802130)) = box17503_12_gram1370_run24 := by decide +kernel

private def box17503_12_gram1370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1370_run24.bind (run row17503Orientation.signs 6 0x321021a4429392a1a2512130))).map Grid.toRows)
private def box17503_12_gram1370_run32 : Option (Grid 11) := box17503_12_gram1370_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1370_run32_eq : (box17503_12_gram1370_run24.bind (run row17503Orientation.signs 6 0x321021a4429392a1a2512130)) = box17503_12_gram1370_run32 := by decide +kernel

private theorem box17503_12_gram1370_run : box17503_12_gram1369_left.bind (run row17503Orientation.signs 38 0x321021a4429392a1a2512130321032a993a8a2514251a941918021303210905292a1a251325150212130321095a8a9434381325121a093a853a891a851a850a89084a94384a140a1a381a081) = box17503_12_gram1370_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x321021a4429392a1a2512130321032a993a8a2514251a941918021303210905292a1a251325150212130321095a8a9434381325121a093a853a891a851a850a89084a94384a140a1a381a081 box17503_12_gram1370_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x321021a4429392a1a2512130321032a993a8a2514251a941918021303210905292a1a251325150212130321095a8a9434381325121a093a853a891a8 box17503_12_gram1370_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x321021a4429392a1a2512130321032a993a8a2514251a941918021303210905292a1a2513251502121303210 box17503_12_gram1370_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x321021a4429392a1a2512130321032a993a8a2514251a94191802130 box17503_12_gram1370_run24_eq (box17503_12_gram1370_run32_eq))))

def box17503_12_gram1370 : Tree 11 := .close 38 0x321021a4429392a1a2512130321032a993a8a2514251a941918021303210905292a1a251325150212130321095a8a9434381325121a093a853a891a851a850a89084a94384a140a1a381a081
private theorem box17503_12_gram1370_checked : box17503_12_gram1370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1369_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1370_run (by decide +kernel)

private def box17503_12_gram1371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1369_right.bind (run row17503Orientation.signs 8 0x8321328082402130321082a932a921a9a2984298927682a5829592a1a25172514251a94121a0918097a895a8a9439043905275a192a14381a251502121a095a893a891a851a850a8918487a3a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1371_run0 : Option (Grid 11) := box17503_12_gram1371_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1371_run0_eq : (box17503_12_gram1369_right.bind (run row17503Orientation.signs 8 0x8321328082402130321082a932a921a9a2984298927682a5829592a1a25172514251a94121a0918097a895a8a9439043905275a192a14381a251502121a095a893a891a851a850a8918487a3a94384a140a1a381a081a25121a0)) = box17503_12_gram1371_run0 := by decide +kernel

private def box17503_12_gram1371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1371_run0.bind (run row17503Orientation.signs 8 0x8321328082402130321082a932a921a9a2984298927682a5829592a1a25172514251a94121a0918097a895a8a9439043905275a192a14381a251502121a095a893a891a851a850a89184))).map Grid.toRows)
private def box17503_12_gram1371_run8 : Option (Grid 11) := box17503_12_gram1371_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1371_run8_eq : (box17503_12_gram1371_run0.bind (run row17503Orientation.signs 8 0x8321328082402130321082a932a921a9a2984298927682a5829592a1a25172514251a94121a0918097a895a8a9439043905275a192a14381a251502121a095a893a891a851a850a89184)) = box17503_12_gram1371_run8 := by decide +kernel

private def box17503_12_gram1371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1371_run8.bind (run row17503Orientation.signs 8 0x8321328082402130321082a932a921a9a2984298927682a5829592a1a25172514251a94121a0918097a895a8a9439043905275a192a14381a251))).map Grid.toRows)
private def box17503_12_gram1371_run16 : Option (Grid 11) := box17503_12_gram1371_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1371_run16_eq : (box17503_12_gram1371_run8.bind (run row17503Orientation.signs 8 0x8321328082402130321082a932a921a9a2984298927682a5829592a1a25172514251a94121a0918097a895a8a9439043905275a192a14381a251)) = box17503_12_gram1371_run16 := by decide +kernel

private def box17503_12_gram1371_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1371_run16.bind (run row17503Orientation.signs 8 0x8321328082402130321082a932a921a9a2984298927682a5829592a1a25172514251a94121a0918097a8))).map Grid.toRows)
private def box17503_12_gram1371_run24 : Option (Grid 11) := box17503_12_gram1371_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1371_run24_eq : (box17503_12_gram1371_run16.bind (run row17503Orientation.signs 8 0x8321328082402130321082a932a921a9a2984298927682a5829592a1a25172514251a94121a0918097a8)) = box17503_12_gram1371_run24 := by decide +kernel

private def box17503_12_gram1371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1371_run24.bind (run row17503Orientation.signs 8 0x8321328082402130321082a932a921a9a2984298927682a58295))).map Grid.toRows)
private def box17503_12_gram1371_run32 : Option (Grid 11) := box17503_12_gram1371_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1371_run32_eq : (box17503_12_gram1371_run24.bind (run row17503Orientation.signs 8 0x8321328082402130321082a932a921a9a2984298927682a58295)) = box17503_12_gram1371_run32 := by decide +kernel

private def box17503_12_gram1371_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1371_run32.bind (run row17503Orientation.signs 5 0x83213280824021303210))).map Grid.toRows)
private def box17503_12_gram1371_run40 : Option (Grid 11) := box17503_12_gram1371_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1371_run40_eq : (box17503_12_gram1371_run32.bind (run row17503Orientation.signs 5 0x83213280824021303210)) = box17503_12_gram1371_run40 := by decide +kernel

private theorem box17503_12_gram1371_run : box17503_12_gram1369_right.bind (run row17503Orientation.signs 45 0x8321328082402130321082a932a921a9a2984298927682a5829592a1a25172514251a94121a0918097a895a8a9439043905275a192a14381a251502121a095a893a891a851a850a8918487a3a94384a140a1a381a081a25121a0) = box17503_12_gram1371_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x8321328082402130321082a932a921a9a2984298927682a5829592a1a25172514251a94121a0918097a895a8a9439043905275a192a14381a251502121a095a893a891a851a850a8918487a3a94384a140a1a381a081a25121a0 box17503_12_gram1371_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x8321328082402130321082a932a921a9a2984298927682a5829592a1a25172514251a94121a0918097a895a8a9439043905275a192a14381a251502121a095a893a891a851a850a89184 box17503_12_gram1371_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x8321328082402130321082a932a921a9a2984298927682a5829592a1a25172514251a94121a0918097a895a8a9439043905275a192a14381a251 box17503_12_gram1371_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x8321328082402130321082a932a921a9a2984298927682a5829592a1a25172514251a94121a0918097a8 box17503_12_gram1371_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x8321328082402130321082a932a921a9a2984298927682a58295 box17503_12_gram1371_run32_eq (box17503_12_gram1371_run40_eq)))))

def box17503_12_gram1371 : Tree 11 := .close 45 0x8321328082402130321082a932a921a9a2984298927682a5829592a1a25172514251a94121a0918097a895a8a9439043905275a192a14381a251502121a095a893a891a851a850a8918487a3a94384a140a1a381a081a25121a0
private theorem box17503_12_gram1371_checked : box17503_12_gram1371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1369_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1371_run (by decide +kernel)

def box17503_12_gram1369 : Tree 11 := .split 30 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a093a8a943a25121a093a8a943954354a14381a25153a851a891a487a184a1a381a081a941 8 10 (-81748122988008) box17503_12_gram1370 box17503_12_gram1371
private theorem box17503_12_gram1369_checked : box17503_12_gram1369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1365_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1369_run box17503_12_gram1369_left_eq box17503_12_gram1369_right_eq box17503_12_gram1370_checked box17503_12_gram1371_checked

def box17503_12_gram1365 : Tree 11 := .split 4 0x9031a083a3818031 1 10 (119029551451253) box17503_12_gram1366 box17503_12_gram1369
private theorem box17503_12_gram1365_checked : box17503_12_gram1365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1364_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1365_run box17503_12_gram1365_left_eq box17503_12_gram1365_right_eq box17503_12_gram1366_checked box17503_12_gram1369_checked

private def box17503_12_gram1372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1364_right.bind (run row17503Orientation.signs 8 0x74519543504354a1403153a851a8a381938143818031))).map Grid.toRows)
private def box17503_12_gram1372_run0 : Option (Grid 11) := box17503_12_gram1372_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1372_run0_eq : (box17503_12_gram1364_right.bind (run row17503Orientation.signs 8 0x74519543504354a1403153a851a8a381938143818031)) = box17503_12_gram1372_run0 := by decide +kernel

private def box17503_12_gram1372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1372_run0.bind (run row17503Orientation.signs 3 0x745195435043))).map Grid.toRows)
private def box17503_12_gram1372_run8 : Option (Grid 11) := box17503_12_gram1372_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1372_run8_eq : (box17503_12_gram1372_run0.bind (run row17503Orientation.signs 3 0x745195435043)) = box17503_12_gram1372_run8 := by decide +kernel

private theorem box17503_12_gram1372_run : box17503_12_gram1364_right.bind (run row17503Orientation.signs 11 0x74519543504354a1403153a851a8a381938143818031) = box17503_12_gram1372_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x74519543504354a1403153a851a8a381938143818031 box17503_12_gram1372_run0_eq (box17503_12_gram1372_run8_eq)

private def box17503_12_gram1372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1372_run8 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1372_left : Option (Grid 11) := box17503_12_gram1372_leftRows.map Grid.ofRows
private theorem box17503_12_gram1372_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1372_run8 0 0 1 10 (119029551451253) false = box17503_12_gram1372_left := by decide +kernel

private def box17503_12_gram1372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1372_run8 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1372_right : Option (Grid 11) := box17503_12_gram1372_rightRows.map Grid.ofRows
private theorem box17503_12_gram1372_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1372_run8 0 0 1 10 (119029551451253) true = box17503_12_gram1372_right := by decide +kernel

private def box17503_12_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1372_left.bind (run row17503Orientation.signs 7 0xa251a0414031438151a884a174a1))).map Grid.toRows)
private def box17503_12_gram1373_run0 : Option (Grid 11) := box17503_12_gram1373_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1373_run0_eq : (box17503_12_gram1372_left.bind (run row17503Orientation.signs 7 0xa251a0414031438151a884a174a1)) = box17503_12_gram1373_run0 := by decide +kernel

private theorem box17503_12_gram1373_run : box17503_12_gram1372_left.bind (run row17503Orientation.signs 7 0xa251a0414031438151a884a174a1) = box17503_12_gram1373_run0 :=
  box17503_12_gram1373_run0_eq

private def box17503_12_gram1373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1373_run0 0 0 8 10 (-81748122988008) false).map Grid.toRows)
private def box17503_12_gram1373_left : Option (Grid 11) := box17503_12_gram1373_leftRows.map Grid.ofRows
private theorem box17503_12_gram1373_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1373_run0 0 0 8 10 (-81748122988008) false = box17503_12_gram1373_left := by decide +kernel

private def box17503_12_gram1373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1373_run0 0 0 8 10 (-81748122988008) true).map Grid.toRows)
private def box17503_12_gram1373_right : Option (Grid 11) := box17503_12_gram1373_rightRows.map Grid.ofRows
private theorem box17503_12_gram1373_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1373_run0 0 0 8 10 (-81748122988008) true = box17503_12_gram1373_right := by decide +kernel

private def box17503_12_gram1374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1373_left.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251328082302130321082a9a2853254429392a1a251823121303210325121303210325121303210325121a0a25121a0a2854251a0414031829592a14351a25121a095a893a854a1a251a94121a053a891a851a8a381a081))).map Grid.toRows)
private def box17503_12_gram1374_run0 : Option (Grid 11) := box17503_12_gram1374_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1374_run0_eq : (box17503_12_gram1373_left.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251328082302130321082a9a2853254429392a1a251823121303210325121303210325121303210325121a0a25121a0a2854251a0414031829592a14351a25121a095a893a854a1a251a94121a053a891a851a8a381a081)) = box17503_12_gram1374_run0 := by decide +kernel

private def box17503_12_gram1374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1374_run0.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251328082302130321082a9a2853254429392a1a251823121303210325121303210325121303210325121a0a25121a0a2854251a0414031829592a14351a25121a095a893a854a1))).map Grid.toRows)
private def box17503_12_gram1374_run8 : Option (Grid 11) := box17503_12_gram1374_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1374_run8_eq : (box17503_12_gram1374_run0.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251328082302130321082a9a2853254429392a1a251823121303210325121303210325121303210325121a0a25121a0a2854251a0414031829592a14351a25121a095a893a854a1)) = box17503_12_gram1374_run8 := by decide +kernel

private def box17503_12_gram1374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1374_run8.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251328082302130321082a9a2853254429392a1a251823121303210325121303210325121303210325121a0a25121a0a2854251a0414031))).map Grid.toRows)
private def box17503_12_gram1374_run16 : Option (Grid 11) := box17503_12_gram1374_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1374_run16_eq : (box17503_12_gram1374_run8.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251328082302130321082a9a2853254429392a1a251823121303210325121303210325121303210325121a0a25121a0a2854251a0414031)) = box17503_12_gram1374_run16 := by decide +kernel

private def box17503_12_gram1374_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1374_run16.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251328082302130321082a9a2853254429392a1a251823121303210325121303210325121303210))).map Grid.toRows)
private def box17503_12_gram1374_run24 : Option (Grid 11) := box17503_12_gram1374_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1374_run24_eq : (box17503_12_gram1374_run16.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251328082302130321082a9a2853254429392a1a251823121303210325121303210325121303210)) = box17503_12_gram1374_run24 := by decide +kernel

private def box17503_12_gram1374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1374_run24.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251328082302130321082a9a2853254429392a1a2518231))).map Grid.toRows)
private def box17503_12_gram1374_run32 : Option (Grid 11) := box17503_12_gram1374_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1374_run32_eq : (box17503_12_gram1374_run24.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251328082302130321082a9a2853254429392a1a2518231)) = box17503_12_gram1374_run32 := by decide +kernel

private def box17503_12_gram1374_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1374_run32.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251328082302130))).map Grid.toRows)
private def box17503_12_gram1374_run40 : Option (Grid 11) := box17503_12_gram1374_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1374_run40_eq : (box17503_12_gram1374_run32.bind (run row17503Orientation.signs 8 0x9642643292a142a1a251328082302130)) = box17503_12_gram1374_run40 := by decide +kernel

private theorem box17503_12_gram1374_run : box17503_12_gram1373_left.bind (run row17503Orientation.signs 48 0x9642643292a142a1a251328082302130321082a9a2853254429392a1a251823121303210325121303210325121303210325121a0a25121a0a2854251a0414031829592a14351a25121a095a893a854a1a251a94121a053a891a851a8a381a081) = box17503_12_gram1374_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x9642643292a142a1a251328082302130321082a9a2853254429392a1a251823121303210325121303210325121303210325121a0a25121a0a2854251a0414031829592a14351a25121a095a893a854a1a251a94121a053a891a851a8a381a081 box17503_12_gram1374_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x9642643292a142a1a251328082302130321082a9a2853254429392a1a251823121303210325121303210325121303210325121a0a25121a0a2854251a0414031829592a14351a25121a095a893a854a1 box17503_12_gram1374_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x9642643292a142a1a251328082302130321082a9a2853254429392a1a251823121303210325121303210325121303210325121a0a25121a0a2854251a0414031 box17503_12_gram1374_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x9642643292a142a1a251328082302130321082a9a2853254429392a1a251823121303210325121303210325121303210 box17503_12_gram1374_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x9642643292a142a1a251328082302130321082a9a2853254429392a1a2518231 box17503_12_gram1374_run32_eq (box17503_12_gram1374_run40_eq)))))

def box17503_12_gram1374 : Tree 11 := .close 48 0x9642643292a142a1a251328082302130321082a9a2853254429392a1a251823121303210325121303210325121303210325121a0a25121a0a2854251a0414031829592a14351a25121a095a893a854a1a251a94121a053a891a851a8a381a081
private theorem box17503_12_gram1374_checked : box17503_12_gram1374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1373_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1374_run (by decide +kernel)

private def box17503_12_gram1375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1373_right.bind (run row17503Orientation.signs 8 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130321064a9325121303210325121303210325121303210325121a093a88295a285a943a25121a095a893a88295a94392a14351a25121a095a893a875a154a1a251a94121a053a891a851a884a1a381a081))).map Grid.toRows)
private def box17503_12_gram1375_run0 : Option (Grid 11) := box17503_12_gram1375_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1375_run0_eq : (box17503_12_gram1373_right.bind (run row17503Orientation.signs 8 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130321064a9325121303210325121303210325121303210325121a093a88295a285a943a25121a095a893a88295a94392a14351a25121a095a893a875a154a1a251a94121a053a891a851a884a1a381a081)) = box17503_12_gram1375_run0 := by decide +kernel

private def box17503_12_gram1375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1375_run0.bind (run row17503Orientation.signs 8 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130321064a9325121303210325121303210325121303210325121a093a88295a285a943a25121a095a893a88295a94392a14351a25121a095a893a875a154a1a251))).map Grid.toRows)
private def box17503_12_gram1375_run8 : Option (Grid 11) := box17503_12_gram1375_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1375_run8_eq : (box17503_12_gram1375_run0.bind (run row17503Orientation.signs 8 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130321064a9325121303210325121303210325121303210325121a093a88295a285a943a25121a095a893a88295a94392a14351a25121a095a893a875a154a1a251)) = box17503_12_gram1375_run8 := by decide +kernel

private def box17503_12_gram1375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1375_run8.bind (run row17503Orientation.signs 8 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130321064a9325121303210325121303210325121303210325121a093a88295a285a943a25121a095a893a88295a94392a1))).map Grid.toRows)
private def box17503_12_gram1375_run16 : Option (Grid 11) := box17503_12_gram1375_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1375_run16_eq : (box17503_12_gram1375_run8.bind (run row17503Orientation.signs 8 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130321064a9325121303210325121303210325121303210325121a093a88295a285a943a25121a095a893a88295a94392a1)) = box17503_12_gram1375_run16 := by decide +kernel

private def box17503_12_gram1375_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1375_run16.bind (run row17503Orientation.signs 8 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130321064a9325121303210325121303210325121303210325121a093a88295a285))).map Grid.toRows)
private def box17503_12_gram1375_run24 : Option (Grid 11) := box17503_12_gram1375_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1375_run24_eq : (box17503_12_gram1375_run16.bind (run row17503Orientation.signs 8 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130321064a9325121303210325121303210325121303210325121a093a88295a285)) = box17503_12_gram1375_run24 := by decide +kernel

private def box17503_12_gram1375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1375_run24.bind (run row17503Orientation.signs 8 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130321064a9325121303210325121303210))).map Grid.toRows)
private def box17503_12_gram1375_run32 : Option (Grid 11) := box17503_12_gram1375_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1375_run32_eq : (box17503_12_gram1375_run24.bind (run row17503Orientation.signs 8 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130321064a9325121303210325121303210)) = box17503_12_gram1375_run32 := by decide +kernel

private def box17503_12_gram1375_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1375_run32.bind (run row17503Orientation.signs 8 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130))).map Grid.toRows)
private def box17503_12_gram1375_run40 : Option (Grid 11) := box17503_12_gram1375_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1375_run40_eq : (box17503_12_gram1375_run32.bind (run row17503Orientation.signs 8 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130)) = box17503_12_gram1375_run40 := by decide +kernel

private def box17503_12_gram1375_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1375_run40.bind (run row17503Orientation.signs 8 0x427672513251213032107296976292a1a251725142513251))).map Grid.toRows)
private def box17503_12_gram1375_run48 : Option (Grid 11) := box17503_12_gram1375_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1375_run48_eq : (box17503_12_gram1375_run40.bind (run row17503Orientation.signs 8 0x427672513251213032107296976292a1a251725142513251)) = box17503_12_gram1375_run48 := by decide +kernel

private def box17503_12_gram1375_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1375_run48.bind (run row17503Orientation.signs 4 0x4276725132512130))).map Grid.toRows)
private def box17503_12_gram1375_run56 : Option (Grid 11) := box17503_12_gram1375_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1375_run56_eq : (box17503_12_gram1375_run48.bind (run row17503Orientation.signs 4 0x4276725132512130)) = box17503_12_gram1375_run56 := by decide +kernel

private theorem box17503_12_gram1375_run : box17503_12_gram1373_right.bind (run row17503Orientation.signs 60 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130321064a9325121303210325121303210325121303210325121a093a88295a285a943a25121a095a893a88295a94392a14351a25121a095a893a875a154a1a251a94121a053a891a851a884a1a381a081) = box17503_12_gram1375_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130321064a9325121303210325121303210325121303210325121a093a88295a285a943a25121a095a893a88295a94392a14351a25121a095a893a875a154a1a251a94121a053a891a851a884a1a381a081 box17503_12_gram1375_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130321064a9325121303210325121303210325121303210325121a093a88295a285a943a25121a095a893a88295a94392a14351a25121a095a893a875a154a1a251 box17503_12_gram1375_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130321064a9325121303210325121303210325121303210325121a093a88295a285a943a25121a095a893a88295a94392a1 box17503_12_gram1375_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130321064a9325121303210325121303210325121303210325121a093a88295a285 box17503_12_gram1375_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130321064a9325121303210325121303210 box17503_12_gram1375_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130 box17503_12_gram1375_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x427672513251213032107296976292a1a251725142513251 box17503_12_gram1375_run48_eq (box17503_12_gram1375_run56_eq)))))))

private def box17503_12_gram1375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1375_run56 0 0 1 8 (193773148439768) false).map Grid.toRows)
private def box17503_12_gram1375_left : Option (Grid 11) := box17503_12_gram1375_leftRows.map Grid.ofRows
private theorem box17503_12_gram1375_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1375_run56 0 0 1 8 (193773148439768) false = box17503_12_gram1375_left := by decide +kernel

private def box17503_12_gram1375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1375_run56 0 0 1 8 (193773148439768) true).map Grid.toRows)
private def box17503_12_gram1375_right : Option (Grid 11) := box17503_12_gram1375_rightRows.map Grid.ofRows
private theorem box17503_12_gram1375_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1375_run56 0 0 1 8 (193773148439768) true = box17503_12_gram1375_right := by decide +kernel

private def box17503_12_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1375_left.bind (run row17503Orientation.signs 8 0x32a772969276325497a34293924342a1a3814381a251725121303210))).map Grid.toRows)
private def box17503_12_gram1376_run0 : Option (Grid 11) := box17503_12_gram1376_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1376_run0_eq : (box17503_12_gram1375_left.bind (run row17503Orientation.signs 8 0x32a772969276325497a34293924342a1a3814381a251725121303210)) = box17503_12_gram1376_run0 := by decide +kernel

private def box17503_12_gram1376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1376_run0.bind (run row17503Orientation.signs 6 0x32a772969276325497a34293))).map Grid.toRows)
private def box17503_12_gram1376_run8 : Option (Grid 11) := box17503_12_gram1376_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1376_run8_eq : (box17503_12_gram1376_run0.bind (run row17503Orientation.signs 6 0x32a772969276325497a34293)) = box17503_12_gram1376_run8 := by decide +kernel

private theorem box17503_12_gram1376_run : box17503_12_gram1375_left.bind (run row17503Orientation.signs 14 0x32a772969276325497a34293924342a1a3814381a251725121303210) = box17503_12_gram1376_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x32a772969276325497a34293924342a1a3814381a251725121303210 box17503_12_gram1376_run0_eq (box17503_12_gram1376_run8_eq)

def box17503_12_gram1376 : Tree 11 := .close 14 0x32a772969276325497a34293924342a1a3814381a251725121303210
private theorem box17503_12_gram1376_checked : box17503_12_gram1376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1375_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1376_run (by decide +kernel)

private def box17503_12_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1375_right.bind (run row17503Orientation.signs 8 0x321032a993a8927621a497a34293a943a3814381a25121303210))).map Grid.toRows)
private def box17503_12_gram1377_run0 : Option (Grid 11) := box17503_12_gram1377_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1377_run0_eq : (box17503_12_gram1375_right.bind (run row17503Orientation.signs 8 0x321032a993a8927621a497a34293a943a3814381a25121303210)) = box17503_12_gram1377_run0 := by decide +kernel

private def box17503_12_gram1377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1377_run0.bind (run row17503Orientation.signs 5 0x321032a993a8927621a4))).map Grid.toRows)
private def box17503_12_gram1377_run8 : Option (Grid 11) := box17503_12_gram1377_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1377_run8_eq : (box17503_12_gram1377_run0.bind (run row17503Orientation.signs 5 0x321032a993a8927621a4)) = box17503_12_gram1377_run8 := by decide +kernel

private theorem box17503_12_gram1377_run : box17503_12_gram1375_right.bind (run row17503Orientation.signs 13 0x321032a993a8927621a497a34293a943a3814381a25121303210) = box17503_12_gram1377_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x321032a993a8927621a497a34293a943a3814381a25121303210 box17503_12_gram1377_run0_eq (box17503_12_gram1377_run8_eq)

def box17503_12_gram1377 : Tree 11 := .close 13 0x321032a993a8927621a497a34293a943a3814381a25121303210
private theorem box17503_12_gram1377_checked : box17503_12_gram1377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1375_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1377_run (by decide +kernel)

def box17503_12_gram1375 : Tree 11 := .split 60 0x427672513251213032107296976292a1a25172514251325121303210a28532512130321032512130321064a9325121303210325121303210325121303210325121a093a88295a285a943a25121a095a893a88295a94392a14351a25121a095a893a875a154a1a251a94121a053a891a851a884a1a381a081 1 8 (193773148439768) box17503_12_gram1376 box17503_12_gram1377
private theorem box17503_12_gram1375_checked : box17503_12_gram1375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1373_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1375_run box17503_12_gram1375_left_eq box17503_12_gram1375_right_eq box17503_12_gram1376_checked box17503_12_gram1377_checked

def box17503_12_gram1373 : Tree 11 := .split 7 0xa251a0414031438151a884a174a1 8 10 (-81748122988008) box17503_12_gram1374 box17503_12_gram1375
private theorem box17503_12_gram1373_checked : box17503_12_gram1373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1372_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1373_run box17503_12_gram1373_left_eq box17503_12_gram1373_right_eq box17503_12_gram1374_checked box17503_12_gram1375_checked

private def box17503_12_gram1378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1372_right.bind (run row17503Orientation.signs 8 0xa0414031435154a1a941903153a891a851a891a451a487a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1378_run0 : Option (Grid 11) := box17503_12_gram1378_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1378_run0_eq : (box17503_12_gram1372_right.bind (run row17503Orientation.signs 8 0xa0414031435154a1a941903153a891a851a891a451a487a140a1a381a081)) = box17503_12_gram1378_run0 := by decide +kernel

private def box17503_12_gram1378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1378_run0.bind (run row17503Orientation.signs 7 0xa0414031435154a1a941903153a8))).map Grid.toRows)
private def box17503_12_gram1378_run8 : Option (Grid 11) := box17503_12_gram1378_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1378_run8_eq : (box17503_12_gram1378_run0.bind (run row17503Orientation.signs 7 0xa0414031435154a1a941903153a8)) = box17503_12_gram1378_run8 := by decide +kernel

private theorem box17503_12_gram1378_run : box17503_12_gram1372_right.bind (run row17503Orientation.signs 15 0xa0414031435154a1a941903153a891a851a891a451a487a140a1a381a081) = box17503_12_gram1378_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa0414031435154a1a941903153a891a851a891a451a487a140a1a381a081 box17503_12_gram1378_run0_eq (box17503_12_gram1378_run8_eq)

private def box17503_12_gram1378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1378_run8 0 0 8 10 (-81748122988008) false).map Grid.toRows)
private def box17503_12_gram1378_left : Option (Grid 11) := box17503_12_gram1378_leftRows.map Grid.ofRows
private theorem box17503_12_gram1378_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1378_run8 0 0 8 10 (-81748122988008) false = box17503_12_gram1378_left := by decide +kernel

private def box17503_12_gram1378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1378_run8 0 0 8 10 (-81748122988008) true).map Grid.toRows)
private def box17503_12_gram1378_right : Option (Grid 11) := box17503_12_gram1378_rightRows.map Grid.ofRows
private theorem box17503_12_gram1378_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1378_run8 0 0 8 10 (-81748122988008) true = box17503_12_gram1378_right := by decide +kernel

private def box17503_12_gram1379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1378_left.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a882a5829592a1a25121303295605292a1a25121a06598a28561945043a0414031321064a995a893a8829575a154a192a14351a251a941215095a853a891a851a850a8a381a081))).map Grid.toRows)
private def box17503_12_gram1379_run0 : Option (Grid 11) := box17503_12_gram1379_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1379_run0_eq : (box17503_12_gram1378_left.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a882a5829592a1a25121303295605292a1a25121a06598a28561945043a0414031321064a995a893a8829575a154a192a14351a251a941215095a853a891a851a850a8a381a081)) = box17503_12_gram1379_run0 := by decide +kernel

private def box17503_12_gram1379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1379_run0.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a882a5829592a1a25121303295605292a1a25121a06598a28561945043a0414031321064a995a893a8829575a154a192a14351a251a941))).map Grid.toRows)
private def box17503_12_gram1379_run8 : Option (Grid 11) := box17503_12_gram1379_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1379_run8_eq : (box17503_12_gram1379_run0.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a882a5829592a1a25121303295605292a1a25121a06598a28561945043a0414031321064a995a893a8829575a154a192a14351a251a941)) = box17503_12_gram1379_run8 := by decide +kernel

private def box17503_12_gram1379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1379_run8.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a882a5829592a1a25121303295605292a1a25121a06598a28561945043a0414031321064a995a8))).map Grid.toRows)
private def box17503_12_gram1379_run16 : Option (Grid 11) := box17503_12_gram1379_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1379_run16_eq : (box17503_12_gram1379_run8.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a882a5829592a1a25121303295605292a1a25121a06598a28561945043a0414031321064a995a8)) = box17503_12_gram1379_run16 := by decide +kernel

private def box17503_12_gram1379_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1379_run16.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a882a5829592a1a25121303295605292a1a25121a06598))).map Grid.toRows)
private def box17503_12_gram1379_run24 : Option (Grid 11) := box17503_12_gram1379_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1379_run24_eq : (box17503_12_gram1379_run16.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a882a5829592a1a25121303295605292a1a25121a06598)) = box17503_12_gram1379_run24 := by decide +kernel

private def box17503_12_gram1379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1379_run24.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a882a5829592a1))).map Grid.toRows)
private def box17503_12_gram1379_run32 : Option (Grid 11) := box17503_12_gram1379_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1379_run32_eq : (box17503_12_gram1379_run24.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231652121306120321032a882a5829592a1)) = box17503_12_gram1379_run32 := by decide +kernel

private def box17503_12_gram1379_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1379_run32.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231))).map Grid.toRows)
private def box17503_12_gram1379_run40 : Option (Grid 11) := box17503_12_gram1379_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1379_run40_eq : (box17503_12_gram1379_run32.bind (run row17503Orientation.signs 8 0x321032a82176a2856194645172518231)) = box17503_12_gram1379_run40 := by decide +kernel

private theorem box17503_12_gram1379_run : box17503_12_gram1378_left.bind (run row17503Orientation.signs 48 0x321032a82176a2856194645172518231652121306120321032a882a5829592a1a25121303295605292a1a25121a06598a28561945043a0414031321064a995a893a8829575a154a192a14351a251a941215095a853a891a851a850a8a381a081) = box17503_12_gram1379_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x321032a82176a2856194645172518231652121306120321032a882a5829592a1a25121303295605292a1a25121a06598a28561945043a0414031321064a995a893a8829575a154a192a14351a251a941215095a853a891a851a850a8a381a081 box17503_12_gram1379_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x321032a82176a2856194645172518231652121306120321032a882a5829592a1a25121303295605292a1a25121a06598a28561945043a0414031321064a995a893a8829575a154a192a14351a251a941 box17503_12_gram1379_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a82176a2856194645172518231652121306120321032a882a5829592a1a25121303295605292a1a25121a06598a28561945043a0414031321064a995a8 box17503_12_gram1379_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a82176a2856194645172518231652121306120321032a882a5829592a1a25121303295605292a1a25121a06598 box17503_12_gram1379_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a82176a2856194645172518231652121306120321032a882a5829592a1 box17503_12_gram1379_run32_eq (box17503_12_gram1379_run40_eq)))))

def box17503_12_gram1379 : Tree 11 := .close 48 0x321032a82176a2856194645172518231652121306120321032a882a5829592a1a25121303295605292a1a25121a06598a28561945043a0414031321064a995a893a8829575a154a192a14351a251a941215095a853a891a851a850a8a381a081
private theorem box17503_12_gram1379_checked : box17503_12_gram1379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1378_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1379_run (by decide +kernel)

private def box17503_12_gram1380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1378_right.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943a25121a095a893a88295a285a9439043504392a1a25121a095a893a88295a285a9439243435142514031321095a893a8829575a154a192a14351a251a941215095a853a891a851a850a886a7a381a081))).map Grid.toRows)
private def box17503_12_gram1380_run0 : Option (Grid 11) := box17503_12_gram1380_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1380_run0_eq : (box17503_12_gram1378_right.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943a25121a095a893a88295a285a9439043504392a1a25121a095a893a88295a285a9439243435142514031321095a893a8829575a154a192a14351a251a941215095a853a891a851a850a886a7a381a081)) = box17503_12_gram1380_run0 := by decide +kernel

private def box17503_12_gram1380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1380_run0.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943a25121a095a893a88295a285a9439043504392a1a25121a095a893a88295a285a9439243435142514031321095a893a8829575a154a192a14351a251a9412150))).map Grid.toRows)
private def box17503_12_gram1380_run8 : Option (Grid 11) := box17503_12_gram1380_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1380_run8_eq : (box17503_12_gram1380_run0.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943a25121a095a893a88295a285a9439043504392a1a25121a095a893a88295a285a9439243435142514031321095a893a8829575a154a192a14351a251a9412150)) = box17503_12_gram1380_run8 := by decide +kernel

private def box17503_12_gram1380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1380_run8.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943a25121a095a893a88295a285a9439043504392a1a25121a095a893a88295a285a9439243435142514031321095a893a8))).map Grid.toRows)
private def box17503_12_gram1380_run16 : Option (Grid 11) := box17503_12_gram1380_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1380_run16_eq : (box17503_12_gram1380_run8.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943a25121a095a893a88295a285a9439043504392a1a25121a095a893a88295a285a9439243435142514031321095a893a8)) = box17503_12_gram1380_run16 := by decide +kernel

private def box17503_12_gram1380_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1380_run16.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943a25121a095a893a88295a285a9439043504392a1a25121a095a893a88295a285))).map Grid.toRows)
private def box17503_12_gram1380_run24 : Option (Grid 11) := box17503_12_gram1380_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1380_run24_eq : (box17503_12_gram1380_run16.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943a25121a095a893a88295a285a9439043504392a1a25121a095a893a88295a285)) = box17503_12_gram1380_run24 := by decide +kernel

private def box17503_12_gram1380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1380_run24.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943a25121a095a893a88295a285a9439043))).map Grid.toRows)
private def box17503_12_gram1380_run32 : Option (Grid 11) := box17503_12_gram1380_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1380_run32_eq : (box17503_12_gram1380_run24.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943a25121a095a893a88295a285a9439043)) = box17503_12_gram1380_run32 := by decide +kernel

private def box17503_12_gram1380_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1380_run32.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943))).map Grid.toRows)
private def box17503_12_gram1380_run40 : Option (Grid 11) := box17503_12_gram1380_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1380_run40_eq : (box17503_12_gram1380_run32.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943)) = box17503_12_gram1380_run40 := by decide +kernel

private def box17503_12_gram1380_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1380_run40.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130))).map Grid.toRows)
private def box17503_12_gram1380_run48 : Option (Grid 11) := box17503_12_gram1380_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1380_run48_eq : (box17503_12_gram1380_run40.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130)) = box17503_12_gram1380_run48 := by decide +kernel

private def box17503_12_gram1380_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1380_run48.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120))).map Grid.toRows)
private def box17503_12_gram1380_run56 : Option (Grid 11) := box17503_12_gram1380_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1380_run56_eq : (box17503_12_gram1380_run48.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120)) = box17503_12_gram1380_run56 := by decide +kernel

private def box17503_12_gram1380_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1380_run56.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a56194))).map Grid.toRows)
private def box17503_12_gram1380_run64 : Option (Grid 11) := box17503_12_gram1380_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1380_run64_eq : (box17503_12_gram1380_run56.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a56194)) = box17503_12_gram1380_run64 := by decide +kernel

private def box17503_12_gram1380_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1380_run64.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a941))).map Grid.toRows)
private def box17503_12_gram1380_run72 : Option (Grid 11) := box17503_12_gram1380_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1380_run72_eq : (box17503_12_gram1380_run64.bind (run row17503Orientation.signs 8 0x32808230321082a92176619432544293615292a16451a2517251a941)) = box17503_12_gram1380_run72 := by decide +kernel

private def box17503_12_gram1380_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1380_run72.bind (run row17503Orientation.signs 6 0x32808230321082a921766194))).map Grid.toRows)
private def box17503_12_gram1380_run80 : Option (Grid 11) := box17503_12_gram1380_run80Rows.map Grid.ofRows
private theorem box17503_12_gram1380_run80_eq : (box17503_12_gram1380_run72.bind (run row17503Orientation.signs 6 0x32808230321082a921766194)) = box17503_12_gram1380_run80 := by decide +kernel

private theorem box17503_12_gram1380_run : box17503_12_gram1378_right.bind (run row17503Orientation.signs 86 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943a25121a095a893a88295a285a9439043504392a1a25121a095a893a88295a285a9439243435142514031321095a893a8829575a154a192a14351a251a941215095a853a891a851a850a886a7a381a081) = box17503_12_gram1380_run80 :=
  run_from_eq row17503Orientation.signs 8 78 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943a25121a095a893a88295a285a9439043504392a1a25121a095a893a88295a285a9439243435142514031321095a893a8829575a154a192a14351a251a941215095a853a891a851a850a886a7a381a081 box17503_12_gram1380_run0_eq (run_from_eq row17503Orientation.signs 8 70 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943a25121a095a893a88295a285a9439043504392a1a25121a095a893a88295a285a9439243435142514031321095a893a8829575a154a192a14351a251a9412150 box17503_12_gram1380_run8_eq (run_from_eq row17503Orientation.signs 8 62 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943a25121a095a893a88295a285a9439043504392a1a25121a095a893a88295a285a9439243435142514031321095a893a8 box17503_12_gram1380_run16_eq (run_from_eq row17503Orientation.signs 8 54 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943a25121a095a893a88295a285a9439043504392a1a25121a095a893a88295a285 box17503_12_gram1380_run24_eq (run_from_eq row17503Orientation.signs 8 46 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943a25121a095a893a88295a285a9439043 box17503_12_gram1380_run32_eq (run_from_eq row17503Orientation.signs 8 38 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943 box17503_12_gram1380_run40_eq (run_from_eq row17503Orientation.signs 8 30 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130 box17503_12_gram1380_run48_eq (run_from_eq row17503Orientation.signs 8 22 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120 box17503_12_gram1380_run56_eq (run_from_eq row17503Orientation.signs 8 14 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a56194 box17503_12_gram1380_run64_eq (run_from_eq row17503Orientation.signs 8 6 0x32808230321082a92176619432544293615292a16451a2517251a941 box17503_12_gram1380_run72_eq (box17503_12_gram1380_run80_eq))))))))))

def box17503_12_gram1380 : Tree 11 := .close 86 0x32808230321082a92176619432544293615292a16451a2517251a9416521918021306120321032a882a561949052605292a16571a251502121306120321064a932a8659882a58295a2512130321095a832a882a58295a2856194a943a25121a095a893a88295a285a9439043504392a1a25121a095a893a88295a285a9439243435142514031321095a893a8829575a154a192a14351a251a941215095a853a891a851a850a886a7a381a081
private theorem box17503_12_gram1380_checked : box17503_12_gram1380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1378_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1380_run (by decide +kernel)

def box17503_12_gram1378 : Tree 11 := .split 15 0xa0414031435154a1a941903153a891a851a891a451a487a140a1a381a081 8 10 (-81748122988008) box17503_12_gram1379 box17503_12_gram1380
private theorem box17503_12_gram1378_checked : box17503_12_gram1378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1372_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1378_run box17503_12_gram1378_left_eq box17503_12_gram1378_right_eq box17503_12_gram1379_checked box17503_12_gram1380_checked

def box17503_12_gram1372 : Tree 11 := .split 11 0x74519543504354a1403153a851a8a381938143818031 1 10 (119029551451253) box17503_12_gram1373 box17503_12_gram1378
private theorem box17503_12_gram1372_checked : box17503_12_gram1372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1364_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1372_run box17503_12_gram1372_left_eq box17503_12_gram1372_right_eq box17503_12_gram1373_checked box17503_12_gram1378_checked

def box17503_12_gram1364 : Tree 11 := .split 0 0x0 1 8 (187740317091245) box17503_12_gram1365 box17503_12_gram1372
theorem box17503_12_gram1364_checked : box17503_12_gram1364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1350_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1364_run box17503_12_gram1364_left_eq box17503_12_gram1364_right_eq box17503_12_gram1365_checked box17503_12_gram1372_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
