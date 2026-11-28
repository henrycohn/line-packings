module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram2001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1979_right.bind (run row17503Orientation.signs 5 0x93819183938191a49183))).map Grid.toRows)
private def box17503_11_gram2001_run0 : Option (Grid 11) := box17503_11_gram2001_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2001_run0_eq : (box17503_11_gram1979_right.bind (run row17503Orientation.signs 5 0x93819183938191a49183)) = box17503_11_gram2001_run0 := by decide +kernel

private theorem box17503_11_gram2001_run : box17503_11_gram1979_right.bind (run row17503Orientation.signs 5 0x93819183938191a49183) = box17503_11_gram2001_run0 :=
  box17503_11_gram2001_run0_eq

private def box17503_11_gram2001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2001_run0 0 0 8 10 (-12231384150710) false).map Grid.toRows)
private def box17503_11_gram2001_left : Option (Grid 11) := box17503_11_gram2001_leftRows.map Grid.ofRows
private theorem box17503_11_gram2001_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2001_run0 0 0 8 10 (-12231384150710) false = box17503_11_gram2001_left := by decide +kernel

private def box17503_11_gram2001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2001_run0 0 0 8 10 (-12231384150710) true).map Grid.toRows)
private def box17503_11_gram2001_right : Option (Grid 11) := box17503_11_gram2001_rightRows.map Grid.ofRows
private theorem box17503_11_gram2001_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2001_run0 0 0 8 10 (-12231384150710) true = box17503_11_gram2001_right := by decide +kernel

private def box17503_11_gram2002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2001_left.bind (run row17503Orientation.signs 8 0x51a4918393a8a94184a591a454a1a94195a851a891a49183a941))).map Grid.toRows)
private def box17503_11_gram2002_run0 : Option (Grid 11) := box17503_11_gram2002_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2002_run0_eq : (box17503_11_gram2001_left.bind (run row17503Orientation.signs 8 0x51a4918393a8a94184a591a454a1a94195a851a891a49183a941)) = box17503_11_gram2002_run0 := by decide +kernel

private def box17503_11_gram2002_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2002_run0.bind (run row17503Orientation.signs 5 0x51a4918393a8a94184a5))).map Grid.toRows)
private def box17503_11_gram2002_run8 : Option (Grid 11) := box17503_11_gram2002_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2002_run8_eq : (box17503_11_gram2002_run0.bind (run row17503Orientation.signs 5 0x51a4918393a8a94184a5)) = box17503_11_gram2002_run8 := by decide +kernel

private theorem box17503_11_gram2002_run : box17503_11_gram2001_left.bind (run row17503Orientation.signs 13 0x51a4918393a8a94184a591a454a1a94195a851a891a49183a941) = box17503_11_gram2002_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x51a4918393a8a94184a591a454a1a94195a851a891a49183a941 box17503_11_gram2002_run0_eq (box17503_11_gram2002_run8_eq)

private def box17503_11_gram2002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2002_run8 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram2002_left : Option (Grid 11) := box17503_11_gram2002_leftRows.map Grid.ofRows
private theorem box17503_11_gram2002_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2002_run8 0 0 1 10 (161947168607978) false = box17503_11_gram2002_left := by decide +kernel

private def box17503_11_gram2002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2002_run8 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram2002_right : Option (Grid 11) := box17503_11_gram2002_rightRows.map Grid.ofRows
private theorem box17503_11_gram2002_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2002_run8 0 0 1 10 (161947168607978) true = box17503_11_gram2002_right := by decide +kernel

private def box17503_11_gram2003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2002_left.bind (run row17503Orientation.signs 8 0x503193a851a454a153a851a851a454a1a371a941))).map Grid.toRows)
private def box17503_11_gram2003_run0 : Option (Grid 11) := box17503_11_gram2003_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2003_run0_eq : (box17503_11_gram2002_left.bind (run row17503Orientation.signs 8 0x503193a851a454a153a851a851a454a1a371a941)) = box17503_11_gram2003_run0 := by decide +kernel

private def box17503_11_gram2003_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2003_run0.bind (run row17503Orientation.signs 2 0x503193a8))).map Grid.toRows)
private def box17503_11_gram2003_run8 : Option (Grid 11) := box17503_11_gram2003_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2003_run8_eq : (box17503_11_gram2003_run0.bind (run row17503Orientation.signs 2 0x503193a8)) = box17503_11_gram2003_run8 := by decide +kernel

private theorem box17503_11_gram2003_run : box17503_11_gram2002_left.bind (run row17503Orientation.signs 10 0x503193a851a454a153a851a851a454a1a371a941) = box17503_11_gram2003_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x503193a851a454a153a851a851a454a1a371a941 box17503_11_gram2003_run0_eq (box17503_11_gram2003_run8_eq)

private def box17503_11_gram2003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2003_run8 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram2003_left : Option (Grid 11) := box17503_11_gram2003_leftRows.map Grid.ofRows
private theorem box17503_11_gram2003_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2003_run8 0 0 1 8 (187267179800668) false = box17503_11_gram2003_left := by decide +kernel

private def box17503_11_gram2003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2003_run8 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram2003_right : Option (Grid 11) := box17503_11_gram2003_rightRows.map Grid.ofRows
private theorem box17503_11_gram2003_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2003_run8 0 0 1 8 (187267179800668) true = box17503_11_gram2003_right := by decide +kernel

private def box17503_11_gram2004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2003_left.bind (run row17503Orientation.signs 8 0x928582a051a4918354a1a251954193a851a8a943a3814381a08190318031))).map Grid.toRows)
private def box17503_11_gram2004_run0 : Option (Grid 11) := box17503_11_gram2004_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2004_run0_eq : (box17503_11_gram2003_left.bind (run row17503Orientation.signs 8 0x928582a051a4918354a1a251954193a851a8a943a3814381a08190318031)) = box17503_11_gram2004_run0 := by decide +kernel

private def box17503_11_gram2004_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2004_run0.bind (run row17503Orientation.signs 7 0x928582a051a4918354a1a2519541))).map Grid.toRows)
private def box17503_11_gram2004_run8 : Option (Grid 11) := box17503_11_gram2004_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2004_run8_eq : (box17503_11_gram2004_run0.bind (run row17503Orientation.signs 7 0x928582a051a4918354a1a2519541)) = box17503_11_gram2004_run8 := by decide +kernel

private theorem box17503_11_gram2004_run : box17503_11_gram2003_left.bind (run row17503Orientation.signs 15 0x928582a051a4918354a1a251954193a851a8a943a3814381a08190318031) = box17503_11_gram2004_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x928582a051a4918354a1a251954193a851a8a943a3814381a08190318031 box17503_11_gram2004_run0_eq (box17503_11_gram2004_run8_eq)

private def box17503_11_gram2004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2004_run8 0 0 1 10 (155709010922258) false).map Grid.toRows)
private def box17503_11_gram2004_left : Option (Grid 11) := box17503_11_gram2004_leftRows.map Grid.ofRows
private theorem box17503_11_gram2004_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2004_run8 0 0 1 10 (155709010922258) false = box17503_11_gram2004_left := by decide +kernel

private def box17503_11_gram2004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2004_run8 0 0 1 10 (155709010922258) true).map Grid.toRows)
private def box17503_11_gram2004_right : Option (Grid 11) := box17503_11_gram2004_rightRows.map Grid.ofRows
private theorem box17503_11_gram2004_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2004_run8 0 0 1 10 (155709010922258) true = box17503_11_gram2004_right := by decide +kernel

private def box17503_11_gram2005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2004_left.bind (run row17503Orientation.signs 8 0x80944093905250a140a143819541a04184909180913093a890a840989052a941954191a8928554a15081a941954182a051a4918354a1a25193a851a851a49184a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram2005_run0 : Option (Grid 11) := box17503_11_gram2005_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2005_run0_eq : (box17503_11_gram2004_left.bind (run row17503Orientation.signs 8 0x80944093905250a140a143819541a04184909180913093a890a840989052a941954191a8928554a15081a941954182a051a4918354a1a25193a851a851a49184a94384a154a140a1a381a081)) = box17503_11_gram2005_run0 := by decide +kernel

private def box17503_11_gram2005_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2005_run0.bind (run row17503Orientation.signs 8 0x80944093905250a140a143819541a04184909180913093a890a840989052a941954191a8928554a15081a941954182a051a4918354a1a25193a851a8))).map Grid.toRows)
private def box17503_11_gram2005_run8 : Option (Grid 11) := box17503_11_gram2005_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2005_run8_eq : (box17503_11_gram2005_run0.bind (run row17503Orientation.signs 8 0x80944093905250a140a143819541a04184909180913093a890a840989052a941954191a8928554a15081a941954182a051a4918354a1a25193a851a8)) = box17503_11_gram2005_run8 := by decide +kernel

private def box17503_11_gram2005_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2005_run8.bind (run row17503Orientation.signs 8 0x80944093905250a140a143819541a04184909180913093a890a840989052a941954191a8928554a15081a941))).map Grid.toRows)
private def box17503_11_gram2005_run16 : Option (Grid 11) := box17503_11_gram2005_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2005_run16_eq : (box17503_11_gram2005_run8.bind (run row17503Orientation.signs 8 0x80944093905250a140a143819541a04184909180913093a890a840989052a941954191a8928554a15081a941)) = box17503_11_gram2005_run16 := by decide +kernel

private def box17503_11_gram2005_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2005_run16.bind (run row17503Orientation.signs 8 0x80944093905250a140a143819541a04184909180913093a890a84098))).map Grid.toRows)
private def box17503_11_gram2005_run24 : Option (Grid 11) := box17503_11_gram2005_run24Rows.map Grid.ofRows
private theorem box17503_11_gram2005_run24_eq : (box17503_11_gram2005_run16.bind (run row17503Orientation.signs 8 0x80944093905250a140a143819541a04184909180913093a890a84098)) = box17503_11_gram2005_run24 := by decide +kernel

private def box17503_11_gram2005_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2005_run24.bind (run row17503Orientation.signs 6 0x80944093905250a140a14381))).map Grid.toRows)
private def box17503_11_gram2005_run32 : Option (Grid 11) := box17503_11_gram2005_run32Rows.map Grid.ofRows
private theorem box17503_11_gram2005_run32_eq : (box17503_11_gram2005_run24.bind (run row17503Orientation.signs 6 0x80944093905250a140a14381)) = box17503_11_gram2005_run32 := by decide +kernel

private theorem box17503_11_gram2005_run : box17503_11_gram2004_left.bind (run row17503Orientation.signs 38 0x80944093905250a140a143819541a04184909180913093a890a840989052a941954191a8928554a15081a941954182a051a4918354a1a25193a851a851a49184a94384a154a140a1a381a081) = box17503_11_gram2005_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x80944093905250a140a143819541a04184909180913093a890a840989052a941954191a8928554a15081a941954182a051a4918354a1a25193a851a851a49184a94384a154a140a1a381a081 box17503_11_gram2005_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x80944093905250a140a143819541a04184909180913093a890a840989052a941954191a8928554a15081a941954182a051a4918354a1a25193a851a8 box17503_11_gram2005_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x80944093905250a140a143819541a04184909180913093a890a840989052a941954191a8928554a15081a941 box17503_11_gram2005_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x80944093905250a140a143819541a04184909180913093a890a84098 box17503_11_gram2005_run24_eq (box17503_11_gram2005_run32_eq))))

def box17503_11_gram2005 : Tree 11 := .close 38 0x80944093905250a140a143819541a04184909180913093a890a840989052a941954191a8928554a15081a941954182a051a4918354a1a25193a851a851a49184a94384a154a140a1a381a081
private theorem box17503_11_gram2005_checked : box17503_11_gram2005.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2004_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2005_run (by decide +kernel)

private def box17503_11_gram2006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2004_right.bind (run row17503Orientation.signs 8 0x8410409890529541849090a89183a943905254a1438150819541503193a853a851a851a49184a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram2006_run0 : Option (Grid 11) := box17503_11_gram2006_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2006_run0_eq : (box17503_11_gram2004_right.bind (run row17503Orientation.signs 8 0x8410409890529541849090a89183a943905254a1438150819541503193a853a851a851a49184a94384a154a140a1a381a081)) = box17503_11_gram2006_run0 := by decide +kernel

private def box17503_11_gram2006_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2006_run0.bind (run row17503Orientation.signs 8 0x8410409890529541849090a89183a943905254a1438150819541503193a853a851a8))).map Grid.toRows)
private def box17503_11_gram2006_run8 : Option (Grid 11) := box17503_11_gram2006_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2006_run8_eq : (box17503_11_gram2006_run0.bind (run row17503Orientation.signs 8 0x8410409890529541849090a89183a943905254a1438150819541503193a853a851a8)) = box17503_11_gram2006_run8 := by decide +kernel

private def box17503_11_gram2006_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2006_run8.bind (run row17503Orientation.signs 8 0x8410409890529541849090a89183a9439052))).map Grid.toRows)
private def box17503_11_gram2006_run16 : Option (Grid 11) := box17503_11_gram2006_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2006_run16_eq : (box17503_11_gram2006_run8.bind (run row17503Orientation.signs 8 0x8410409890529541849090a89183a9439052)) = box17503_11_gram2006_run16 := by decide +kernel

private def box17503_11_gram2006_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2006_run16.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_11_gram2006_run24 : Option (Grid 11) := box17503_11_gram2006_run24Rows.map Grid.ofRows
private theorem box17503_11_gram2006_run24_eq : (box17503_11_gram2006_run16.bind (run row17503Orientation.signs 1 0x8410)) = box17503_11_gram2006_run24 := by decide +kernel

private theorem box17503_11_gram2006_run : box17503_11_gram2004_right.bind (run row17503Orientation.signs 25 0x8410409890529541849090a89183a943905254a1438150819541503193a853a851a851a49184a94384a154a140a1a381a081) = box17503_11_gram2006_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8410409890529541849090a89183a943905254a1438150819541503193a853a851a851a49184a94384a154a140a1a381a081 box17503_11_gram2006_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8410409890529541849090a89183a943905254a1438150819541503193a853a851a8 box17503_11_gram2006_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8410409890529541849090a89183a9439052 box17503_11_gram2006_run16_eq (box17503_11_gram2006_run24_eq)))

def box17503_11_gram2006 : Tree 11 := .close 25 0x8410409890529541849090a89183a943905254a1438150819541503193a853a851a851a49184a94384a154a140a1a381a081
private theorem box17503_11_gram2006_checked : box17503_11_gram2006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2004_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2006_run (by decide +kernel)

def box17503_11_gram2004 : Tree 11 := .split 15 0x928582a051a4918354a1a251954193a851a8a943a3814381a08190318031 1 10 (155709010922258) box17503_11_gram2005 box17503_11_gram2006
private theorem box17503_11_gram2004_checked : box17503_11_gram2004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2003_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2004_run box17503_11_gram2004_left_eq box17503_11_gram2004_right_eq box17503_11_gram2005_checked box17503_11_gram2006_checked

private def box17503_11_gram2007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2003_right.bind (run row17503Orientation.signs 8 0x9043905292a14381a2514051a9419541504150318490918091302130321093a890a8409884a591a451a43294a943905254a192a143818451a2514251a05195415031215093a851a891a49183a94384a140a1a3814381a0815081845190318031))).map Grid.toRows)
private def box17503_11_gram2007_run0 : Option (Grid 11) := box17503_11_gram2007_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2007_run0_eq : (box17503_11_gram2003_right.bind (run row17503Orientation.signs 8 0x9043905292a14381a2514051a9419541504150318490918091302130321093a890a8409884a591a451a43294a943905254a192a143818451a2514251a05195415031215093a851a891a49183a94384a140a1a3814381a0815081845190318031)) = box17503_11_gram2007_run0 := by decide +kernel

private def box17503_11_gram2007_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2007_run0.bind (run row17503Orientation.signs 8 0x9043905292a14381a2514051a9419541504150318490918091302130321093a890a8409884a591a451a43294a943905254a192a143818451a2514251a05195415031215093a851a891a49183a94384a1))).map Grid.toRows)
private def box17503_11_gram2007_run8 : Option (Grid 11) := box17503_11_gram2007_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2007_run8_eq : (box17503_11_gram2007_run0.bind (run row17503Orientation.signs 8 0x9043905292a14381a2514051a9419541504150318490918091302130321093a890a8409884a591a451a43294a943905254a192a143818451a2514251a05195415031215093a851a891a49183a94384a1)) = box17503_11_gram2007_run8 := by decide +kernel

private def box17503_11_gram2007_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2007_run8.bind (run row17503Orientation.signs 8 0x9043905292a14381a2514051a9419541504150318490918091302130321093a890a8409884a591a451a43294a943905254a192a143818451a2514251a0519541))).map Grid.toRows)
private def box17503_11_gram2007_run16 : Option (Grid 11) := box17503_11_gram2007_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2007_run16_eq : (box17503_11_gram2007_run8.bind (run row17503Orientation.signs 8 0x9043905292a14381a2514051a9419541504150318490918091302130321093a890a8409884a591a451a43294a943905254a192a143818451a2514251a0519541)) = box17503_11_gram2007_run16 := by decide +kernel

private def box17503_11_gram2007_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2007_run16.bind (run row17503Orientation.signs 8 0x9043905292a14381a2514051a9419541504150318490918091302130321093a890a8409884a591a451a43294a9439052))).map Grid.toRows)
private def box17503_11_gram2007_run24 : Option (Grid 11) := box17503_11_gram2007_run24Rows.map Grid.ofRows
private theorem box17503_11_gram2007_run24_eq : (box17503_11_gram2007_run16.bind (run row17503Orientation.signs 8 0x9043905292a14381a2514051a9419541504150318490918091302130321093a890a8409884a591a451a43294a9439052)) = box17503_11_gram2007_run24 := by decide +kernel

private def box17503_11_gram2007_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2007_run24.bind (run row17503Orientation.signs 8 0x9043905292a14381a2514051a9419541504150318490918091302130321093a8))).map Grid.toRows)
private def box17503_11_gram2007_run32 : Option (Grid 11) := box17503_11_gram2007_run32Rows.map Grid.ofRows
private theorem box17503_11_gram2007_run32_eq : (box17503_11_gram2007_run24.bind (run row17503Orientation.signs 8 0x9043905292a14381a2514051a9419541504150318490918091302130321093a8)) = box17503_11_gram2007_run32 := by decide +kernel

private def box17503_11_gram2007_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2007_run32.bind (run row17503Orientation.signs 8 0x9043905292a14381a2514051a9419541))).map Grid.toRows)
private def box17503_11_gram2007_run40 : Option (Grid 11) := box17503_11_gram2007_run40Rows.map Grid.ofRows
private theorem box17503_11_gram2007_run40_eq : (box17503_11_gram2007_run32.bind (run row17503Orientation.signs 8 0x9043905292a14381a2514051a9419541)) = box17503_11_gram2007_run40 := by decide +kernel

private theorem box17503_11_gram2007_run : box17503_11_gram2003_right.bind (run row17503Orientation.signs 48 0x9043905292a14381a2514051a9419541504150318490918091302130321093a890a8409884a591a451a43294a943905254a192a143818451a2514251a05195415031215093a851a891a49183a94384a140a1a3814381a0815081845190318031) = box17503_11_gram2007_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x9043905292a14381a2514051a9419541504150318490918091302130321093a890a8409884a591a451a43294a943905254a192a143818451a2514251a05195415031215093a851a891a49183a94384a140a1a3814381a0815081845190318031 box17503_11_gram2007_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x9043905292a14381a2514051a9419541504150318490918091302130321093a890a8409884a591a451a43294a943905254a192a143818451a2514251a05195415031215093a851a891a49183a94384a1 box17503_11_gram2007_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x9043905292a14381a2514051a9419541504150318490918091302130321093a890a8409884a591a451a43294a943905254a192a143818451a2514251a0519541 box17503_11_gram2007_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x9043905292a14381a2514051a9419541504150318490918091302130321093a890a8409884a591a451a43294a9439052 box17503_11_gram2007_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x9043905292a14381a2514051a9419541504150318490918091302130321093a8 box17503_11_gram2007_run32_eq (box17503_11_gram2007_run40_eq)))))

def box17503_11_gram2007 : Tree 11 := .close 48 0x9043905292a14381a2514051a9419541504150318490918091302130321093a890a8409884a591a451a43294a943905254a192a143818451a2514251a05195415031215093a851a891a49183a94384a140a1a3814381a0815081845190318031
private theorem box17503_11_gram2007_checked : box17503_11_gram2007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2003_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2007_run (by decide +kernel)

def box17503_11_gram2003 : Tree 11 := .split 10 0x503193a851a454a153a851a851a454a1a371a941 1 8 (187267179800668) box17503_11_gram2004 box17503_11_gram2007
private theorem box17503_11_gram2003_checked : box17503_11_gram2003.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2002_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2003_run box17503_11_gram2003_left_eq box17503_11_gram2003_right_eq box17503_11_gram2004_checked box17503_11_gram2007_checked

private def box17503_11_gram2008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2002_right.bind (run row17503Orientation.signs 8 0x8490905250814051954184a59285918354a19541503193a882a591a451a4918354a1a251a941215093a851a4918354a15081a9419031503193a853a851a891a451a454a1a371a941))).map Grid.toRows)
private def box17503_11_gram2008_run0 : Option (Grid 11) := box17503_11_gram2008_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2008_run0_eq : (box17503_11_gram2002_right.bind (run row17503Orientation.signs 8 0x8490905250814051954184a59285918354a19541503193a882a591a451a4918354a1a251a941215093a851a4918354a15081a9419031503193a853a851a891a451a454a1a371a941)) = box17503_11_gram2008_run0 := by decide +kernel

private def box17503_11_gram2008_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2008_run0.bind (run row17503Orientation.signs 8 0x8490905250814051954184a59285918354a19541503193a882a591a451a4918354a1a251a941215093a851a4918354a15081a94190315031))).map Grid.toRows)
private def box17503_11_gram2008_run8 : Option (Grid 11) := box17503_11_gram2008_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2008_run8_eq : (box17503_11_gram2008_run0.bind (run row17503Orientation.signs 8 0x8490905250814051954184a59285918354a19541503193a882a591a451a4918354a1a251a941215093a851a4918354a15081a94190315031)) = box17503_11_gram2008_run8 := by decide +kernel

private def box17503_11_gram2008_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2008_run8.bind (run row17503Orientation.signs 8 0x8490905250814051954184a59285918354a19541503193a882a591a451a4918354a1a251a9412150))).map Grid.toRows)
private def box17503_11_gram2008_run16 : Option (Grid 11) := box17503_11_gram2008_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2008_run16_eq : (box17503_11_gram2008_run8.bind (run row17503Orientation.signs 8 0x8490905250814051954184a59285918354a19541503193a882a591a451a4918354a1a251a9412150)) = box17503_11_gram2008_run16 := by decide +kernel

private def box17503_11_gram2008_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2008_run16.bind (run row17503Orientation.signs 8 0x8490905250814051954184a59285918354a19541503193a8))).map Grid.toRows)
private def box17503_11_gram2008_run24 : Option (Grid 11) := box17503_11_gram2008_run24Rows.map Grid.ofRows
private theorem box17503_11_gram2008_run24_eq : (box17503_11_gram2008_run16.bind (run row17503Orientation.signs 8 0x8490905250814051954184a59285918354a19541503193a8)) = box17503_11_gram2008_run24 := by decide +kernel

private def box17503_11_gram2008_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2008_run24.bind (run row17503Orientation.signs 4 0x8490905250814051))).map Grid.toRows)
private def box17503_11_gram2008_run32 : Option (Grid 11) := box17503_11_gram2008_run32Rows.map Grid.ofRows
private theorem box17503_11_gram2008_run32_eq : (box17503_11_gram2008_run24.bind (run row17503Orientation.signs 4 0x8490905250814051)) = box17503_11_gram2008_run32 := by decide +kernel

private theorem box17503_11_gram2008_run : box17503_11_gram2002_right.bind (run row17503Orientation.signs 36 0x8490905250814051954184a59285918354a19541503193a882a591a451a4918354a1a251a941215093a851a4918354a15081a9419031503193a853a851a891a451a454a1a371a941) = box17503_11_gram2008_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x8490905250814051954184a59285918354a19541503193a882a591a451a4918354a1a251a941215093a851a4918354a15081a9419031503193a853a851a891a451a454a1a371a941 box17503_11_gram2008_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x8490905250814051954184a59285918354a19541503193a882a591a451a4918354a1a251a941215093a851a4918354a15081a94190315031 box17503_11_gram2008_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x8490905250814051954184a59285918354a19541503193a882a591a451a4918354a1a251a9412150 box17503_11_gram2008_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x8490905250814051954184a59285918354a19541503193a8 box17503_11_gram2008_run24_eq (box17503_11_gram2008_run32_eq))))

def box17503_11_gram2008 : Tree 11 := .close 36 0x8490905250814051954184a59285918354a19541503193a882a591a451a4918354a1a251a941215093a851a4918354a15081a9419031503193a853a851a891a451a454a1a371a941
private theorem box17503_11_gram2008_checked : box17503_11_gram2008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2002_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2008_run (by decide +kernel)

def box17503_11_gram2002 : Tree 11 := .split 13 0x51a4918393a8a94184a591a454a1a94195a851a891a49183a941 1 10 (161947168607978) box17503_11_gram2003 box17503_11_gram2008
private theorem box17503_11_gram2002_checked : box17503_11_gram2002.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2001_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2002_run box17503_11_gram2002_left_eq box17503_11_gram2002_right_eq box17503_11_gram2003_checked box17503_11_gram2008_checked

private def box17503_11_gram2009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2001_right.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a151a8a15454a151a8a154a94151a851a4a15451a8a15454a151a891a451a4a15454a151a8a154918354a195a851a89031))).map Grid.toRows)
private def box17503_11_gram2009_run0 : Option (Grid 11) := box17503_11_gram2009_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2009_run0_eq : (box17503_11_gram2001_right.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a151a8a15454a151a8a154a94151a851a4a15451a8a15454a151a891a451a4a15454a151a8a154918354a195a851a89031)) = box17503_11_gram2009_run0 := by decide +kernel

private def box17503_11_gram2009_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2009_run0.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a151a8a15454a151a8a154a94151a851a4a15451a8a15454a151a891a451a4a154))).map Grid.toRows)
private def box17503_11_gram2009_run8 : Option (Grid 11) := box17503_11_gram2009_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2009_run8_eq : (box17503_11_gram2009_run0.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a151a8a15454a151a8a154a94151a851a4a15451a8a15454a151a891a451a4a154)) = box17503_11_gram2009_run8 := by decide +kernel

private def box17503_11_gram2009_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2009_run8.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a151a8a15454a151a8a154a94151a851a4))).map Grid.toRows)
private def box17503_11_gram2009_run16 : Option (Grid 11) := box17503_11_gram2009_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2009_run16_eq : (box17503_11_gram2009_run8.bind (run row17503Orientation.signs 8 0x93a851a884a551a4a15454a151a8a15454a151a8a154a94151a851a4)) = box17503_11_gram2009_run16 := by decide +kernel

private def box17503_11_gram2009_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2009_run16.bind (run row17503Orientation.signs 6 0x93a851a884a551a4a15454a1))).map Grid.toRows)
private def box17503_11_gram2009_run24 : Option (Grid 11) := box17503_11_gram2009_run24Rows.map Grid.ofRows
private theorem box17503_11_gram2009_run24_eq : (box17503_11_gram2009_run16.bind (run row17503Orientation.signs 6 0x93a851a884a551a4a15454a1)) = box17503_11_gram2009_run24 := by decide +kernel

private theorem box17503_11_gram2009_run : box17503_11_gram2001_right.bind (run row17503Orientation.signs 30 0x93a851a884a551a4a15454a151a8a15454a151a8a154a94151a851a4a15451a8a15454a151a891a451a4a15454a151a8a154918354a195a851a89031) = box17503_11_gram2009_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x93a851a884a551a4a15454a151a8a15454a151a8a154a94151a851a4a15451a8a15454a151a891a451a4a15454a151a8a154918354a195a851a89031 box17503_11_gram2009_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x93a851a884a551a4a15454a151a8a15454a151a8a154a94151a851a4a15451a8a15454a151a891a451a4a154 box17503_11_gram2009_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x93a851a884a551a4a15454a151a8a15454a151a8a154a94151a851a4 box17503_11_gram2009_run16_eq (box17503_11_gram2009_run24_eq)))

private def box17503_11_gram2009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2009_run24 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram2009_left : Option (Grid 11) := box17503_11_gram2009_leftRows.map Grid.ofRows
private theorem box17503_11_gram2009_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2009_run24 0 0 1 8 (187267179800668) false = box17503_11_gram2009_left := by decide +kernel

private def box17503_11_gram2009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2009_run24 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram2009_right : Option (Grid 11) := box17503_11_gram2009_rightRows.map Grid.ofRows
private theorem box17503_11_gram2009_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2009_run24 0 0 1 8 (187267179800668) true = box17503_11_gram2009_right := by decide +kernel

private def box17503_11_gram2010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2009_left.bind (run row17503Orientation.signs 8 0x905250a192519541a04195809180215091a890a840985092905284a154a1a0815081a941954191a851a890a8928551a4a15454a1a941954151a882a5a154918354a1a251215093a851a850a89184a154a94384a154a1a3814381a08150818031))).map Grid.toRows)
private def box17503_11_gram2010_run0 : Option (Grid 11) := box17503_11_gram2010_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2010_run0_eq : (box17503_11_gram2009_left.bind (run row17503Orientation.signs 8 0x905250a192519541a04195809180215091a890a840985092905284a154a1a0815081a941954191a851a890a8928551a4a15454a1a941954151a882a5a154918354a1a251215093a851a850a89184a154a94384a154a1a3814381a08150818031)) = box17503_11_gram2010_run0 := by decide +kernel

private def box17503_11_gram2010_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2010_run0.bind (run row17503Orientation.signs 8 0x905250a192519541a04195809180215091a890a840985092905284a154a1a0815081a941954191a851a890a8928551a4a15454a1a941954151a882a5a154918354a1a251215093a851a850a89184a154))).map Grid.toRows)
private def box17503_11_gram2010_run8 : Option (Grid 11) := box17503_11_gram2010_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2010_run8_eq : (box17503_11_gram2010_run0.bind (run row17503Orientation.signs 8 0x905250a192519541a04195809180215091a890a840985092905284a154a1a0815081a941954191a851a890a8928551a4a15454a1a941954151a882a5a154918354a1a251215093a851a850a89184a154)) = box17503_11_gram2010_run8 := by decide +kernel

private def box17503_11_gram2010_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2010_run8.bind (run row17503Orientation.signs 8 0x905250a192519541a04195809180215091a890a840985092905284a154a1a0815081a941954191a851a890a8928551a4a15454a1a941954151a882a5a1549183))).map Grid.toRows)
private def box17503_11_gram2010_run16 : Option (Grid 11) := box17503_11_gram2010_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2010_run16_eq : (box17503_11_gram2010_run8.bind (run row17503Orientation.signs 8 0x905250a192519541a04195809180215091a890a840985092905284a154a1a0815081a941954191a851a890a8928551a4a15454a1a941954151a882a5a1549183)) = box17503_11_gram2010_run16 := by decide +kernel

private def box17503_11_gram2010_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2010_run16.bind (run row17503Orientation.signs 8 0x905250a192519541a04195809180215091a890a840985092905284a154a1a0815081a941954191a851a890a8928551a4))).map Grid.toRows)
private def box17503_11_gram2010_run24 : Option (Grid 11) := box17503_11_gram2010_run24Rows.map Grid.ofRows
private theorem box17503_11_gram2010_run24_eq : (box17503_11_gram2010_run16.bind (run row17503Orientation.signs 8 0x905250a192519541a04195809180215091a890a840985092905284a154a1a0815081a941954191a851a890a8928551a4)) = box17503_11_gram2010_run24 := by decide +kernel

private def box17503_11_gram2010_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2010_run24.bind (run row17503Orientation.signs 8 0x905250a192519541a04195809180215091a890a840985092905284a154a1a081))).map Grid.toRows)
private def box17503_11_gram2010_run32 : Option (Grid 11) := box17503_11_gram2010_run32Rows.map Grid.ofRows
private theorem box17503_11_gram2010_run32_eq : (box17503_11_gram2010_run24.bind (run row17503Orientation.signs 8 0x905250a192519541a04195809180215091a890a840985092905284a154a1a081)) = box17503_11_gram2010_run32 := by decide +kernel

private def box17503_11_gram2010_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2010_run32.bind (run row17503Orientation.signs 8 0x905250a192519541a041958091802150))).map Grid.toRows)
private def box17503_11_gram2010_run40 : Option (Grid 11) := box17503_11_gram2010_run40Rows.map Grid.ofRows
private theorem box17503_11_gram2010_run40_eq : (box17503_11_gram2010_run32.bind (run row17503Orientation.signs 8 0x905250a192519541a041958091802150)) = box17503_11_gram2010_run40 := by decide +kernel

private theorem box17503_11_gram2010_run : box17503_11_gram2009_left.bind (run row17503Orientation.signs 48 0x905250a192519541a04195809180215091a890a840985092905284a154a1a0815081a941954191a851a890a8928551a4a15454a1a941954151a882a5a154918354a1a251215093a851a850a89184a154a94384a154a1a3814381a08150818031) = box17503_11_gram2010_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x905250a192519541a04195809180215091a890a840985092905284a154a1a0815081a941954191a851a890a8928551a4a15454a1a941954151a882a5a154918354a1a251215093a851a850a89184a154a94384a154a1a3814381a08150818031 box17503_11_gram2010_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x905250a192519541a04195809180215091a890a840985092905284a154a1a0815081a941954191a851a890a8928551a4a15454a1a941954151a882a5a154918354a1a251215093a851a850a89184a154 box17503_11_gram2010_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x905250a192519541a04195809180215091a890a840985092905284a154a1a0815081a941954191a851a890a8928551a4a15454a1a941954151a882a5a1549183 box17503_11_gram2010_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x905250a192519541a04195809180215091a890a840985092905284a154a1a0815081a941954191a851a890a8928551a4 box17503_11_gram2010_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x905250a192519541a04195809180215091a890a840985092905284a154a1a081 box17503_11_gram2010_run32_eq (box17503_11_gram2010_run40_eq)))))

def box17503_11_gram2010 : Tree 11 := .close 48 0x905250a192519541a04195809180215091a890a840985092905284a154a1a0815081a941954191a851a890a8928551a4a15454a1a941954151a882a5a154918354a1a251215093a851a850a89184a154a94384a154a1a3814381a08150818031
private theorem box17503_11_gram2010_checked : box17503_11_gram2010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2009_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2010_run (by decide +kernel)

private def box17503_11_gram2011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2009_right.bind (run row17503Orientation.signs 4 0xa18551a4a15454a1))).map Grid.toRows)
private def box17503_11_gram2011_run0 : Option (Grid 11) := box17503_11_gram2011_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2011_run0_eq : (box17503_11_gram2009_right.bind (run row17503Orientation.signs 4 0xa18551a4a15454a1)) = box17503_11_gram2011_run0 := by decide +kernel

private theorem box17503_11_gram2011_run : box17503_11_gram2009_right.bind (run row17503Orientation.signs 4 0xa18551a4a15454a1) = box17503_11_gram2011_run0 :=
  box17503_11_gram2011_run0_eq

def box17503_11_gram2011 : Tree 11 := .close 4 0xa18551a4a15454a1
private theorem box17503_11_gram2011_checked : box17503_11_gram2011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2009_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2011_run (by decide +kernel)

def box17503_11_gram2009 : Tree 11 := .split 30 0x93a851a884a551a4a15454a151a8a15454a151a8a154a94151a851a4a15451a8a15454a151a891a451a4a15454a151a8a154918354a195a851a89031 1 8 (187267179800668) box17503_11_gram2010 box17503_11_gram2011
private theorem box17503_11_gram2009_checked : box17503_11_gram2009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2001_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2009_run box17503_11_gram2009_left_eq box17503_11_gram2009_right_eq box17503_11_gram2010_checked box17503_11_gram2011_checked

def box17503_11_gram2001 : Tree 11 := .split 5 0x93819183938191a49183 8 10 (-12231384150710) box17503_11_gram2002 box17503_11_gram2009
theorem box17503_11_gram2001_checked : box17503_11_gram2001.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1979_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram2001_run box17503_11_gram2001_left_eq box17503_11_gram2001_right_eq box17503_11_gram2002_checked box17503_11_gram2009_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
