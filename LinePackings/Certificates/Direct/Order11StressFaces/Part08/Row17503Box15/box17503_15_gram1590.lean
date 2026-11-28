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
private def box17503_15_gram1590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1589_left.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_15_gram1590_run0 : Option (Grid 11) := box17503_15_gram1590_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1590_run0_eq : (box17503_15_gram1589_left.bind (run row17503Orientation.signs 1 0x9031)) = box17503_15_gram1590_run0 := by decide +kernel

private theorem box17503_15_gram1590_run : box17503_15_gram1589_left.bind (run row17503Orientation.signs 1 0x9031) = box17503_15_gram1590_run0 :=
  box17503_15_gram1590_run0_eq

private def box17503_15_gram1590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1590_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram1590_left : Option (Grid 11) := box17503_15_gram1590_leftRows.map Grid.ofRows
private theorem box17503_15_gram1590_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1590_run0 0 0 1 8 (189161105121101) false = box17503_15_gram1590_left := by decide +kernel

private def box17503_15_gram1590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1590_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram1590_right : Option (Grid 11) := box17503_15_gram1590_rightRows.map Grid.ofRows
private theorem box17503_15_gram1590_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1590_run0 0 0 1 8 (189161105121101) true = box17503_15_gram1590_right := by decide +kernel

private def box17503_15_gram1591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1590_left.bind (run row17503Orientation.signs 2 0xa3818031))).map Grid.toRows)
private def box17503_15_gram1591_run0 : Option (Grid 11) := box17503_15_gram1591_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1591_run0_eq : (box17503_15_gram1590_left.bind (run row17503Orientation.signs 2 0xa3818031)) = box17503_15_gram1591_run0 := by decide +kernel

private theorem box17503_15_gram1591_run : box17503_15_gram1590_left.bind (run row17503Orientation.signs 2 0xa3818031) = box17503_15_gram1591_run0 :=
  box17503_15_gram1591_run0_eq

private def box17503_15_gram1591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1591_run0 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1591_left : Option (Grid 11) := box17503_15_gram1591_leftRows.map Grid.ofRows
private theorem box17503_15_gram1591_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1591_run0 0 0 1 10 (109005771662428) false = box17503_15_gram1591_left := by decide +kernel

private def box17503_15_gram1591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1591_run0 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1591_right : Option (Grid 11) := box17503_15_gram1591_rightRows.map Grid.ofRows
private theorem box17503_15_gram1591_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1591_run0 0 0 1 10 (109005771662428) true = box17503_15_gram1591_right := by decide +kernel

private def box17503_15_gram1592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1591_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a075a1a25151a890a1a081a941a031))).map Grid.toRows)
private def box17503_15_gram1592_run0 : Option (Grid 11) := box17503_15_gram1592_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1592_run0_eq : (box17503_15_gram1591_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a075a1a25151a890a1a081a941a031)) = box17503_15_gram1592_run0 := by decide +kernel

private def box17503_15_gram1592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1592_run0.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25121a0a251))).map Grid.toRows)
private def box17503_15_gram1592_run8 : Option (Grid 11) := box17503_15_gram1592_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1592_run8_eq : (box17503_15_gram1592_run0.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25121a0a251)) = box17503_15_gram1592_run8 := by decide +kernel

private theorem box17503_15_gram1592_run : box17503_15_gram1591_left.bind (run row17503Orientation.signs 15 0xa25121a0a25121a0a25121a0a25121a075a1a25151a890a1a081a941a031) = box17503_15_gram1592_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa25121a0a25121a0a25121a0a25121a075a1a25151a890a1a081a941a031 box17503_15_gram1592_run0_eq (box17503_15_gram1592_run8_eq)

private def box17503_15_gram1592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1592_run8 0 0 8 10 (-96727131219248) false).map Grid.toRows)
private def box17503_15_gram1592_left : Option (Grid 11) := box17503_15_gram1592_leftRows.map Grid.ofRows
private theorem box17503_15_gram1592_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1592_run8 0 0 8 10 (-96727131219248) false = box17503_15_gram1592_left := by decide +kernel

private def box17503_15_gram1592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1592_run8 0 0 8 10 (-96727131219248) true).map Grid.toRows)
private def box17503_15_gram1592_right : Option (Grid 11) := box17503_15_gram1592_rightRows.map Grid.ofRows
private theorem box17503_15_gram1592_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1592_run8 0 0 8 10 (-96727131219248) true = box17503_15_gram1592_right := by decide +kernel

private def box17503_15_gram1593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1592_left.bind (run row17503Orientation.signs 8 0x718387a175a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210325121303210718332512130321093a887a154a13251a94121a053a891a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram1593_run0 : Option (Grid 11) := box17503_15_gram1593_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1593_run0_eq : (box17503_15_gram1592_left.bind (run row17503Orientation.signs 8 0x718387a175a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210325121303210718332512130321093a887a154a13251a94121a053a891a851a887a384a1a381a081)) = box17503_15_gram1593_run0 := by decide +kernel

private def box17503_15_gram1593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1593_run0.bind (run row17503Orientation.signs 8 0x718387a175a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210325121303210718332512130321093a887a154a13251a941))).map Grid.toRows)
private def box17503_15_gram1593_run8 : Option (Grid 11) := box17503_15_gram1593_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1593_run8_eq : (box17503_15_gram1593_run0.bind (run row17503Orientation.signs 8 0x718387a175a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210325121303210718332512130321093a887a154a13251a941)) = box17503_15_gram1593_run8 := by decide +kernel

private def box17503_15_gram1593_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1593_run8.bind (run row17503Orientation.signs 8 0x718387a175a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a13251213032103251213032107183))).map Grid.toRows)
private def box17503_15_gram1593_run16 : Option (Grid 11) := box17503_15_gram1593_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1593_run16_eq : (box17503_15_gram1593_run8.bind (run row17503Orientation.signs 8 0x718387a175a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a13251213032103251213032107183)) = box17503_15_gram1593_run16 := by decide +kernel

private def box17503_15_gram1593_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1593_run16.bind (run row17503Orientation.signs 8 0x718387a175a1325121303210718387a1325121303210718387a1325121303210718387a13251213032107183))).map Grid.toRows)
private def box17503_15_gram1593_run24 : Option (Grid 11) := box17503_15_gram1593_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1593_run24_eq : (box17503_15_gram1593_run16.bind (run row17503Orientation.signs 8 0x718387a175a1325121303210718387a1325121303210718387a1325121303210718387a13251213032107183)) = box17503_15_gram1593_run24 := by decide +kernel

private def box17503_15_gram1593_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1593_run24.bind (run row17503Orientation.signs 8 0x718387a175a1325121303210718387a1325121303210718387a13251))).map Grid.toRows)
private def box17503_15_gram1593_run32 : Option (Grid 11) := box17503_15_gram1593_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1593_run32_eq : (box17503_15_gram1593_run24.bind (run row17503Orientation.signs 8 0x718387a175a1325121303210718387a1325121303210718387a13251)) = box17503_15_gram1593_run32 := by decide +kernel

private def box17503_15_gram1593_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1593_run32.bind (run row17503Orientation.signs 6 0x718387a175a1325121303210))).map Grid.toRows)
private def box17503_15_gram1593_run40 : Option (Grid 11) := box17503_15_gram1593_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1593_run40_eq : (box17503_15_gram1593_run32.bind (run row17503Orientation.signs 6 0x718387a175a1325121303210)) = box17503_15_gram1593_run40 := by decide +kernel

private theorem box17503_15_gram1593_run : box17503_15_gram1592_left.bind (run row17503Orientation.signs 46 0x718387a175a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210325121303210718332512130321093a887a154a13251a94121a053a891a851a887a384a1a381a081) = box17503_15_gram1593_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x718387a175a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210325121303210718332512130321093a887a154a13251a94121a053a891a851a887a384a1a381a081 box17503_15_gram1593_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x718387a175a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210325121303210718332512130321093a887a154a13251a941 box17503_15_gram1593_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x718387a175a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a13251213032103251213032107183 box17503_15_gram1593_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x718387a175a1325121303210718387a1325121303210718387a1325121303210718387a13251213032107183 box17503_15_gram1593_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x718387a175a1325121303210718387a1325121303210718387a13251 box17503_15_gram1593_run32_eq (box17503_15_gram1593_run40_eq)))))

private def box17503_15_gram1593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1593_run40 0 0 1 8 (183193870188513) false).map Grid.toRows)
private def box17503_15_gram1593_left : Option (Grid 11) := box17503_15_gram1593_leftRows.map Grid.ofRows
private theorem box17503_15_gram1593_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1593_run40 0 0 1 8 (183193870188513) false = box17503_15_gram1593_left := by decide +kernel

private def box17503_15_gram1593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1593_run40 0 0 1 8 (183193870188513) true).map Grid.toRows)
private def box17503_15_gram1593_right : Option (Grid 11) := box17503_15_gram1593_rightRows.map Grid.ofRows
private theorem box17503_15_gram1593_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1593_run40 0 0 1 8 (183193870188513) true = box17503_15_gram1593_right := by decide +kernel

private def box17503_15_gram1594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1593_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a285918497a3a94384a192a1a3814381a2517251823121303210))).map Grid.toRows)
private def box17503_15_gram1594_run0 : Option (Grid 11) := box17503_15_gram1594_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1594_run0_eq : (box17503_15_gram1593_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a285918497a3a94384a192a1a3814381a2517251823121303210)) = box17503_15_gram1594_run0 := by decide +kernel

private def box17503_15_gram1594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1594_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a285918497a3a94384a1))).map Grid.toRows)
private def box17503_15_gram1594_run8 : Option (Grid 11) := box17503_15_gram1594_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1594_run8_eq : (box17503_15_gram1594_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a285918497a3a94384a1)) = box17503_15_gram1594_run8 := by decide +kernel

private def box17503_15_gram1594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1594_run8.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_15_gram1594_run16 : Option (Grid 11) := box17503_15_gram1594_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1594_run16_eq : (box17503_15_gram1594_run8.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_15_gram1594_run16 := by decide +kernel

private theorem box17503_15_gram1594_run : box17503_15_gram1593_left.bind (run row17503Orientation.signs 18 0x312032a921a993a89276a285918497a3a94384a192a1a3814381a2517251823121303210) = box17503_15_gram1594_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x312032a921a993a89276a285918497a3a94384a192a1a3814381a2517251823121303210 box17503_15_gram1594_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a993a89276a285918497a3a94384a1 box17503_15_gram1594_run8_eq (box17503_15_gram1594_run16_eq))

def box17503_15_gram1594 : Tree 11 := .close 18 0x312032a921a993a89276a285918497a3a94384a192a1a3814381a2517251823121303210
private theorem box17503_15_gram1594_checked : box17503_15_gram1594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1593_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1594_run (by decide +kernel)

private def box17503_15_gram1595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1593_right.bind (run row17503Orientation.signs 8 0x21766194718364536592637254a192a14381a25172513251a94121a095a853a891a851a87296918487a371839543976287a184a192a1a3814381a081a25172518031))).map Grid.toRows)
private def box17503_15_gram1595_run0 : Option (Grid 11) := box17503_15_gram1595_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1595_run0_eq : (box17503_15_gram1593_right.bind (run row17503Orientation.signs 8 0x21766194718364536592637254a192a14381a25172513251a94121a095a853a891a851a87296918487a371839543976287a184a192a1a3814381a081a25172518031)) = box17503_15_gram1595_run0 := by decide +kernel

private def box17503_15_gram1595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1595_run0.bind (run row17503Orientation.signs 8 0x21766194718364536592637254a192a14381a25172513251a94121a095a853a891a851a87296918487a371839543976287a1))).map Grid.toRows)
private def box17503_15_gram1595_run8 : Option (Grid 11) := box17503_15_gram1595_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1595_run8_eq : (box17503_15_gram1595_run0.bind (run row17503Orientation.signs 8 0x21766194718364536592637254a192a14381a25172513251a94121a095a853a891a851a87296918487a371839543976287a1)) = box17503_15_gram1595_run8 := by decide +kernel

private def box17503_15_gram1595_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1595_run8.bind (run row17503Orientation.signs 8 0x21766194718364536592637254a192a14381a25172513251a94121a095a853a891a8))).map Grid.toRows)
private def box17503_15_gram1595_run16 : Option (Grid 11) := box17503_15_gram1595_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1595_run16_eq : (box17503_15_gram1595_run8.bind (run row17503Orientation.signs 8 0x21766194718364536592637254a192a14381a25172513251a94121a095a853a891a8)) = box17503_15_gram1595_run16 := by decide +kernel

private def box17503_15_gram1595_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1595_run16.bind (run row17503Orientation.signs 8 0x21766194718364536592637254a192a14381))).map Grid.toRows)
private def box17503_15_gram1595_run24 : Option (Grid 11) := box17503_15_gram1595_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1595_run24_eq : (box17503_15_gram1595_run16.bind (run row17503Orientation.signs 8 0x21766194718364536592637254a192a14381)) = box17503_15_gram1595_run24 := by decide +kernel

private def box17503_15_gram1595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1595_run24.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_15_gram1595_run32 : Option (Grid 11) := box17503_15_gram1595_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1595_run32_eq : (box17503_15_gram1595_run24.bind (run row17503Orientation.signs 1 0x2176)) = box17503_15_gram1595_run32 := by decide +kernel

private theorem box17503_15_gram1595_run : box17503_15_gram1593_right.bind (run row17503Orientation.signs 33 0x21766194718364536592637254a192a14381a25172513251a94121a095a853a891a851a87296918487a371839543976287a184a192a1a3814381a081a25172518031) = box17503_15_gram1595_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x21766194718364536592637254a192a14381a25172513251a94121a095a853a891a851a87296918487a371839543976287a184a192a1a3814381a081a25172518031 box17503_15_gram1595_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x21766194718364536592637254a192a14381a25172513251a94121a095a853a891a851a87296918487a371839543976287a1 box17503_15_gram1595_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x21766194718364536592637254a192a14381a25172513251a94121a095a853a891a8 box17503_15_gram1595_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x21766194718364536592637254a192a14381 box17503_15_gram1595_run24_eq (box17503_15_gram1595_run32_eq))))

def box17503_15_gram1595 : Tree 11 := .close 33 0x21766194718364536592637254a192a14381a25172513251a94121a095a853a891a851a87296918487a371839543976287a184a192a1a3814381a081a25172518031
private theorem box17503_15_gram1595_checked : box17503_15_gram1595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1593_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1595_run (by decide +kernel)

def box17503_15_gram1593 : Tree 11 := .split 46 0x718387a175a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210325121303210718332512130321093a887a154a13251a94121a053a891a851a887a384a1a381a081 1 8 (183193870188513) box17503_15_gram1594 box17503_15_gram1595
private theorem box17503_15_gram1593_checked : box17503_15_gram1593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1592_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1593_run box17503_15_gram1593_left_eq box17503_15_gram1593_right_eq box17503_15_gram1594_checked box17503_15_gram1595_checked

private def box17503_15_gram1596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1592_right.bind (run row17503Orientation.signs 8 0x409890a2a09292a1a251a941a04121a091804098927690a2905292a1a2517251502121a09276954397a175a154a193814381a2517251a94121a091a851a850a89184908484a140a1a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1596_run0 : Option (Grid 11) := box17503_15_gram1596_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1596_run0_eq : (box17503_15_gram1592_right.bind (run row17503Orientation.signs 8 0x409890a2a09292a1a251a941a04121a091804098927690a2905292a1a2517251502121a09276954397a175a154a193814381a2517251a94121a091a851a850a89184908484a140a1a081a25121a0)) = box17503_15_gram1596_run0 := by decide +kernel

private def box17503_15_gram1596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1596_run0.bind (run row17503Orientation.signs 8 0x409890a2a09292a1a251a941a04121a091804098927690a2905292a1a2517251502121a09276954397a175a154a193814381a2517251a94121a091a851a8))).map Grid.toRows)
private def box17503_15_gram1596_run8 : Option (Grid 11) := box17503_15_gram1596_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1596_run8_eq : (box17503_15_gram1596_run0.bind (run row17503Orientation.signs 8 0x409890a2a09292a1a251a941a04121a091804098927690a2905292a1a2517251502121a09276954397a175a154a193814381a2517251a94121a091a851a8)) = box17503_15_gram1596_run8 := by decide +kernel

private def box17503_15_gram1596_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1596_run8.bind (run row17503Orientation.signs 8 0x409890a2a09292a1a251a941a04121a091804098927690a2905292a1a2517251502121a09276954397a175a154a1))).map Grid.toRows)
private def box17503_15_gram1596_run16 : Option (Grid 11) := box17503_15_gram1596_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1596_run16_eq : (box17503_15_gram1596_run8.bind (run row17503Orientation.signs 8 0x409890a2a09292a1a251a941a04121a091804098927690a2905292a1a2517251502121a09276954397a175a154a1)) = box17503_15_gram1596_run16 := by decide +kernel

private def box17503_15_gram1596_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1596_run16.bind (run row17503Orientation.signs 8 0x409890a2a09292a1a251a941a04121a091804098927690a2905292a1a251))).map Grid.toRows)
private def box17503_15_gram1596_run24 : Option (Grid 11) := box17503_15_gram1596_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1596_run24_eq : (box17503_15_gram1596_run16.bind (run row17503Orientation.signs 8 0x409890a2a09292a1a251a941a04121a091804098927690a2905292a1a251)) = box17503_15_gram1596_run24 := by decide +kernel

private def box17503_15_gram1596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1596_run24.bind (run row17503Orientation.signs 7 0x409890a2a09292a1a251a941a041))).map Grid.toRows)
private def box17503_15_gram1596_run32 : Option (Grid 11) := box17503_15_gram1596_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1596_run32_eq : (box17503_15_gram1596_run24.bind (run row17503Orientation.signs 7 0x409890a2a09292a1a251a941a041)) = box17503_15_gram1596_run32 := by decide +kernel

private theorem box17503_15_gram1596_run : box17503_15_gram1592_right.bind (run row17503Orientation.signs 39 0x409890a2a09292a1a251a941a04121a091804098927690a2905292a1a2517251502121a09276954397a175a154a193814381a2517251a94121a091a851a850a89184908484a140a1a081a25121a0) = box17503_15_gram1596_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x409890a2a09292a1a251a941a04121a091804098927690a2905292a1a2517251502121a09276954397a175a154a193814381a2517251a94121a091a851a850a89184908484a140a1a081a25121a0 box17503_15_gram1596_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x409890a2a09292a1a251a941a04121a091804098927690a2905292a1a2517251502121a09276954397a175a154a193814381a2517251a94121a091a851a8 box17503_15_gram1596_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x409890a2a09292a1a251a941a04121a091804098927690a2905292a1a2517251502121a09276954397a175a154a1 box17503_15_gram1596_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x409890a2a09292a1a251a941a04121a091804098927690a2905292a1a251 box17503_15_gram1596_run24_eq (box17503_15_gram1596_run32_eq))))

def box17503_15_gram1596 : Tree 11 := .close 39 0x409890a2a09292a1a251a941a04121a091804098927690a2905292a1a2517251502121a09276954397a175a154a193814381a2517251a94121a091a851a850a89184908484a140a1a081a25121a0
private theorem box17503_15_gram1596_checked : box17503_15_gram1596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1592_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1596_run (by decide +kernel)

def box17503_15_gram1592 : Tree 11 := .split 15 0xa25121a0a25121a0a25121a0a25121a075a1a25151a890a1a081a941a031 8 10 (-96727131219248) box17503_15_gram1593 box17503_15_gram1596
private theorem box17503_15_gram1592_checked : box17503_15_gram1592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1591_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1592_run box17503_15_gram1592_left_eq box17503_15_gram1592_right_eq box17503_15_gram1593_checked box17503_15_gram1596_checked

private def box17503_15_gram1597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1591_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0954354a143819081a251215053a891a851a850a891a451a4908484a190a140a1a081a941a031))).map Grid.toRows)
private def box17503_15_gram1597_run0 : Option (Grid 11) := box17503_15_gram1597_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1597_run0_eq : (box17503_15_gram1591_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0954354a143819081a251215053a891a851a850a891a451a4908484a190a140a1a081a941a031)) = box17503_15_gram1597_run0 := by decide +kernel

private def box17503_15_gram1597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1597_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0954354a143819081a251215053a891a851a850a891a4))).map Grid.toRows)
private def box17503_15_gram1597_run8 : Option (Grid 11) := box17503_15_gram1597_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1597_run8_eq : (box17503_15_gram1597_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0954354a143819081a251215053a891a851a850a891a4)) = box17503_15_gram1597_run8 := by decide +kernel

private def box17503_15_gram1597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1597_run8.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0954354a14381))).map Grid.toRows)
private def box17503_15_gram1597_run16 : Option (Grid 11) := box17503_15_gram1597_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1597_run16_eq : (box17503_15_gram1597_run8.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0954354a14381)) = box17503_15_gram1597_run16 := by decide +kernel

private theorem box17503_15_gram1597_run : box17503_15_gram1591_right.bind (run row17503Orientation.signs 23 0xa25121a0a25121a0954354a143819081a251215053a891a851a850a891a451a4908484a190a140a1a081a941a031) = box17503_15_gram1597_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa25121a0a25121a0954354a143819081a251215053a891a851a850a891a451a4908484a190a140a1a081a941a031 box17503_15_gram1597_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa25121a0a25121a0954354a143819081a251215053a891a851a850a891a4 box17503_15_gram1597_run8_eq (box17503_15_gram1597_run16_eq))

private def box17503_15_gram1597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1597_run16 0 0 8 10 (-96727131219248) false).map Grid.toRows)
private def box17503_15_gram1597_left : Option (Grid 11) := box17503_15_gram1597_leftRows.map Grid.ofRows
private theorem box17503_15_gram1597_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1597_run16 0 0 8 10 (-96727131219248) false = box17503_15_gram1597_left := by decide +kernel

private def box17503_15_gram1597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1597_run16 0 0 8 10 (-96727131219248) true).map Grid.toRows)
private def box17503_15_gram1597_right : Option (Grid 11) := box17503_15_gram1597_rightRows.map Grid.ofRows
private theorem box17503_15_gram1597_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1597_run16 0 0 8 10 (-96727131219248) true = box17503_15_gram1597_right := by decide +kernel

private def box17503_15_gram1598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1597_left.bind (run row17503Orientation.signs 8 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1a2513251823150212130321087a5605275a142513251213032108295619471835043435132512130321064a995a887a575a154a192a13251a94121a053a891a851a887a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1598_run0 : Option (Grid 11) := box17503_15_gram1598_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1598_run0_eq : (box17503_15_gram1597_left.bind (run row17503Orientation.signs 8 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1a2513251823150212130321087a5605275a142513251213032108295619471835043435132512130321064a995a887a575a154a192a13251a94121a053a891a851a887a184a140a1a381a081a25121a0)) = box17503_15_gram1598_run0 := by decide +kernel

private def box17503_15_gram1598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1598_run0.bind (run row17503Orientation.signs 8 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1a2513251823150212130321087a5605275a142513251213032108295619471835043435132512130321064a995a887a575a154a192a13251a94121a053a891a8))).map Grid.toRows)
private def box17503_15_gram1598_run8 : Option (Grid 11) := box17503_15_gram1598_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1598_run8_eq : (box17503_15_gram1598_run0.bind (run row17503Orientation.signs 8 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1a2513251823150212130321087a5605275a142513251213032108295619471835043435132512130321064a995a887a575a154a192a13251a94121a053a891a8)) = box17503_15_gram1598_run8 := by decide +kernel

private def box17503_15_gram1598_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1598_run8.bind (run row17503Orientation.signs 8 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1a2513251823150212130321087a5605275a142513251213032108295619471835043435132512130321064a995a887a5))).map Grid.toRows)
private def box17503_15_gram1598_run16 : Option (Grid 11) := box17503_15_gram1598_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1598_run16_eq : (box17503_15_gram1598_run8.bind (run row17503Orientation.signs 8 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1a2513251823150212130321087a5605275a142513251213032108295619471835043435132512130321064a995a887a5)) = box17503_15_gram1598_run16 := by decide +kernel

private def box17503_15_gram1598_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1598_run16.bind (run row17503Orientation.signs 8 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1a2513251823150212130321087a5605275a14251325121303210829561947183))).map Grid.toRows)
private def box17503_15_gram1598_run24 : Option (Grid 11) := box17503_15_gram1598_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1598_run24_eq : (box17503_15_gram1598_run16.bind (run row17503Orientation.signs 8 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1a2513251823150212130321087a5605275a14251325121303210829561947183)) = box17503_15_gram1598_run24 := by decide +kernel

private def box17503_15_gram1598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1598_run24.bind (run row17503Orientation.signs 8 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1a2513251823150212130321087a56052))).map Grid.toRows)
private def box17503_15_gram1598_run32 : Option (Grid 11) := box17503_15_gram1598_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1598_run32_eq : (box17503_15_gram1598_run24.bind (run row17503Orientation.signs 8 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1a2513251823150212130321087a56052)) = box17503_15_gram1598_run32 := by decide +kernel

private def box17503_15_gram1598_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1598_run32.bind (run row17503Orientation.signs 8 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1))).map Grid.toRows)
private def box17503_15_gram1598_run40 : Option (Grid 11) := box17503_15_gram1598_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1598_run40_eq : (box17503_15_gram1598_run32.bind (run row17503Orientation.signs 8 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1)) = box17503_15_gram1598_run40 := by decide +kernel

private def box17503_15_gram1598_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1598_run40.bind (run row17503Orientation.signs 8 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180))).map Grid.toRows)
private def box17503_15_gram1598_run48 : Option (Grid 11) := box17503_15_gram1598_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1598_run48_eq : (box17503_15_gram1598_run40.bind (run row17503Orientation.signs 8 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180)) = box17503_15_gram1598_run48 := by decide +kernel

private def box17503_15_gram1598_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1598_run48.bind (run row17503Orientation.signs 8 0x21766194718387a264826452615272a142a172618231652191802130321082a9a28561948692645261529052))).map Grid.toRows)
private def box17503_15_gram1598_run56 : Option (Grid 11) := box17503_15_gram1598_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1598_run56_eq : (box17503_15_gram1598_run48.bind (run row17503Orientation.signs 8 0x21766194718387a264826452615272a142a172618231652191802130321082a9a28561948692645261529052)) = box17503_15_gram1598_run56 := by decide +kernel

private def box17503_15_gram1598_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1598_run56.bind (run row17503Orientation.signs 8 0x21766194718387a264826452615272a142a172618231652191802130))).map Grid.toRows)
private def box17503_15_gram1598_run64 : Option (Grid 11) := box17503_15_gram1598_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1598_run64_eq : (box17503_15_gram1598_run56.bind (run row17503Orientation.signs 8 0x21766194718387a264826452615272a142a172618231652191802130)) = box17503_15_gram1598_run64 := by decide +kernel

private def box17503_15_gram1598_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1598_run64.bind (run row17503Orientation.signs 6 0x21766194718387a264826452))).map Grid.toRows)
private def box17503_15_gram1598_run72 : Option (Grid 11) := box17503_15_gram1598_run72Rows.map Grid.ofRows
private theorem box17503_15_gram1598_run72_eq : (box17503_15_gram1598_run64.bind (run row17503Orientation.signs 6 0x21766194718387a264826452)) = box17503_15_gram1598_run72 := by decide +kernel

private theorem box17503_15_gram1598_run : box17503_15_gram1597_left.bind (run row17503Orientation.signs 78 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1a2513251823150212130321087a5605275a142513251213032108295619471835043435132512130321064a995a887a575a154a192a13251a94121a053a891a851a887a184a140a1a381a081a25121a0) = box17503_15_gram1598_run72 :=
  run_from_eq row17503Orientation.signs 8 70 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1a2513251823150212130321087a5605275a142513251213032108295619471835043435132512130321064a995a887a575a154a192a13251a94121a053a891a851a887a184a140a1a381a081a25121a0 box17503_15_gram1598_run0_eq (run_from_eq row17503Orientation.signs 8 62 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1a2513251823150212130321087a5605275a142513251213032108295619471835043435132512130321064a995a887a575a154a192a13251a94121a053a891a8 box17503_15_gram1598_run8_eq (run_from_eq row17503Orientation.signs 8 54 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1a2513251823150212130321087a5605275a142513251213032108295619471835043435132512130321064a995a887a5 box17503_15_gram1598_run16_eq (run_from_eq row17503Orientation.signs 8 46 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1a2513251823150212130321087a5605275a14251325121303210829561947183 box17503_15_gram1598_run24_eq (run_from_eq row17503Orientation.signs 8 38 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1a2513251823150212130321087a56052 box17503_15_gram1598_run32_eq (run_from_eq row17503Orientation.signs 8 30 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1 box17503_15_gram1598_run40_eq (run_from_eq row17503Orientation.signs 8 22 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180 box17503_15_gram1598_run48_eq (run_from_eq row17503Orientation.signs 8 14 0x21766194718387a264826452615272a142a172618231652191802130321082a9a28561948692645261529052 box17503_15_gram1598_run56_eq (run_from_eq row17503Orientation.signs 8 6 0x21766194718387a264826452615272a142a172618231652191802130 box17503_15_gram1598_run64_eq (box17503_15_gram1598_run72_eq)))))))))

def box17503_15_gram1598 : Tree 11 := .close 78 0x21766194718387a264826452615272a142a172618231652191802130321082a9a2856194869264526152905292a142a172513251a941823165219180213061203210a28571836592905292a1a2513251823150212130321087a5605275a142513251213032108295619471835043435132512130321064a995a887a575a154a192a13251a94121a053a891a851a887a184a140a1a381a081a25121a0
private theorem box17503_15_gram1598_checked : box17503_15_gram1598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1597_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1598_run (by decide +kernel)

private def box17503_15_gram1599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1597_right.bind (run row17503Orientation.signs 8 0x75a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a132512130325121a0321093a8718387a1a251a94121a053a891a851a887a384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1599_run0 : Option (Grid 11) := box17503_15_gram1599_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1599_run0_eq : (box17503_15_gram1597_right.bind (run row17503Orientation.signs 8 0x75a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a132512130325121a0321093a8718387a1a251a94121a053a891a851a887a384a1a381a081a25121a0)) = box17503_15_gram1599_run0 := by decide +kernel

private def box17503_15_gram1599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1599_run0.bind (run row17503Orientation.signs 8 0x75a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a132512130325121a0321093a8718387a1a251a94121a053a8))).map Grid.toRows)
private def box17503_15_gram1599_run8 : Option (Grid 11) := box17503_15_gram1599_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1599_run8_eq : (box17503_15_gram1599_run0.bind (run row17503Orientation.signs 8 0x75a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a132512130325121a0321093a8718387a1a251a94121a053a8)) = box17503_15_gram1599_run8 := by decide +kernel

private def box17503_15_gram1599_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1599_run8.bind (run row17503Orientation.signs 8 0x75a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a132512130325121a0))).map Grid.toRows)
private def box17503_15_gram1599_run16 : Option (Grid 11) := box17503_15_gram1599_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1599_run16_eq : (box17503_15_gram1599_run8.bind (run row17503Orientation.signs 8 0x75a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a132512130325121a0)) = box17503_15_gram1599_run16 := by decide +kernel

private def box17503_15_gram1599_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1599_run16.bind (run row17503Orientation.signs 8 0x75a1325121303210718387a1325121303210718387a1325121303210718387a13251))).map Grid.toRows)
private def box17503_15_gram1599_run24 : Option (Grid 11) := box17503_15_gram1599_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1599_run24_eq : (box17503_15_gram1599_run16.bind (run row17503Orientation.signs 8 0x75a1325121303210718387a1325121303210718387a1325121303210718387a13251)) = box17503_15_gram1599_run24 := by decide +kernel

private def box17503_15_gram1599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1599_run24.bind (run row17503Orientation.signs 8 0x75a1325121303210718387a1325121303210))).map Grid.toRows)
private def box17503_15_gram1599_run32 : Option (Grid 11) := box17503_15_gram1599_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1599_run32_eq : (box17503_15_gram1599_run24.bind (run row17503Orientation.signs 8 0x75a1325121303210718387a1325121303210)) = box17503_15_gram1599_run32 := by decide +kernel

private def box17503_15_gram1599_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1599_run32.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_15_gram1599_run40 : Option (Grid 11) := box17503_15_gram1599_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1599_run40_eq : (box17503_15_gram1599_run32.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_15_gram1599_run40 := by decide +kernel

private theorem box17503_15_gram1599_run : box17503_15_gram1597_right.bind (run row17503Orientation.signs 41 0x75a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a132512130325121a0321093a8718387a1a251a94121a053a891a851a887a384a1a381a081a25121a0) = box17503_15_gram1599_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x75a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a132512130325121a0321093a8718387a1a251a94121a053a891a851a887a384a1a381a081a25121a0 box17503_15_gram1599_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x75a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a132512130325121a0321093a8718387a1a251a94121a053a8 box17503_15_gram1599_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x75a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a132512130325121a0 box17503_15_gram1599_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x75a1325121303210718387a1325121303210718387a1325121303210718387a13251 box17503_15_gram1599_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x75a1325121303210718387a1325121303210 box17503_15_gram1599_run32_eq (box17503_15_gram1599_run40_eq)))))

private def box17503_15_gram1599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1599_run40 0 0 1 8 (183193870188513) false).map Grid.toRows)
private def box17503_15_gram1599_left : Option (Grid 11) := box17503_15_gram1599_leftRows.map Grid.ofRows
private theorem box17503_15_gram1599_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1599_run40 0 0 1 8 (183193870188513) false = box17503_15_gram1599_left := by decide +kernel

private def box17503_15_gram1599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1599_run40 0 0 1 8 (183193870188513) true).map Grid.toRows)
private def box17503_15_gram1599_right : Option (Grid 11) := box17503_15_gram1599_rightRows.map Grid.ofRows
private theorem box17503_15_gram1599_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1599_run40 0 0 1 8 (183193870188513) true = box17503_15_gram1599_right := by decide +kernel

private def box17503_15_gram1600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1599_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276918497a3a94384a192a1a3814381a251725121303210))).map Grid.toRows)
private def box17503_15_gram1600_run0 : Option (Grid 11) := box17503_15_gram1600_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1600_run0_eq : (box17503_15_gram1599_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276918497a3a94384a192a1a3814381a251725121303210)) = box17503_15_gram1600_run0 := by decide +kernel

private def box17503_15_gram1600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1600_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276918497a3a943))).map Grid.toRows)
private def box17503_15_gram1600_run8 : Option (Grid 11) := box17503_15_gram1600_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1600_run8_eq : (box17503_15_gram1600_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276918497a3a943)) = box17503_15_gram1600_run8 := by decide +kernel

private theorem box17503_15_gram1600_run : box17503_15_gram1599_left.bind (run row17503Orientation.signs 16 0x312032a921a993a89276918497a3a94384a192a1a3814381a251725121303210) = box17503_15_gram1600_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x312032a921a993a89276918497a3a94384a192a1a3814381a251725121303210 box17503_15_gram1600_run0_eq (box17503_15_gram1600_run8_eq)

def box17503_15_gram1600 : Tree 11 := .close 16 0x312032a921a993a89276918497a3a94384a192a1a3814381a251725121303210
private theorem box17503_15_gram1600_checked : box17503_15_gram1600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1599_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1600_run (by decide +kernel)

private def box17503_15_gram1601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1599_right.bind (run row17503Orientation.signs 8 0x927692a1a25172512130321032a997a893a891a851a887a3a943a38193814381a251))).map Grid.toRows)
private def box17503_15_gram1601_run0 : Option (Grid 11) := box17503_15_gram1601_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1601_run0_eq : (box17503_15_gram1599_right.bind (run row17503Orientation.signs 8 0x927692a1a25172512130321032a997a893a891a851a887a3a943a38193814381a251)) = box17503_15_gram1601_run0 := by decide +kernel

private def box17503_15_gram1601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1601_run0.bind (run row17503Orientation.signs 8 0x927692a1a25172512130321032a997a893a8))).map Grid.toRows)
private def box17503_15_gram1601_run8 : Option (Grid 11) := box17503_15_gram1601_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1601_run8_eq : (box17503_15_gram1601_run0.bind (run row17503Orientation.signs 8 0x927692a1a25172512130321032a997a893a8)) = box17503_15_gram1601_run8 := by decide +kernel

private def box17503_15_gram1601_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1601_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_15_gram1601_run16 : Option (Grid 11) := box17503_15_gram1601_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1601_run16_eq : (box17503_15_gram1601_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_15_gram1601_run16 := by decide +kernel

private theorem box17503_15_gram1601_run : box17503_15_gram1599_right.bind (run row17503Orientation.signs 17 0x927692a1a25172512130321032a997a893a891a851a887a3a943a38193814381a251) = box17503_15_gram1601_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927692a1a25172512130321032a997a893a891a851a887a3a943a38193814381a251 box17503_15_gram1601_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927692a1a25172512130321032a997a893a8 box17503_15_gram1601_run8_eq (box17503_15_gram1601_run16_eq))

def box17503_15_gram1601 : Tree 11 := .close 17 0x927692a1a25172512130321032a997a893a891a851a887a3a943a38193814381a251
private theorem box17503_15_gram1601_checked : box17503_15_gram1601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1599_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1601_run (by decide +kernel)

def box17503_15_gram1599 : Tree 11 := .split 41 0x75a1325121303210718387a1325121303210718387a1325121303210718387a1325121303210718387a132512130325121a0321093a8718387a1a251a94121a053a891a851a887a384a1a381a081a25121a0 1 8 (183193870188513) box17503_15_gram1600 box17503_15_gram1601
private theorem box17503_15_gram1599_checked : box17503_15_gram1599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1597_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1599_run box17503_15_gram1599_left_eq box17503_15_gram1599_right_eq box17503_15_gram1600_checked box17503_15_gram1601_checked

def box17503_15_gram1597 : Tree 11 := .split 23 0xa25121a0a25121a0954354a143819081a251215053a891a851a850a891a451a4908484a190a140a1a081a941a031 8 10 (-96727131219248) box17503_15_gram1598 box17503_15_gram1599
private theorem box17503_15_gram1597_checked : box17503_15_gram1597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1591_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1597_run box17503_15_gram1597_left_eq box17503_15_gram1597_right_eq box17503_15_gram1598_checked box17503_15_gram1599_checked

def box17503_15_gram1591 : Tree 11 := .split 2 0xa3818031 1 10 (109005771662428) box17503_15_gram1592 box17503_15_gram1597
private theorem box17503_15_gram1591_checked : box17503_15_gram1591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1590_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1591_run box17503_15_gram1591_left_eq box17503_15_gram1591_right_eq box17503_15_gram1592_checked box17503_15_gram1597_checked

private def box17503_15_gram1602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1590_right.bind (run row17503Orientation.signs 8 0x5198745195a8954375a154a193814381a94153a891a851a8a381a08184318031))).map Grid.toRows)
private def box17503_15_gram1602_run0 : Option (Grid 11) := box17503_15_gram1602_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1602_run0_eq : (box17503_15_gram1590_right.bind (run row17503Orientation.signs 8 0x5198745195a8954375a154a193814381a94153a891a851a8a381a08184318031)) = box17503_15_gram1602_run0 := by decide +kernel

private def box17503_15_gram1602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1602_run0.bind (run row17503Orientation.signs 8 0x5198745195a8954375a154a193814381))).map Grid.toRows)
private def box17503_15_gram1602_run8 : Option (Grid 11) := box17503_15_gram1602_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1602_run8_eq : (box17503_15_gram1602_run0.bind (run row17503Orientation.signs 8 0x5198745195a8954375a154a193814381)) = box17503_15_gram1602_run8 := by decide +kernel

private theorem box17503_15_gram1602_run : box17503_15_gram1590_right.bind (run row17503Orientation.signs 16 0x5198745195a8954375a154a193814381a94153a891a851a8a381a08184318031) = box17503_15_gram1602_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x5198745195a8954375a154a193814381a94153a891a851a8a381a08184318031 box17503_15_gram1602_run0_eq (box17503_15_gram1602_run8_eq)

private def box17503_15_gram1602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1602_run8 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1602_left : Option (Grid 11) := box17503_15_gram1602_leftRows.map Grid.ofRows
private theorem box17503_15_gram1602_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1602_run8 0 0 1 10 (109005771662428) false = box17503_15_gram1602_left := by decide +kernel

private def box17503_15_gram1602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1602_run8 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1602_right : Option (Grid 11) := box17503_15_gram1602_rightRows.map Grid.ofRows
private theorem box17503_15_gram1602_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1602_run8 0 0 1 10 (109005771662428) true = box17503_15_gram1602_right := by decide +kernel

private def box17503_15_gram1603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1602_left.bind (run row17503Orientation.signs 6 0xa0414031438184a174a154a1))).map Grid.toRows)
private def box17503_15_gram1603_run0 : Option (Grid 11) := box17503_15_gram1603_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1603_run0_eq : (box17503_15_gram1602_left.bind (run row17503Orientation.signs 6 0xa0414031438184a174a154a1)) = box17503_15_gram1603_run0 := by decide +kernel

private theorem box17503_15_gram1603_run : box17503_15_gram1602_left.bind (run row17503Orientation.signs 6 0xa0414031438184a174a154a1) = box17503_15_gram1603_run0 :=
  box17503_15_gram1603_run0_eq

private def box17503_15_gram1603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1603_run0 0 0 8 10 (-96727131219248) false).map Grid.toRows)
private def box17503_15_gram1603_left : Option (Grid 11) := box17503_15_gram1603_leftRows.map Grid.ofRows
private theorem box17503_15_gram1603_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1603_run0 0 0 8 10 (-96727131219248) false = box17503_15_gram1603_left := by decide +kernel

private def box17503_15_gram1603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1603_run0 0 0 8 10 (-96727131219248) true).map Grid.toRows)
private def box17503_15_gram1603_right : Option (Grid 11) := box17503_15_gram1603_rightRows.map Grid.ofRows
private theorem box17503_15_gram1603_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1603_run0 0 0 8 10 (-96727131219248) true = box17503_15_gram1603_right := by decide +kernel

private def box17503_15_gram1604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1603_left.bind (run row17503Orientation.signs 8 0xa25121a06194a251a041403121a064a995a84381a251a941215091a851a850a884a1a081))).map Grid.toRows)
private def box17503_15_gram1604_run0 : Option (Grid 11) := box17503_15_gram1604_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1604_run0_eq : (box17503_15_gram1603_left.bind (run row17503Orientation.signs 8 0xa25121a06194a251a041403121a064a995a84381a251a941215091a851a850a884a1a081)) = box17503_15_gram1604_run0 := by decide +kernel

private def box17503_15_gram1604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1604_run0.bind (run row17503Orientation.signs 8 0xa25121a06194a251a041403121a064a995a84381))).map Grid.toRows)
private def box17503_15_gram1604_run8 : Option (Grid 11) := box17503_15_gram1604_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1604_run8_eq : (box17503_15_gram1604_run0.bind (run row17503Orientation.signs 8 0xa25121a06194a251a041403121a064a995a84381)) = box17503_15_gram1604_run8 := by decide +kernel

private def box17503_15_gram1604_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1604_run8.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_15_gram1604_run16 : Option (Grid 11) := box17503_15_gram1604_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1604_run16_eq : (box17503_15_gram1604_run8.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_15_gram1604_run16 := by decide +kernel

private theorem box17503_15_gram1604_run : box17503_15_gram1603_left.bind (run row17503Orientation.signs 18 0xa25121a06194a251a041403121a064a995a84381a251a941215091a851a850a884a1a081) = box17503_15_gram1604_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa25121a06194a251a041403121a064a995a84381a251a941215091a851a850a884a1a081 box17503_15_gram1604_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a06194a251a041403121a064a995a84381 box17503_15_gram1604_run8_eq (box17503_15_gram1604_run16_eq))

private def box17503_15_gram1604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1604_run16 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1604_left : Option (Grid 11) := box17503_15_gram1604_leftRows.map Grid.ofRows
private theorem box17503_15_gram1604_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1604_run16 0 0 1 8 (195128340053689) false = box17503_15_gram1604_left := by decide +kernel

private def box17503_15_gram1604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1604_run16 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1604_right : Option (Grid 11) := box17503_15_gram1604_rightRows.map Grid.ofRows
private theorem box17503_15_gram1604_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1604_run16 0 0 1 8 (195128340053689) true = box17503_15_gram1604_right := by decide +kernel

private def box17503_15_gram1605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1604_left.bind (run row17503Orientation.signs 8 0x217661546453715375a1725165212130612032107153605275a154a13251503121a053a851a8a381a081a251803121a0))).map Grid.toRows)
private def box17503_15_gram1605_run0 : Option (Grid 11) := box17503_15_gram1605_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1605_run0_eq : (box17503_15_gram1604_left.bind (run row17503Orientation.signs 8 0x217661546453715375a1725165212130612032107153605275a154a13251503121a053a851a8a381a081a251803121a0)) = box17503_15_gram1605_run0 := by decide +kernel

private def box17503_15_gram1605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1605_run0.bind (run row17503Orientation.signs 8 0x217661546453715375a1725165212130612032107153605275a154a132515031))).map Grid.toRows)
private def box17503_15_gram1605_run8 : Option (Grid 11) := box17503_15_gram1605_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1605_run8_eq : (box17503_15_gram1605_run0.bind (run row17503Orientation.signs 8 0x217661546453715375a1725165212130612032107153605275a154a132515031)) = box17503_15_gram1605_run8 := by decide +kernel

private def box17503_15_gram1605_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1605_run8.bind (run row17503Orientation.signs 8 0x217661546453715375a1725165212130))).map Grid.toRows)
private def box17503_15_gram1605_run16 : Option (Grid 11) := box17503_15_gram1605_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1605_run16_eq : (box17503_15_gram1605_run8.bind (run row17503Orientation.signs 8 0x217661546453715375a1725165212130)) = box17503_15_gram1605_run16 := by decide +kernel

private theorem box17503_15_gram1605_run : box17503_15_gram1604_left.bind (run row17503Orientation.signs 24 0x217661546453715375a1725165212130612032107153605275a154a13251503121a053a851a8a381a081a251803121a0) = box17503_15_gram1605_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x217661546453715375a1725165212130612032107153605275a154a13251503121a053a851a8a381a081a251803121a0 box17503_15_gram1605_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x217661546453715375a1725165212130612032107153605275a154a132515031 box17503_15_gram1605_run8_eq (box17503_15_gram1605_run16_eq))

def box17503_15_gram1605 : Tree 11 := .close 24 0x217661546453715375a1725165212130612032107153605275a154a13251503121a053a851a8a381a081a251803121a0
private theorem box17503_15_gram1605_checked : box17503_15_gram1605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1604_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1605_run (by decide +kernel)

private def box17503_15_gram1606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1604_right.bind (run row17503Orientation.signs 8 0x312032a882a5a285824342a14381a25142513251a34121a0a2104210321053a8519884a140a1a3814381a081a251843121a0))).map Grid.toRows)
private def box17503_15_gram1606_run0 : Option (Grid 11) := box17503_15_gram1606_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1606_run0_eq : (box17503_15_gram1604_right.bind (run row17503Orientation.signs 8 0x312032a882a5a285824342a14381a25142513251a34121a0a2104210321053a8519884a140a1a3814381a081a251843121a0)) = box17503_15_gram1606_run0 := by decide +kernel

private def box17503_15_gram1606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1606_run0.bind (run row17503Orientation.signs 8 0x312032a882a5a285824342a14381a25142513251a34121a0a2104210321053a85198))).map Grid.toRows)
private def box17503_15_gram1606_run8 : Option (Grid 11) := box17503_15_gram1606_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1606_run8_eq : (box17503_15_gram1606_run0.bind (run row17503Orientation.signs 8 0x312032a882a5a285824342a14381a25142513251a34121a0a2104210321053a85198)) = box17503_15_gram1606_run8 := by decide +kernel

private def box17503_15_gram1606_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1606_run8.bind (run row17503Orientation.signs 8 0x312032a882a5a285824342a14381a2514251))).map Grid.toRows)
private def box17503_15_gram1606_run16 : Option (Grid 11) := box17503_15_gram1606_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1606_run16_eq : (box17503_15_gram1606_run8.bind (run row17503Orientation.signs 8 0x312032a882a5a285824342a14381a2514251)) = box17503_15_gram1606_run16 := by decide +kernel

private def box17503_15_gram1606_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1606_run16.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_15_gram1606_run24 : Option (Grid 11) := box17503_15_gram1606_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1606_run24_eq : (box17503_15_gram1606_run16.bind (run row17503Orientation.signs 1 0x3120)) = box17503_15_gram1606_run24 := by decide +kernel

private theorem box17503_15_gram1606_run : box17503_15_gram1604_right.bind (run row17503Orientation.signs 25 0x312032a882a5a285824342a14381a25142513251a34121a0a2104210321053a8519884a140a1a3814381a081a251843121a0) = box17503_15_gram1606_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x312032a882a5a285824342a14381a25142513251a34121a0a2104210321053a8519884a140a1a3814381a081a251843121a0 box17503_15_gram1606_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x312032a882a5a285824342a14381a25142513251a34121a0a2104210321053a85198 box17503_15_gram1606_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a882a5a285824342a14381a2514251 box17503_15_gram1606_run16_eq (box17503_15_gram1606_run24_eq)))

def box17503_15_gram1606 : Tree 11 := .close 25 0x312032a882a5a285824342a14381a25142513251a34121a0a2104210321053a8519884a140a1a3814381a081a251843121a0
private theorem box17503_15_gram1606_checked : box17503_15_gram1606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1604_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1606_run (by decide +kernel)

def box17503_15_gram1604 : Tree 11 := .split 18 0xa25121a06194a251a041403121a064a995a84381a251a941215091a851a850a884a1a081 1 8 (195128340053689) box17503_15_gram1605 box17503_15_gram1606
private theorem box17503_15_gram1604_checked : box17503_15_gram1604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1603_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1604_run box17503_15_gram1604_left_eq box17503_15_gram1604_right_eq box17503_15_gram1605_checked box17503_15_gram1606_checked

private def box17503_15_gram1607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1603_right.bind (run row17503Orientation.signs 8 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130321082a9729682a5a285976292a1a25172513251823121303210325121303210325121303210325121303210325121a06194a251a041403121a064a975a14351a251a941215053a891a851a850a8a381))).map Grid.toRows)
private def box17503_15_gram1607_run0 : Option (Grid 11) := box17503_15_gram1607_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1607_run0_eq : (box17503_15_gram1603_right.bind (run row17503Orientation.signs 8 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130321082a9729682a5a285976292a1a25172513251823121303210325121303210325121303210325121303210325121a06194a251a041403121a064a975a14351a251a941215053a891a851a850a8a381)) = box17503_15_gram1607_run0 := by decide +kernel

private def box17503_15_gram1607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1607_run0.bind (run row17503Orientation.signs 8 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130321082a9729682a5a285976292a1a25172513251823121303210325121303210325121303210325121303210325121a06194a251a041403121a064a975a14351))).map Grid.toRows)
private def box17503_15_gram1607_run8 : Option (Grid 11) := box17503_15_gram1607_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1607_run8_eq : (box17503_15_gram1607_run0.bind (run row17503Orientation.signs 8 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130321082a9729682a5a285976292a1a25172513251823121303210325121303210325121303210325121303210325121a06194a251a041403121a064a975a14351)) = box17503_15_gram1607_run8 := by decide +kernel

private def box17503_15_gram1607_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1607_run8.bind (run row17503Orientation.signs 8 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130321082a9729682a5a285976292a1a25172513251823121303210325121303210325121303210325121303210325121a0))).map Grid.toRows)
private def box17503_15_gram1607_run16 : Option (Grid 11) := box17503_15_gram1607_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1607_run16_eq : (box17503_15_gram1607_run8.bind (run row17503Orientation.signs 8 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130321082a9729682a5a285976292a1a25172513251823121303210325121303210325121303210325121303210325121a0)) = box17503_15_gram1607_run16 := by decide +kernel

private def box17503_15_gram1607_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1607_run16.bind (run row17503Orientation.signs 8 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130321082a9729682a5a285976292a1a25172513251823121303210325121303210))).map Grid.toRows)
private def box17503_15_gram1607_run24 : Option (Grid 11) := box17503_15_gram1607_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1607_run24_eq : (box17503_15_gram1607_run16.bind (run row17503Orientation.signs 8 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130321082a9729682a5a285976292a1a25172513251823121303210325121303210)) = box17503_15_gram1607_run24 := by decide +kernel

private def box17503_15_gram1607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1607_run24.bind (run row17503Orientation.signs 8 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130321082a9729682a5a285976292a1a251))).map Grid.toRows)
private def box17503_15_gram1607_run32 : Option (Grid 11) := box17503_15_gram1607_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1607_run32_eq : (box17503_15_gram1607_run24.bind (run row17503Orientation.signs 8 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130321082a9729682a5a285976292a1a251)) = box17503_15_gram1607_run32 := by decide +kernel

private def box17503_15_gram1607_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1607_run32.bind (run row17503Orientation.signs 8 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130))).map Grid.toRows)
private def box17503_15_gram1607_run40 : Option (Grid 11) := box17503_15_gram1607_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1607_run40_eq : (box17503_15_gram1607_run32.bind (run row17503Orientation.signs 8 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130)) = box17503_15_gram1607_run40 := by decide +kernel

private def box17503_15_gram1607_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1607_run40.bind (run row17503Orientation.signs 8 0x321032a82176a28561946482645272a142a1823165212130321082a932a8))).map Grid.toRows)
private def box17503_15_gram1607_run48 : Option (Grid 11) := box17503_15_gram1607_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1607_run48_eq : (box17503_15_gram1607_run40.bind (run row17503Orientation.signs 8 0x321032a82176a28561946482645272a142a1823165212130321082a932a8)) = box17503_15_gram1607_run48 := by decide +kernel

private def box17503_15_gram1607_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1607_run48.bind (run row17503Orientation.signs 7 0x321032a82176a285619464826452))).map Grid.toRows)
private def box17503_15_gram1607_run56 : Option (Grid 11) := box17503_15_gram1607_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1607_run56_eq : (box17503_15_gram1607_run48.bind (run row17503Orientation.signs 7 0x321032a82176a285619464826452)) = box17503_15_gram1607_run56 := by decide +kernel

private theorem box17503_15_gram1607_run : box17503_15_gram1603_right.bind (run row17503Orientation.signs 63 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130321082a9729682a5a285976292a1a25172513251823121303210325121303210325121303210325121303210325121a06194a251a041403121a064a975a14351a251a941215053a891a851a850a8a381) = box17503_15_gram1607_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130321082a9729682a5a285976292a1a25172513251823121303210325121303210325121303210325121303210325121a06194a251a041403121a064a975a14351a251a941215053a891a851a850a8a381 box17503_15_gram1607_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130321082a9729682a5a285976292a1a25172513251823121303210325121303210325121303210325121303210325121a06194a251a041403121a064a975a14351 box17503_15_gram1607_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130321082a9729682a5a285976292a1a25172513251823121303210325121303210325121303210325121303210325121a0 box17503_15_gram1607_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130321082a9729682a5a285976292a1a25172513251823121303210325121303210 box17503_15_gram1607_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130321082a9729682a5a285976292a1a251 box17503_15_gram1607_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130 box17503_15_gram1607_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a82176a28561946482645272a142a1823165212130321082a932a8 box17503_15_gram1607_run48_eq (box17503_15_gram1607_run56_eq)))))))

def box17503_15_gram1607 : Tree 11 := .close 63 0x321032a82176a28561946482645272a142a1823165212130321082a932a84276a28542938692659292a182312130321082a9729682a5a285976292a1a25172513251823121303210325121303210325121303210325121303210325121a06194a251a041403121a064a975a14351a251a941215053a891a851a850a8a381
private theorem box17503_15_gram1607_checked : box17503_15_gram1607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1603_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1607_run (by decide +kernel)

def box17503_15_gram1603 : Tree 11 := .split 6 0xa0414031438184a174a154a1 8 10 (-96727131219248) box17503_15_gram1604 box17503_15_gram1607
private theorem box17503_15_gram1603_checked : box17503_15_gram1603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1602_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1603_run box17503_15_gram1603_left_eq box17503_15_gram1603_right_eq box17503_15_gram1604_checked box17503_15_gram1607_checked

private def box17503_15_gram1608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1602_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a04140314381a251519891a484a1a081))).map Grid.toRows)
private def box17503_15_gram1608_run0 : Option (Grid 11) := box17503_15_gram1608_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1608_run0_eq : (box17503_15_gram1602_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a04140314381a251519891a484a1a081)) = box17503_15_gram1608_run0 := by decide +kernel

private def box17503_15_gram1608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1608_run0.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_15_gram1608_run8 : Option (Grid 11) := box17503_15_gram1608_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1608_run8_eq : (box17503_15_gram1608_run0.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_15_gram1608_run8 := by decide +kernel

private theorem box17503_15_gram1608_run : box17503_15_gram1602_right.bind (run row17503Orientation.signs 12 0xa25121a0a25121a0a04140314381a251519891a484a1a081) = box17503_15_gram1608_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a0a04140314381a251519891a484a1a081 box17503_15_gram1608_run0_eq (box17503_15_gram1608_run8_eq)

private def box17503_15_gram1608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1608_run8 0 0 8 10 (-96727131219248) false).map Grid.toRows)
private def box17503_15_gram1608_left : Option (Grid 11) := box17503_15_gram1608_leftRows.map Grid.ofRows
private theorem box17503_15_gram1608_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1608_run8 0 0 8 10 (-96727131219248) false = box17503_15_gram1608_left := by decide +kernel

private def box17503_15_gram1608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1608_run8 0 0 8 10 (-96727131219248) true).map Grid.toRows)
private def box17503_15_gram1608_right : Option (Grid 11) := box17503_15_gram1608_rightRows.map Grid.ofRows
private theorem box17503_15_gram1608_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1608_run8 0 0 8 10 (-96727131219248) true = box17503_15_gram1608_right := by decide +kernel

private def box17503_15_gram1609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1608_left.bind (run row17503Orientation.signs 8 0xa4212130321032a8429682a5a2856482865242a1a2717261a251725182316521a3212130321032a84296a285619475a192a182312130321064a9519882a53251a94121a0a21095a853a891a861a851a8a381a081a251425121a0))).map Grid.toRows)
private def box17503_15_gram1609_run0 : Option (Grid 11) := box17503_15_gram1609_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1609_run0_eq : (box17503_15_gram1608_left.bind (run row17503Orientation.signs 8 0xa4212130321032a8429682a5a2856482865242a1a2717261a251725182316521a3212130321032a84296a285619475a192a182312130321064a9519882a53251a94121a0a21095a853a891a861a851a8a381a081a251425121a0)) = box17503_15_gram1609_run0 := by decide +kernel

private def box17503_15_gram1609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1609_run0.bind (run row17503Orientation.signs 8 0xa4212130321032a8429682a5a2856482865242a1a2717261a251725182316521a3212130321032a84296a285619475a192a182312130321064a9519882a53251a94121a0a21095a853a8))).map Grid.toRows)
private def box17503_15_gram1609_run8 : Option (Grid 11) := box17503_15_gram1609_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1609_run8_eq : (box17503_15_gram1609_run0.bind (run row17503Orientation.signs 8 0xa4212130321032a8429682a5a2856482865242a1a2717261a251725182316521a3212130321032a84296a285619475a192a182312130321064a9519882a53251a94121a0a21095a853a8)) = box17503_15_gram1609_run8 := by decide +kernel

private def box17503_15_gram1609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1609_run8.bind (run row17503Orientation.signs 8 0xa4212130321032a8429682a5a2856482865242a1a2717261a251725182316521a3212130321032a84296a285619475a192a182312130321064a9))).map Grid.toRows)
private def box17503_15_gram1609_run16 : Option (Grid 11) := box17503_15_gram1609_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1609_run16_eq : (box17503_15_gram1609_run8.bind (run row17503Orientation.signs 8 0xa4212130321032a8429682a5a2856482865242a1a2717261a251725182316521a3212130321032a84296a285619475a192a182312130321064a9)) = box17503_15_gram1609_run16 := by decide +kernel

private def box17503_15_gram1609_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1609_run16.bind (run row17503Orientation.signs 8 0xa4212130321032a8429682a5a2856482865242a1a2717261a251725182316521a3212130321032a84296))).map Grid.toRows)
private def box17503_15_gram1609_run24 : Option (Grid 11) := box17503_15_gram1609_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1609_run24_eq : (box17503_15_gram1609_run16.bind (run row17503Orientation.signs 8 0xa4212130321032a8429682a5a2856482865242a1a2717261a251725182316521a3212130321032a84296)) = box17503_15_gram1609_run24 := by decide +kernel

private def box17503_15_gram1609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1609_run24.bind (run row17503Orientation.signs 8 0xa4212130321032a8429682a5a2856482865242a1a2717261a251))).map Grid.toRows)
private def box17503_15_gram1609_run32 : Option (Grid 11) := box17503_15_gram1609_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1609_run32_eq : (box17503_15_gram1609_run24.bind (run row17503Orientation.signs 8 0xa4212130321032a8429682a5a2856482865242a1a2717261a251)) = box17503_15_gram1609_run32 := by decide +kernel

private def box17503_15_gram1609_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1609_run32.bind (run row17503Orientation.signs 5 0xa4212130321032a84296))).map Grid.toRows)
private def box17503_15_gram1609_run40 : Option (Grid 11) := box17503_15_gram1609_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1609_run40_eq : (box17503_15_gram1609_run32.bind (run row17503Orientation.signs 5 0xa4212130321032a84296)) = box17503_15_gram1609_run40 := by decide +kernel

private theorem box17503_15_gram1609_run : box17503_15_gram1608_left.bind (run row17503Orientation.signs 45 0xa4212130321032a8429682a5a2856482865242a1a2717261a251725182316521a3212130321032a84296a285619475a192a182312130321064a9519882a53251a94121a0a21095a853a891a861a851a8a381a081a251425121a0) = box17503_15_gram1609_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa4212130321032a8429682a5a2856482865242a1a2717261a251725182316521a3212130321032a84296a285619475a192a182312130321064a9519882a53251a94121a0a21095a853a891a861a851a8a381a081a251425121a0 box17503_15_gram1609_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa4212130321032a8429682a5a2856482865242a1a2717261a251725182316521a3212130321032a84296a285619475a192a182312130321064a9519882a53251a94121a0a21095a853a8 box17503_15_gram1609_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa4212130321032a8429682a5a2856482865242a1a2717261a251725182316521a3212130321032a84296a285619475a192a182312130321064a9 box17503_15_gram1609_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa4212130321032a8429682a5a2856482865242a1a2717261a251725182316521a3212130321032a84296 box17503_15_gram1609_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa4212130321032a8429682a5a2856482865242a1a2717261a251 box17503_15_gram1609_run32_eq (box17503_15_gram1609_run40_eq)))))

def box17503_15_gram1609 : Tree 11 := .close 45 0xa4212130321032a8429682a5a2856482865242a1a2717261a251725182316521a3212130321032a84296a285619475a192a182312130321064a9519882a53251a94121a0a21095a853a891a861a851a8a381a081a251425121a0
private theorem box17503_15_gram1609_checked : box17503_15_gram1609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1608_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1609_run (by decide +kernel)

private def box17503_15_gram1610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1608_right.bind (run row17503Orientation.signs 6 0xa251619464a9a94191a851a8))).map Grid.toRows)
private def box17503_15_gram1610_run0 : Option (Grid 11) := box17503_15_gram1610_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1610_run0_eq : (box17503_15_gram1608_right.bind (run row17503Orientation.signs 6 0xa251619464a9a94191a851a8)) = box17503_15_gram1610_run0 := by decide +kernel

private theorem box17503_15_gram1610_run : box17503_15_gram1608_right.bind (run row17503Orientation.signs 6 0xa251619464a9a94191a851a8) = box17503_15_gram1610_run0 :=
  box17503_15_gram1610_run0_eq

private def box17503_15_gram1610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1610_run0 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1610_left : Option (Grid 11) := box17503_15_gram1610_leftRows.map Grid.ofRows
private theorem box17503_15_gram1610_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1610_run0 0 0 1 8 (195128340053689) false = box17503_15_gram1610_left := by decide +kernel

private def box17503_15_gram1610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1610_run0 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1610_right : Option (Grid 11) := box17503_15_gram1610_rightRows.map Grid.ofRows
private theorem box17503_15_gram1610_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1610_run0 0 0 1 8 (195128340053689) true = box17503_15_gram1610_right := by decide +kernel

private def box17503_15_gram1611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1610_left.bind (run row17503Orientation.signs 8 0x2176619471836453637287a1726143517251325165212130612032107153605275a154a13251503121a053a851a887a3a381a081a251803121a0))).map Grid.toRows)
private def box17503_15_gram1611_run0 : Option (Grid 11) := box17503_15_gram1611_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1611_run0_eq : (box17503_15_gram1610_left.bind (run row17503Orientation.signs 8 0x2176619471836453637287a1726143517251325165212130612032107153605275a154a13251503121a053a851a887a3a381a081a251803121a0)) = box17503_15_gram1611_run0 := by decide +kernel

private def box17503_15_gram1611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1611_run0.bind (run row17503Orientation.signs 8 0x2176619471836453637287a1726143517251325165212130612032107153605275a154a13251503121a0))).map Grid.toRows)
private def box17503_15_gram1611_run8 : Option (Grid 11) := box17503_15_gram1611_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1611_run8_eq : (box17503_15_gram1611_run0.bind (run row17503Orientation.signs 8 0x2176619471836453637287a1726143517251325165212130612032107153605275a154a13251503121a0)) = box17503_15_gram1611_run8 := by decide +kernel

private def box17503_15_gram1611_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1611_run8.bind (run row17503Orientation.signs 8 0x2176619471836453637287a17261435172513251652121306120))).map Grid.toRows)
private def box17503_15_gram1611_run16 : Option (Grid 11) := box17503_15_gram1611_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1611_run16_eq : (box17503_15_gram1611_run8.bind (run row17503Orientation.signs 8 0x2176619471836453637287a17261435172513251652121306120)) = box17503_15_gram1611_run16 := by decide +kernel

private def box17503_15_gram1611_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1611_run16.bind (run row17503Orientation.signs 5 0x21766194718364536372))).map Grid.toRows)
private def box17503_15_gram1611_run24 : Option (Grid 11) := box17503_15_gram1611_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1611_run24_eq : (box17503_15_gram1611_run16.bind (run row17503Orientation.signs 5 0x21766194718364536372)) = box17503_15_gram1611_run24 := by decide +kernel

private theorem box17503_15_gram1611_run : box17503_15_gram1610_left.bind (run row17503Orientation.signs 29 0x2176619471836453637287a1726143517251325165212130612032107153605275a154a13251503121a053a851a887a3a381a081a251803121a0) = box17503_15_gram1611_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x2176619471836453637287a1726143517251325165212130612032107153605275a154a13251503121a053a851a887a3a381a081a251803121a0 box17503_15_gram1611_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x2176619471836453637287a1726143517251325165212130612032107153605275a154a13251503121a0 box17503_15_gram1611_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x2176619471836453637287a17261435172513251652121306120 box17503_15_gram1611_run16_eq (box17503_15_gram1611_run24_eq)))

def box17503_15_gram1611 : Tree 11 := .close 29 0x2176619471836453637287a1726143517251325165212130612032107153605275a154a13251503121a053a851a887a3a381a081a251803121a0
private theorem box17503_15_gram1611_checked : box17503_15_gram1611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1610_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1611_run (by decide +kernel)

private def box17503_15_gram1612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1610_right.bind (run row17503Orientation.signs 8 0x80648692648260828652603292a142a1a251823140316521328082302130321032a882a56194a2514251a941a34121a0a210421091a840a1a3814381a081a2518431803121a0))).map Grid.toRows)
private def box17503_15_gram1612_run0 : Option (Grid 11) := box17503_15_gram1612_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1612_run0_eq : (box17503_15_gram1610_right.bind (run row17503Orientation.signs 8 0x80648692648260828652603292a142a1a251823140316521328082302130321032a882a56194a2514251a941a34121a0a210421091a840a1a3814381a081a2518431803121a0)) = box17503_15_gram1612_run0 := by decide +kernel

private def box17503_15_gram1612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1612_run0.bind (run row17503Orientation.signs 8 0x80648692648260828652603292a142a1a251823140316521328082302130321032a882a56194a2514251a941a34121a0a210421091a8))).map Grid.toRows)
private def box17503_15_gram1612_run8 : Option (Grid 11) := box17503_15_gram1612_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1612_run8_eq : (box17503_15_gram1612_run0.bind (run row17503Orientation.signs 8 0x80648692648260828652603292a142a1a251823140316521328082302130321032a882a56194a2514251a941a34121a0a210421091a8)) = box17503_15_gram1612_run8 := by decide +kernel

private def box17503_15_gram1612_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1612_run8.bind (run row17503Orientation.signs 8 0x80648692648260828652603292a142a1a251823140316521328082302130321032a882a56194))).map Grid.toRows)
private def box17503_15_gram1612_run16 : Option (Grid 11) := box17503_15_gram1612_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1612_run16_eq : (box17503_15_gram1612_run8.bind (run row17503Orientation.signs 8 0x80648692648260828652603292a142a1a251823140316521328082302130321032a882a56194)) = box17503_15_gram1612_run16 := by decide +kernel

private def box17503_15_gram1612_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1612_run16.bind (run row17503Orientation.signs 8 0x80648692648260828652603292a142a1a25182314031))).map Grid.toRows)
private def box17503_15_gram1612_run24 : Option (Grid 11) := box17503_15_gram1612_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1612_run24_eq : (box17503_15_gram1612_run16.bind (run row17503Orientation.signs 8 0x80648692648260828652603292a142a1a25182314031)) = box17503_15_gram1612_run24 := by decide +kernel

private def box17503_15_gram1612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1612_run24.bind (run row17503Orientation.signs 3 0x806486926482))).map Grid.toRows)
private def box17503_15_gram1612_run32 : Option (Grid 11) := box17503_15_gram1612_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1612_run32_eq : (box17503_15_gram1612_run24.bind (run row17503Orientation.signs 3 0x806486926482)) = box17503_15_gram1612_run32 := by decide +kernel

private theorem box17503_15_gram1612_run : box17503_15_gram1610_right.bind (run row17503Orientation.signs 35 0x80648692648260828652603292a142a1a251823140316521328082302130321032a882a56194a2514251a941a34121a0a210421091a840a1a3814381a081a2518431803121a0) = box17503_15_gram1612_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x80648692648260828652603292a142a1a251823140316521328082302130321032a882a56194a2514251a941a34121a0a210421091a840a1a3814381a081a2518431803121a0 box17503_15_gram1612_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x80648692648260828652603292a142a1a251823140316521328082302130321032a882a56194a2514251a941a34121a0a210421091a8 box17503_15_gram1612_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x80648692648260828652603292a142a1a251823140316521328082302130321032a882a56194 box17503_15_gram1612_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x80648692648260828652603292a142a1a25182314031 box17503_15_gram1612_run24_eq (box17503_15_gram1612_run32_eq))))

def box17503_15_gram1612 : Tree 11 := .close 35 0x80648692648260828652603292a142a1a251823140316521328082302130321032a882a56194a2514251a941a34121a0a210421091a840a1a3814381a081a2518431803121a0
private theorem box17503_15_gram1612_checked : box17503_15_gram1612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1610_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1612_run (by decide +kernel)

def box17503_15_gram1610 : Tree 11 := .split 6 0xa251619464a9a94191a851a8 1 8 (195128340053689) box17503_15_gram1611 box17503_15_gram1612
private theorem box17503_15_gram1610_checked : box17503_15_gram1610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1608_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1610_run box17503_15_gram1610_left_eq box17503_15_gram1610_right_eq box17503_15_gram1611_checked box17503_15_gram1612_checked

def box17503_15_gram1608 : Tree 11 := .split 12 0xa25121a0a25121a0a04140314381a251519891a484a1a081 8 10 (-96727131219248) box17503_15_gram1609 box17503_15_gram1610
private theorem box17503_15_gram1608_checked : box17503_15_gram1608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1602_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1608_run box17503_15_gram1608_left_eq box17503_15_gram1608_right_eq box17503_15_gram1609_checked box17503_15_gram1610_checked

def box17503_15_gram1602 : Tree 11 := .split 16 0x5198745195a8954375a154a193814381a94153a891a851a8a381a08184318031 1 10 (109005771662428) box17503_15_gram1603 box17503_15_gram1608
private theorem box17503_15_gram1602_checked : box17503_15_gram1602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1590_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1602_run box17503_15_gram1602_left_eq box17503_15_gram1602_right_eq box17503_15_gram1603_checked box17503_15_gram1608_checked

def box17503_15_gram1590 : Tree 11 := .split 1 0x9031 1 8 (189161105121101) box17503_15_gram1591 box17503_15_gram1602
theorem box17503_15_gram1590_checked : box17503_15_gram1590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1589_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1590_run box17503_15_gram1590_left_eq box17503_15_gram1590_right_eq box17503_15_gram1591_checked box17503_15_gram1602_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
