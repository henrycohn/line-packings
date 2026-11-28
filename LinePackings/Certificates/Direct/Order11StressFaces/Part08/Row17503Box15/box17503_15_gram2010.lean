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
private def box17503_15_gram2010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1986_right.bind (run row17503Orientation.signs 4 0x904184a040a1a081))).map Grid.toRows)
private def box17503_15_gram2010_run0 : Option (Grid 11) := box17503_15_gram2010_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2010_run0_eq : (box17503_15_gram1986_right.bind (run row17503Orientation.signs 4 0x904184a040a1a081)) = box17503_15_gram2010_run0 := by decide +kernel

private theorem box17503_15_gram2010_run : box17503_15_gram1986_right.bind (run row17503Orientation.signs 4 0x904184a040a1a081) = box17503_15_gram2010_run0 :=
  box17503_15_gram2010_run0_eq

private def box17503_15_gram2010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2010_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram2010_left : Option (Grid 11) := box17503_15_gram2010_leftRows.map Grid.ofRows
private theorem box17503_15_gram2010_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2010_run0 0 0 1 8 (129488755795221) false = box17503_15_gram2010_left := by decide +kernel

private def box17503_15_gram2010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2010_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram2010_right : Option (Grid 11) := box17503_15_gram2010_rightRows.map Grid.ofRows
private theorem box17503_15_gram2010_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2010_run0 0 0 1 8 (129488755795221) true = box17503_15_gram2010_right := by decide +kernel

private def box17503_15_gram2011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2010_left.bind (run row17503Orientation.signs 8 0x9062603292312130321093849184908421938431403184a03240431093849184438184314231403184a042a02130431032104381403184a0431042514031213043103210438184a054a021a051a850a8a08140818031))).map Grid.toRows)
private def box17503_15_gram2011_run0 : Option (Grid 11) := box17503_15_gram2011_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2011_run0_eq : (box17503_15_gram2010_left.bind (run row17503Orientation.signs 8 0x9062603292312130321093849184908421938431403184a03240431093849184438184314231403184a042a02130431032104381403184a0431042514031213043103210438184a054a021a051a850a8a08140818031)) = box17503_15_gram2011_run0 := by decide +kernel

private def box17503_15_gram2011_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2011_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321093849184908421938431403184a03240431093849184438184314231403184a042a02130431032104381403184a04310425140312130431032104381))).map Grid.toRows)
private def box17503_15_gram2011_run8 : Option (Grid 11) := box17503_15_gram2011_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2011_run8_eq : (box17503_15_gram2011_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321093849184908421938431403184a03240431093849184438184314231403184a042a02130431032104381403184a04310425140312130431032104381)) = box17503_15_gram2011_run8 := by decide +kernel

private def box17503_15_gram2011_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2011_run8.bind (run row17503Orientation.signs 8 0x9062603292312130321093849184908421938431403184a03240431093849184438184314231403184a042a021304310321043814031))).map Grid.toRows)
private def box17503_15_gram2011_run16 : Option (Grid 11) := box17503_15_gram2011_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2011_run16_eq : (box17503_15_gram2011_run8.bind (run row17503Orientation.signs 8 0x9062603292312130321093849184908421938431403184a03240431093849184438184314231403184a042a021304310321043814031)) = box17503_15_gram2011_run16 := by decide +kernel

private def box17503_15_gram2011_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2011_run16.bind (run row17503Orientation.signs 8 0x9062603292312130321093849184908421938431403184a03240431093849184438184314231))).map Grid.toRows)
private def box17503_15_gram2011_run24 : Option (Grid 11) := box17503_15_gram2011_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2011_run24_eq : (box17503_15_gram2011_run16.bind (run row17503Orientation.signs 8 0x9062603292312130321093849184908421938431403184a03240431093849184438184314231)) = box17503_15_gram2011_run24 := by decide +kernel

private def box17503_15_gram2011_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2011_run24.bind (run row17503Orientation.signs 8 0x90626032923121303210938491849084219384314031))).map Grid.toRows)
private def box17503_15_gram2011_run32 : Option (Grid 11) := box17503_15_gram2011_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2011_run32_eq : (box17503_15_gram2011_run24.bind (run row17503Orientation.signs 8 0x90626032923121303210938491849084219384314031)) = box17503_15_gram2011_run32 := by decide +kernel

private def box17503_15_gram2011_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2011_run32.bind (run row17503Orientation.signs 3 0x906260329231))).map Grid.toRows)
private def box17503_15_gram2011_run40 : Option (Grid 11) := box17503_15_gram2011_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2011_run40_eq : (box17503_15_gram2011_run32.bind (run row17503Orientation.signs 3 0x906260329231)) = box17503_15_gram2011_run40 := by decide +kernel

private theorem box17503_15_gram2011_run : box17503_15_gram2010_left.bind (run row17503Orientation.signs 43 0x9062603292312130321093849184908421938431403184a03240431093849184438184314231403184a042a02130431032104381403184a0431042514031213043103210438184a054a021a051a850a8a08140818031) = box17503_15_gram2011_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x9062603292312130321093849184908421938431403184a03240431093849184438184314231403184a042a02130431032104381403184a0431042514031213043103210438184a054a021a051a850a8a08140818031 box17503_15_gram2011_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x9062603292312130321093849184908421938431403184a03240431093849184438184314231403184a042a02130431032104381403184a04310425140312130431032104381 box17503_15_gram2011_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x9062603292312130321093849184908421938431403184a03240431093849184438184314231403184a042a021304310321043814031 box17503_15_gram2011_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x9062603292312130321093849184908421938431403184a03240431093849184438184314231 box17503_15_gram2011_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x90626032923121303210938491849084219384314031 box17503_15_gram2011_run32_eq (box17503_15_gram2011_run40_eq)))))

def box17503_15_gram2011 : Tree 11 := .close 43 0x9062603292312130321093849184908421938431403184a03240431093849184438184314231403184a042a02130431032104381403184a0431042514031213043103210438184a054a021a051a850a8a08140818031
private theorem box17503_15_gram2011_checked : box17503_15_gram2011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2010_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2011_run (by decide +kernel)

private def box17503_15_gram2012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2010_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram2012_run0 : Option (Grid 11) := box17503_15_gram2012_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2012_run0_eq : (box17503_15_gram2010_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram2012_run0 := by decide +kernel

private theorem box17503_15_gram2012_run : box17503_15_gram2010_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram2012_run0 :=
  box17503_15_gram2012_run0_eq

private def box17503_15_gram2012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2012_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
private def box17503_15_gram2012_left : Option (Grid 11) := box17503_15_gram2012_leftRows.map Grid.ofRows
private theorem box17503_15_gram2012_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2012_run0 0 0 1 10 (139702372770378) false = box17503_15_gram2012_left := by decide +kernel

private def box17503_15_gram2012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2012_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
private def box17503_15_gram2012_right : Option (Grid 11) := box17503_15_gram2012_rightRows.map Grid.ofRows
private theorem box17503_15_gram2012_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2012_run0 0 0 1 10 (139702372770378) true = box17503_15_gram2012_right := by decide +kernel

private theorem box17503_15_gram2013_run : box17503_15_gram2012_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2012_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2012_left

private def box17503_15_gram2013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2012_left 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram2013_left : Option (Grid 11) := box17503_15_gram2013_leftRows.map Grid.ofRows
private theorem box17503_15_gram2013_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2012_left 0 0 8 10 (-16915968338578) false = box17503_15_gram2013_left := by decide +kernel

private def box17503_15_gram2013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2012_left 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram2013_right : Option (Grid 11) := box17503_15_gram2013_rightRows.map Grid.ofRows
private theorem box17503_15_gram2013_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2012_left 0 0 8 10 (-16915968338578) true = box17503_15_gram2013_right := by decide +kernel

private def box17503_15_gram2014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2013_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram2014_run0 : Option (Grid 11) := box17503_15_gram2014_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2014_run0_eq : (box17503_15_gram2013_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram2014_run0 := by decide +kernel

private theorem box17503_15_gram2014_run : box17503_15_gram2013_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_15_gram2014_run0 :=
  box17503_15_gram2014_run0_eq

private def box17503_15_gram2014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2014_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2014_left : Option (Grid 11) := box17503_15_gram2014_leftRows.map Grid.ofRows
private theorem box17503_15_gram2014_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2014_run0 0 0 1 8 (141423225660397) false = box17503_15_gram2014_left := by decide +kernel

private def box17503_15_gram2014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2014_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2014_right : Option (Grid 11) := box17503_15_gram2014_rightRows.map Grid.ofRows
private theorem box17503_15_gram2014_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2014_run0 0 0 1 8 (141423225660397) true = box17503_15_gram2014_right := by decide +kernel

private def box17503_15_gram2015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2014_left.bind (run row17503Orientation.signs 8 0x9076607363929762978172519231903172302130321075a870a8927687a19781938121a0723071a851a870a891a487a3a981a381a08187318031))).map Grid.toRows)
private def box17503_15_gram2015_run0 : Option (Grid 11) := box17503_15_gram2015_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2015_run0_eq : (box17503_15_gram2014_left.bind (run row17503Orientation.signs 8 0x9076607363929762978172519231903172302130321075a870a8927687a19781938121a0723071a851a870a891a487a3a981a381a08187318031)) = box17503_15_gram2015_run0 := by decide +kernel

private def box17503_15_gram2015_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2015_run0.bind (run row17503Orientation.signs 8 0x9076607363929762978172519231903172302130321075a870a8927687a19781938121a0723071a851a8))).map Grid.toRows)
private def box17503_15_gram2015_run8 : Option (Grid 11) := box17503_15_gram2015_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2015_run8_eq : (box17503_15_gram2015_run0.bind (run row17503Orientation.signs 8 0x9076607363929762978172519231903172302130321075a870a8927687a19781938121a0723071a851a8)) = box17503_15_gram2015_run8 := by decide +kernel

private def box17503_15_gram2015_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2015_run8.bind (run row17503Orientation.signs 8 0x9076607363929762978172519231903172302130321075a870a8))).map Grid.toRows)
private def box17503_15_gram2015_run16 : Option (Grid 11) := box17503_15_gram2015_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2015_run16_eq : (box17503_15_gram2015_run8.bind (run row17503Orientation.signs 8 0x9076607363929762978172519231903172302130321075a870a8)) = box17503_15_gram2015_run16 := by decide +kernel

private def box17503_15_gram2015_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2015_run16.bind (run row17503Orientation.signs 5 0x90766073639297629781))).map Grid.toRows)
private def box17503_15_gram2015_run24 : Option (Grid 11) := box17503_15_gram2015_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2015_run24_eq : (box17503_15_gram2015_run16.bind (run row17503Orientation.signs 5 0x90766073639297629781)) = box17503_15_gram2015_run24 := by decide +kernel

private theorem box17503_15_gram2015_run : box17503_15_gram2014_left.bind (run row17503Orientation.signs 29 0x9076607363929762978172519231903172302130321075a870a8927687a19781938121a0723071a851a870a891a487a3a981a381a08187318031) = box17503_15_gram2015_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9076607363929762978172519231903172302130321075a870a8927687a19781938121a0723071a851a870a891a487a3a981a381a08187318031 box17503_15_gram2015_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9076607363929762978172519231903172302130321075a870a8927687a19781938121a0723071a851a8 box17503_15_gram2015_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9076607363929762978172519231903172302130321075a870a8 box17503_15_gram2015_run16_eq (box17503_15_gram2015_run24_eq)))

def box17503_15_gram2015 : Tree 11 := .close 29 0x9076607363929762978172519231903172302130321075a870a8927687a19781938121a0723071a851a870a891a487a3a981a381a08187318031
private theorem box17503_15_gram2015_checked : box17503_15_gram2015.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2014_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2015_run (by decide +kernel)

private def box17503_15_gram2016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2014_right.bind (run row17503Orientation.signs 8 0x40989076607297629231403184a032a02130321072969184978193814381a2519231403184a032a072302130321070a8918487a1938143814081a25184a021a051a8918487a384a1a381a08140818031))).map Grid.toRows)
private def box17503_15_gram2016_run0 : Option (Grid 11) := box17503_15_gram2016_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2016_run0_eq : (box17503_15_gram2014_right.bind (run row17503Orientation.signs 8 0x40989076607297629231403184a032a02130321072969184978193814381a2519231403184a032a072302130321070a8918487a1938143814081a25184a021a051a8918487a384a1a381a08140818031)) = box17503_15_gram2016_run0 := by decide +kernel

private def box17503_15_gram2016_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2016_run0.bind (run row17503Orientation.signs 8 0x40989076607297629231403184a032a02130321072969184978193814381a2519231403184a032a072302130321070a8918487a1938143814081a25184a021a0))).map Grid.toRows)
private def box17503_15_gram2016_run8 : Option (Grid 11) := box17503_15_gram2016_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2016_run8_eq : (box17503_15_gram2016_run0.bind (run row17503Orientation.signs 8 0x40989076607297629231403184a032a02130321072969184978193814381a2519231403184a032a072302130321070a8918487a1938143814081a25184a021a0)) = box17503_15_gram2016_run8 := by decide +kernel

private def box17503_15_gram2016_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2016_run8.bind (run row17503Orientation.signs 8 0x40989076607297629231403184a032a02130321072969184978193814381a2519231403184a032a072302130321070a8))).map Grid.toRows)
private def box17503_15_gram2016_run16 : Option (Grid 11) := box17503_15_gram2016_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2016_run16_eq : (box17503_15_gram2016_run8.bind (run row17503Orientation.signs 8 0x40989076607297629231403184a032a02130321072969184978193814381a2519231403184a032a072302130321070a8)) = box17503_15_gram2016_run16 := by decide +kernel

private def box17503_15_gram2016_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2016_run16.bind (run row17503Orientation.signs 8 0x40989076607297629231403184a032a02130321072969184978193814381a251))).map Grid.toRows)
private def box17503_15_gram2016_run24 : Option (Grid 11) := box17503_15_gram2016_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2016_run24_eq : (box17503_15_gram2016_run16.bind (run row17503Orientation.signs 8 0x40989076607297629231403184a032a02130321072969184978193814381a251)) = box17503_15_gram2016_run24 := by decide +kernel

private def box17503_15_gram2016_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2016_run24.bind (run row17503Orientation.signs 8 0x40989076607297629231403184a032a0))).map Grid.toRows)
private def box17503_15_gram2016_run32 : Option (Grid 11) := box17503_15_gram2016_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2016_run32_eq : (box17503_15_gram2016_run24.bind (run row17503Orientation.signs 8 0x40989076607297629231403184a032a0)) = box17503_15_gram2016_run32 := by decide +kernel

private theorem box17503_15_gram2016_run : box17503_15_gram2014_right.bind (run row17503Orientation.signs 40 0x40989076607297629231403184a032a02130321072969184978193814381a2519231403184a032a072302130321070a8918487a1938143814081a25184a021a051a8918487a384a1a381a08140818031) = box17503_15_gram2016_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x40989076607297629231403184a032a02130321072969184978193814381a2519231403184a032a072302130321070a8918487a1938143814081a25184a021a051a8918487a384a1a381a08140818031 box17503_15_gram2016_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x40989076607297629231403184a032a02130321072969184978193814381a2519231403184a032a072302130321070a8918487a1938143814081a25184a021a0 box17503_15_gram2016_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x40989076607297629231403184a032a02130321072969184978193814381a2519231403184a032a072302130321070a8 box17503_15_gram2016_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x40989076607297629231403184a032a02130321072969184978193814381a251 box17503_15_gram2016_run24_eq (box17503_15_gram2016_run32_eq))))

def box17503_15_gram2016 : Tree 11 := .close 40 0x40989076607297629231403184a032a02130321072969184978193814381a2519231403184a032a072302130321070a8918487a1938143814081a25184a021a051a8918487a384a1a381a08140818031
private theorem box17503_15_gram2016_checked : box17503_15_gram2016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2014_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2016_run (by decide +kernel)

def box17503_15_gram2014 : Tree 11 := .split 1 0xa285 1 8 (141423225660397) box17503_15_gram2015 box17503_15_gram2016
private theorem box17503_15_gram2014_checked : box17503_15_gram2014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2013_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2014_run box17503_15_gram2014_left_eq box17503_15_gram2014_right_eq box17503_15_gram2015_checked box17503_15_gram2016_checked

private def box17503_15_gram2017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2013_right.bind (run row17503Orientation.signs 8 0x918484a0213032104031213043103210438184a02130321021a0a28540a1a081))).map Grid.toRows)
private def box17503_15_gram2017_run0 : Option (Grid 11) := box17503_15_gram2017_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2017_run0_eq : (box17503_15_gram2013_right.bind (run row17503Orientation.signs 8 0x918484a0213032104031213043103210438184a02130321021a0a28540a1a081)) = box17503_15_gram2017_run0 := by decide +kernel

private def box17503_15_gram2017_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2017_run0.bind (run row17503Orientation.signs 8 0x918484a0213032104031213043103210))).map Grid.toRows)
private def box17503_15_gram2017_run8 : Option (Grid 11) := box17503_15_gram2017_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2017_run8_eq : (box17503_15_gram2017_run0.bind (run row17503Orientation.signs 8 0x918484a0213032104031213043103210)) = box17503_15_gram2017_run8 := by decide +kernel

private theorem box17503_15_gram2017_run : box17503_15_gram2013_right.bind (run row17503Orientation.signs 16 0x918484a0213032104031213043103210438184a02130321021a0a28540a1a081) = box17503_15_gram2017_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x918484a0213032104031213043103210438184a02130321021a0a28540a1a081 box17503_15_gram2017_run0_eq (box17503_15_gram2017_run8_eq)

private def box17503_15_gram2017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2017_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2017_left : Option (Grid 11) := box17503_15_gram2017_leftRows.map Grid.ofRows
private theorem box17503_15_gram2017_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2017_run8 0 0 1 8 (141423225660397) false = box17503_15_gram2017_left := by decide +kernel

private def box17503_15_gram2017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2017_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2017_right : Option (Grid 11) := box17503_15_gram2017_rightRows.map Grid.ofRows
private theorem box17503_15_gram2017_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2017_run8 0 0 1 8 (141423225660397) true = box17503_15_gram2017_right := by decide +kernel

private def box17503_15_gram2018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2017_left.bind (run row17503Orientation.signs 8 0x90626032329193819231903121a02130321091a42193a9819381a0818031))).map Grid.toRows)
private def box17503_15_gram2018_run0 : Option (Grid 11) := box17503_15_gram2018_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2018_run0_eq : (box17503_15_gram2017_left.bind (run row17503Orientation.signs 8 0x90626032329193819231903121a02130321091a42193a9819381a0818031)) = box17503_15_gram2018_run0 := by decide +kernel

private def box17503_15_gram2018_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2018_run0.bind (run row17503Orientation.signs 7 0x90626032329193819231903121a0))).map Grid.toRows)
private def box17503_15_gram2018_run8 : Option (Grid 11) := box17503_15_gram2018_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2018_run8_eq : (box17503_15_gram2018_run0.bind (run row17503Orientation.signs 7 0x90626032329193819231903121a0)) = box17503_15_gram2018_run8 := by decide +kernel

private theorem box17503_15_gram2018_run : box17503_15_gram2017_left.bind (run row17503Orientation.signs 15 0x90626032329193819231903121a02130321091a42193a9819381a0818031) = box17503_15_gram2018_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90626032329193819231903121a02130321091a42193a9819381a0818031 box17503_15_gram2018_run0_eq (box17503_15_gram2018_run8_eq)

def box17503_15_gram2018 : Tree 11 := .close 15 0x90626032329193819231903121a02130321091a42193a9819381a0818031
private theorem box17503_15_gram2018_checked : box17503_15_gram2018.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2017_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2018_run (by decide +kernel)

private def box17503_15_gram2019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2017_right.bind (run row17503Orientation.signs 8 0x8094906260329231403184a021303210219393814381a081))).map Grid.toRows)
private def box17503_15_gram2019_run0 : Option (Grid 11) := box17503_15_gram2019_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2019_run0_eq : (box17503_15_gram2017_right.bind (run row17503Orientation.signs 8 0x8094906260329231403184a021303210219393814381a081)) = box17503_15_gram2019_run0 := by decide +kernel

private def box17503_15_gram2019_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2019_run0.bind (run row17503Orientation.signs 4 0x8094906260329231))).map Grid.toRows)
private def box17503_15_gram2019_run8 : Option (Grid 11) := box17503_15_gram2019_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2019_run8_eq : (box17503_15_gram2019_run0.bind (run row17503Orientation.signs 4 0x8094906260329231)) = box17503_15_gram2019_run8 := by decide +kernel

private theorem box17503_15_gram2019_run : box17503_15_gram2017_right.bind (run row17503Orientation.signs 12 0x8094906260329231403184a021303210219393814381a081) = box17503_15_gram2019_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8094906260329231403184a021303210219393814381a081 box17503_15_gram2019_run0_eq (box17503_15_gram2019_run8_eq)

def box17503_15_gram2019 : Tree 11 := .close 12 0x8094906260329231403184a021303210219393814381a081
private theorem box17503_15_gram2019_checked : box17503_15_gram2019.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2017_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2019_run (by decide +kernel)

def box17503_15_gram2017 : Tree 11 := .split 16 0x918484a0213032104031213043103210438184a02130321021a0a28540a1a081 1 8 (141423225660397) box17503_15_gram2018 box17503_15_gram2019
private theorem box17503_15_gram2017_checked : box17503_15_gram2017.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2013_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2017_run box17503_15_gram2017_left_eq box17503_15_gram2017_right_eq box17503_15_gram2018_checked box17503_15_gram2019_checked

def box17503_15_gram2013 : Tree 11 := .split 0 0x0 8 10 (-16915968338578) box17503_15_gram2014 box17503_15_gram2017
private theorem box17503_15_gram2013_checked : box17503_15_gram2013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2012_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2013_run box17503_15_gram2013_left_eq box17503_15_gram2013_right_eq box17503_15_gram2014_checked box17503_15_gram2017_checked

private def box17503_15_gram2020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2012_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_15_gram2020_run0 : Option (Grid 11) := box17503_15_gram2020_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2020_run0_eq : (box17503_15_gram2012_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_15_gram2020_run0 := by decide +kernel

private theorem box17503_15_gram2020_run : box17503_15_gram2012_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_15_gram2020_run0 :=
  box17503_15_gram2020_run0_eq

private def box17503_15_gram2020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2020_run0 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram2020_left : Option (Grid 11) := box17503_15_gram2020_leftRows.map Grid.ofRows
private theorem box17503_15_gram2020_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2020_run0 0 0 8 10 (-16915968338578) false = box17503_15_gram2020_left := by decide +kernel

private def box17503_15_gram2020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2020_run0 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram2020_right : Option (Grid 11) := box17503_15_gram2020_rightRows.map Grid.ofRows
private theorem box17503_15_gram2020_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2020_run0 0 0 8 10 (-16915968338578) true = box17503_15_gram2020_right := by decide +kernel

private theorem box17503_15_gram2021_run : box17503_15_gram2020_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2020_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2020_left

private def box17503_15_gram2021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2020_left 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2021_left : Option (Grid 11) := box17503_15_gram2021_leftRows.map Grid.ofRows
private theorem box17503_15_gram2021_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2020_left 0 0 1 8 (141423225660397) false = box17503_15_gram2021_left := by decide +kernel

private def box17503_15_gram2021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2020_left 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2021_right : Option (Grid 11) := box17503_15_gram2021_rightRows.map Grid.ofRows
private theorem box17503_15_gram2021_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2020_left 0 0 1 8 (141423225660397) true = box17503_15_gram2021_right := by decide +kernel

private def box17503_15_gram2022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2021_left.bind (run row17503Orientation.signs 8 0x9062603232919231213032102193938132a021303210a2859184908484a082a021a0a25050a840a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2022_run0 : Option (Grid 11) := box17503_15_gram2022_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2022_run0_eq : (box17503_15_gram2021_left.bind (run row17503Orientation.signs 8 0x9062603232919231213032102193938132a021303210a2859184908484a082a021a0a25050a840a1a381a0818031)) = box17503_15_gram2022_run0 := by decide +kernel

private def box17503_15_gram2022_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2022_run0.bind (run row17503Orientation.signs 8 0x9062603232919231213032102193938132a021303210a2859184908484a0))).map Grid.toRows)
private def box17503_15_gram2022_run8 : Option (Grid 11) := box17503_15_gram2022_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2022_run8_eq : (box17503_15_gram2022_run0.bind (run row17503Orientation.signs 8 0x9062603232919231213032102193938132a021303210a2859184908484a0)) = box17503_15_gram2022_run8 := by decide +kernel

private def box17503_15_gram2022_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2022_run8.bind (run row17503Orientation.signs 7 0x9062603232919231213032102193))).map Grid.toRows)
private def box17503_15_gram2022_run16 : Option (Grid 11) := box17503_15_gram2022_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2022_run16_eq : (box17503_15_gram2022_run8.bind (run row17503Orientation.signs 7 0x9062603232919231213032102193)) = box17503_15_gram2022_run16 := by decide +kernel

private theorem box17503_15_gram2022_run : box17503_15_gram2021_left.bind (run row17503Orientation.signs 23 0x9062603232919231213032102193938132a021303210a2859184908484a082a021a0a25050a840a1a381a0818031) = box17503_15_gram2022_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9062603232919231213032102193938132a021303210a2859184908484a082a021a0a25050a840a1a381a0818031 box17503_15_gram2022_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9062603232919231213032102193938132a021303210a2859184908484a0 box17503_15_gram2022_run8_eq (box17503_15_gram2022_run16_eq))

def box17503_15_gram2022 : Tree 11 := .close 23 0x9062603232919231213032102193938132a021303210a2859184908484a082a021a0a25050a840a1a381a0818031
private theorem box17503_15_gram2022_checked : box17503_15_gram2022.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2021_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2022_run (by decide +kernel)

private def box17503_15_gram2023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2021_right.bind (run row17503Orientation.signs 8 0x4298a2859184923184a082a042a093a8a285403182a0a285a981438184a082a032a0a285403182a0a2859184438184a082a0a285403182a0a285438184a082a0a28582a0a28582a0a28582a04081a25184a051a8a3819381a08140818031))).map Grid.toRows)
private def box17503_15_gram2023_run0 : Option (Grid 11) := box17503_15_gram2023_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2023_run0_eq : (box17503_15_gram2021_right.bind (run row17503Orientation.signs 8 0x4298a2859184923184a082a042a093a8a285403182a0a285a981438184a082a032a0a285403182a0a2859184438184a082a0a285403182a0a285438184a082a0a28582a0a28582a0a28582a04081a25184a051a8a3819381a08140818031)) = box17503_15_gram2023_run0 := by decide +kernel

private def box17503_15_gram2023_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2023_run0.bind (run row17503Orientation.signs 8 0x4298a2859184923184a082a042a093a8a285403182a0a285a981438184a082a032a0a285403182a0a2859184438184a082a0a285403182a0a285438184a082a0a28582a0a28582a0a28582a04081))).map Grid.toRows)
private def box17503_15_gram2023_run8 : Option (Grid 11) := box17503_15_gram2023_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2023_run8_eq : (box17503_15_gram2023_run0.bind (run row17503Orientation.signs 8 0x4298a2859184923184a082a042a093a8a285403182a0a285a981438184a082a032a0a285403182a0a2859184438184a082a0a285403182a0a285438184a082a0a28582a0a28582a0a28582a04081)) = box17503_15_gram2023_run8 := by decide +kernel

private def box17503_15_gram2023_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2023_run8.bind (run row17503Orientation.signs 8 0x4298a2859184923184a082a042a093a8a285403182a0a285a981438184a082a032a0a285403182a0a2859184438184a082a0a285403182a0a285438184a0))).map Grid.toRows)
private def box17503_15_gram2023_run16 : Option (Grid 11) := box17503_15_gram2023_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2023_run16_eq : (box17503_15_gram2023_run8.bind (run row17503Orientation.signs 8 0x4298a2859184923184a082a042a093a8a285403182a0a285a981438184a082a032a0a285403182a0a2859184438184a082a0a285403182a0a285438184a0)) = box17503_15_gram2023_run16 := by decide +kernel

private def box17503_15_gram2023_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2023_run16.bind (run row17503Orientation.signs 8 0x4298a2859184923184a082a042a093a8a285403182a0a285a981438184a082a032a0a285403182a0a28591844381))).map Grid.toRows)
private def box17503_15_gram2023_run24 : Option (Grid 11) := box17503_15_gram2023_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2023_run24_eq : (box17503_15_gram2023_run16.bind (run row17503Orientation.signs 8 0x4298a2859184923184a082a042a093a8a285403182a0a285a981438184a082a032a0a285403182a0a28591844381)) = box17503_15_gram2023_run24 := by decide +kernel

private def box17503_15_gram2023_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2023_run24.bind (run row17503Orientation.signs 8 0x4298a2859184923184a082a042a093a8a285403182a0a285a981438184a0))).map Grid.toRows)
private def box17503_15_gram2023_run32 : Option (Grid 11) := box17503_15_gram2023_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2023_run32_eq : (box17503_15_gram2023_run24.bind (run row17503Orientation.signs 8 0x4298a2859184923184a082a042a093a8a285403182a0a285a981438184a0)) = box17503_15_gram2023_run32 := by decide +kernel

private def box17503_15_gram2023_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2023_run32.bind (run row17503Orientation.signs 7 0x4298a2859184923184a082a042a0))).map Grid.toRows)
private def box17503_15_gram2023_run40 : Option (Grid 11) := box17503_15_gram2023_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2023_run40_eq : (box17503_15_gram2023_run32.bind (run row17503Orientation.signs 7 0x4298a2859184923184a082a042a0)) = box17503_15_gram2023_run40 := by decide +kernel

private theorem box17503_15_gram2023_run : box17503_15_gram2021_right.bind (run row17503Orientation.signs 47 0x4298a2859184923184a082a042a093a8a285403182a0a285a981438184a082a032a0a285403182a0a2859184438184a082a0a285403182a0a285438184a082a0a28582a0a28582a0a28582a04081a25184a051a8a3819381a08140818031) = box17503_15_gram2023_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x4298a2859184923184a082a042a093a8a285403182a0a285a981438184a082a032a0a285403182a0a2859184438184a082a0a285403182a0a285438184a082a0a28582a0a28582a0a28582a04081a25184a051a8a3819381a08140818031 box17503_15_gram2023_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x4298a2859184923184a082a042a093a8a285403182a0a285a981438184a082a032a0a285403182a0a2859184438184a082a0a285403182a0a285438184a082a0a28582a0a28582a0a28582a04081 box17503_15_gram2023_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x4298a2859184923184a082a042a093a8a285403182a0a285a981438184a082a032a0a285403182a0a2859184438184a082a0a285403182a0a285438184a0 box17503_15_gram2023_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x4298a2859184923184a082a042a093a8a285403182a0a285a981438184a082a032a0a285403182a0a28591844381 box17503_15_gram2023_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x4298a2859184923184a082a042a093a8a285403182a0a285a981438184a0 box17503_15_gram2023_run32_eq (box17503_15_gram2023_run40_eq)))))

private def box17503_15_gram2023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2023_run40 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram2023_left : Option (Grid 11) := box17503_15_gram2023_leftRows.map Grid.ofRows
private theorem box17503_15_gram2023_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2023_run40 0 0 1 10 (145841692991968) false = box17503_15_gram2023_left := by decide +kernel

private def box17503_15_gram2023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2023_run40 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram2023_right : Option (Grid 11) := box17503_15_gram2023_rightRows.map Grid.ofRows
private theorem box17503_15_gram2023_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2023_run40 0 0 1 10 (145841692991968) true = box17503_15_gram2023_right := by decide +kernel

private def box17503_15_gram2024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2023_left.bind (run row17503Orientation.signs 8 0x809490626032324042934381923184a032a021a0213093a84298a28540a1a981a381a08182a03240))).map Grid.toRows)
private def box17503_15_gram2024_run0 : Option (Grid 11) := box17503_15_gram2024_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2024_run0_eq : (box17503_15_gram2023_left.bind (run row17503Orientation.signs 8 0x809490626032324042934381923184a032a021a0213093a84298a28540a1a981a381a08182a03240)) = box17503_15_gram2024_run0 := by decide +kernel

private def box17503_15_gram2024_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2024_run0.bind (run row17503Orientation.signs 8 0x809490626032324042934381923184a032a021a0213093a8))).map Grid.toRows)
private def box17503_15_gram2024_run8 : Option (Grid 11) := box17503_15_gram2024_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2024_run8_eq : (box17503_15_gram2024_run0.bind (run row17503Orientation.signs 8 0x809490626032324042934381923184a032a021a0213093a8)) = box17503_15_gram2024_run8 := by decide +kernel

private def box17503_15_gram2024_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2024_run8.bind (run row17503Orientation.signs 4 0x8094906260323240))).map Grid.toRows)
private def box17503_15_gram2024_run16 : Option (Grid 11) := box17503_15_gram2024_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2024_run16_eq : (box17503_15_gram2024_run8.bind (run row17503Orientation.signs 4 0x8094906260323240)) = box17503_15_gram2024_run16 := by decide +kernel

private theorem box17503_15_gram2024_run : box17503_15_gram2023_left.bind (run row17503Orientation.signs 20 0x809490626032324042934381923184a032a021a0213093a84298a28540a1a981a381a08182a03240) = box17503_15_gram2024_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490626032324042934381923184a032a021a0213093a84298a28540a1a981a381a08182a03240 box17503_15_gram2024_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490626032324042934381923184a032a021a0213093a8 box17503_15_gram2024_run8_eq (box17503_15_gram2024_run16_eq))

def box17503_15_gram2024 : Tree 11 := .close 20 0x809490626032324042934381923184a032a021a0213093a84298a28540a1a981a381a08182a03240
private theorem box17503_15_gram2024_checked : box17503_15_gram2024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2023_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2024_run (by decide +kernel)

private def box17503_15_gram2025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2023_right.bind (run row17503Orientation.signs 8 0x809490626032324042934381923184a032a0213093a8429840a1a981a381a04182a03240))).map Grid.toRows)
private def box17503_15_gram2025_run0 : Option (Grid 11) := box17503_15_gram2025_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2025_run0_eq : (box17503_15_gram2023_right.bind (run row17503Orientation.signs 8 0x809490626032324042934381923184a032a0213093a8429840a1a981a381a04182a03240)) = box17503_15_gram2025_run0 := by decide +kernel

private def box17503_15_gram2025_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2025_run0.bind (run row17503Orientation.signs 8 0x809490626032324042934381923184a032a02130))).map Grid.toRows)
private def box17503_15_gram2025_run8 : Option (Grid 11) := box17503_15_gram2025_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2025_run8_eq : (box17503_15_gram2025_run0.bind (run row17503Orientation.signs 8 0x809490626032324042934381923184a032a02130)) = box17503_15_gram2025_run8 := by decide +kernel

private def box17503_15_gram2025_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2025_run8.bind (run row17503Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box17503_15_gram2025_run16 : Option (Grid 11) := box17503_15_gram2025_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2025_run16_eq : (box17503_15_gram2025_run8.bind (run row17503Orientation.signs 2 0x80949062)) = box17503_15_gram2025_run16 := by decide +kernel

private theorem box17503_15_gram2025_run : box17503_15_gram2023_right.bind (run row17503Orientation.signs 18 0x809490626032324042934381923184a032a0213093a8429840a1a981a381a04182a03240) = box17503_15_gram2025_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x809490626032324042934381923184a032a0213093a8429840a1a981a381a04182a03240 box17503_15_gram2025_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x809490626032324042934381923184a032a02130 box17503_15_gram2025_run8_eq (box17503_15_gram2025_run16_eq))

def box17503_15_gram2025 : Tree 11 := .close 18 0x809490626032324042934381923184a032a0213093a8429840a1a981a381a04182a03240
private theorem box17503_15_gram2025_checked : box17503_15_gram2025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2023_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2025_run (by decide +kernel)

def box17503_15_gram2023 : Tree 11 := .split 47 0x4298a2859184923184a082a042a093a8a285403182a0a285a981438184a082a032a0a285403182a0a2859184438184a082a0a285403182a0a285438184a082a0a28582a0a28582a0a28582a04081a25184a051a8a3819381a08140818031 1 10 (145841692991968) box17503_15_gram2024 box17503_15_gram2025
private theorem box17503_15_gram2023_checked : box17503_15_gram2023.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2021_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2023_run box17503_15_gram2023_left_eq box17503_15_gram2023_right_eq box17503_15_gram2024_checked box17503_15_gram2025_checked

def box17503_15_gram2021 : Tree 11 := .split 0 0x0 1 8 (141423225660397) box17503_15_gram2022 box17503_15_gram2023
private theorem box17503_15_gram2021_checked : box17503_15_gram2021.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2020_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2021_run box17503_15_gram2021_left_eq box17503_15_gram2021_right_eq box17503_15_gram2022_checked box17503_15_gram2023_checked

private def box17503_15_gram2026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2020_right.bind (run row17503Orientation.signs 8 0x61206571a2512130321075a89184908484a054a021a051a850a8a28540a1a081))).map Grid.toRows)
private def box17503_15_gram2026_run0 : Option (Grid 11) := box17503_15_gram2026_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2026_run0_eq : (box17503_15_gram2020_right.bind (run row17503Orientation.signs 8 0x61206571a2512130321075a89184908484a054a021a051a850a8a28540a1a081)) = box17503_15_gram2026_run0 := by decide +kernel

private def box17503_15_gram2026_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2026_run0.bind (run row17503Orientation.signs 8 0x61206571a2512130321075a891849084))).map Grid.toRows)
private def box17503_15_gram2026_run8 : Option (Grid 11) := box17503_15_gram2026_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2026_run8_eq : (box17503_15_gram2026_run0.bind (run row17503Orientation.signs 8 0x61206571a2512130321075a891849084)) = box17503_15_gram2026_run8 := by decide +kernel

private theorem box17503_15_gram2026_run : box17503_15_gram2020_right.bind (run row17503Orientation.signs 16 0x61206571a2512130321075a89184908484a054a021a051a850a8a28540a1a081) = box17503_15_gram2026_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x61206571a2512130321075a89184908484a054a021a051a850a8a28540a1a081 box17503_15_gram2026_run0_eq (box17503_15_gram2026_run8_eq)

private def box17503_15_gram2026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2026_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2026_left : Option (Grid 11) := box17503_15_gram2026_leftRows.map Grid.ofRows
private theorem box17503_15_gram2026_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2026_run8 0 0 1 8 (141423225660397) false = box17503_15_gram2026_left := by decide +kernel

private def box17503_15_gram2026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2026_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2026_right : Option (Grid 11) := box17503_15_gram2026_rightRows.map Grid.ofRows
private theorem box17503_15_gram2026_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2026_run8 0 0 1 8 (141423225660397) true = box17503_15_gram2026_right := by decide +kernel

private def box17503_15_gram2027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2026_left.bind (run row17503Orientation.signs 8 0x9561952165219580213061203210619890768694918460542193659297819381923184a054a032a021a09580645095a870a850a891a487a340a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_15_gram2027_run0 : Option (Grid 11) := box17503_15_gram2027_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2027_run0_eq : (box17503_15_gram2026_left.bind (run row17503Orientation.signs 8 0x9561952165219580213061203210619890768694918460542193659297819381923184a054a032a021a09580645095a870a850a891a487a340a1a981a3819381a08190818031)) = box17503_15_gram2027_run0 := by decide +kernel

private def box17503_15_gram2027_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2027_run0.bind (run row17503Orientation.signs 8 0x9561952165219580213061203210619890768694918460542193659297819381923184a054a032a021a09580645095a870a850a891a4))).map Grid.toRows)
private def box17503_15_gram2027_run8 : Option (Grid 11) := box17503_15_gram2027_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2027_run8_eq : (box17503_15_gram2027_run0.bind (run row17503Orientation.signs 8 0x9561952165219580213061203210619890768694918460542193659297819381923184a054a032a021a09580645095a870a850a891a4)) = box17503_15_gram2027_run8 := by decide +kernel

private def box17503_15_gram2027_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2027_run8.bind (run row17503Orientation.signs 8 0x9561952165219580213061203210619890768694918460542193659297819381923184a054a0))).map Grid.toRows)
private def box17503_15_gram2027_run16 : Option (Grid 11) := box17503_15_gram2027_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2027_run16_eq : (box17503_15_gram2027_run8.bind (run row17503Orientation.signs 8 0x9561952165219580213061203210619890768694918460542193659297819381923184a054a0)) = box17503_15_gram2027_run16 := by decide +kernel

private def box17503_15_gram2027_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2027_run16.bind (run row17503Orientation.signs 8 0x95619521652195802130612032106198907686949184))).map Grid.toRows)
private def box17503_15_gram2027_run24 : Option (Grid 11) := box17503_15_gram2027_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2027_run24_eq : (box17503_15_gram2027_run16.bind (run row17503Orientation.signs 8 0x95619521652195802130612032106198907686949184)) = box17503_15_gram2027_run24 := by decide +kernel

private def box17503_15_gram2027_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2027_run24.bind (run row17503Orientation.signs 3 0x956195216521))).map Grid.toRows)
private def box17503_15_gram2027_run32 : Option (Grid 11) := box17503_15_gram2027_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2027_run32_eq : (box17503_15_gram2027_run24.bind (run row17503Orientation.signs 3 0x956195216521)) = box17503_15_gram2027_run32 := by decide +kernel

private theorem box17503_15_gram2027_run : box17503_15_gram2026_left.bind (run row17503Orientation.signs 35 0x9561952165219580213061203210619890768694918460542193659297819381923184a054a032a021a09580645095a870a850a891a487a340a1a981a3819381a08190818031) = box17503_15_gram2027_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9561952165219580213061203210619890768694918460542193659297819381923184a054a032a021a09580645095a870a850a891a487a340a1a981a3819381a08190818031 box17503_15_gram2027_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9561952165219580213061203210619890768694918460542193659297819381923184a054a032a021a09580645095a870a850a891a4 box17503_15_gram2027_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9561952165219580213061203210619890768694918460542193659297819381923184a054a0 box17503_15_gram2027_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x95619521652195802130612032106198907686949184 box17503_15_gram2027_run24_eq (box17503_15_gram2027_run32_eq))))

def box17503_15_gram2027 : Tree 11 := .close 35 0x9561952165219580213061203210619890768694918460542193659297819381923184a054a032a021a09580645095a870a850a891a487a340a1a981a3819381a08190818031
private theorem box17503_15_gram2027_checked : box17503_15_gram2027.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2026_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2027_run (by decide +kernel)

private def box17503_15_gram2028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2026_right.bind (run row17503Orientation.signs 8 0x809490629231403121303210605443816571403184a054a021a075a851a850a887a3a38193814381a08140818031))).map Grid.toRows)
private def box17503_15_gram2028_run0 : Option (Grid 11) := box17503_15_gram2028_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2028_run0_eq : (box17503_15_gram2026_right.bind (run row17503Orientation.signs 8 0x809490629231403121303210605443816571403184a054a021a075a851a850a887a3a38193814381a08140818031)) = box17503_15_gram2028_run0 := by decide +kernel

private def box17503_15_gram2028_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2028_run0.bind (run row17503Orientation.signs 8 0x809490629231403121303210605443816571403184a054a021a075a851a8))).map Grid.toRows)
private def box17503_15_gram2028_run8 : Option (Grid 11) := box17503_15_gram2028_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2028_run8_eq : (box17503_15_gram2028_run0.bind (run row17503Orientation.signs 8 0x809490629231403121303210605443816571403184a054a021a075a851a8)) = box17503_15_gram2028_run8 := by decide +kernel

private def box17503_15_gram2028_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2028_run8.bind (run row17503Orientation.signs 7 0x8094906292314031213032106054))).map Grid.toRows)
private def box17503_15_gram2028_run16 : Option (Grid 11) := box17503_15_gram2028_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2028_run16_eq : (box17503_15_gram2028_run8.bind (run row17503Orientation.signs 7 0x8094906292314031213032106054)) = box17503_15_gram2028_run16 := by decide +kernel

private theorem box17503_15_gram2028_run : box17503_15_gram2026_right.bind (run row17503Orientation.signs 23 0x809490629231403121303210605443816571403184a054a021a075a851a850a887a3a38193814381a08140818031) = box17503_15_gram2028_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490629231403121303210605443816571403184a054a021a075a851a850a887a3a38193814381a08140818031 box17503_15_gram2028_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490629231403121303210605443816571403184a054a021a075a851a8 box17503_15_gram2028_run8_eq (box17503_15_gram2028_run16_eq))

def box17503_15_gram2028 : Tree 11 := .close 23 0x809490629231403121303210605443816571403184a054a021a075a851a850a887a3a38193814381a08140818031
private theorem box17503_15_gram2028_checked : box17503_15_gram2028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2026_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2028_run (by decide +kernel)

def box17503_15_gram2026 : Tree 11 := .split 16 0x61206571a2512130321075a89184908484a054a021a051a850a8a28540a1a081 1 8 (141423225660397) box17503_15_gram2027 box17503_15_gram2028
private theorem box17503_15_gram2026_checked : box17503_15_gram2026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2020_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2026_run box17503_15_gram2026_left_eq box17503_15_gram2026_right_eq box17503_15_gram2027_checked box17503_15_gram2028_checked

def box17503_15_gram2020 : Tree 11 := .split 2 0x51a4a041 8 10 (-16915968338578) box17503_15_gram2021 box17503_15_gram2026
private theorem box17503_15_gram2020_checked : box17503_15_gram2020.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2012_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2020_run box17503_15_gram2020_left_eq box17503_15_gram2020_right_eq box17503_15_gram2021_checked box17503_15_gram2026_checked

def box17503_15_gram2012 : Tree 11 := .split 1 0x8031 1 10 (139702372770378) box17503_15_gram2013 box17503_15_gram2020
private theorem box17503_15_gram2012_checked : box17503_15_gram2012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2010_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2012_run box17503_15_gram2012_left_eq box17503_15_gram2012_right_eq box17503_15_gram2013_checked box17503_15_gram2020_checked

def box17503_15_gram2010 : Tree 11 := .split 4 0x904184a040a1a081 1 8 (129488755795221) box17503_15_gram2011 box17503_15_gram2012
theorem box17503_15_gram2010_checked : box17503_15_gram2010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1986_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2010_run box17503_15_gram2010_left_eq box17503_15_gram2010_right_eq box17503_15_gram2011_checked box17503_15_gram2012_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
