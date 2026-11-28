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
private def box17503_15_gram1639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1638_left.bind (run row17503Orientation.signs 6 0x54a153a891a851a884a1a381))).map Grid.toRows)
private def box17503_15_gram1639_run0 : Option (Grid 11) := box17503_15_gram1639_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1639_run0_eq : (box17503_15_gram1638_left.bind (run row17503Orientation.signs 6 0x54a153a891a851a884a1a381)) = box17503_15_gram1639_run0 := by decide +kernel

private theorem box17503_15_gram1639_run : box17503_15_gram1638_left.bind (run row17503Orientation.signs 6 0x54a153a891a851a884a1a381) = box17503_15_gram1639_run0 :=
  box17503_15_gram1639_run0_eq

private def box17503_15_gram1639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1639_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram1639_left : Option (Grid 11) := box17503_15_gram1639_leftRows.map Grid.ofRows
private theorem box17503_15_gram1639_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1639_run0 0 0 1 8 (189161105121101) false = box17503_15_gram1639_left := by decide +kernel

private def box17503_15_gram1639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1639_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram1639_right : Option (Grid 11) := box17503_15_gram1639_rightRows.map Grid.ofRows
private theorem box17503_15_gram1639_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1639_run0 0 0 1 8 (189161105121101) true = box17503_15_gram1639_right := by decide +kernel

private def box17503_15_gram1640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1639_left.bind (run row17503Orientation.signs 4 0x9543938143818031))).map Grid.toRows)
private def box17503_15_gram1640_run0 : Option (Grid 11) := box17503_15_gram1640_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1640_run0_eq : (box17503_15_gram1639_left.bind (run row17503Orientation.signs 4 0x9543938143818031)) = box17503_15_gram1640_run0 := by decide +kernel

private theorem box17503_15_gram1640_run : box17503_15_gram1639_left.bind (run row17503Orientation.signs 4 0x9543938143818031) = box17503_15_gram1640_run0 :=
  box17503_15_gram1640_run0_eq

private def box17503_15_gram1640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1640_run0 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1640_left : Option (Grid 11) := box17503_15_gram1640_leftRows.map Grid.ofRows
private theorem box17503_15_gram1640_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1640_run0 0 0 1 10 (121284412105608) false = box17503_15_gram1640_left := by decide +kernel

private def box17503_15_gram1640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1640_run0 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1640_right : Option (Grid 11) := box17503_15_gram1640_rightRows.map Grid.ofRows
private theorem box17503_15_gram1640_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1640_run0 0 0 1 10 (121284412105608) true = box17503_15_gram1640_right := by decide +kernel

private def box17503_15_gram1641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1640_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_15_gram1641_run0 : Option (Grid 11) := box17503_15_gram1641_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1641_run0_eq : (box17503_15_gram1640_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_15_gram1641_run0 := by decide +kernel

private theorem box17503_15_gram1641_run : box17503_15_gram1640_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_15_gram1641_run0 :=
  box17503_15_gram1641_run0_eq

private def box17503_15_gram1641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1641_run0 0 0 8 10 (-96727131219248) false).map Grid.toRows)
private def box17503_15_gram1641_left : Option (Grid 11) := box17503_15_gram1641_leftRows.map Grid.ofRows
private theorem box17503_15_gram1641_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1641_run0 0 0 8 10 (-96727131219248) false = box17503_15_gram1641_left := by decide +kernel

private def box17503_15_gram1641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1641_run0 0 0 8 10 (-96727131219248) true).map Grid.toRows)
private def box17503_15_gram1641_right : Option (Grid 11) := box17503_15_gram1641_rightRows.map Grid.ofRows
private theorem box17503_15_gram1641_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1641_run0 0 0 8 10 (-96727131219248) true = box17503_15_gram1641_right := by decide +kernel

private def box17503_15_gram1642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1641_left.bind (run row17503Orientation.signs 8 0x21506194504364a9a94153a891a861a851a887a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1642_run0 : Option (Grid 11) := box17503_15_gram1642_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1642_run0_eq : (box17503_15_gram1641_left.bind (run row17503Orientation.signs 8 0x21506194504364a9a94153a891a861a851a887a140a1a381a081)) = box17503_15_gram1642_run0 := by decide +kernel

private def box17503_15_gram1642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1642_run0.bind (run row17503Orientation.signs 5 0x21506194504364a9a941))).map Grid.toRows)
private def box17503_15_gram1642_run8 : Option (Grid 11) := box17503_15_gram1642_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1642_run8_eq : (box17503_15_gram1642_run0.bind (run row17503Orientation.signs 5 0x21506194504364a9a941)) = box17503_15_gram1642_run8 := by decide +kernel

private theorem box17503_15_gram1642_run : box17503_15_gram1641_left.bind (run row17503Orientation.signs 13 0x21506194504364a9a94153a891a861a851a887a140a1a381a081) = box17503_15_gram1642_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x21506194504364a9a94153a891a861a851a887a140a1a381a081 box17503_15_gram1642_run0_eq (box17503_15_gram1642_run8_eq)

private def box17503_15_gram1642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1642_run8 0 0 1 8 (183193870188513) false).map Grid.toRows)
private def box17503_15_gram1642_left : Option (Grid 11) := box17503_15_gram1642_leftRows.map Grid.ofRows
private theorem box17503_15_gram1642_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1642_run8 0 0 1 8 (183193870188513) false = box17503_15_gram1642_left := by decide +kernel

private def box17503_15_gram1642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1642_run8 0 0 1 8 (183193870188513) true).map Grid.toRows)
private def box17503_15_gram1642_right : Option (Grid 11) := box17503_15_gram1642_rightRows.map Grid.ofRows
private theorem box17503_15_gram1642_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1642_run8 0 0 1 8 (183193870188513) true = box17503_15_gram1642_right := by decide +kernel

private def box17503_15_gram1643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1642_left.bind (run row17503Orientation.signs 8 0x605454636453654363726052657172614351725132516521502121306120321071835043605275a154a143816571325121a075a853a851a850a887a3718384a140a1a381a081a2518031))).map Grid.toRows)
private def box17503_15_gram1643_run0 : Option (Grid 11) := box17503_15_gram1643_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1643_run0_eq : (box17503_15_gram1642_left.bind (run row17503Orientation.signs 8 0x605454636453654363726052657172614351725132516521502121306120321071835043605275a154a143816571325121a075a853a851a850a887a3718384a140a1a381a081a2518031)) = box17503_15_gram1643_run0 := by decide +kernel

private def box17503_15_gram1643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1643_run0.bind (run row17503Orientation.signs 8 0x605454636453654363726052657172614351725132516521502121306120321071835043605275a154a143816571325121a075a853a851a850a8))).map Grid.toRows)
private def box17503_15_gram1643_run8 : Option (Grid 11) := box17503_15_gram1643_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1643_run8_eq : (box17503_15_gram1643_run0.bind (run row17503Orientation.signs 8 0x605454636453654363726052657172614351725132516521502121306120321071835043605275a154a143816571325121a075a853a851a850a8)) = box17503_15_gram1643_run8 := by decide +kernel

private def box17503_15_gram1643_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1643_run8.bind (run row17503Orientation.signs 8 0x605454636453654363726052657172614351725132516521502121306120321071835043605275a154a1))).map Grid.toRows)
private def box17503_15_gram1643_run16 : Option (Grid 11) := box17503_15_gram1643_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1643_run16_eq : (box17503_15_gram1643_run8.bind (run row17503Orientation.signs 8 0x605454636453654363726052657172614351725132516521502121306120321071835043605275a154a1)) = box17503_15_gram1643_run16 := by decide +kernel

private def box17503_15_gram1643_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1643_run16.bind (run row17503Orientation.signs 8 0x6054546364536543637260526571726143517251325165215021))).map Grid.toRows)
private def box17503_15_gram1643_run24 : Option (Grid 11) := box17503_15_gram1643_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1643_run24_eq : (box17503_15_gram1643_run16.bind (run row17503Orientation.signs 8 0x6054546364536543637260526571726143517251325165215021)) = box17503_15_gram1643_run24 := by decide +kernel

private def box17503_15_gram1643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1643_run24.bind (run row17503Orientation.signs 5 0x60545463645365436372))).map Grid.toRows)
private def box17503_15_gram1643_run32 : Option (Grid 11) := box17503_15_gram1643_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1643_run32_eq : (box17503_15_gram1643_run24.bind (run row17503Orientation.signs 5 0x60545463645365436372)) = box17503_15_gram1643_run32 := by decide +kernel

private theorem box17503_15_gram1643_run : box17503_15_gram1642_left.bind (run row17503Orientation.signs 37 0x605454636453654363726052657172614351725132516521502121306120321071835043605275a154a143816571325121a075a853a851a850a887a3718384a140a1a381a081a2518031) = box17503_15_gram1643_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x605454636453654363726052657172614351725132516521502121306120321071835043605275a154a143816571325121a075a853a851a850a887a3718384a140a1a381a081a2518031 box17503_15_gram1643_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x605454636453654363726052657172614351725132516521502121306120321071835043605275a154a143816571325121a075a853a851a850a8 box17503_15_gram1643_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x605454636453654363726052657172614351725132516521502121306120321071835043605275a154a1 box17503_15_gram1643_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x6054546364536543637260526571726143517251325165215021 box17503_15_gram1643_run24_eq (box17503_15_gram1643_run32_eq))))

def box17503_15_gram1643 : Tree 11 := .close 37 0x605454636453654363726052657172614351725132516521502121306120321071835043605275a154a143816571325121a075a853a851a850a887a3718384a140a1a381a081a2518031
private theorem box17503_15_gram1643_checked : box17503_15_gram1643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1642_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1643_run (by decide +kernel)

private def box17503_15_gram1644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1642_right.bind (run row17503Orientation.signs 8 0x2176619464536372726143517251652121303210619475a154a1325121a0a21064a953a891a861a851a87183a94387a1a38193814381a081a25184318031))).map Grid.toRows)
private def box17503_15_gram1644_run0 : Option (Grid 11) := box17503_15_gram1644_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1644_run0_eq : (box17503_15_gram1642_right.bind (run row17503Orientation.signs 8 0x2176619464536372726143517251652121303210619475a154a1325121a0a21064a953a891a861a851a87183a94387a1a38193814381a081a25184318031)) = box17503_15_gram1644_run0 := by decide +kernel

private def box17503_15_gram1644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1644_run0.bind (run row17503Orientation.signs 8 0x2176619464536372726143517251652121303210619475a154a1325121a0a21064a953a891a861a851a87183a943))).map Grid.toRows)
private def box17503_15_gram1644_run8 : Option (Grid 11) := box17503_15_gram1644_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1644_run8_eq : (box17503_15_gram1644_run0.bind (run row17503Orientation.signs 8 0x2176619464536372726143517251652121303210619475a154a1325121a0a21064a953a891a861a851a87183a943)) = box17503_15_gram1644_run8 := by decide +kernel

private def box17503_15_gram1644_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1644_run8.bind (run row17503Orientation.signs 8 0x2176619464536372726143517251652121303210619475a154a1325121a0))).map Grid.toRows)
private def box17503_15_gram1644_run16 : Option (Grid 11) := box17503_15_gram1644_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1644_run16_eq : (box17503_15_gram1644_run8.bind (run row17503Orientation.signs 8 0x2176619464536372726143517251652121303210619475a154a1325121a0)) = box17503_15_gram1644_run16 := by decide +kernel

private def box17503_15_gram1644_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1644_run16.bind (run row17503Orientation.signs 7 0x2176619464536372726143517251))).map Grid.toRows)
private def box17503_15_gram1644_run24 : Option (Grid 11) := box17503_15_gram1644_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1644_run24_eq : (box17503_15_gram1644_run16.bind (run row17503Orientation.signs 7 0x2176619464536372726143517251)) = box17503_15_gram1644_run24 := by decide +kernel

private theorem box17503_15_gram1644_run : box17503_15_gram1642_right.bind (run row17503Orientation.signs 31 0x2176619464536372726143517251652121303210619475a154a1325121a0a21064a953a891a861a851a87183a94387a1a38193814381a081a25184318031) = box17503_15_gram1644_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x2176619464536372726143517251652121303210619475a154a1325121a0a21064a953a891a861a851a87183a94387a1a38193814381a081a25184318031 box17503_15_gram1644_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x2176619464536372726143517251652121303210619475a154a1325121a0a21064a953a891a861a851a87183a943 box17503_15_gram1644_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x2176619464536372726143517251652121303210619475a154a1325121a0 box17503_15_gram1644_run16_eq (box17503_15_gram1644_run24_eq)))

def box17503_15_gram1644 : Tree 11 := .close 31 0x2176619464536372726143517251652121303210619475a154a1325121a0a21064a953a891a861a851a87183a94387a1a38193814381a081a25184318031
private theorem box17503_15_gram1644_checked : box17503_15_gram1644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1642_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1644_run (by decide +kernel)

def box17503_15_gram1642 : Tree 11 := .split 13 0x21506194504364a9a94153a891a861a851a887a140a1a381a081 1 8 (183193870188513) box17503_15_gram1643 box17503_15_gram1644
private theorem box17503_15_gram1642_checked : box17503_15_gram1642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1641_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1642_run box17503_15_gram1642_left_eq box17503_15_gram1642_right_eq box17503_15_gram1643_checked box17503_15_gram1644_checked

private def box17503_15_gram1645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1641_right.bind (run row17503Orientation.signs 8 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a25182312130321082a9a285659292a1a251325182312130321032512130321042513251213032103251213032108295504392a14351325121a095a854a1a251a941215053a891a851a850a840a1a381a081))).map Grid.toRows)
private def box17503_15_gram1645_run0 : Option (Grid 11) := box17503_15_gram1645_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1645_run0_eq : (box17503_15_gram1641_right.bind (run row17503Orientation.signs 8 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a25182312130321082a9a285659292a1a251325182312130321032512130321042513251213032103251213032108295504392a14351325121a095a854a1a251a941215053a891a851a850a840a1a381a081)) = box17503_15_gram1645_run0 := by decide +kernel

private def box17503_15_gram1645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1645_run0.bind (run row17503Orientation.signs 8 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a25182312130321082a9a285659292a1a251325182312130321032512130321042513251213032103251213032108295504392a14351325121a095a854a1a251a941))).map Grid.toRows)
private def box17503_15_gram1645_run8 : Option (Grid 11) := box17503_15_gram1645_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1645_run8_eq : (box17503_15_gram1645_run0.bind (run row17503Orientation.signs 8 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a25182312130321082a9a285659292a1a251325182312130321032512130321042513251213032103251213032108295504392a14351325121a095a854a1a251a941)) = box17503_15_gram1645_run8 := by decide +kernel

private def box17503_15_gram1645_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1645_run8.bind (run row17503Orientation.signs 8 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a25182312130321082a9a285659292a1a2513251823121303210325121303210425132512130321032512130321082955043))).map Grid.toRows)
private def box17503_15_gram1645_run16 : Option (Grid 11) := box17503_15_gram1645_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1645_run16_eq : (box17503_15_gram1645_run8.bind (run row17503Orientation.signs 8 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a25182312130321082a9a285659292a1a2513251823121303210325121303210425132512130321032512130321082955043)) = box17503_15_gram1645_run16 := by decide +kernel

private def box17503_15_gram1645_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1645_run16.bind (run row17503Orientation.signs 8 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a25182312130321082a9a285659292a1a25132518231213032103251213032104251))).map Grid.toRows)
private def box17503_15_gram1645_run24 : Option (Grid 11) := box17503_15_gram1645_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1645_run24_eq : (box17503_15_gram1645_run16.bind (run row17503Orientation.signs 8 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a25182312130321082a9a285659292a1a25132518231213032103251213032104251)) = box17503_15_gram1645_run24 := by decide +kernel

private def box17503_15_gram1645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1645_run24.bind (run row17503Orientation.signs 8 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a25182312130321082a9a285659292a1a251))).map Grid.toRows)
private def box17503_15_gram1645_run32 : Option (Grid 11) := box17503_15_gram1645_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1645_run32_eq : (box17503_15_gram1645_run24.bind (run row17503Orientation.signs 8 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a25182312130321082a9a285659292a1a251)) = box17503_15_gram1645_run32 := by decide +kernel

private def box17503_15_gram1645_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1645_run32.bind (run row17503Orientation.signs 8 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a251))).map Grid.toRows)
private def box17503_15_gram1645_run40 : Option (Grid 11) := box17503_15_gram1645_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1645_run40_eq : (box17503_15_gram1645_run32.bind (run row17503Orientation.signs 8 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a251)) = box17503_15_gram1645_run40 := by decide +kernel

private def box17503_15_gram1645_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1645_run40.bind (run row17503Orientation.signs 8 0x321032a821766194648242a1645172518231652121306120321082a932a8a285))).map Grid.toRows)
private def box17503_15_gram1645_run48 : Option (Grid 11) := box17503_15_gram1645_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1645_run48_eq : (box17503_15_gram1645_run40.bind (run row17503Orientation.signs 8 0x321032a821766194648242a1645172518231652121306120321082a932a8a285)) = box17503_15_gram1645_run48 := by decide +kernel

private def box17503_15_gram1645_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1645_run48.bind (run row17503Orientation.signs 8 0x321032a821766194648242a164517251))).map Grid.toRows)
private def box17503_15_gram1645_run56 : Option (Grid 11) := box17503_15_gram1645_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1645_run56_eq : (box17503_15_gram1645_run48.bind (run row17503Orientation.signs 8 0x321032a821766194648242a164517251)) = box17503_15_gram1645_run56 := by decide +kernel

private theorem box17503_15_gram1645_run : box17503_15_gram1641_right.bind (run row17503Orientation.signs 64 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a25182312130321082a9a285659292a1a251325182312130321032512130321042513251213032103251213032108295504392a14351325121a095a854a1a251a941215053a891a851a850a840a1a381a081) = box17503_15_gram1645_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a25182312130321082a9a285659292a1a251325182312130321032512130321042513251213032103251213032108295504392a14351325121a095a854a1a251a941215053a891a851a850a840a1a381a081 box17503_15_gram1645_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a25182312130321082a9a285659292a1a251325182312130321032512130321042513251213032103251213032108295504392a14351325121a095a854a1a251a941 box17503_15_gram1645_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a25182312130321082a9a285659292a1a2513251823121303210325121303210425132512130321032512130321082955043 box17503_15_gram1645_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a25182312130321082a9a285659292a1a25132518231213032103251213032104251 box17503_15_gram1645_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a25182312130321082a9a285659292a1a251 box17503_15_gram1645_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a251 box17503_15_gram1645_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a821766194648242a1645172518231652121306120321082a932a8a285 box17503_15_gram1645_run48_eq (box17503_15_gram1645_run56_eq)))))))

def box17503_15_gram1645 : Tree 11 := .close 64 0x321032a821766194648242a1645172518231652121306120321082a932a8a285619486926452605275a192a142a1a25182312130321082a9a285659292a1a251325182312130321032512130321042513251213032103251213032108295504392a14351325121a095a854a1a251a941215053a891a851a850a840a1a381a081
private theorem box17503_15_gram1645_checked : box17503_15_gram1645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1641_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1645_run (by decide +kernel)

def box17503_15_gram1641 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-96727131219248) box17503_15_gram1642 box17503_15_gram1645
private theorem box17503_15_gram1641_checked : box17503_15_gram1641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1640_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1641_run box17503_15_gram1641_left_eq box17503_15_gram1641_right_eq box17503_15_gram1642_checked box17503_15_gram1645_checked

private def box17503_15_gram1646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1640_right.bind (run row17503Orientation.signs 8 0x403154a1519895a891a891a487a1a941))).map Grid.toRows)
private def box17503_15_gram1646_run0 : Option (Grid 11) := box17503_15_gram1646_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1646_run0_eq : (box17503_15_gram1640_right.bind (run row17503Orientation.signs 8 0x403154a1519895a891a891a487a1a941)) = box17503_15_gram1646_run0 := by decide +kernel

private theorem box17503_15_gram1646_run : box17503_15_gram1640_right.bind (run row17503Orientation.signs 8 0x403154a1519895a891a891a487a1a941) = box17503_15_gram1646_run0 :=
  box17503_15_gram1646_run0_eq

private def box17503_15_gram1646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1646_run0 0 0 8 10 (-96727131219248) false).map Grid.toRows)
private def box17503_15_gram1646_left : Option (Grid 11) := box17503_15_gram1646_leftRows.map Grid.ofRows
private theorem box17503_15_gram1646_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1646_run0 0 0 8 10 (-96727131219248) false = box17503_15_gram1646_left := by decide +kernel

private def box17503_15_gram1646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1646_run0 0 0 8 10 (-96727131219248) true).map Grid.toRows)
private def box17503_15_gram1646_right : Option (Grid 11) := box17503_15_gram1646_rightRows.map Grid.ofRows
private theorem box17503_15_gram1646_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1646_run0 0 0 8 10 (-96727131219248) true = box17503_15_gram1646_right := by decide +kernel

private def box17503_15_gram1647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1646_left.bind (run row17503Orientation.signs 8 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480a28550436052867165714351a251a0414031215082956194504375a154a192a14351a2514031215064a995a85198504354a14351a94195a853a891a861a851a87183708387a184a170a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1647_run0 : Option (Grid 11) := box17503_15_gram1647_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1647_run0_eq : (box17503_15_gram1646_left.bind (run row17503Orientation.signs 8 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480a28550436052867165714351a251a0414031215082956194504375a154a192a14351a2514031215064a995a85198504354a14351a94195a853a891a861a851a87183708387a184a170a140a1a381a081)) = box17503_15_gram1647_run0 := by decide +kernel

private def box17503_15_gram1647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1647_run0.bind (run row17503Orientation.signs 8 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480a28550436052867165714351a251a0414031215082956194504375a154a192a14351a2514031215064a995a85198504354a14351a94195a853a891a861a851a8))).map Grid.toRows)
private def box17503_15_gram1647_run8 : Option (Grid 11) := box17503_15_gram1647_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1647_run8_eq : (box17503_15_gram1647_run0.bind (run row17503Orientation.signs 8 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480a28550436052867165714351a251a0414031215082956194504375a154a192a14351a2514031215064a995a85198504354a14351a94195a853a891a861a851a8)) = box17503_15_gram1647_run8 := by decide +kernel

private def box17503_15_gram1647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1647_run8.bind (run row17503Orientation.signs 8 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480a28550436052867165714351a251a0414031215082956194504375a154a192a14351a2514031215064a995a851985043))).map Grid.toRows)
private def box17503_15_gram1647_run16 : Option (Grid 11) := box17503_15_gram1647_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1647_run16_eq : (box17503_15_gram1647_run8.bind (run row17503Orientation.signs 8 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480a28550436052867165714351a251a0414031215082956194504375a154a192a14351a2514031215064a995a851985043)) = box17503_15_gram1647_run16 := by decide +kernel

private def box17503_15_gram1647_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1647_run16.bind (run row17503Orientation.signs 8 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480a28550436052867165714351a251a0414031215082956194504375a154a192a1))).map Grid.toRows)
private def box17503_15_gram1647_run24 : Option (Grid 11) := box17503_15_gram1647_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1647_run24_eq : (box17503_15_gram1647_run16.bind (run row17503Orientation.signs 8 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480a28550436052867165714351a251a0414031215082956194504375a154a192a1)) = box17503_15_gram1647_run24 := by decide +kernel

private def box17503_15_gram1647_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1647_run24.bind (run row17503Orientation.signs 8 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480a28550436052867165714351a251a041))).map Grid.toRows)
private def box17503_15_gram1647_run32 : Option (Grid 11) := box17503_15_gram1647_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1647_run32_eq : (box17503_15_gram1647_run24.bind (run row17503Orientation.signs 8 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480a28550436052867165714351a251a041)) = box17503_15_gram1647_run32 := by decide +kernel

private def box17503_15_gram1647_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1647_run32.bind (run row17503Orientation.signs 8 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480))).map Grid.toRows)
private def box17503_15_gram1647_run40 : Option (Grid 11) := box17503_15_gram1647_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1647_run40_eq : (box17503_15_gram1647_run32.bind (run row17503Orientation.signs 8 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480)) = box17503_15_gram1647_run40 := by decide +kernel

private def box17503_15_gram1647_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1647_run40.bind (run row17503Orientation.signs 8 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8))).map Grid.toRows)
private def box17503_15_gram1647_run48 : Option (Grid 11) := box17503_15_gram1647_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1647_run48_eq : (box17503_15_gram1647_run40.bind (run row17503Orientation.signs 8 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8)) = box17503_15_gram1647_run48 := by decide +kernel

private def box17503_15_gram1647_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1647_run48.bind (run row17503Orientation.signs 8 0x716561a451725162a671657175617261a651652161702130612032106194608432546052))).map Grid.toRows)
private def box17503_15_gram1647_run56 : Option (Grid 11) := box17503_15_gram1647_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1647_run56_eq : (box17503_15_gram1647_run48.bind (run row17503Orientation.signs 8 0x716561a451725162a671657175617261a651652161702130612032106194608432546052)) = box17503_15_gram1647_run56 := by decide +kernel

private def box17503_15_gram1647_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1647_run56.bind (run row17503Orientation.signs 8 0x716561a451725162a671657175617261a6516521))).map Grid.toRows)
private def box17503_15_gram1647_run64 : Option (Grid 11) := box17503_15_gram1647_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1647_run64_eq : (box17503_15_gram1647_run56.bind (run row17503Orientation.signs 8 0x716561a451725162a671657175617261a6516521)) = box17503_15_gram1647_run64 := by decide +kernel

private def box17503_15_gram1647_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1647_run64.bind (run row17503Orientation.signs 2 0x716561a4))).map Grid.toRows)
private def box17503_15_gram1647_run72 : Option (Grid 11) := box17503_15_gram1647_run72Rows.map Grid.ofRows
private theorem box17503_15_gram1647_run72_eq : (box17503_15_gram1647_run64.bind (run row17503Orientation.signs 2 0x716561a4)) = box17503_15_gram1647_run72 := by decide +kernel

private theorem box17503_15_gram1647_run : box17503_15_gram1646_left.bind (run row17503Orientation.signs 74 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480a28550436052867165714351a251a0414031215082956194504375a154a192a14351a2514031215064a995a85198504354a14351a94195a853a891a861a851a87183708387a184a170a140a1a381a081) = box17503_15_gram1647_run72 :=
  run_from_eq row17503Orientation.signs 8 66 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480a28550436052867165714351a251a0414031215082956194504375a154a192a14351a2514031215064a995a85198504354a14351a94195a853a891a861a851a87183708387a184a170a140a1a381a081 box17503_15_gram1647_run0_eq (run_from_eq row17503Orientation.signs 8 58 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480a28550436052867165714351a251a0414031215082956194504375a154a192a14351a2514031215064a995a85198504354a14351a94195a853a891a861a851a8 box17503_15_gram1647_run8_eq (run_from_eq row17503Orientation.signs 8 50 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480a28550436052867165714351a251a0414031215082956194504375a154a192a14351a2514031215064a995a851985043 box17503_15_gram1647_run16_eq (run_from_eq row17503Orientation.signs 8 42 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480a28550436052867165714351a251a0414031215082956194504375a154a192a1 box17503_15_gram1647_run24_eq (run_from_eq row17503Orientation.signs 8 34 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480a28550436052867165714351a251a041 box17503_15_gram1647_run32_eq (run_from_eq row17503Orientation.signs 8 26 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480 box17503_15_gram1647_run40_eq (run_from_eq row17503Orientation.signs 8 18 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8 box17503_15_gram1647_run48_eq (run_from_eq row17503Orientation.signs 8 10 0x716561a451725162a671657175617261a651652161702130612032106194608432546052 box17503_15_gram1647_run56_eq (run_from_eq row17503Orientation.signs 8 2 0x716561a451725162a671657175617261a6516521 box17503_15_gram1647_run64_eq (box17503_15_gram1647_run72_eq)))))))))

def box17503_15_gram1647 : Tree 11 := .close 74 0x716561a451725162a671657175617261a651652161702130612032106194608432546052867165714251648021306120321032a8429682956194605292a1a25121a06480a28550436052867165714351a251a0414031215082956194504375a154a192a14351a2514031215064a995a85198504354a14351a94195a853a891a861a851a87183708387a184a170a140a1a381a081
private theorem box17503_15_gram1647_checked : box17503_15_gram1647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1646_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1647_run (by decide +kernel)

private def box17503_15_gram1648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1646_right.bind (run row17503Orientation.signs 8 0xa251a041403121504351503153a884a1a381))).map Grid.toRows)
private def box17503_15_gram1648_run0 : Option (Grid 11) := box17503_15_gram1648_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1648_run0_eq : (box17503_15_gram1646_right.bind (run row17503Orientation.signs 8 0xa251a041403121504351503153a884a1a381)) = box17503_15_gram1648_run0 := by decide +kernel

private def box17503_15_gram1648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1648_run0.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_15_gram1648_run8 : Option (Grid 11) := box17503_15_gram1648_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1648_run8_eq : (box17503_15_gram1648_run0.bind (run row17503Orientation.signs 1 0xa251)) = box17503_15_gram1648_run8 := by decide +kernel

private theorem box17503_15_gram1648_run : box17503_15_gram1646_right.bind (run row17503Orientation.signs 9 0xa251a041403121504351503153a884a1a381) = box17503_15_gram1648_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa251a041403121504351503153a884a1a381 box17503_15_gram1648_run0_eq (box17503_15_gram1648_run8_eq)

private def box17503_15_gram1648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1648_run8 0 0 1 8 (183193870188513) false).map Grid.toRows)
private def box17503_15_gram1648_left : Option (Grid 11) := box17503_15_gram1648_leftRows.map Grid.ofRows
private theorem box17503_15_gram1648_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1648_run8 0 0 1 8 (183193870188513) false = box17503_15_gram1648_left := by decide +kernel

private def box17503_15_gram1648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1648_run8 0 0 1 8 (183193870188513) true).map Grid.toRows)
private def box17503_15_gram1648_right : Option (Grid 11) := box17503_15_gram1648_rightRows.map Grid.ofRows
private theorem box17503_15_gram1648_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1648_run8 0 0 1 8 (183193870188513) true = box17503_15_gram1648_right := by decide +kernel

private def box17503_15_gram1649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1648_left.bind (run row17503Orientation.signs 8 0x80648654409364538692637290729762605297a192a16571a27172614351a2517251325182316521213061203210829561947183605275a154a192a13251502121a064a995a893a853a851a887a371837083a943504384a170a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_15_gram1649_run0 : Option (Grid 11) := box17503_15_gram1649_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1649_run0_eq : (box17503_15_gram1648_left.bind (run row17503Orientation.signs 8 0x80648654409364538692637290729762605297a192a16571a27172614351a2517251325182316521213061203210829561947183605275a154a192a13251502121a064a995a893a853a851a887a371837083a943504384a170a140a1a38193814381a0818031)) = box17503_15_gram1649_run0 := by decide +kernel

private def box17503_15_gram1649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1649_run0.bind (run row17503Orientation.signs 8 0x80648654409364538692637290729762605297a192a16571a27172614351a2517251325182316521213061203210829561947183605275a154a192a13251502121a064a995a893a853a851a887a371837083a9435043))).map Grid.toRows)
private def box17503_15_gram1649_run8 : Option (Grid 11) := box17503_15_gram1649_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1649_run8_eq : (box17503_15_gram1649_run0.bind (run row17503Orientation.signs 8 0x80648654409364538692637290729762605297a192a16571a27172614351a2517251325182316521213061203210829561947183605275a154a192a13251502121a064a995a893a853a851a887a371837083a9435043)) = box17503_15_gram1649_run8 := by decide +kernel

private def box17503_15_gram1649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1649_run8.bind (run row17503Orientation.signs 8 0x80648654409364538692637290729762605297a192a16571a27172614351a2517251325182316521213061203210829561947183605275a154a192a13251502121a064a995a8))).map Grid.toRows)
private def box17503_15_gram1649_run16 : Option (Grid 11) := box17503_15_gram1649_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1649_run16_eq : (box17503_15_gram1649_run8.bind (run row17503Orientation.signs 8 0x80648654409364538692637290729762605297a192a16571a27172614351a2517251325182316521213061203210829561947183605275a154a192a13251502121a064a995a8)) = box17503_15_gram1649_run16 := by decide +kernel

private def box17503_15_gram1649_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1649_run16.bind (run row17503Orientation.signs 8 0x80648654409364538692637290729762605297a192a16571a27172614351a25172513251823165212130612032108295619471836052))).map Grid.toRows)
private def box17503_15_gram1649_run24 : Option (Grid 11) := box17503_15_gram1649_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1649_run24_eq : (box17503_15_gram1649_run16.bind (run row17503Orientation.signs 8 0x80648654409364538692637290729762605297a192a16571a27172614351a25172513251823165212130612032108295619471836052)) = box17503_15_gram1649_run24 := by decide +kernel

private def box17503_15_gram1649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1649_run24.bind (run row17503Orientation.signs 8 0x80648654409364538692637290729762605297a192a16571a27172614351a251725132518231))).map Grid.toRows)
private def box17503_15_gram1649_run32 : Option (Grid 11) := box17503_15_gram1649_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1649_run32_eq : (box17503_15_gram1649_run24.bind (run row17503Orientation.signs 8 0x80648654409364538692637290729762605297a192a16571a27172614351a251725132518231)) = box17503_15_gram1649_run32 := by decide +kernel

private def box17503_15_gram1649_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1649_run32.bind (run row17503Orientation.signs 8 0x80648654409364538692637290729762605297a192a1))).map Grid.toRows)
private def box17503_15_gram1649_run40 : Option (Grid 11) := box17503_15_gram1649_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1649_run40_eq : (box17503_15_gram1649_run32.bind (run row17503Orientation.signs 8 0x80648654409364538692637290729762605297a192a1)) = box17503_15_gram1649_run40 := by decide +kernel

private def box17503_15_gram1649_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1649_run40.bind (run row17503Orientation.signs 3 0x806486544093))).map Grid.toRows)
private def box17503_15_gram1649_run48 : Option (Grid 11) := box17503_15_gram1649_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1649_run48_eq : (box17503_15_gram1649_run40.bind (run row17503Orientation.signs 3 0x806486544093)) = box17503_15_gram1649_run48 := by decide +kernel

private theorem box17503_15_gram1649_run : box17503_15_gram1648_left.bind (run row17503Orientation.signs 51 0x80648654409364538692637290729762605297a192a16571a27172614351a2517251325182316521213061203210829561947183605275a154a192a13251502121a064a995a893a853a851a887a371837083a943504384a170a140a1a38193814381a0818031) = box17503_15_gram1649_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x80648654409364538692637290729762605297a192a16571a27172614351a2517251325182316521213061203210829561947183605275a154a192a13251502121a064a995a893a853a851a887a371837083a943504384a170a140a1a38193814381a0818031 box17503_15_gram1649_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x80648654409364538692637290729762605297a192a16571a27172614351a2517251325182316521213061203210829561947183605275a154a192a13251502121a064a995a893a853a851a887a371837083a9435043 box17503_15_gram1649_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x80648654409364538692637290729762605297a192a16571a27172614351a2517251325182316521213061203210829561947183605275a154a192a13251502121a064a995a8 box17503_15_gram1649_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x80648654409364538692637290729762605297a192a16571a27172614351a25172513251823165212130612032108295619471836052 box17503_15_gram1649_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x80648654409364538692637290729762605297a192a16571a27172614351a251725132518231 box17503_15_gram1649_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x80648654409364538692637290729762605297a192a1 box17503_15_gram1649_run40_eq (box17503_15_gram1649_run48_eq))))))

def box17503_15_gram1649 : Tree 11 := .close 51 0x80648654409364538692637290729762605297a192a16571a27172614351a2517251325182316521213061203210829561947183605275a154a192a13251502121a064a995a893a853a851a887a371837083a943504384a170a140a1a38193814381a0818031
private theorem box17503_15_gram1649_checked : box17503_15_gram1649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1648_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1649_run (by decide +kernel)

private def box17503_15_gram1650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1648_right.bind (run row17503Orientation.signs 8 0x32103276217661946354645143517251652121303210619475a154a1325121a0a21064a953a891a861a851a87183a94387a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_15_gram1650_run0 : Option (Grid 11) := box17503_15_gram1650_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1650_run0_eq : (box17503_15_gram1648_right.bind (run row17503Orientation.signs 8 0x32103276217661946354645143517251652121303210619475a154a1325121a0a21064a953a891a861a851a87183a94387a1a38193814381a08184318031)) = box17503_15_gram1650_run0 := by decide +kernel

private def box17503_15_gram1650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1650_run0.bind (run row17503Orientation.signs 8 0x32103276217661946354645143517251652121303210619475a154a1325121a0a21064a953a891a861a851a87183))).map Grid.toRows)
private def box17503_15_gram1650_run8 : Option (Grid 11) := box17503_15_gram1650_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1650_run8_eq : (box17503_15_gram1650_run0.bind (run row17503Orientation.signs 8 0x32103276217661946354645143517251652121303210619475a154a1325121a0a21064a953a891a861a851a87183)) = box17503_15_gram1650_run8 := by decide +kernel

private def box17503_15_gram1650_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1650_run8.bind (run row17503Orientation.signs 8 0x32103276217661946354645143517251652121303210619475a154a13251))).map Grid.toRows)
private def box17503_15_gram1650_run16 : Option (Grid 11) := box17503_15_gram1650_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1650_run16_eq : (box17503_15_gram1650_run8.bind (run row17503Orientation.signs 8 0x32103276217661946354645143517251652121303210619475a154a13251)) = box17503_15_gram1650_run16 := by decide +kernel

private def box17503_15_gram1650_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1650_run16.bind (run row17503Orientation.signs 7 0x3210327621766194635464514351))).map Grid.toRows)
private def box17503_15_gram1650_run24 : Option (Grid 11) := box17503_15_gram1650_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1650_run24_eq : (box17503_15_gram1650_run16.bind (run row17503Orientation.signs 7 0x3210327621766194635464514351)) = box17503_15_gram1650_run24 := by decide +kernel

private theorem box17503_15_gram1650_run : box17503_15_gram1648_right.bind (run row17503Orientation.signs 31 0x32103276217661946354645143517251652121303210619475a154a1325121a0a21064a953a891a861a851a87183a94387a1a38193814381a08184318031) = box17503_15_gram1650_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x32103276217661946354645143517251652121303210619475a154a1325121a0a21064a953a891a861a851a87183a94387a1a38193814381a08184318031 box17503_15_gram1650_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x32103276217661946354645143517251652121303210619475a154a1325121a0a21064a953a891a861a851a87183 box17503_15_gram1650_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x32103276217661946354645143517251652121303210619475a154a13251 box17503_15_gram1650_run16_eq (box17503_15_gram1650_run24_eq)))

def box17503_15_gram1650 : Tree 11 := .close 31 0x32103276217661946354645143517251652121303210619475a154a1325121a0a21064a953a891a861a851a87183a94387a1a38193814381a08184318031
private theorem box17503_15_gram1650_checked : box17503_15_gram1650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1648_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1650_run (by decide +kernel)

def box17503_15_gram1648 : Tree 11 := .split 9 0xa251a041403121504351503153a884a1a381 1 8 (183193870188513) box17503_15_gram1649 box17503_15_gram1650
private theorem box17503_15_gram1648_checked : box17503_15_gram1648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1646_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1648_run box17503_15_gram1648_left_eq box17503_15_gram1648_right_eq box17503_15_gram1649_checked box17503_15_gram1650_checked

def box17503_15_gram1646 : Tree 11 := .split 8 0x403154a1519895a891a891a487a1a941 8 10 (-96727131219248) box17503_15_gram1647 box17503_15_gram1648
private theorem box17503_15_gram1646_checked : box17503_15_gram1646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1640_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1646_run box17503_15_gram1646_left_eq box17503_15_gram1646_right_eq box17503_15_gram1647_checked box17503_15_gram1648_checked

def box17503_15_gram1640 : Tree 11 := .split 4 0x9543938143818031 1 10 (121284412105608) box17503_15_gram1641 box17503_15_gram1646
private theorem box17503_15_gram1640_checked : box17503_15_gram1640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1639_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1640_run box17503_15_gram1640_left_eq box17503_15_gram1640_right_eq box17503_15_gram1641_checked box17503_15_gram1646_checked

private def box17503_15_gram1651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1639_right.bind (run row17503Orientation.signs 8 0xa251a041403121a04351a041403154a14351a2512150519854a195a85198a9415031a21053a891a8519886a7954387a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_15_gram1651_run0 : Option (Grid 11) := box17503_15_gram1651_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1651_run0_eq : (box17503_15_gram1639_right.bind (run row17503Orientation.signs 8 0xa251a041403121a04351a041403154a14351a2512150519854a195a85198a9415031a21053a891a8519886a7954387a1a38193814381a08184318031)) = box17503_15_gram1651_run0 := by decide +kernel

private def box17503_15_gram1651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1651_run0.bind (run row17503Orientation.signs 8 0xa251a041403121a04351a041403154a14351a2512150519854a195a85198a9415031a21053a891a8519886a7))).map Grid.toRows)
private def box17503_15_gram1651_run8 : Option (Grid 11) := box17503_15_gram1651_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1651_run8_eq : (box17503_15_gram1651_run0.bind (run row17503Orientation.signs 8 0xa251a041403121a04351a041403154a14351a2512150519854a195a85198a9415031a21053a891a8519886a7)) = box17503_15_gram1651_run8 := by decide +kernel

private def box17503_15_gram1651_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1651_run8.bind (run row17503Orientation.signs 8 0xa251a041403121a04351a041403154a14351a2512150519854a195a8))).map Grid.toRows)
private def box17503_15_gram1651_run16 : Option (Grid 11) := box17503_15_gram1651_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1651_run16_eq : (box17503_15_gram1651_run8.bind (run row17503Orientation.signs 8 0xa251a041403121a04351a041403154a14351a2512150519854a195a8)) = box17503_15_gram1651_run16 := by decide +kernel

private def box17503_15_gram1651_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1651_run16.bind (run row17503Orientation.signs 6 0xa251a041403121a04351a041))).map Grid.toRows)
private def box17503_15_gram1651_run24 : Option (Grid 11) := box17503_15_gram1651_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1651_run24_eq : (box17503_15_gram1651_run16.bind (run row17503Orientation.signs 6 0xa251a041403121a04351a041)) = box17503_15_gram1651_run24 := by decide +kernel

private theorem box17503_15_gram1651_run : box17503_15_gram1639_right.bind (run row17503Orientation.signs 30 0xa251a041403121a04351a041403154a14351a2512150519854a195a85198a9415031a21053a891a8519886a7954387a1a38193814381a08184318031) = box17503_15_gram1651_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa251a041403121a04351a041403154a14351a2512150519854a195a85198a9415031a21053a891a8519886a7954387a1a38193814381a08184318031 box17503_15_gram1651_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa251a041403121a04351a041403154a14351a2512150519854a195a85198a9415031a21053a891a8519886a7 box17503_15_gram1651_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa251a041403121a04351a041403154a14351a2512150519854a195a8 box17503_15_gram1651_run16_eq (box17503_15_gram1651_run24_eq)))

private def box17503_15_gram1651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1651_run24 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram1651_left : Option (Grid 11) := box17503_15_gram1651_leftRows.map Grid.ofRows
private theorem box17503_15_gram1651_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1651_run24 0 0 1 10 (121284412105608) false = box17503_15_gram1651_left := by decide +kernel

private def box17503_15_gram1651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1651_run24 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram1651_right : Option (Grid 11) := box17503_15_gram1651_rightRows.map Grid.ofRows
private theorem box17503_15_gram1651_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1651_run24 0 0 1 10 (121284412105608) true = box17503_15_gram1651_right := by decide +kernel

private def box17503_15_gram1652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1651_left.bind (run row17503Orientation.signs 8 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a164516351a251823165212130612032104296605292a14251325121303210504375a132514031502121a06598519882a561944351a25121a064a995a853a884a154a140a1a381a251a941a04121a0a210))).map Grid.toRows)
private def box17503_15_gram1652_run0 : Option (Grid 11) := box17503_15_gram1652_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1652_run0_eq : (box17503_15_gram1651_left.bind (run row17503Orientation.signs 8 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a164516351a251823165212130612032104296605292a14251325121303210504375a132514031502121a06598519882a561944351a25121a064a995a853a884a154a140a1a381a251a941a04121a0a210)) = box17503_15_gram1652_run0 := by decide +kernel

private def box17503_15_gram1652_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1652_run0.bind (run row17503Orientation.signs 8 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a164516351a251823165212130612032104296605292a14251325121303210504375a132514031502121a06598519882a561944351a25121a064a995a853a884a1))).map Grid.toRows)
private def box17503_15_gram1652_run8 : Option (Grid 11) := box17503_15_gram1652_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1652_run8_eq : (box17503_15_gram1652_run0.bind (run row17503Orientation.signs 8 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a164516351a251823165212130612032104296605292a14251325121303210504375a132514031502121a06598519882a561944351a25121a064a995a853a884a1)) = box17503_15_gram1652_run8 := by decide +kernel

private def box17503_15_gram1652_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1652_run8.bind (run row17503Orientation.signs 8 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a164516351a251823165212130612032104296605292a14251325121303210504375a132514031502121a06598519882a5))).map Grid.toRows)
private def box17503_15_gram1652_run16 : Option (Grid 11) := box17503_15_gram1652_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1652_run16_eq : (box17503_15_gram1652_run8.bind (run row17503Orientation.signs 8 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a164516351a251823165212130612032104296605292a14251325121303210504375a132514031502121a06598519882a5)) = box17503_15_gram1652_run16 := by decide +kernel

private def box17503_15_gram1652_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1652_run16.bind (run row17503Orientation.signs 8 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a164516351a251823165212130612032104296605292a142513251213032105043))).map Grid.toRows)
private def box17503_15_gram1652_run24 : Option (Grid 11) := box17503_15_gram1652_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1652_run24_eq : (box17503_15_gram1652_run16.bind (run row17503Orientation.signs 8 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a164516351a251823165212130612032104296605292a142513251213032105043)) = box17503_15_gram1652_run24 := by decide +kernel

private def box17503_15_gram1652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1652_run24.bind (run row17503Orientation.signs 8 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a164516351a25182316521213061203210))).map Grid.toRows)
private def box17503_15_gram1652_run32 : Option (Grid 11) := box17503_15_gram1652_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1652_run32_eq : (box17503_15_gram1652_run24.bind (run row17503Orientation.signs 8 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a164516351a25182316521213061203210)) = box17503_15_gram1652_run32 := by decide +kernel

private def box17503_15_gram1652_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1652_run32.bind (run row17503Orientation.signs 8 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a1))).map Grid.toRows)
private def box17503_15_gram1652_run40 : Option (Grid 11) := box17503_15_gram1652_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1652_run40_eq : (box17503_15_gram1652_run32.bind (run row17503Orientation.signs 8 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a1)) = box17503_15_gram1652_run40 := by decide +kernel

private def box17503_15_gram1652_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1652_run40.bind (run row17503Orientation.signs 8 0x312032a882a5a285a37272a1a2717261725132518231a32121303210))).map Grid.toRows)
private def box17503_15_gram1652_run48 : Option (Grid 11) := box17503_15_gram1652_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1652_run48_eq : (box17503_15_gram1652_run40.bind (run row17503Orientation.signs 8 0x312032a882a5a285a37272a1a2717261725132518231a32121303210)) = box17503_15_gram1652_run48 := by decide +kernel

private def box17503_15_gram1652_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1652_run48.bind (run row17503Orientation.signs 6 0x312032a882a5a285a37272a1))).map Grid.toRows)
private def box17503_15_gram1652_run56 : Option (Grid 11) := box17503_15_gram1652_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1652_run56_eq : (box17503_15_gram1652_run48.bind (run row17503Orientation.signs 6 0x312032a882a5a285a37272a1)) = box17503_15_gram1652_run56 := by decide +kernel

private theorem box17503_15_gram1652_run : box17503_15_gram1651_left.bind (run row17503Orientation.signs 62 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a164516351a251823165212130612032104296605292a14251325121303210504375a132514031502121a06598519882a561944351a25121a064a995a853a884a154a140a1a381a251a941a04121a0a210) = box17503_15_gram1652_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a164516351a251823165212130612032104296605292a14251325121303210504375a132514031502121a06598519882a561944351a25121a064a995a853a884a154a140a1a381a251a941a04121a0a210 box17503_15_gram1652_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a164516351a251823165212130612032104296605292a14251325121303210504375a132514031502121a06598519882a561944351a25121a064a995a853a884a1 box17503_15_gram1652_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a164516351a251823165212130612032104296605292a14251325121303210504375a132514031502121a06598519882a5 box17503_15_gram1652_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a164516351a251823165212130612032104296605292a142513251213032105043 box17503_15_gram1652_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a164516351a25182316521213061203210 box17503_15_gram1652_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a1 box17503_15_gram1652_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a882a5a285a37272a1a2717261725132518231a32121303210 box17503_15_gram1652_run48_eq (box17503_15_gram1652_run56_eq)))))))

def box17503_15_gram1652 : Tree 11 := .close 62 0x312032a882a5a285a37272a1a2717261725132518231a3212130321032a861a8a685a28561948673648242a164516351a251823165212130612032104296605292a14251325121303210504375a132514031502121a06598519882a561944351a25121a064a995a853a884a154a140a1a381a251a941a04121a0a210
private theorem box17503_15_gram1652_checked : box17503_15_gram1652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1651_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1652_run (by decide +kernel)

private def box17503_15_gram1653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1651_right.bind (run row17503Orientation.signs 8 0x806464826082864286a142a1a6516451a251823165212130321061a932a8429682a5619492a1a251a94121a0a21064a991a891a451a484a1a381a081a251a94121a0))).map Grid.toRows)
private def box17503_15_gram1653_run0 : Option (Grid 11) := box17503_15_gram1653_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1653_run0_eq : (box17503_15_gram1651_right.bind (run row17503Orientation.signs 8 0x806464826082864286a142a1a6516451a251823165212130321061a932a8429682a5619492a1a251a94121a0a21064a991a891a451a484a1a381a081a251a94121a0)) = box17503_15_gram1653_run0 := by decide +kernel

private def box17503_15_gram1653_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1653_run0.bind (run row17503Orientation.signs 8 0x806464826082864286a142a1a6516451a251823165212130321061a932a8429682a5619492a1a251a94121a0a21064a991a8))).map Grid.toRows)
private def box17503_15_gram1653_run8 : Option (Grid 11) := box17503_15_gram1653_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1653_run8_eq : (box17503_15_gram1653_run0.bind (run row17503Orientation.signs 8 0x806464826082864286a142a1a6516451a251823165212130321061a932a8429682a5619492a1a251a94121a0a21064a991a8)) = box17503_15_gram1653_run8 := by decide +kernel

private def box17503_15_gram1653_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1653_run8.bind (run row17503Orientation.signs 8 0x806464826082864286a142a1a6516451a251823165212130321061a932a8429682a5))).map Grid.toRows)
private def box17503_15_gram1653_run16 : Option (Grid 11) := box17503_15_gram1653_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1653_run16_eq : (box17503_15_gram1653_run8.bind (run row17503Orientation.signs 8 0x806464826082864286a142a1a6516451a251823165212130321061a932a8429682a5)) = box17503_15_gram1653_run16 := by decide +kernel

private def box17503_15_gram1653_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1653_run16.bind (run row17503Orientation.signs 8 0x806464826082864286a142a1a6516451a251))).map Grid.toRows)
private def box17503_15_gram1653_run24 : Option (Grid 11) := box17503_15_gram1653_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1653_run24_eq : (box17503_15_gram1653_run16.bind (run row17503Orientation.signs 8 0x806464826082864286a142a1a6516451a251)) = box17503_15_gram1653_run24 := by decide +kernel

private def box17503_15_gram1653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1653_run24.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_15_gram1653_run32 : Option (Grid 11) := box17503_15_gram1653_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1653_run32_eq : (box17503_15_gram1653_run24.bind (run row17503Orientation.signs 1 0x8064)) = box17503_15_gram1653_run32 := by decide +kernel

private theorem box17503_15_gram1653_run : box17503_15_gram1651_right.bind (run row17503Orientation.signs 33 0x806464826082864286a142a1a6516451a251823165212130321061a932a8429682a5619492a1a251a94121a0a21064a991a891a451a484a1a381a081a251a94121a0) = box17503_15_gram1653_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x806464826082864286a142a1a6516451a251823165212130321061a932a8429682a5619492a1a251a94121a0a21064a991a891a451a484a1a381a081a251a94121a0 box17503_15_gram1653_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x806464826082864286a142a1a6516451a251823165212130321061a932a8429682a5619492a1a251a94121a0a21064a991a8 box17503_15_gram1653_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x806464826082864286a142a1a6516451a251823165212130321061a932a8429682a5 box17503_15_gram1653_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x806464826082864286a142a1a6516451a251 box17503_15_gram1653_run24_eq (box17503_15_gram1653_run32_eq))))

def box17503_15_gram1653 : Tree 11 := .close 33 0x806464826082864286a142a1a6516451a251823165212130321061a932a8429682a5619492a1a251a94121a0a21064a991a891a451a484a1a381a081a251a94121a0
private theorem box17503_15_gram1653_checked : box17503_15_gram1653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1651_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1653_run (by decide +kernel)

def box17503_15_gram1651 : Tree 11 := .split 30 0xa251a041403121a04351a041403154a14351a2512150519854a195a85198a9415031a21053a891a8519886a7954387a1a38193814381a08184318031 1 10 (121284412105608) box17503_15_gram1652 box17503_15_gram1653
private theorem box17503_15_gram1651_checked : box17503_15_gram1651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1639_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1651_run box17503_15_gram1651_left_eq box17503_15_gram1651_right_eq box17503_15_gram1652_checked box17503_15_gram1653_checked

def box17503_15_gram1639 : Tree 11 := .split 6 0x54a153a891a851a884a1a381 1 8 (189161105121101) box17503_15_gram1640 box17503_15_gram1651
theorem box17503_15_gram1639_checked : box17503_15_gram1639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1638_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1639_run box17503_15_gram1639_left_eq box17503_15_gram1639_right_eq box17503_15_gram1640_checked box17503_15_gram1651_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
