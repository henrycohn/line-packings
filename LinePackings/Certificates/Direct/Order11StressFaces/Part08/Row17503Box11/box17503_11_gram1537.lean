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
private def box17503_11_gram1537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1525_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_11_gram1537_run0 : Option (Grid 11) := box17503_11_gram1537_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1537_run0_eq : (box17503_11_gram1525_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_11_gram1537_run0 := by decide +kernel

private theorem box17503_11_gram1537_run : box17503_11_gram1525_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_11_gram1537_run0 :=
  box17503_11_gram1537_run0_eq

private def box17503_11_gram1537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1537_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram1537_left : Option (Grid 11) := box17503_11_gram1537_leftRows.map Grid.ofRows
private theorem box17503_11_gram1537_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1537_run0 0 0 1 10 (112041907122222) false = box17503_11_gram1537_left := by decide +kernel

private def box17503_11_gram1537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1537_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram1537_right : Option (Grid 11) := box17503_11_gram1537_rightRows.map Grid.ofRows
private theorem box17503_11_gram1537_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1537_run0 0 0 1 10 (112041907122222) true = box17503_11_gram1537_right := by decide +kernel

private def box17503_11_gram1538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1537_left.bind (run row17503Orientation.signs 5 0x87a187a5918375a151a8))).map Grid.toRows)
private def box17503_11_gram1538_run0 : Option (Grid 11) := box17503_11_gram1538_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1538_run0_eq : (box17503_11_gram1537_left.bind (run row17503Orientation.signs 5 0x87a187a5918375a151a8)) = box17503_11_gram1538_run0 := by decide +kernel

private theorem box17503_11_gram1538_run : box17503_11_gram1537_left.bind (run row17503Orientation.signs 5 0x87a187a5918375a151a8) = box17503_11_gram1538_run0 :=
  box17503_11_gram1538_run0_eq

private def box17503_11_gram1538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1538_run0 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1538_left : Option (Grid 11) := box17503_11_gram1538_leftRows.map Grid.ofRows
private theorem box17503_11_gram1538_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1538_run0 0 0 8 10 (-37184014893588) false = box17503_11_gram1538_left := by decide +kernel

private def box17503_11_gram1538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1538_run0 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1538_right : Option (Grid 11) := box17503_11_gram1538_rightRows.map Grid.ofRows
private theorem box17503_11_gram1538_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1538_run0 0 0 8 10 (-37184014893588) true = box17503_11_gram1538_right := by decide +kernel

private theorem box17503_11_gram1539_run : box17503_11_gram1538_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1538_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1538_left

private def box17503_11_gram1539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1538_left 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1539_left : Option (Grid 11) := box17503_11_gram1539_leftRows.map Grid.ofRows
private theorem box17503_11_gram1539_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1538_left 0 0 1 8 (187267179800668) false = box17503_11_gram1539_left := by decide +kernel

private def box17503_11_gram1539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1538_left 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1539_right : Option (Grid 11) := box17503_11_gram1539_rightRows.map Grid.ofRows
private theorem box17503_11_gram1539_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1538_left 0 0 1 8 (187267179800668) true = box17503_11_gram1539_right := by decide +kernel

private def box17503_11_gram1540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1539_left.bind (run row17503Orientation.signs 8 0x21a77296a285728521a48294a2544293924342a1978121a0324021a993a842989276a2859285728591839543978193814251a94182a0a087918375a154a1938143814081a251215053a871a851a870a850a8a08791849183708387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1540_run0 : Option (Grid 11) := box17503_11_gram1540_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1540_run0_eq : (box17503_11_gram1539_left.bind (run row17503Orientation.signs 8 0x21a77296a285728521a48294a2544293924342a1978121a0324021a993a842989276a2859285728591839543978193814251a94182a0a087918375a154a1938143814081a251215053a871a851a870a850a8a08791849183708387a184a1a3819381a0818031)) = box17503_11_gram1540_run0 := by decide +kernel

private def box17503_11_gram1540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1540_run0.bind (run row17503Orientation.signs 8 0x21a77296a285728521a48294a2544293924342a1978121a0324021a993a842989276a2859285728591839543978193814251a94182a0a087918375a154a1938143814081a251215053a871a851a870a850a8a0879184))).map Grid.toRows)
private def box17503_11_gram1540_run8 : Option (Grid 11) := box17503_11_gram1540_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1540_run8_eq : (box17503_11_gram1540_run0.bind (run row17503Orientation.signs 8 0x21a77296a285728521a48294a2544293924342a1978121a0324021a993a842989276a2859285728591839543978193814251a94182a0a087918375a154a1938143814081a251215053a871a851a870a850a8a0879184)) = box17503_11_gram1540_run8 := by decide +kernel

private def box17503_11_gram1540_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1540_run8.bind (run row17503Orientation.signs 8 0x21a77296a285728521a48294a2544293924342a1978121a0324021a993a842989276a2859285728591839543978193814251a94182a0a087918375a154a1938143814081a251))).map Grid.toRows)
private def box17503_11_gram1540_run16 : Option (Grid 11) := box17503_11_gram1540_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1540_run16_eq : (box17503_11_gram1540_run8.bind (run row17503Orientation.signs 8 0x21a77296a285728521a48294a2544293924342a1978121a0324021a993a842989276a2859285728591839543978193814251a94182a0a087918375a154a1938143814081a251)) = box17503_11_gram1540_run16 := by decide +kernel

private def box17503_11_gram1540_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1540_run16.bind (run row17503Orientation.signs 8 0x21a77296a285728521a48294a2544293924342a1978121a0324021a993a842989276a2859285728591839543978193814251a94182a0))).map Grid.toRows)
private def box17503_11_gram1540_run24 : Option (Grid 11) := box17503_11_gram1540_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1540_run24_eq : (box17503_11_gram1540_run16.bind (run row17503Orientation.signs 8 0x21a77296a285728521a48294a2544293924342a1978121a0324021a993a842989276a2859285728591839543978193814251a94182a0)) = box17503_11_gram1540_run24 := by decide +kernel

private def box17503_11_gram1540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1540_run24.bind (run row17503Orientation.signs 8 0x21a77296a285728521a48294a2544293924342a1978121a0324021a993a842989276a2859285))).map Grid.toRows)
private def box17503_11_gram1540_run32 : Option (Grid 11) := box17503_11_gram1540_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1540_run32_eq : (box17503_11_gram1540_run24.bind (run row17503Orientation.signs 8 0x21a77296a285728521a48294a2544293924342a1978121a0324021a993a842989276a2859285)) = box17503_11_gram1540_run32 := by decide +kernel

private def box17503_11_gram1540_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1540_run32.bind (run row17503Orientation.signs 8 0x21a77296a285728521a48294a2544293924342a19781))).map Grid.toRows)
private def box17503_11_gram1540_run40 : Option (Grid 11) := box17503_11_gram1540_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1540_run40_eq : (box17503_11_gram1540_run32.bind (run row17503Orientation.signs 8 0x21a77296a285728521a48294a2544293924342a19781)) = box17503_11_gram1540_run40 := by decide +kernel

private def box17503_11_gram1540_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1540_run40.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_11_gram1540_run48 : Option (Grid 11) := box17503_11_gram1540_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1540_run48_eq : (box17503_11_gram1540_run40.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_11_gram1540_run48 := by decide +kernel

private theorem box17503_11_gram1540_run : box17503_11_gram1539_left.bind (run row17503Orientation.signs 51 0x21a77296a285728521a48294a2544293924342a1978121a0324021a993a842989276a2859285728591839543978193814251a94182a0a087918375a154a1938143814081a251215053a871a851a870a850a8a08791849183708387a184a1a3819381a0818031) = box17503_11_gram1540_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x21a77296a285728521a48294a2544293924342a1978121a0324021a993a842989276a2859285728591839543978193814251a94182a0a087918375a154a1938143814081a251215053a871a851a870a850a8a08791849183708387a184a1a3819381a0818031 box17503_11_gram1540_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x21a77296a285728521a48294a2544293924342a1978121a0324021a993a842989276a2859285728591839543978193814251a94182a0a087918375a154a1938143814081a251215053a871a851a870a850a8a0879184 box17503_11_gram1540_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x21a77296a285728521a48294a2544293924342a1978121a0324021a993a842989276a2859285728591839543978193814251a94182a0a087918375a154a1938143814081a251 box17503_11_gram1540_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x21a77296a285728521a48294a2544293924342a1978121a0324021a993a842989276a2859285728591839543978193814251a94182a0 box17503_11_gram1540_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x21a77296a285728521a48294a2544293924342a1978121a0324021a993a842989276a2859285 box17503_11_gram1540_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a285728521a48294a2544293924342a19781 box17503_11_gram1540_run40_eq (box17503_11_gram1540_run48_eq))))))

def box17503_11_gram1540 : Tree 11 := .close 51 0x21a77296a285728521a48294a2544293924342a1978121a0324021a993a842989276a2859285728591839543978193814251a94182a0a087918375a154a1938143814081a251215053a871a851a870a850a8a08791849183708387a184a1a3819381a0818031
private theorem box17503_11_gram1540_checked : box17503_11_gram1540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1539_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1540_run (by decide +kernel)

private def box17503_11_gram1541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1539_right.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a8918397a1a94193a89183a94193a891839381a941918375a19381904151a89184918384a1a3818031))).map Grid.toRows)
private def box17503_11_gram1541_run0 : Option (Grid 11) := box17503_11_gram1541_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1541_run0_eq : (box17503_11_gram1539_right.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a8918397a1a94193a89183a94193a891839381a941918375a19381904151a89184918384a1a3818031)) = box17503_11_gram1541_run0 := by decide +kernel

private def box17503_11_gram1541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1541_run0.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a8918397a1a94193a89183a94193a891839381a941918375a1))).map Grid.toRows)
private def box17503_11_gram1541_run8 : Option (Grid 11) := box17503_11_gram1541_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1541_run8_eq : (box17503_11_gram1541_run0.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a8918397a1a94193a89183a94193a891839381a941918375a1)) = box17503_11_gram1541_run8 := by decide +kernel

private def box17503_11_gram1541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1541_run8.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a8918397a1a94193a8))).map Grid.toRows)
private def box17503_11_gram1541_run16 : Option (Grid 11) := box17503_11_gram1541_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1541_run16_eq : (box17503_11_gram1541_run8.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a8918397a1a94193a8)) = box17503_11_gram1541_run16 := by decide +kernel

private def box17503_11_gram1541_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1541_run16.bind (run row17503Orientation.signs 3 0x93a89183a941))).map Grid.toRows)
private def box17503_11_gram1541_run24 : Option (Grid 11) := box17503_11_gram1541_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1541_run24_eq : (box17503_11_gram1541_run16.bind (run row17503Orientation.signs 3 0x93a89183a941)) = box17503_11_gram1541_run24 := by decide +kernel

private theorem box17503_11_gram1541_run : box17503_11_gram1539_right.bind (run row17503Orientation.signs 27 0x93a89183a94193a89183a94193a8918397a1a94193a89183a94193a891839381a941918375a19381904151a89184918384a1a3818031) = box17503_11_gram1541_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x93a89183a94193a89183a94193a8918397a1a94193a89183a94193a891839381a941918375a19381904151a89184918384a1a3818031 box17503_11_gram1541_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x93a89183a94193a89183a94193a8918397a1a94193a89183a94193a891839381a941918375a1 box17503_11_gram1541_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x93a89183a94193a89183a94193a8918397a1a94193a8 box17503_11_gram1541_run16_eq (box17503_11_gram1541_run24_eq)))

private def box17503_11_gram1541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1541_run24 0 0 1 10 (105803749436502) false).map Grid.toRows)
private def box17503_11_gram1541_left : Option (Grid 11) := box17503_11_gram1541_leftRows.map Grid.ofRows
private theorem box17503_11_gram1541_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1541_run24 0 0 1 10 (105803749436502) false = box17503_11_gram1541_left := by decide +kernel

private def box17503_11_gram1541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1541_run24 0 0 1 10 (105803749436502) true).map Grid.toRows)
private def box17503_11_gram1541_right : Option (Grid 11) := box17503_11_gram1541_rightRows.map Grid.ofRows
private theorem box17503_11_gram1541_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1541_run24 0 0 1 10 (105803749436502) true = box17503_11_gram1541_right := by decide +kernel

private def box17503_11_gram1542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1541_left.bind (run row17503Orientation.signs 8 0x8051502121305120321021a9a2877296927692a1a2517251a941215097a851a850a89184918387a175a184a1a081a941))).map Grid.toRows)
private def box17503_11_gram1542_run0 : Option (Grid 11) := box17503_11_gram1542_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1542_run0_eq : (box17503_11_gram1541_left.bind (run row17503Orientation.signs 8 0x8051502121305120321021a9a2877296927692a1a2517251a941215097a851a850a89184918387a175a184a1a081a941)) = box17503_11_gram1542_run0 := by decide +kernel

private def box17503_11_gram1542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1542_run0.bind (run row17503Orientation.signs 8 0x8051502121305120321021a9a2877296927692a1a2517251a941215097a851a8))).map Grid.toRows)
private def box17503_11_gram1542_run8 : Option (Grid 11) := box17503_11_gram1542_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1542_run8_eq : (box17503_11_gram1542_run0.bind (run row17503Orientation.signs 8 0x8051502121305120321021a9a2877296927692a1a2517251a941215097a851a8)) = box17503_11_gram1542_run8 := by decide +kernel

private def box17503_11_gram1542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1542_run8.bind (run row17503Orientation.signs 8 0x8051502121305120321021a9a2877296))).map Grid.toRows)
private def box17503_11_gram1542_run16 : Option (Grid 11) := box17503_11_gram1542_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1542_run16_eq : (box17503_11_gram1542_run8.bind (run row17503Orientation.signs 8 0x8051502121305120321021a9a2877296)) = box17503_11_gram1542_run16 := by decide +kernel

private theorem box17503_11_gram1542_run : box17503_11_gram1541_left.bind (run row17503Orientation.signs 24 0x8051502121305120321021a9a2877296927692a1a2517251a941215097a851a850a89184918387a175a184a1a081a941) = box17503_11_gram1542_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8051502121305120321021a9a2877296927692a1a2517251a941215097a851a850a89184918387a175a184a1a081a941 box17503_11_gram1542_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8051502121305120321021a9a2877296927692a1a2517251a941215097a851a8 box17503_11_gram1542_run8_eq (box17503_11_gram1542_run16_eq))

def box17503_11_gram1542 : Tree 11 := .close 24 0x8051502121305120321021a9a2877296927692a1a2517251a941215097a851a850a89184918387a175a184a1a081a941
private theorem box17503_11_gram1542_checked : box17503_11_gram1542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1541_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1542_run (by decide +kernel)

private def box17503_11_gram1543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1541_right.bind (run row17503Orientation.signs 8 0x905290a89276954354a192a14381a2517251a941215097a893a853a851a850a8918484a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1543_run0 : Option (Grid 11) := box17503_11_gram1543_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1543_run0_eq : (box17503_11_gram1541_right.bind (run row17503Orientation.signs 8 0x905290a89276954354a192a14381a2517251a941215097a893a853a851a850a8918484a1a381a081a941)) = box17503_11_gram1543_run0 := by decide +kernel

private def box17503_11_gram1543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1543_run0.bind (run row17503Orientation.signs 8 0x905290a89276954354a192a14381a2517251a941215097a893a8))).map Grid.toRows)
private def box17503_11_gram1543_run8 : Option (Grid 11) := box17503_11_gram1543_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1543_run8_eq : (box17503_11_gram1543_run0.bind (run row17503Orientation.signs 8 0x905290a89276954354a192a14381a2517251a941215097a893a8)) = box17503_11_gram1543_run8 := by decide +kernel

private def box17503_11_gram1543_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1543_run8.bind (run row17503Orientation.signs 5 0x905290a89276954354a1))).map Grid.toRows)
private def box17503_11_gram1543_run16 : Option (Grid 11) := box17503_11_gram1543_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1543_run16_eq : (box17503_11_gram1543_run8.bind (run row17503Orientation.signs 5 0x905290a89276954354a1)) = box17503_11_gram1543_run16 := by decide +kernel

private theorem box17503_11_gram1543_run : box17503_11_gram1541_right.bind (run row17503Orientation.signs 21 0x905290a89276954354a192a14381a2517251a941215097a893a853a851a850a8918484a1a381a081a941) = box17503_11_gram1543_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x905290a89276954354a192a14381a2517251a941215097a893a853a851a850a8918484a1a381a081a941 box17503_11_gram1543_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x905290a89276954354a192a14381a2517251a941215097a893a8 box17503_11_gram1543_run8_eq (box17503_11_gram1543_run16_eq))

def box17503_11_gram1543 : Tree 11 := .close 21 0x905290a89276954354a192a14381a2517251a941215097a893a853a851a850a8918484a1a381a081a941
private theorem box17503_11_gram1543_checked : box17503_11_gram1543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1541_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1543_run (by decide +kernel)

def box17503_11_gram1541 : Tree 11 := .split 27 0x93a89183a94193a89183a94193a8918397a1a94193a89183a94193a891839381a941918375a19381904151a89184918384a1a3818031 1 10 (105803749436502) box17503_11_gram1542 box17503_11_gram1543
private theorem box17503_11_gram1541_checked : box17503_11_gram1541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1539_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1541_run box17503_11_gram1541_left_eq box17503_11_gram1541_right_eq box17503_11_gram1542_checked box17503_11_gram1543_checked

def box17503_11_gram1539 : Tree 11 := .split 0 0x0 1 8 (187267179800668) box17503_11_gram1540 box17503_11_gram1541
private theorem box17503_11_gram1539_checked : box17503_11_gram1539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1538_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1539_run box17503_11_gram1539_left_eq box17503_11_gram1539_right_eq box17503_11_gram1540_checked box17503_11_gram1541_checked

private def box17503_11_gram1544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1538_right.bind (run row17503Orientation.signs 6 0x918393819041918487a184a1))).map Grid.toRows)
private def box17503_11_gram1544_run0 : Option (Grid 11) := box17503_11_gram1544_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1544_run0_eq : (box17503_11_gram1538_right.bind (run row17503Orientation.signs 6 0x918393819041918487a184a1)) = box17503_11_gram1544_run0 := by decide +kernel

private theorem box17503_11_gram1544_run : box17503_11_gram1538_right.bind (run row17503Orientation.signs 6 0x918393819041918487a184a1) = box17503_11_gram1544_run0 :=
  box17503_11_gram1544_run0_eq

private def box17503_11_gram1544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1544_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1544_left : Option (Grid 11) := box17503_11_gram1544_leftRows.map Grid.ofRows
private theorem box17503_11_gram1544_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1544_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1544_left := by decide +kernel

private def box17503_11_gram1544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1544_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1544_right : Option (Grid 11) := box17503_11_gram1544_rightRows.map Grid.ofRows
private theorem box17503_11_gram1544_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1544_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1544_right := by decide +kernel

private def box17503_11_gram1545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1544_left.bind (run row17503Orientation.signs 8 0x409890529276954354a192a140a197819381a2517251a941215075a853a871a851a850a8a08791849183708387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1545_run0 : Option (Grid 11) := box17503_11_gram1545_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1545_run0_eq : (box17503_11_gram1544_left.bind (run row17503Orientation.signs 8 0x409890529276954354a192a140a197819381a2517251a941215075a853a871a851a850a8a08791849183708387a184a1a38193814381a0818031)) = box17503_11_gram1545_run0 := by decide +kernel

private def box17503_11_gram1545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1545_run0.bind (run row17503Orientation.signs 8 0x409890529276954354a192a140a197819381a2517251a941215075a853a871a851a850a8a08791849183))).map Grid.toRows)
private def box17503_11_gram1545_run8 : Option (Grid 11) := box17503_11_gram1545_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1545_run8_eq : (box17503_11_gram1545_run0.bind (run row17503Orientation.signs 8 0x409890529276954354a192a140a197819381a2517251a941215075a853a871a851a850a8a08791849183)) = box17503_11_gram1545_run8 := by decide +kernel

private def box17503_11_gram1545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1545_run8.bind (run row17503Orientation.signs 8 0x409890529276954354a192a140a197819381a2517251a9412150))).map Grid.toRows)
private def box17503_11_gram1545_run16 : Option (Grid 11) := box17503_11_gram1545_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1545_run16_eq : (box17503_11_gram1545_run8.bind (run row17503Orientation.signs 8 0x409890529276954354a192a140a197819381a2517251a9412150)) = box17503_11_gram1545_run16 := by decide +kernel

private def box17503_11_gram1545_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1545_run16.bind (run row17503Orientation.signs 5 0x409890529276954354a1))).map Grid.toRows)
private def box17503_11_gram1545_run24 : Option (Grid 11) := box17503_11_gram1545_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1545_run24_eq : (box17503_11_gram1545_run16.bind (run row17503Orientation.signs 5 0x409890529276954354a1)) = box17503_11_gram1545_run24 := by decide +kernel

private theorem box17503_11_gram1545_run : box17503_11_gram1544_left.bind (run row17503Orientation.signs 29 0x409890529276954354a192a140a197819381a2517251a941215075a853a871a851a850a8a08791849183708387a184a1a38193814381a0818031) = box17503_11_gram1545_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x409890529276954354a192a140a197819381a2517251a941215075a853a871a851a850a8a08791849183708387a184a1a38193814381a0818031 box17503_11_gram1545_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x409890529276954354a192a140a197819381a2517251a941215075a853a871a851a850a8a08791849183 box17503_11_gram1545_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x409890529276954354a192a140a197819381a2517251a9412150 box17503_11_gram1545_run16_eq (box17503_11_gram1545_run24_eq)))

def box17503_11_gram1545 : Tree 11 := .close 29 0x409890529276954354a192a140a197819381a2517251a941215075a853a871a851a850a8a08791849183708387a184a1a38193814381a0818031
private theorem box17503_11_gram1545_checked : box17503_11_gram1545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1544_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1545_run (by decide +kernel)

private def box17503_11_gram1546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1544_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a89183a94193a89183a941938171a851a870a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1546_run0 : Option (Grid 11) := box17503_11_gram1546_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1546_run0_eq : (box17503_11_gram1544_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a89183a94193a89183a941938171a851a870a89184918384a1a3819381a0818031)) = box17503_11_gram1546_run0 := by decide +kernel

private def box17503_11_gram1546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1546_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a89183a94193a89183a941938171a851a8))).map Grid.toRows)
private def box17503_11_gram1546_run8 : Option (Grid 11) := box17503_11_gram1546_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1546_run8_eq : (box17503_11_gram1546_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a89183a94193a89183a941938171a851a8)) = box17503_11_gram1546_run8 := by decide +kernel

private def box17503_11_gram1546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1546_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_11_gram1546_run16 : Option (Grid 11) := box17503_11_gram1546_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1546_run16_eq : (box17503_11_gram1546_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a8)) = box17503_11_gram1546_run16 := by decide +kernel

private def box17503_11_gram1546_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1546_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941))).map Grid.toRows)
private def box17503_11_gram1546_run24 : Option (Grid 11) := box17503_11_gram1546_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1546_run24_eq : (box17503_11_gram1546_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941)) = box17503_11_gram1546_run24 := by decide +kernel

private def box17503_11_gram1546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1546_run24.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183))).map Grid.toRows)
private def box17503_11_gram1546_run32 : Option (Grid 11) := box17503_11_gram1546_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1546_run32_eq : (box17503_11_gram1546_run24.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183)) = box17503_11_gram1546_run32 := by decide +kernel

private def box17503_11_gram1546_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1546_run32.bind (run row17503Orientation.signs 3 0x93a891a89183))).map Grid.toRows)
private def box17503_11_gram1546_run40 : Option (Grid 11) := box17503_11_gram1546_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1546_run40_eq : (box17503_11_gram1546_run32.bind (run row17503Orientation.signs 3 0x93a891a89183)) = box17503_11_gram1546_run40 := by decide +kernel

private theorem box17503_11_gram1546_run : box17503_11_gram1544_right.bind (run row17503Orientation.signs 43 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a89183a94193a89183a941938171a851a870a89184918384a1a3819381a0818031) = box17503_11_gram1546_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a89183a94193a89183a941938171a851a870a89184918384a1a3819381a0818031 box17503_11_gram1546_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a89183a94193a89183a941938171a851a8 box17503_11_gram1546_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a8 box17503_11_gram1546_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941 box17503_11_gram1546_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x93a891a89183a94193a891a89183a94193a891a89183 box17503_11_gram1546_run32_eq (box17503_11_gram1546_run40_eq)))))

private def box17503_11_gram1546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1546_run40 0 0 1 10 (105803749436502) false).map Grid.toRows)
private def box17503_11_gram1546_left : Option (Grid 11) := box17503_11_gram1546_leftRows.map Grid.ofRows
private theorem box17503_11_gram1546_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1546_run40 0 0 1 10 (105803749436502) false = box17503_11_gram1546_left := by decide +kernel

private def box17503_11_gram1546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1546_run40 0 0 1 10 (105803749436502) true).map Grid.toRows)
private def box17503_11_gram1546_right : Option (Grid 11) := box17503_11_gram1546_rightRows.map Grid.ofRows
private theorem box17503_11_gram1546_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1546_run40 0 0 1 10 (105803749436502) true = box17503_11_gram1546_right := by decide +kernel

private def box17503_11_gram1547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1546_left.bind (run row17503Orientation.signs 8 0x934242a1a2913291a2512130321021a993a891a892764381a25172514251a941215097a891a851a850a84398a08787a175a184a154a1a081a941))).map Grid.toRows)
private def box17503_11_gram1547_run0 : Option (Grid 11) := box17503_11_gram1547_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1547_run0_eq : (box17503_11_gram1546_left.bind (run row17503Orientation.signs 8 0x934242a1a2913291a2512130321021a993a891a892764381a25172514251a941215097a891a851a850a84398a08787a175a184a154a1a081a941)) = box17503_11_gram1547_run0 := by decide +kernel

private def box17503_11_gram1547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1547_run0.bind (run row17503Orientation.signs 8 0x934242a1a2913291a2512130321021a993a891a892764381a25172514251a941215097a891a851a850a8))).map Grid.toRows)
private def box17503_11_gram1547_run8 : Option (Grid 11) := box17503_11_gram1547_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1547_run8_eq : (box17503_11_gram1547_run0.bind (run row17503Orientation.signs 8 0x934242a1a2913291a2512130321021a993a891a892764381a25172514251a941215097a891a851a850a8)) = box17503_11_gram1547_run8 := by decide +kernel

private def box17503_11_gram1547_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1547_run8.bind (run row17503Orientation.signs 8 0x934242a1a2913291a2512130321021a993a891a892764381a251))).map Grid.toRows)
private def box17503_11_gram1547_run16 : Option (Grid 11) := box17503_11_gram1547_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1547_run16_eq : (box17503_11_gram1547_run8.bind (run row17503Orientation.signs 8 0x934242a1a2913291a2512130321021a993a891a892764381a251)) = box17503_11_gram1547_run16 := by decide +kernel

private def box17503_11_gram1547_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1547_run16.bind (run row17503Orientation.signs 5 0x934242a1a2913291a251))).map Grid.toRows)
private def box17503_11_gram1547_run24 : Option (Grid 11) := box17503_11_gram1547_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1547_run24_eq : (box17503_11_gram1547_run16.bind (run row17503Orientation.signs 5 0x934242a1a2913291a251)) = box17503_11_gram1547_run24 := by decide +kernel

private theorem box17503_11_gram1547_run : box17503_11_gram1546_left.bind (run row17503Orientation.signs 29 0x934242a1a2913291a2512130321021a993a891a892764381a25172514251a941215097a891a851a850a84398a08787a175a184a154a1a081a941) = box17503_11_gram1547_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x934242a1a2913291a2512130321021a993a891a892764381a25172514251a941215097a891a851a850a84398a08787a175a184a154a1a081a941 box17503_11_gram1547_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x934242a1a2913291a2512130321021a993a891a892764381a25172514251a941215097a891a851a850a8 box17503_11_gram1547_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x934242a1a2913291a2512130321021a993a891a892764381a251 box17503_11_gram1547_run16_eq (box17503_11_gram1547_run24_eq)))

def box17503_11_gram1547 : Tree 11 := .close 29 0x934242a1a2913291a2512130321021a993a891a892764381a25172514251a941215097a891a851a850a84398a08787a175a184a154a1a081a941
private theorem box17503_11_gram1547_checked : box17503_11_gram1547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1546_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1547_run (by decide +kernel)

private def box17503_11_gram1548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1546_right.bind (run row17503Orientation.signs 8 0x843043104098906292a1a941a29091a890a892769076918360727251a94197a893a891a87296918375a192a1a251a941215097a893a891a851a850a8918384a140a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1548_run0 : Option (Grid 11) := box17503_11_gram1548_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1548_run0_eq : (box17503_11_gram1546_right.bind (run row17503Orientation.signs 8 0x843043104098906292a1a941a29091a890a892769076918360727251a94197a893a891a87296918375a192a1a251a941215097a893a891a851a850a8918384a140a1a381a081a941)) = box17503_11_gram1548_run0 := by decide +kernel

private def box17503_11_gram1548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1548_run0.bind (run row17503Orientation.signs 8 0x843043104098906292a1a941a29091a890a892769076918360727251a94197a893a891a87296918375a192a1a251a941215097a893a891a8))).map Grid.toRows)
private def box17503_11_gram1548_run8 : Option (Grid 11) := box17503_11_gram1548_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1548_run8_eq : (box17503_11_gram1548_run0.bind (run row17503Orientation.signs 8 0x843043104098906292a1a941a29091a890a892769076918360727251a94197a893a891a87296918375a192a1a251a941215097a893a891a8)) = box17503_11_gram1548_run8 := by decide +kernel

private def box17503_11_gram1548_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1548_run8.bind (run row17503Orientation.signs 8 0x843043104098906292a1a941a29091a890a892769076918360727251a94197a893a891a872969183))).map Grid.toRows)
private def box17503_11_gram1548_run16 : Option (Grid 11) := box17503_11_gram1548_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1548_run16_eq : (box17503_11_gram1548_run8.bind (run row17503Orientation.signs 8 0x843043104098906292a1a941a29091a890a892769076918360727251a94197a893a891a872969183)) = box17503_11_gram1548_run16 := by decide +kernel

private def box17503_11_gram1548_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1548_run16.bind (run row17503Orientation.signs 8 0x843043104098906292a1a941a29091a890a8927690769183))).map Grid.toRows)
private def box17503_11_gram1548_run24 : Option (Grid 11) := box17503_11_gram1548_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1548_run24_eq : (box17503_11_gram1548_run16.bind (run row17503Orientation.signs 8 0x843043104098906292a1a941a29091a890a8927690769183)) = box17503_11_gram1548_run24 := by decide +kernel

private def box17503_11_gram1548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1548_run24.bind (run row17503Orientation.signs 4 0x8430431040989062))).map Grid.toRows)
private def box17503_11_gram1548_run32 : Option (Grid 11) := box17503_11_gram1548_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1548_run32_eq : (box17503_11_gram1548_run24.bind (run row17503Orientation.signs 4 0x8430431040989062)) = box17503_11_gram1548_run32 := by decide +kernel

private theorem box17503_11_gram1548_run : box17503_11_gram1546_right.bind (run row17503Orientation.signs 36 0x843043104098906292a1a941a29091a890a892769076918360727251a94197a893a891a87296918375a192a1a251a941215097a893a891a851a850a8918384a140a1a381a081a941) = box17503_11_gram1548_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x843043104098906292a1a941a29091a890a892769076918360727251a94197a893a891a87296918375a192a1a251a941215097a893a891a851a850a8918384a140a1a381a081a941 box17503_11_gram1548_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x843043104098906292a1a941a29091a890a892769076918360727251a94197a893a891a87296918375a192a1a251a941215097a893a891a8 box17503_11_gram1548_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x843043104098906292a1a941a29091a890a892769076918360727251a94197a893a891a872969183 box17503_11_gram1548_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x843043104098906292a1a941a29091a890a8927690769183 box17503_11_gram1548_run24_eq (box17503_11_gram1548_run32_eq))))

def box17503_11_gram1548 : Tree 11 := .close 36 0x843043104098906292a1a941a29091a890a892769076918360727251a94197a893a891a87296918375a192a1a251a941215097a893a891a851a850a8918384a140a1a381a081a941
private theorem box17503_11_gram1548_checked : box17503_11_gram1548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1546_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1548_run (by decide +kernel)

def box17503_11_gram1546 : Tree 11 := .split 43 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a89183a94193a89183a941938171a851a870a89184918384a1a3819381a0818031 1 10 (105803749436502) box17503_11_gram1547 box17503_11_gram1548
private theorem box17503_11_gram1546_checked : box17503_11_gram1546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1544_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1546_run box17503_11_gram1546_left_eq box17503_11_gram1546_right_eq box17503_11_gram1547_checked box17503_11_gram1548_checked

def box17503_11_gram1544 : Tree 11 := .split 6 0x918393819041918487a184a1 1 8 (187267179800668) box17503_11_gram1545 box17503_11_gram1546
private theorem box17503_11_gram1544_checked : box17503_11_gram1544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1538_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1544_run box17503_11_gram1544_left_eq box17503_11_gram1544_right_eq box17503_11_gram1545_checked box17503_11_gram1546_checked

def box17503_11_gram1538 : Tree 11 := .split 5 0x87a187a5918375a151a8 8 10 (-37184014893588) box17503_11_gram1539 box17503_11_gram1544
private theorem box17503_11_gram1538_checked : box17503_11_gram1538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1537_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1538_run box17503_11_gram1538_left_eq box17503_11_gram1538_right_eq box17503_11_gram1539_checked box17503_11_gram1544_checked

private def box17503_11_gram1549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1537_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_11_gram1549_run0 : Option (Grid 11) := box17503_11_gram1549_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1549_run0_eq : (box17503_11_gram1537_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_11_gram1549_run0 := by decide +kernel

private theorem box17503_11_gram1549_run : box17503_11_gram1537_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_11_gram1549_run0 :=
  box17503_11_gram1549_run0_eq

private def box17503_11_gram1549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1549_run0 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1549_left : Option (Grid 11) := box17503_11_gram1549_leftRows.map Grid.ofRows
private theorem box17503_11_gram1549_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1549_run0 0 0 8 10 (-37184014893588) false = box17503_11_gram1549_left := by decide +kernel

private def box17503_11_gram1549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1549_run0 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1549_right : Option (Grid 11) := box17503_11_gram1549_rightRows.map Grid.ofRows
private theorem box17503_11_gram1549_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1549_run0 0 0 8 10 (-37184014893588) true = box17503_11_gram1549_right := by decide +kernel

private def box17503_11_gram1550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1549_left.bind (run row17503Orientation.signs 3 0x87a575a151a8))).map Grid.toRows)
private def box17503_11_gram1550_run0 : Option (Grid 11) := box17503_11_gram1550_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1550_run0_eq : (box17503_11_gram1549_left.bind (run row17503Orientation.signs 3 0x87a575a151a8)) = box17503_11_gram1550_run0 := by decide +kernel

private theorem box17503_11_gram1550_run : box17503_11_gram1549_left.bind (run row17503Orientation.signs 3 0x87a575a151a8) = box17503_11_gram1550_run0 :=
  box17503_11_gram1550_run0_eq

private def box17503_11_gram1550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1550_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1550_left : Option (Grid 11) := box17503_11_gram1550_leftRows.map Grid.ofRows
private theorem box17503_11_gram1550_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1550_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1550_left := by decide +kernel

private def box17503_11_gram1550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1550_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1550_right : Option (Grid 11) := box17503_11_gram1550_rightRows.map Grid.ofRows
private theorem box17503_11_gram1550_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1550_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1550_right := by decide +kernel

private def box17503_11_gram1551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1550_left.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a285918382a093814381a25175a853a851a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1551_run0 : Option (Grid 11) := box17503_11_gram1551_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1551_run0_eq : (box17503_11_gram1550_left.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a285918382a093814381a25175a853a851a89184918387a184a1a3819381a0818031)) = box17503_11_gram1551_run0 := by decide +kernel

private def box17503_11_gram1551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1551_run0.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a285918382a093814381a25175a853a851a8))).map Grid.toRows)
private def box17503_11_gram1551_run8 : Option (Grid 11) := box17503_11_gram1551_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1551_run8_eq : (box17503_11_gram1551_run0.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a285918382a093814381a25175a853a851a8)) = box17503_11_gram1551_run8 := by decide +kernel

private def box17503_11_gram1551_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1551_run8.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a285))).map Grid.toRows)
private def box17503_11_gram1551_run16 : Option (Grid 11) := box17503_11_gram1551_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1551_run16_eq : (box17503_11_gram1551_run8.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a285)) = box17503_11_gram1551_run16 := by decide +kernel

private def box17503_11_gram1551_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1551_run16.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1551_run24 : Option (Grid 11) := box17503_11_gram1551_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1551_run24_eq : (box17503_11_gram1551_run16.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0)) = box17503_11_gram1551_run24 := by decide +kernel

private def box17503_11_gram1551_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1551_run24.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285))).map Grid.toRows)
private def box17503_11_gram1551_run32 : Option (Grid 11) := box17503_11_gram1551_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1551_run32_eq : (box17503_11_gram1551_run24.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285)) = box17503_11_gram1551_run32 := by decide +kernel

private def box17503_11_gram1551_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1551_run32.bind (run row17503Orientation.signs 7 0xa285918382a093a8a285a94182a0))).map Grid.toRows)
private def box17503_11_gram1551_run40 : Option (Grid 11) := box17503_11_gram1551_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1551_run40_eq : (box17503_11_gram1551_run32.bind (run row17503Orientation.signs 7 0xa285918382a093a8a285a94182a0)) = box17503_11_gram1551_run40 := by decide +kernel

private theorem box17503_11_gram1551_run : box17503_11_gram1550_left.bind (run row17503Orientation.signs 47 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a285918382a093814381a25175a853a851a89184918387a184a1a3819381a0818031) = box17503_11_gram1551_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a285918382a093814381a25175a853a851a89184918387a184a1a3819381a0818031 box17503_11_gram1551_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a285918382a093814381a25175a853a851a8 box17503_11_gram1551_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a285 box17503_11_gram1551_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0 box17503_11_gram1551_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285 box17503_11_gram1551_run32_eq (box17503_11_gram1551_run40_eq)))))

private def box17503_11_gram1551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1551_run40 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram1551_left : Option (Grid 11) := box17503_11_gram1551_leftRows.map Grid.ofRows
private theorem box17503_11_gram1551_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1551_run40 0 0 1 10 (118280064807941) false = box17503_11_gram1551_left := by decide +kernel

private def box17503_11_gram1551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1551_run40 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram1551_right : Option (Grid 11) := box17503_11_gram1551_rightRows.map Grid.ofRows
private theorem box17503_11_gram1551_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1551_run40 0 0 1 10 (118280064807941) true = box17503_11_gram1551_right := by decide +kernel

private def box17503_11_gram1552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1551_left.bind (run row17503Orientation.signs 8 0x7291975172519521752121a992a851a8a29882a721a772969276a285928572859184954397a187a175a184a154a1a94182a021a0))).map Grid.toRows)
private def box17503_11_gram1552_run0 : Option (Grid 11) := box17503_11_gram1552_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1552_run0_eq : (box17503_11_gram1551_left.bind (run row17503Orientation.signs 8 0x7291975172519521752121a992a851a8a29882a721a772969276a285928572859184954397a187a175a184a154a1a94182a021a0)) = box17503_11_gram1552_run0 := by decide +kernel

private def box17503_11_gram1552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1552_run0.bind (run row17503Orientation.signs 8 0x7291975172519521752121a992a851a8a29882a721a772969276a2859285728591849543))).map Grid.toRows)
private def box17503_11_gram1552_run8 : Option (Grid 11) := box17503_11_gram1552_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1552_run8_eq : (box17503_11_gram1552_run0.bind (run row17503Orientation.signs 8 0x7291975172519521752121a992a851a8a29882a721a772969276a2859285728591849543)) = box17503_11_gram1552_run8 := by decide +kernel

private def box17503_11_gram1552_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1552_run8.bind (run row17503Orientation.signs 8 0x7291975172519521752121a992a851a8a29882a7))).map Grid.toRows)
private def box17503_11_gram1552_run16 : Option (Grid 11) := box17503_11_gram1552_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1552_run16_eq : (box17503_11_gram1552_run8.bind (run row17503Orientation.signs 8 0x7291975172519521752121a992a851a8a29882a7)) = box17503_11_gram1552_run16 := by decide +kernel

private def box17503_11_gram1552_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1552_run16.bind (run row17503Orientation.signs 2 0x72919751))).map Grid.toRows)
private def box17503_11_gram1552_run24 : Option (Grid 11) := box17503_11_gram1552_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1552_run24_eq : (box17503_11_gram1552_run16.bind (run row17503Orientation.signs 2 0x72919751)) = box17503_11_gram1552_run24 := by decide +kernel

private theorem box17503_11_gram1552_run : box17503_11_gram1551_left.bind (run row17503Orientation.signs 26 0x7291975172519521752121a992a851a8a29882a721a772969276a285928572859184954397a187a175a184a154a1a94182a021a0) = box17503_11_gram1552_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x7291975172519521752121a992a851a8a29882a721a772969276a285928572859184954397a187a175a184a154a1a94182a021a0 box17503_11_gram1552_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x7291975172519521752121a992a851a8a29882a721a772969276a2859285728591849543 box17503_11_gram1552_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x7291975172519521752121a992a851a8a29882a7 box17503_11_gram1552_run16_eq (box17503_11_gram1552_run24_eq)))

def box17503_11_gram1552 : Tree 11 := .close 26 0x7291975172519521752121a992a851a8a29882a721a772969276a285928572859184954397a187a175a184a154a1a94182a021a0
private theorem box17503_11_gram1552_checked : box17503_11_gram1552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1551_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1552_run (by decide +kernel)

private def box17503_11_gram1553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1551_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381725182a021a053a851a8729692859184954397a184a154a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1553_run0 : Option (Grid 11) := box17503_11_gram1553_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1553_run0_eq : (box17503_11_gram1551_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381725182a021a053a851a8729692859184954397a184a154a1a381a081a941)) = box17503_11_gram1553_run0 := by decide +kernel

private def box17503_11_gram1553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1553_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381725182a021a053a851a872969285))).map Grid.toRows)
private def box17503_11_gram1553_run8 : Option (Grid 11) := box17503_11_gram1553_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1553_run8_eq : (box17503_11_gram1553_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381725182a021a053a851a872969285)) = box17503_11_gram1553_run8 := by decide +kernel

private def box17503_11_gram1553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1553_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a1))).map Grid.toRows)
private def box17503_11_gram1553_run16 : Option (Grid 11) := box17503_11_gram1553_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1553_run16_eq : (box17503_11_gram1553_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a1)) = box17503_11_gram1553_run16 := by decide +kernel

private def box17503_11_gram1553_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1553_run16.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_11_gram1553_run24 : Option (Grid 11) := box17503_11_gram1553_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1553_run24_eq : (box17503_11_gram1553_run16.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_11_gram1553_run24 := by decide +kernel

private theorem box17503_11_gram1553_run : box17503_11_gram1551_right.bind (run row17503Orientation.signs 27 0x21a7219772969276a28592859543976297a154a192a14381725182a021a053a851a8729692859184954397a184a154a1a381a081a941) = box17503_11_gram1553_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276a28592859543976297a154a192a14381725182a021a053a851a8729692859184954397a184a154a1a381a081a941 box17503_11_gram1553_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a28592859543976297a154a192a14381725182a021a053a851a872969285 box17503_11_gram1553_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a28592859543976297a154a192a1 box17503_11_gram1553_run16_eq (box17503_11_gram1553_run24_eq)))

def box17503_11_gram1553 : Tree 11 := .close 27 0x21a7219772969276a28592859543976297a154a192a14381725182a021a053a851a8729692859184954397a184a154a1a381a081a941
private theorem box17503_11_gram1553_checked : box17503_11_gram1553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1551_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1553_run (by decide +kernel)

def box17503_11_gram1551 : Tree 11 := .split 47 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a285918382a093814381a25175a853a851a89184918387a184a1a3819381a0818031 1 10 (118280064807941) box17503_11_gram1552 box17503_11_gram1553
private theorem box17503_11_gram1551_checked : box17503_11_gram1551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1550_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1551_run box17503_11_gram1551_left_eq box17503_11_gram1551_right_eq box17503_11_gram1552_checked box17503_11_gram1553_checked

private def box17503_11_gram1554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1550_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a94191839381a251215091a851a850a890a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1554_run0 : Option (Grid 11) := box17503_11_gram1554_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1554_run0_eq : (box17503_11_gram1550_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a94191839381a251215091a851a850a890a4918484a140a1a381a0818031)) = box17503_11_gram1554_run0 := by decide +kernel

private def box17503_11_gram1554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1554_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a94191839381a251215091a851a8))).map Grid.toRows)
private def box17503_11_gram1554_run8 : Option (Grid 11) := box17503_11_gram1554_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1554_run8_eq : (box17503_11_gram1554_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a94191839381a251215091a851a8)) = box17503_11_gram1554_run8 := by decide +kernel

private def box17503_11_gram1554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1554_run8.bind (run row17503Orientation.signs 6 0x93a8a941918393a8a9419183))).map Grid.toRows)
private def box17503_11_gram1554_run16 : Option (Grid 11) := box17503_11_gram1554_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1554_run16_eq : (box17503_11_gram1554_run8.bind (run row17503Orientation.signs 6 0x93a8a941918393a8a9419183)) = box17503_11_gram1554_run16 := by decide +kernel

private theorem box17503_11_gram1554_run : box17503_11_gram1550_right.bind (run row17503Orientation.signs 22 0x93a8a941918393a8a941918393a8a94191839381a251215091a851a850a890a4918484a140a1a381a0818031) = box17503_11_gram1554_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x93a8a941918393a8a941918393a8a94191839381a251215091a851a850a890a4918484a140a1a381a0818031 box17503_11_gram1554_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x93a8a941918393a8a941918393a8a94191839381a251215091a851a8 box17503_11_gram1554_run8_eq (box17503_11_gram1554_run16_eq))

private def box17503_11_gram1554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1554_run16 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram1554_left : Option (Grid 11) := box17503_11_gram1554_leftRows.map Grid.ofRows
private theorem box17503_11_gram1554_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1554_run16 0 0 1 10 (118280064807941) false = box17503_11_gram1554_left := by decide +kernel

private def box17503_11_gram1554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1554_run16 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram1554_right : Option (Grid 11) := box17503_11_gram1554_rightRows.map Grid.ofRows
private theorem box17503_11_gram1554_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1554_run16 0 0 1 10 (118280064807941) true = box17503_11_gram1554_right := by decide +kernel

private def box17503_11_gram1555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1554_left.bind (run row17503Orientation.signs 8 0x4098905292a195a892769183954343817251a941215097a853a851a850a8918497a187a175a184a154a140a1a081a941))).map Grid.toRows)
private def box17503_11_gram1555_run0 : Option (Grid 11) := box17503_11_gram1555_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1555_run0_eq : (box17503_11_gram1554_left.bind (run row17503Orientation.signs 8 0x4098905292a195a892769183954343817251a941215097a853a851a850a8918497a187a175a184a154a140a1a081a941)) = box17503_11_gram1555_run0 := by decide +kernel

private def box17503_11_gram1555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1555_run0.bind (run row17503Orientation.signs 8 0x4098905292a195a892769183954343817251a941215097a853a851a850a89184))).map Grid.toRows)
private def box17503_11_gram1555_run8 : Option (Grid 11) := box17503_11_gram1555_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1555_run8_eq : (box17503_11_gram1555_run0.bind (run row17503Orientation.signs 8 0x4098905292a195a892769183954343817251a941215097a853a851a850a89184)) = box17503_11_gram1555_run8 := by decide +kernel

private def box17503_11_gram1555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1555_run8.bind (run row17503Orientation.signs 8 0x4098905292a195a89276918395434381))).map Grid.toRows)
private def box17503_11_gram1555_run16 : Option (Grid 11) := box17503_11_gram1555_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1555_run16_eq : (box17503_11_gram1555_run8.bind (run row17503Orientation.signs 8 0x4098905292a195a89276918395434381)) = box17503_11_gram1555_run16 := by decide +kernel

private theorem box17503_11_gram1555_run : box17503_11_gram1554_left.bind (run row17503Orientation.signs 24 0x4098905292a195a892769183954343817251a941215097a853a851a850a8918497a187a175a184a154a140a1a081a941) = box17503_11_gram1555_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x4098905292a195a892769183954343817251a941215097a853a851a850a8918497a187a175a184a154a140a1a081a941 box17503_11_gram1555_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x4098905292a195a892769183954343817251a941215097a853a851a850a89184 box17503_11_gram1555_run8_eq (box17503_11_gram1555_run16_eq))

def box17503_11_gram1555 : Tree 11 := .close 24 0x4098905292a195a892769183954343817251a941215097a853a851a850a8918497a187a175a184a154a140a1a081a941
private theorem box17503_11_gram1555_checked : box17503_11_gram1555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1554_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1555_run (by decide +kernel)

private def box17503_11_gram1556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1554_right.bind (run row17503Orientation.signs 8 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a84098a2859285905240a1a941a04182a0849095a84098a285928591839052a94182a095a893a892859183954354a14381a251a94182a0215093a853a851a890a850a89184918384a140a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1556_run0 : Option (Grid 11) := box17503_11_gram1556_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1556_run0_eq : (box17503_11_gram1554_right.bind (run row17503Orientation.signs 8 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a84098a2859285905240a1a941a04182a0849095a84098a285928591839052a94182a095a893a892859183954354a14381a251a94182a0215093a853a851a890a850a89184918384a140a1a381a081a941)) = box17503_11_gram1556_run0 := by decide +kernel

private def box17503_11_gram1556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1556_run0.bind (run row17503Orientation.signs 8 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a84098a2859285905240a1a941a04182a0849095a84098a285928591839052a94182a095a893a892859183954354a14381a251a94182a0215093a853a851a890a8))).map Grid.toRows)
private def box17503_11_gram1556_run8 : Option (Grid 11) := box17503_11_gram1556_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1556_run8_eq : (box17503_11_gram1556_run0.bind (run row17503Orientation.signs 8 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a84098a2859285905240a1a941a04182a0849095a84098a285928591839052a94182a095a893a892859183954354a14381a251a94182a0215093a853a851a890a8)) = box17503_11_gram1556_run8 := by decide +kernel

private def box17503_11_gram1556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1556_run8.bind (run row17503Orientation.signs 8 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a84098a2859285905240a1a941a04182a0849095a84098a285928591839052a94182a095a893a892859183954354a14381))).map Grid.toRows)
private def box17503_11_gram1556_run16 : Option (Grid 11) := box17503_11_gram1556_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1556_run16_eq : (box17503_11_gram1556_run8.bind (run row17503Orientation.signs 8 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a84098a2859285905240a1a941a04182a0849095a84098a285928591839052a94182a095a893a892859183954354a14381)) = box17503_11_gram1556_run16 := by decide +kernel

private def box17503_11_gram1556_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1556_run16.bind (run row17503Orientation.signs 8 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a84098a2859285905240a1a941a04182a0849095a84098a285928591839052a941))).map Grid.toRows)
private def box17503_11_gram1556_run24 : Option (Grid 11) := box17503_11_gram1556_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1556_run24_eq : (box17503_11_gram1556_run16.bind (run row17503Orientation.signs 8 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a84098a2859285905240a1a941a04182a0849095a84098a285928591839052a941)) = box17503_11_gram1556_run24 := by decide +kernel

private def box17503_11_gram1556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1556_run24.bind (run row17503Orientation.signs 8 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a84098a2859285905240a1a941a04182a0))).map Grid.toRows)
private def box17503_11_gram1556_run32 : Option (Grid 11) := box17503_11_gram1556_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1556_run32_eq : (box17503_11_gram1556_run24.bind (run row17503Orientation.signs 8 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a84098a2859285905240a1a941a04182a0)) = box17503_11_gram1556_run32 := by decide +kernel

private def box17503_11_gram1556_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1556_run32.bind (run row17503Orientation.signs 8 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a8))).map Grid.toRows)
private def box17503_11_gram1556_run40 : Option (Grid 11) := box17503_11_gram1556_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1556_run40_eq : (box17503_11_gram1556_run32.bind (run row17503Orientation.signs 8 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a8)) = box17503_11_gram1556_run40 := by decide +kernel

private def box17503_11_gram1556_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1556_run40.bind (run row17503Orientation.signs 8 0xa291a251a94192a021a0a290a980a94091404098a28591a49084))).map Grid.toRows)
private def box17503_11_gram1556_run48 : Option (Grid 11) := box17503_11_gram1556_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1556_run48_eq : (box17503_11_gram1556_run40.bind (run row17503Orientation.signs 8 0xa291a251a94192a021a0a290a980a94091404098a28591a49084)) = box17503_11_gram1556_run48 := by decide +kernel

private def box17503_11_gram1556_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1556_run48.bind (run row17503Orientation.signs 5 0xa291a251a94192a021a0))).map Grid.toRows)
private def box17503_11_gram1556_run56 : Option (Grid 11) := box17503_11_gram1556_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1556_run56_eq : (box17503_11_gram1556_run48.bind (run row17503Orientation.signs 5 0xa291a251a94192a021a0)) = box17503_11_gram1556_run56 := by decide +kernel

private theorem box17503_11_gram1556_run : box17503_11_gram1554_right.bind (run row17503Orientation.signs 61 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a84098a2859285905240a1a941a04182a0849095a84098a285928591839052a94182a095a893a892859183954354a14381a251a94182a0215093a853a851a890a850a89184918384a140a1a381a081a941) = box17503_11_gram1556_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a84098a2859285905240a1a941a04182a0849095a84098a285928591839052a94182a095a893a892859183954354a14381a251a94182a0215093a853a851a890a850a89184918384a140a1a381a081a941 box17503_11_gram1556_run0_eq (run_from_eq row17503Orientation.signs 8 45 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a84098a2859285905240a1a941a04182a0849095a84098a285928591839052a94182a095a893a892859183954354a14381a251a94182a0215093a853a851a890a8 box17503_11_gram1556_run8_eq (run_from_eq row17503Orientation.signs 8 37 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a84098a2859285905240a1a941a04182a0849095a84098a285928591839052a94182a095a893a892859183954354a14381 box17503_11_gram1556_run16_eq (run_from_eq row17503Orientation.signs 8 29 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a84098a2859285905240a1a941a04182a0849095a84098a285928591839052a941 box17503_11_gram1556_run24_eq (run_from_eq row17503Orientation.signs 8 21 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a84098a2859285905240a1a941a04182a0 box17503_11_gram1556_run32_eq (run_from_eq row17503Orientation.signs 8 13 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a8 box17503_11_gram1556_run40_eq (run_from_eq row17503Orientation.signs 8 5 0xa291a251a94192a021a0a290a980a94091404098a28591a49084 box17503_11_gram1556_run48_eq (box17503_11_gram1556_run56_eq)))))))

def box17503_11_gram1556 : Tree 11 := .close 61 0xa291a251a94192a021a0a290a980a94091404098a28591a49084905250a140a1a04182a08490a98095a84098a2859285905240a1a941a04182a0849095a84098a285928591839052a94182a095a893a892859183954354a14381a251a94182a0215093a853a851a890a850a89184918384a140a1a381a081a941
private theorem box17503_11_gram1556_checked : box17503_11_gram1556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1554_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1556_run (by decide +kernel)

def box17503_11_gram1554 : Tree 11 := .split 22 0x93a8a941918393a8a941918393a8a94191839381a251215091a851a850a890a4918484a140a1a381a0818031 1 10 (118280064807941) box17503_11_gram1555 box17503_11_gram1556
private theorem box17503_11_gram1554_checked : box17503_11_gram1554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1550_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1554_run box17503_11_gram1554_left_eq box17503_11_gram1554_right_eq box17503_11_gram1555_checked box17503_11_gram1556_checked

def box17503_11_gram1550 : Tree 11 := .split 3 0x87a575a151a8 1 8 (187267179800668) box17503_11_gram1551 box17503_11_gram1554
private theorem box17503_11_gram1550_checked : box17503_11_gram1550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1549_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1550_run box17503_11_gram1550_left_eq box17503_11_gram1550_right_eq box17503_11_gram1551_checked box17503_11_gram1554_checked

private def box17503_11_gram1557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1549_right.bind (run row17503Orientation.signs 5 0x918387a187a575a151a8))).map Grid.toRows)
private def box17503_11_gram1557_run0 : Option (Grid 11) := box17503_11_gram1557_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1557_run0_eq : (box17503_11_gram1549_right.bind (run row17503Orientation.signs 5 0x918387a187a575a151a8)) = box17503_11_gram1557_run0 := by decide +kernel

private theorem box17503_11_gram1557_run : box17503_11_gram1549_right.bind (run row17503Orientation.signs 5 0x918387a187a575a151a8) = box17503_11_gram1557_run0 :=
  box17503_11_gram1557_run0_eq

private def box17503_11_gram1557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1557_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1557_left : Option (Grid 11) := box17503_11_gram1557_leftRows.map Grid.ofRows
private theorem box17503_11_gram1557_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1557_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1557_left := by decide +kernel

private def box17503_11_gram1557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1557_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1557_right : Option (Grid 11) := box17503_11_gram1557_rightRows.map Grid.ofRows
private theorem box17503_11_gram1557_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1557_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1557_right := by decide +kernel

private def box17503_11_gram1558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1557_left.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a891839381a941903151a870a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1558_run0 : Option (Grid 11) := box17503_11_gram1558_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1558_run0_eq : (box17503_11_gram1557_left.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a891839381a941903151a870a89184918387a184a1a3819381a0818031)) = box17503_11_gram1558_run0 := by decide +kernel

private def box17503_11_gram1558_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1558_run0.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a891839381a941903151a870a8))).map Grid.toRows)
private def box17503_11_gram1558_run8 : Option (Grid 11) := box17503_11_gram1558_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1558_run8_eq : (box17503_11_gram1558_run0.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a891839381a941903151a870a8)) = box17503_11_gram1558_run8 := by decide +kernel

private def box17503_11_gram1558_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1558_run8.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183))).map Grid.toRows)
private def box17503_11_gram1558_run16 : Option (Grid 11) := box17503_11_gram1558_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1558_run16_eq : (box17503_11_gram1558_run8.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183)) = box17503_11_gram1558_run16 := by decide +kernel

private theorem box17503_11_gram1558_run : box17503_11_gram1557_left.bind (run row17503Orientation.signs 24 0x93a89183a94193a89183a94193a89183a94193a891839381a941903151a870a89184918387a184a1a3819381a0818031) = box17503_11_gram1558_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x93a89183a94193a89183a94193a89183a94193a891839381a941903151a870a89184918387a184a1a3819381a0818031 box17503_11_gram1558_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x93a89183a94193a89183a94193a89183a94193a891839381a941903151a870a8 box17503_11_gram1558_run8_eq (box17503_11_gram1558_run16_eq))

private def box17503_11_gram1558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1558_run16 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram1558_left : Option (Grid 11) := box17503_11_gram1558_leftRows.map Grid.ofRows
private theorem box17503_11_gram1558_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1558_run16 0 0 1 10 (118280064807941) false = box17503_11_gram1558_left := by decide +kernel

private def box17503_11_gram1558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1558_run16 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram1558_right : Option (Grid 11) := box17503_11_gram1558_rightRows.map Grid.ofRows
private theorem box17503_11_gram1558_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1558_run16 0 0 1 10 (118280064807941) true = box17503_11_gram1558_right := by decide +kernel

private def box17503_11_gram1559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1558_left.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a850a8a28772969276a2859285954354a143817251a94182a097a893a853a871a851a8a0879184918387a175a184a1a381a081a251a941))).map Grid.toRows)
private def box17503_11_gram1559_run0 : Option (Grid 11) := box17503_11_gram1559_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1559_run0_eq : (box17503_11_gram1558_left.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a850a8a28772969276a2859285954354a143817251a94182a097a893a853a871a851a8a0879184918387a175a184a1a381a081a251a941)) = box17503_11_gram1559_run0 := by decide +kernel

private def box17503_11_gram1559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1559_run0.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a850a8a28772969276a2859285954354a143817251a94182a097a893a853a871a851a8a0879184))).map Grid.toRows)
private def box17503_11_gram1559_run8 : Option (Grid 11) := box17503_11_gram1559_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1559_run8_eq : (box17503_11_gram1559_run0.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a850a8a28772969276a2859285954354a143817251a94182a097a893a853a871a851a8a0879184)) = box17503_11_gram1559_run8 := by decide +kernel

private def box17503_11_gram1559_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1559_run8.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a850a8a28772969276a2859285954354a143817251a941))).map Grid.toRows)
private def box17503_11_gram1559_run16 : Option (Grid 11) := box17503_11_gram1559_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1559_run16_eq : (box17503_11_gram1559_run8.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a850a8a28772969276a2859285954354a143817251a941)) = box17503_11_gram1559_run16 := by decide +kernel

private def box17503_11_gram1559_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1559_run16.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a850a8a2877296))).map Grid.toRows)
private def box17503_11_gram1559_run24 : Option (Grid 11) := box17503_11_gram1559_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1559_run24_eq : (box17503_11_gram1559_run16.bind (run row17503Orientation.signs 8 0x905292a1a291a2512130321021a990a850a8a2877296)) = box17503_11_gram1559_run24 := by decide +kernel

private def box17503_11_gram1559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1559_run24.bind (run row17503Orientation.signs 3 0x905292a1a291))).map Grid.toRows)
private def box17503_11_gram1559_run32 : Option (Grid 11) := box17503_11_gram1559_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1559_run32_eq : (box17503_11_gram1559_run24.bind (run row17503Orientation.signs 3 0x905292a1a291)) = box17503_11_gram1559_run32 := by decide +kernel

private theorem box17503_11_gram1559_run : box17503_11_gram1558_left.bind (run row17503Orientation.signs 35 0x905292a1a291a2512130321021a990a850a8a28772969276a2859285954354a143817251a94182a097a893a853a871a851a8a0879184918387a175a184a1a381a081a251a941) = box17503_11_gram1559_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x905292a1a291a2512130321021a990a850a8a28772969276a2859285954354a143817251a94182a097a893a853a871a851a8a0879184918387a175a184a1a381a081a251a941 box17503_11_gram1559_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x905292a1a291a2512130321021a990a850a8a28772969276a2859285954354a143817251a94182a097a893a853a871a851a8a0879184 box17503_11_gram1559_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a1a291a2512130321021a990a850a8a28772969276a2859285954354a143817251a941 box17503_11_gram1559_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a1a291a2512130321021a990a850a8a2877296 box17503_11_gram1559_run24_eq (box17503_11_gram1559_run32_eq))))

def box17503_11_gram1559 : Tree 11 := .close 35 0x905292a1a291a2512130321021a990a850a8a28772969276a2859285954354a143817251a94182a097a893a853a871a851a8a0879184918387a175a184a1a381a081a251a941
private theorem box17503_11_gram1559_checked : box17503_11_gram1559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1558_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1559_run (by decide +kernel)

private def box17503_11_gram1560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1558_right.bind (run row17503Orientation.signs 8 0x8094906240a1a041849090a8409860729052729692769285725182a097a8954375a154a14381a251a94193a853a851a850a89184918384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1560_run0 : Option (Grid 11) := box17503_11_gram1560_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1560_run0_eq : (box17503_11_gram1558_right.bind (run row17503Orientation.signs 8 0x8094906240a1a041849090a8409860729052729692769285725182a097a8954375a154a14381a251a94193a853a851a850a89184918384a140a1a381a081)) = box17503_11_gram1560_run0 := by decide +kernel

private def box17503_11_gram1560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1560_run0.bind (run row17503Orientation.signs 8 0x8094906240a1a041849090a8409860729052729692769285725182a097a8954375a154a14381a251a94193a853a8))).map Grid.toRows)
private def box17503_11_gram1560_run8 : Option (Grid 11) := box17503_11_gram1560_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1560_run8_eq : (box17503_11_gram1560_run0.bind (run row17503Orientation.signs 8 0x8094906240a1a041849090a8409860729052729692769285725182a097a8954375a154a14381a251a94193a853a8)) = box17503_11_gram1560_run8 := by decide +kernel

private def box17503_11_gram1560_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1560_run8.bind (run row17503Orientation.signs 8 0x8094906240a1a041849090a8409860729052729692769285725182a097a8))).map Grid.toRows)
private def box17503_11_gram1560_run16 : Option (Grid 11) := box17503_11_gram1560_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1560_run16_eq : (box17503_11_gram1560_run8.bind (run row17503Orientation.signs 8 0x8094906240a1a041849090a8409860729052729692769285725182a097a8)) = box17503_11_gram1560_run16 := by decide +kernel

private def box17503_11_gram1560_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1560_run16.bind (run row17503Orientation.signs 7 0x8094906240a1a041849090a84098))).map Grid.toRows)
private def box17503_11_gram1560_run24 : Option (Grid 11) := box17503_11_gram1560_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1560_run24_eq : (box17503_11_gram1560_run16.bind (run row17503Orientation.signs 7 0x8094906240a1a041849090a84098)) = box17503_11_gram1560_run24 := by decide +kernel

private theorem box17503_11_gram1560_run : box17503_11_gram1558_right.bind (run row17503Orientation.signs 31 0x8094906240a1a041849090a8409860729052729692769285725182a097a8954375a154a14381a251a94193a853a851a850a89184918384a140a1a381a081) = box17503_11_gram1560_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8094906240a1a041849090a8409860729052729692769285725182a097a8954375a154a14381a251a94193a853a851a850a89184918384a140a1a381a081 box17503_11_gram1560_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8094906240a1a041849090a8409860729052729692769285725182a097a8954375a154a14381a251a94193a853a8 box17503_11_gram1560_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8094906240a1a041849090a8409860729052729692769285725182a097a8 box17503_11_gram1560_run16_eq (box17503_11_gram1560_run24_eq)))

def box17503_11_gram1560 : Tree 11 := .close 31 0x8094906240a1a041849090a8409860729052729692769285725182a097a8954375a154a14381a251a94193a853a851a850a89184918384a140a1a381a081
private theorem box17503_11_gram1560_checked : box17503_11_gram1560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1558_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1560_run (by decide +kernel)

def box17503_11_gram1558 : Tree 11 := .split 24 0x93a89183a94193a89183a94193a89183a94193a891839381a941903151a870a89184918387a184a1a3819381a0818031 1 10 (118280064807941) box17503_11_gram1559 box17503_11_gram1560
private theorem box17503_11_gram1558_checked : box17503_11_gram1558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1557_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1558_run box17503_11_gram1558_left_eq box17503_11_gram1558_right_eq box17503_11_gram1559_checked box17503_11_gram1560_checked

private def box17503_11_gram1561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1557_right.bind (run row17503Orientation.signs 8 0x93a891a8a94191a89183a94193a891a8a941918393a8a941918393a89381a94190319184918384a1a38193818031))).map Grid.toRows)
private def box17503_11_gram1561_run0 : Option (Grid 11) := box17503_11_gram1561_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1561_run0_eq : (box17503_11_gram1557_right.bind (run row17503Orientation.signs 8 0x93a891a8a94191a89183a94193a891a8a941918393a8a941918393a89381a94190319184918384a1a38193818031)) = box17503_11_gram1561_run0 := by decide +kernel

private def box17503_11_gram1561_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1561_run0.bind (run row17503Orientation.signs 8 0x93a891a8a94191a89183a94193a891a8a941918393a8a941918393a89381))).map Grid.toRows)
private def box17503_11_gram1561_run8 : Option (Grid 11) := box17503_11_gram1561_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1561_run8_eq : (box17503_11_gram1561_run0.bind (run row17503Orientation.signs 8 0x93a891a8a94191a89183a94193a891a8a941918393a8a941918393a89381)) = box17503_11_gram1561_run8 := by decide +kernel

private def box17503_11_gram1561_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1561_run8.bind (run row17503Orientation.signs 7 0x93a891a8a94191a89183a94193a8))).map Grid.toRows)
private def box17503_11_gram1561_run16 : Option (Grid 11) := box17503_11_gram1561_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1561_run16_eq : (box17503_11_gram1561_run8.bind (run row17503Orientation.signs 7 0x93a891a8a94191a89183a94193a8)) = box17503_11_gram1561_run16 := by decide +kernel

private theorem box17503_11_gram1561_run : box17503_11_gram1557_right.bind (run row17503Orientation.signs 23 0x93a891a8a94191a89183a94193a891a8a941918393a8a941918393a89381a94190319184918384a1a38193818031) = box17503_11_gram1561_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x93a891a8a94191a89183a94193a891a8a941918393a8a941918393a89381a94190319184918384a1a38193818031 box17503_11_gram1561_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x93a891a8a94191a89183a94193a891a8a941918393a8a941918393a89381 box17503_11_gram1561_run8_eq (box17503_11_gram1561_run16_eq))

private def box17503_11_gram1561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1561_run16 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram1561_left : Option (Grid 11) := box17503_11_gram1561_leftRows.map Grid.ofRows
private theorem box17503_11_gram1561_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1561_run16 0 0 1 10 (118280064807941) false = box17503_11_gram1561_left := by decide +kernel

private def box17503_11_gram1561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1561_run16 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram1561_right : Option (Grid 11) := box17503_11_gram1561_rightRows.map Grid.ofRows
private theorem box17503_11_gram1561_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1561_run16 0 0 1 10 (118280064807941) true = box17503_11_gram1561_right := by decide +kernel

private def box17503_11_gram1562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1561_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a94197a893a891a89183a251a941215093a891a851a870a850a8918387a184a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1562_run0 : Option (Grid 11) := box17503_11_gram1562_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1562_run0_eq : (box17503_11_gram1561_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a94197a893a891a89183a251a941215093a891a851a870a850a8918387a184a1a381a081a941)) = box17503_11_gram1562_run0 := by decide +kernel

private def box17503_11_gram1562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1562_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a94197a893a891a89183a251a941215093a891a851a8))).map Grid.toRows)
private def box17503_11_gram1562_run8 : Option (Grid 11) := box17503_11_gram1562_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1562_run8_eq : (box17503_11_gram1562_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a94197a893a891a89183a251a941215093a891a851a8)) = box17503_11_gram1562_run8 := by decide +kernel

private def box17503_11_gram1562_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1562_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a94197a893a8))).map Grid.toRows)
private def box17503_11_gram1562_run16 : Option (Grid 11) := box17503_11_gram1562_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1562_run16_eq : (box17503_11_gram1562_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a94197a893a8)) = box17503_11_gram1562_run16 := by decide +kernel

private def box17503_11_gram1562_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1562_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a271a94197a8))).map Grid.toRows)
private def box17503_11_gram1562_run24 : Option (Grid 11) := box17503_11_gram1562_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1562_run24_eq : (box17503_11_gram1562_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a271a94197a8)) = box17503_11_gram1562_run24 := by decide +kernel

private def box17503_11_gram1562_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1562_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a8))).map Grid.toRows)
private def box17503_11_gram1562_run32 : Option (Grid 11) := box17503_11_gram1562_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1562_run32_eq : (box17503_11_gram1562_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a8)) = box17503_11_gram1562_run32 := by decide +kernel

private def box17503_11_gram1562_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1562_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a8))).map Grid.toRows)
private def box17503_11_gram1562_run40 : Option (Grid 11) := box17503_11_gram1562_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1562_run40_eq : (box17503_11_gram1562_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a8)) = box17503_11_gram1562_run40 := by decide +kernel

private def box17503_11_gram1562_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1562_run40.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a8))).map Grid.toRows)
private def box17503_11_gram1562_run48 : Option (Grid 11) := box17503_11_gram1562_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1562_run48_eq : (box17503_11_gram1562_run40.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a8)) = box17503_11_gram1562_run48 := by decide +kernel

private def box17503_11_gram1562_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1562_run48.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980))).map Grid.toRows)
private def box17503_11_gram1562_run56 : Option (Grid 11) := box17503_11_gram1562_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1562_run56_eq : (box17503_11_gram1562_run48.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980)) = box17503_11_gram1562_run56 := by decide +kernel

private def box17503_11_gram1562_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1562_run56.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098))).map Grid.toRows)
private def box17503_11_gram1562_run64 : Option (Grid 11) := box17503_11_gram1562_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1562_run64_eq : (box17503_11_gram1562_run56.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098)) = box17503_11_gram1562_run64 := by decide +kernel

private def box17503_11_gram1562_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1562_run64.bind (run row17503Orientation.signs 6 0x905292a190a150a1a251a941))).map Grid.toRows)
private def box17503_11_gram1562_run72 : Option (Grid 11) := box17503_11_gram1562_run72Rows.map Grid.ofRows
private theorem box17503_11_gram1562_run72_eq : (box17503_11_gram1562_run64.bind (run row17503Orientation.signs 6 0x905292a190a150a1a251a941)) = box17503_11_gram1562_run72 := by decide +kernel

private theorem box17503_11_gram1562_run : box17503_11_gram1561_left.bind (run row17503Orientation.signs 78 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a94197a893a891a89183a251a941215093a891a851a870a850a8918387a184a1a381a081a941) = box17503_11_gram1562_run72 :=
  run_from_eq row17503Orientation.signs 8 70 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a94197a893a891a89183a251a941215093a891a851a870a850a8918387a184a1a381a081a941 box17503_11_gram1562_run0_eq (run_from_eq row17503Orientation.signs 8 62 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a94197a893a891a89183a251a941215093a891a851a8 box17503_11_gram1562_run8_eq (run_from_eq row17503Orientation.signs 8 54 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a94197a893a8 box17503_11_gram1562_run16_eq (run_from_eq row17503Orientation.signs 8 46 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a271a94197a8 box17503_11_gram1562_run24_eq (run_from_eq row17503Orientation.signs 8 38 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a8 box17503_11_gram1562_run32_eq (run_from_eq row17503Orientation.signs 8 30 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a8 box17503_11_gram1562_run40_eq (run_from_eq row17503Orientation.signs 8 22 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a8 box17503_11_gram1562_run48_eq (run_from_eq row17503Orientation.signs 8 14 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980 box17503_11_gram1562_run56_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098 box17503_11_gram1562_run64_eq (box17503_11_gram1562_run72_eq)))))))))

def box17503_11_gram1562 : Tree 11 := .close 78 0x905292a190a150a1a251a941a041a290a9809180215095a850a8a098409891a4906295a192a1a271a941a980918072966072906292a1a271a94191a890a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a94197a893a891a89183a251a941215093a891a851a870a850a8918387a184a1a381a081a941
private theorem box17503_11_gram1562_checked : box17503_11_gram1562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1561_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1562_run (by decide +kernel)

private def box17503_11_gram1563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1561_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a381a941))).map Grid.toRows)
private def box17503_11_gram1563_run0 : Option (Grid 11) := box17503_11_gram1563_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1563_run0_eq : (box17503_11_gram1561_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a381a941)) = box17503_11_gram1563_run0 := by decide +kernel

private def box17503_11_gram1563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1563_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_11_gram1563_run8 : Option (Grid 11) := box17503_11_gram1563_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1563_run8_eq : (box17503_11_gram1563_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8)) = box17503_11_gram1563_run8 := by decide +kernel

private def box17503_11_gram1563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1563_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_11_gram1563_run16 : Option (Grid 11) := box17503_11_gram1563_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1563_run16_eq : (box17503_11_gram1563_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a8)) = box17503_11_gram1563_run16 := by decide +kernel

private def box17503_11_gram1563_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1563_run16.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_11_gram1563_run24 : Option (Grid 11) := box17503_11_gram1563_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1563_run24_eq : (box17503_11_gram1563_run16.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_11_gram1563_run24 := by decide +kernel

private theorem box17503_11_gram1563_run : box17503_11_gram1561_right.bind (run row17503Orientation.signs 25 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a381a941) = box17503_11_gram1563_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a381a941 box17503_11_gram1563_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8 box17503_11_gram1563_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x93a891a89183a94193a891a89183a94193a8 box17503_11_gram1563_run16_eq (box17503_11_gram1563_run24_eq)))

private def box17503_11_gram1563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1563_run24 0 0 8 10 (-30945857207869) false).map Grid.toRows)
private def box17503_11_gram1563_left : Option (Grid 11) := box17503_11_gram1563_leftRows.map Grid.ofRows
private theorem box17503_11_gram1563_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1563_run24 0 0 8 10 (-30945857207869) false = box17503_11_gram1563_left := by decide +kernel

private def box17503_11_gram1563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1563_run24 0 0 8 10 (-30945857207869) true).map Grid.toRows)
private def box17503_11_gram1563_right : Option (Grid 11) := box17503_11_gram1563_rightRows.map Grid.ofRows
private theorem box17503_11_gram1563_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1563_run24 0 0 8 10 (-30945857207869) true = box17503_11_gram1563_right := by decide +kernel

private def box17503_11_gram1564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1563_left.bind (run row17503Orientation.signs 8 0x92a8a29882a77296927692a1a2517251a941215097a875a891a851a850a89183a081a941))).map Grid.toRows)
private def box17503_11_gram1564_run0 : Option (Grid 11) := box17503_11_gram1564_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1564_run0_eq : (box17503_11_gram1563_left.bind (run row17503Orientation.signs 8 0x92a8a29882a77296927692a1a2517251a941215097a875a891a851a850a89183a081a941)) = box17503_11_gram1564_run0 := by decide +kernel

private def box17503_11_gram1564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1564_run0.bind (run row17503Orientation.signs 8 0x92a8a29882a77296927692a1a2517251a9412150))).map Grid.toRows)
private def box17503_11_gram1564_run8 : Option (Grid 11) := box17503_11_gram1564_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1564_run8_eq : (box17503_11_gram1564_run0.bind (run row17503Orientation.signs 8 0x92a8a29882a77296927692a1a2517251a9412150)) = box17503_11_gram1564_run8 := by decide +kernel

private def box17503_11_gram1564_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1564_run8.bind (run row17503Orientation.signs 2 0x92a8a298))).map Grid.toRows)
private def box17503_11_gram1564_run16 : Option (Grid 11) := box17503_11_gram1564_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1564_run16_eq : (box17503_11_gram1564_run8.bind (run row17503Orientation.signs 2 0x92a8a298)) = box17503_11_gram1564_run16 := by decide +kernel

private theorem box17503_11_gram1564_run : box17503_11_gram1563_left.bind (run row17503Orientation.signs 18 0x92a8a29882a77296927692a1a2517251a941215097a875a891a851a850a89183a081a941) = box17503_11_gram1564_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x92a8a29882a77296927692a1a2517251a941215097a875a891a851a850a89183a081a941 box17503_11_gram1564_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x92a8a29882a77296927692a1a2517251a9412150 box17503_11_gram1564_run8_eq (box17503_11_gram1564_run16_eq))

def box17503_11_gram1564 : Tree 11 := .close 18 0x92a8a29882a77296927692a1a2517251a941215097a875a891a851a850a89183a081a941
private theorem box17503_11_gram1564_checked : box17503_11_gram1564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1563_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1564_run (by decide +kernel)

private def box17503_11_gram1565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1563_right.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927692a1a2517251215097a875a891a851a850a887a1a081))).map Grid.toRows)
private def box17503_11_gram1565_run0 : Option (Grid 11) := box17503_11_gram1565_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1565_run0_eq : (box17503_11_gram1563_right.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927692a1a2517251215097a875a891a851a850a887a1a081)) = box17503_11_gram1565_run0 := by decide +kernel

private def box17503_11_gram1565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1565_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927692a1a2517251))).map Grid.toRows)
private def box17503_11_gram1565_run8 : Option (Grid 11) := box17503_11_gram1565_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1565_run8_eq : (box17503_11_gram1565_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927692a1a2517251)) = box17503_11_gram1565_run8 := by decide +kernel

private def box17503_11_gram1565_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1565_run8.bind (run row17503Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box17503_11_gram1565_run16 : Option (Grid 11) := box17503_11_gram1565_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1565_run16_eq : (box17503_11_gram1565_run8.bind (run row17503Orientation.signs 1 0x21a9)) = box17503_11_gram1565_run16 := by decide +kernel

private theorem box17503_11_gram1565_run : box17503_11_gram1563_right.bind (run row17503Orientation.signs 17 0x21a9a29882a721a77296927692a1a2517251215097a875a891a851a850a887a1a081) = box17503_11_gram1565_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a9a29882a721a77296927692a1a2517251215097a875a891a851a850a887a1a081 box17503_11_gram1565_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a9a29882a721a77296927692a1a2517251 box17503_11_gram1565_run8_eq (box17503_11_gram1565_run16_eq))

def box17503_11_gram1565 : Tree 11 := .close 17 0x21a9a29882a721a77296927692a1a2517251215097a875a891a851a850a887a1a081
private theorem box17503_11_gram1565_checked : box17503_11_gram1565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1563_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1565_run (by decide +kernel)

def box17503_11_gram1563 : Tree 11 := .split 25 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a381a941 8 10 (-30945857207869) box17503_11_gram1564 box17503_11_gram1565
private theorem box17503_11_gram1563_checked : box17503_11_gram1563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1561_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1563_run box17503_11_gram1563_left_eq box17503_11_gram1563_right_eq box17503_11_gram1564_checked box17503_11_gram1565_checked

def box17503_11_gram1561 : Tree 11 := .split 23 0x93a891a8a94191a89183a94193a891a8a941918393a8a941918393a89381a94190319184918384a1a38193818031 1 10 (118280064807941) box17503_11_gram1562 box17503_11_gram1563
private theorem box17503_11_gram1561_checked : box17503_11_gram1561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1557_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1561_run box17503_11_gram1561_left_eq box17503_11_gram1561_right_eq box17503_11_gram1562_checked box17503_11_gram1563_checked

def box17503_11_gram1557 : Tree 11 := .split 5 0x918387a187a575a151a8 1 8 (187267179800668) box17503_11_gram1558 box17503_11_gram1561
private theorem box17503_11_gram1557_checked : box17503_11_gram1557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1549_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1557_run box17503_11_gram1557_left_eq box17503_11_gram1557_right_eq box17503_11_gram1558_checked box17503_11_gram1561_checked

def box17503_11_gram1549 : Tree 11 := .split 1 0x51a4 8 10 (-37184014893588) box17503_11_gram1550 box17503_11_gram1557
private theorem box17503_11_gram1549_checked : box17503_11_gram1549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1537_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1549_run box17503_11_gram1549_left_eq box17503_11_gram1549_right_eq box17503_11_gram1550_checked box17503_11_gram1557_checked

def box17503_11_gram1537 : Tree 11 := .split 1 0x8431 1 10 (112041907122222) box17503_11_gram1538 box17503_11_gram1549
theorem box17503_11_gram1537_checked : box17503_11_gram1537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1525_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1537_run box17503_11_gram1537_left_eq box17503_11_gram1537_right_eq box17503_11_gram1538_checked box17503_11_gram1549_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
