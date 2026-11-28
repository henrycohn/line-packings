module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram2168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2146_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_13_gram2168_run0 : Option (Grid 11) := box17503_13_gram2168_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2168_run0_eq : (box17503_13_gram2146_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram2168_run0 := by decide +kernel

private theorem box17503_13_gram2168_run : box17503_13_gram2146_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_13_gram2168_run0 :=
  box17503_13_gram2168_run0_eq

private def box17503_13_gram2168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2168_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram2168_left : Option (Grid 11) := box17503_13_gram2168_leftRows.map Grid.ofRows
private theorem box17503_13_gram2168_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2168_run0 0 0 1 8 (128102879811978) false = box17503_13_gram2168_left := by decide +kernel

private def box17503_13_gram2168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2168_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram2168_right : Option (Grid 11) := box17503_13_gram2168_rightRows.map Grid.ofRows
private theorem box17503_13_gram2168_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2168_run0 0 0 1 8 (128102879811978) true = box17503_13_gram2168_right := by decide +kernel

private def box17503_13_gram2169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2168_left.bind (run row17503Orientation.signs 8 0x40314310938491848431403143104381403184a043104381403184a043104381408184a0a08140818031))).map Grid.toRows)
private def box17503_13_gram2169_run0 : Option (Grid 11) := box17503_13_gram2169_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2169_run0_eq : (box17503_13_gram2168_left.bind (run row17503Orientation.signs 8 0x40314310938491848431403143104381403184a043104381403184a043104381408184a0a08140818031)) = box17503_13_gram2169_run0 := by decide +kernel

private def box17503_13_gram2169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2169_run0.bind (run row17503Orientation.signs 8 0x40314310938491848431403143104381403184a0431043814031))).map Grid.toRows)
private def box17503_13_gram2169_run8 : Option (Grid 11) := box17503_13_gram2169_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2169_run8_eq : (box17503_13_gram2169_run0.bind (run row17503Orientation.signs 8 0x40314310938491848431403143104381403184a0431043814031)) = box17503_13_gram2169_run8 := by decide +kernel

private def box17503_13_gram2169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2169_run8.bind (run row17503Orientation.signs 5 0x40314310938491848431))).map Grid.toRows)
private def box17503_13_gram2169_run16 : Option (Grid 11) := box17503_13_gram2169_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2169_run16_eq : (box17503_13_gram2169_run8.bind (run row17503Orientation.signs 5 0x40314310938491848431)) = box17503_13_gram2169_run16 := by decide +kernel

private theorem box17503_13_gram2169_run : box17503_13_gram2168_left.bind (run row17503Orientation.signs 21 0x40314310938491848431403143104381403184a043104381403184a043104381408184a0a08140818031) = box17503_13_gram2169_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x40314310938491848431403143104381403184a043104381403184a043104381408184a0a08140818031 box17503_13_gram2169_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x40314310938491848431403143104381403184a0431043814031 box17503_13_gram2169_run8_eq (box17503_13_gram2169_run16_eq))

private def box17503_13_gram2169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2169_run16 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram2169_left : Option (Grid 11) := box17503_13_gram2169_leftRows.map Grid.ofRows
private theorem box17503_13_gram2169_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2169_run16 0 0 1 10 (163102426405524) false = box17503_13_gram2169_left := by decide +kernel

private def box17503_13_gram2169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2169_run16 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram2169_right : Option (Grid 11) := box17503_13_gram2169_rightRows.map Grid.ofRows
private theorem box17503_13_gram2169_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2169_run16 0 0 1 10 (163102426405524) true = box17503_13_gram2169_right := by decide +kernel

private def box17503_13_gram2170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2169_left.bind (run row17503Orientation.signs 8 0x93212130321091842193843121304310321093a89184a9438431403184a021a04310a981a081a34140314310))).map Grid.toRows)
private def box17503_13_gram2170_run0 : Option (Grid 11) := box17503_13_gram2170_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2170_run0_eq : (box17503_13_gram2169_left.bind (run row17503Orientation.signs 8 0x93212130321091842193843121304310321093a89184a9438431403184a021a04310a981a081a34140314310)) = box17503_13_gram2170_run0 := by decide +kernel

private def box17503_13_gram2170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2170_run0.bind (run row17503Orientation.signs 8 0x93212130321091842193843121304310321093a89184a94384314031))).map Grid.toRows)
private def box17503_13_gram2170_run8 : Option (Grid 11) := box17503_13_gram2170_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2170_run8_eq : (box17503_13_gram2170_run0.bind (run row17503Orientation.signs 8 0x93212130321091842193843121304310321093a89184a94384314031)) = box17503_13_gram2170_run8 := by decide +kernel

private def box17503_13_gram2170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2170_run8.bind (run row17503Orientation.signs 6 0x932121303210918421938431))).map Grid.toRows)
private def box17503_13_gram2170_run16 : Option (Grid 11) := box17503_13_gram2170_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2170_run16_eq : (box17503_13_gram2170_run8.bind (run row17503Orientation.signs 6 0x932121303210918421938431)) = box17503_13_gram2170_run16 := by decide +kernel

private theorem box17503_13_gram2170_run : box17503_13_gram2169_left.bind (run row17503Orientation.signs 22 0x93212130321091842193843121304310321093a89184a9438431403184a021a04310a981a081a34140314310) = box17503_13_gram2170_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x93212130321091842193843121304310321093a89184a9438431403184a021a04310a981a081a34140314310 box17503_13_gram2170_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x93212130321091842193843121304310321093a89184a94384314031 box17503_13_gram2170_run8_eq (box17503_13_gram2170_run16_eq))

def box17503_13_gram2170 : Tree 11 := .close 22 0x93212130321091842193843121304310321093a89184a9438431403184a021a04310a981a081a34140314310
private theorem box17503_13_gram2170_checked : box17503_13_gram2170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2169_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2170_run (by decide +kernel)

private def box17503_13_gram2171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2169_right.bind (run row17503Orientation.signs 8 0x93a840312130321051a4a943438184a054a021a050a8a981a341a0419031))).map Grid.toRows)
private def box17503_13_gram2171_run0 : Option (Grid 11) := box17503_13_gram2171_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2171_run0_eq : (box17503_13_gram2169_right.bind (run row17503Orientation.signs 8 0x93a840312130321051a4a943438184a054a021a050a8a981a341a0419031)) = box17503_13_gram2171_run0 := by decide +kernel

private def box17503_13_gram2171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2171_run0.bind (run row17503Orientation.signs 7 0x93a840312130321051a4a9434381))).map Grid.toRows)
private def box17503_13_gram2171_run8 : Option (Grid 11) := box17503_13_gram2171_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2171_run8_eq : (box17503_13_gram2171_run0.bind (run row17503Orientation.signs 7 0x93a840312130321051a4a9434381)) = box17503_13_gram2171_run8 := by decide +kernel

private theorem box17503_13_gram2171_run : box17503_13_gram2169_right.bind (run row17503Orientation.signs 15 0x93a840312130321051a4a943438184a054a021a050a8a981a341a0419031) = box17503_13_gram2171_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a840312130321051a4a943438184a054a021a050a8a981a341a0419031 box17503_13_gram2171_run0_eq (box17503_13_gram2171_run8_eq)

private def box17503_13_gram2171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2171_run8 0 0 8 10 (-14568752610478) false).map Grid.toRows)
private def box17503_13_gram2171_left : Option (Grid 11) := box17503_13_gram2171_leftRows.map Grid.ofRows
private theorem box17503_13_gram2171_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2171_run8 0 0 8 10 (-14568752610478) false = box17503_13_gram2171_left := by decide +kernel

private def box17503_13_gram2171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2171_run8 0 0 8 10 (-14568752610478) true).map Grid.toRows)
private def box17503_13_gram2171_right : Option (Grid 11) := box17503_13_gram2171_rightRows.map Grid.ofRows
private theorem box17503_13_gram2171_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2171_run8 0 0 8 10 (-14568752610478) true = box17503_13_gram2171_right := by decide +kernel

private def box17503_13_gram2172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2171_left.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a25095a890a850a8a943a3414310))).map Grid.toRows)
private def box17503_13_gram2172_run0 : Option (Grid 11) := box17503_13_gram2172_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2172_run0_eq : (box17503_13_gram2171_left.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a25095a890a850a8a943a3414310)) = box17503_13_gram2172_run0 := by decide +kernel

private def box17503_13_gram2172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2172_run0.bind (run row17503Orientation.signs 4 0x9052923132a021a0))).map Grid.toRows)
private def box17503_13_gram2172_run8 : Option (Grid 11) := box17503_13_gram2172_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2172_run8_eq : (box17503_13_gram2172_run0.bind (run row17503Orientation.signs 4 0x9052923132a021a0)) = box17503_13_gram2172_run8 := by decide +kernel

private theorem box17503_13_gram2172_run : box17503_13_gram2171_left.bind (run row17503Orientation.signs 12 0x9052923132a021a09580a25095a890a850a8a943a3414310) = box17503_13_gram2172_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9052923132a021a09580a25095a890a850a8a943a3414310 box17503_13_gram2172_run0_eq (box17503_13_gram2172_run8_eq)

def box17503_13_gram2172 : Tree 11 := .close 12 0x9052923132a021a09580a25095a890a850a8a943a3414310
private theorem box17503_13_gram2172_checked : box17503_13_gram2172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2171_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2172_run (by decide +kernel)

private def box17503_13_gram2173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2171_right.bind (run row17503Orientation.signs 8 0x31202154429343819231423184a054a042a032a0a290a3104310a21093a851a890a850a8a28550a4a943a9814381a081a34192318031403184a081a04310))).map Grid.toRows)
private def box17503_13_gram2173_run0 : Option (Grid 11) := box17503_13_gram2173_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2173_run0_eq : (box17503_13_gram2171_right.bind (run row17503Orientation.signs 8 0x31202154429343819231423184a054a042a032a0a290a3104310a21093a851a890a850a8a28550a4a943a9814381a081a34192318031403184a081a04310)) = box17503_13_gram2173_run0 := by decide +kernel

private def box17503_13_gram2173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2173_run0.bind (run row17503Orientation.signs 8 0x31202154429343819231423184a054a042a032a0a290a3104310a21093a851a890a850a8a28550a4a943a9814381))).map Grid.toRows)
private def box17503_13_gram2173_run8 : Option (Grid 11) := box17503_13_gram2173_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2173_run8_eq : (box17503_13_gram2173_run0.bind (run row17503Orientation.signs 8 0x31202154429343819231423184a054a042a032a0a290a3104310a21093a851a890a850a8a28550a4a943a9814381)) = box17503_13_gram2173_run8 := by decide +kernel

private def box17503_13_gram2173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2173_run8.bind (run row17503Orientation.signs 8 0x31202154429343819231423184a054a042a032a0a290a3104310a21093a8))).map Grid.toRows)
private def box17503_13_gram2173_run16 : Option (Grid 11) := box17503_13_gram2173_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2173_run16_eq : (box17503_13_gram2173_run8.bind (run row17503Orientation.signs 8 0x31202154429343819231423184a054a042a032a0a290a3104310a21093a8)) = box17503_13_gram2173_run16 := by decide +kernel

private def box17503_13_gram2173_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2173_run16.bind (run row17503Orientation.signs 7 0x31202154429343819231423184a0))).map Grid.toRows)
private def box17503_13_gram2173_run24 : Option (Grid 11) := box17503_13_gram2173_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2173_run24_eq : (box17503_13_gram2173_run16.bind (run row17503Orientation.signs 7 0x31202154429343819231423184a0)) = box17503_13_gram2173_run24 := by decide +kernel

private theorem box17503_13_gram2173_run : box17503_13_gram2171_right.bind (run row17503Orientation.signs 31 0x31202154429343819231423184a054a042a032a0a290a3104310a21093a851a890a850a8a28550a4a943a9814381a081a34192318031403184a081a04310) = box17503_13_gram2173_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x31202154429343819231423184a054a042a032a0a290a3104310a21093a851a890a850a8a28550a4a943a9814381a081a34192318031403184a081a04310 box17503_13_gram2173_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x31202154429343819231423184a054a042a032a0a290a3104310a21093a851a890a850a8a28550a4a943a9814381 box17503_13_gram2173_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x31202154429343819231423184a054a042a032a0a290a3104310a21093a8 box17503_13_gram2173_run16_eq (box17503_13_gram2173_run24_eq)))

def box17503_13_gram2173 : Tree 11 := .close 31 0x31202154429343819231423184a054a042a032a0a290a3104310a21093a851a890a850a8a28550a4a943a9814381a081a34192318031403184a081a04310
private theorem box17503_13_gram2173_checked : box17503_13_gram2173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2171_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2173_run (by decide +kernel)

def box17503_13_gram2171 : Tree 11 := .split 15 0x93a840312130321051a4a943438184a054a021a050a8a981a341a0419031 8 10 (-14568752610478) box17503_13_gram2172 box17503_13_gram2173
private theorem box17503_13_gram2171_checked : box17503_13_gram2171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2169_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2171_run box17503_13_gram2171_left_eq box17503_13_gram2171_right_eq box17503_13_gram2172_checked box17503_13_gram2173_checked

def box17503_13_gram2169 : Tree 11 := .split 21 0x40314310938491848431403143104381403184a043104381403184a043104381408184a0a08140818031 1 10 (163102426405524) box17503_13_gram2170 box17503_13_gram2171
private theorem box17503_13_gram2169_checked : box17503_13_gram2169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2168_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2169_run box17503_13_gram2169_left_eq box17503_13_gram2169_right_eq box17503_13_gram2170_checked box17503_13_gram2171_checked

private def box17503_13_gram2174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2168_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_13_gram2174_run0 : Option (Grid 11) := box17503_13_gram2174_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2174_run0_eq : (box17503_13_gram2168_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_13_gram2174_run0 := by decide +kernel

private theorem box17503_13_gram2174_run : box17503_13_gram2168_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_13_gram2174_run0 :=
  box17503_13_gram2174_run0_eq

private def box17503_13_gram2174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2174_run0 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram2174_left : Option (Grid 11) := box17503_13_gram2174_leftRows.map Grid.ofRows
private theorem box17503_13_gram2174_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2174_run0 0 0 1 10 (163102426405524) false = box17503_13_gram2174_left := by decide +kernel

private def box17503_13_gram2174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2174_run0 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram2174_right : Option (Grid 11) := box17503_13_gram2174_rightRows.map Grid.ofRows
private theorem box17503_13_gram2174_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2174_run0 0 0 1 10 (163102426405524) true = box17503_13_gram2174_right := by decide +kernel

private def box17503_13_gram2175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2174_left.bind (run row17503Orientation.signs 5 0x918484a051a440a1a081))).map Grid.toRows)
private def box17503_13_gram2175_run0 : Option (Grid 11) := box17503_13_gram2175_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2175_run0_eq : (box17503_13_gram2174_left.bind (run row17503Orientation.signs 5 0x918484a051a440a1a081)) = box17503_13_gram2175_run0 := by decide +kernel

private theorem box17503_13_gram2175_run : box17503_13_gram2174_left.bind (run row17503Orientation.signs 5 0x918484a051a440a1a081) = box17503_13_gram2175_run0 :=
  box17503_13_gram2175_run0_eq

private def box17503_13_gram2175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2175_run0 0 0 8 10 (-14568752610478) false).map Grid.toRows)
private def box17503_13_gram2175_left : Option (Grid 11) := box17503_13_gram2175_leftRows.map Grid.ofRows
private theorem box17503_13_gram2175_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2175_run0 0 0 8 10 (-14568752610478) false = box17503_13_gram2175_left := by decide +kernel

private def box17503_13_gram2175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2175_run0 0 0 8 10 (-14568752610478) true).map Grid.toRows)
private def box17503_13_gram2175_right : Option (Grid 11) := box17503_13_gram2175_rightRows.map Grid.ofRows
private theorem box17503_13_gram2175_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2175_run0 0 0 8 10 (-14568752610478) true = box17503_13_gram2175_right := by decide +kernel

private def box17503_13_gram2176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2175_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_13_gram2176_run0 : Option (Grid 11) := box17503_13_gram2176_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2176_run0_eq : (box17503_13_gram2175_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8)) = box17503_13_gram2176_run0 := by decide +kernel

private def box17503_13_gram2176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2176_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram2176_run8 : Option (Grid 11) := box17503_13_gram2176_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2176_run8_eq : (box17503_13_gram2176_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_13_gram2176_run8 := by decide +kernel

private def box17503_13_gram2176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2176_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram2176_run16 : Option (Grid 11) := box17503_13_gram2176_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2176_run16_eq : (box17503_13_gram2176_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_13_gram2176_run16 := by decide +kernel

private theorem box17503_13_gram2176_run : box17503_13_gram2175_left.bind (run row17503Orientation.signs 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8) = box17503_13_gram2176_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8 box17503_13_gram2176_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_13_gram2176_run8_eq (box17503_13_gram2176_run16_eq))

private def box17503_13_gram2176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2176_run16 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2176_left : Option (Grid 11) := box17503_13_gram2176_leftRows.map Grid.ofRows
private theorem box17503_13_gram2176_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2176_run16 0 0 1 8 (140125040652363) false = box17503_13_gram2176_left := by decide +kernel

private def box17503_13_gram2176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2176_run16 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2176_right : Option (Grid 11) := box17503_13_gram2176_rightRows.map Grid.ofRows
private theorem box17503_13_gram2176_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2176_run16 0 0 1 8 (140125040652363) true = box17503_13_gram2176_right := by decide +kernel

private def box17503_13_gram2177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2176_left.bind (run row17503Orientation.signs 8 0x304140989062603243819081923184a032a021a0213032a8a285918484a140a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_13_gram2177_run0 : Option (Grid 11) := box17503_13_gram2177_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2177_run0_eq : (box17503_13_gram2176_left.bind (run row17503Orientation.signs 8 0x304140989062603243819081923184a032a021a0213032a8a285918484a140a1a3819381a081803182a0)) = box17503_13_gram2177_run0 := by decide +kernel

private def box17503_13_gram2177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2177_run0.bind (run row17503Orientation.signs 8 0x304140989062603243819081923184a032a021a0213032a8a285))).map Grid.toRows)
private def box17503_13_gram2177_run8 : Option (Grid 11) := box17503_13_gram2177_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2177_run8_eq : (box17503_13_gram2177_run0.bind (run row17503Orientation.signs 8 0x304140989062603243819081923184a032a021a0213032a8a285)) = box17503_13_gram2177_run8 := by decide +kernel

private def box17503_13_gram2177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2177_run8.bind (run row17503Orientation.signs 5 0x30414098906260324381))).map Grid.toRows)
private def box17503_13_gram2177_run16 : Option (Grid 11) := box17503_13_gram2177_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2177_run16_eq : (box17503_13_gram2177_run8.bind (run row17503Orientation.signs 5 0x30414098906260324381)) = box17503_13_gram2177_run16 := by decide +kernel

private theorem box17503_13_gram2177_run : box17503_13_gram2176_left.bind (run row17503Orientation.signs 21 0x304140989062603243819081923184a032a021a0213032a8a285918484a140a1a3819381a081803182a0) = box17503_13_gram2177_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x304140989062603243819081923184a032a021a0213032a8a285918484a140a1a3819381a081803182a0 box17503_13_gram2177_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x304140989062603243819081923184a032a021a0213032a8a285 box17503_13_gram2177_run8_eq (box17503_13_gram2177_run16_eq))

def box17503_13_gram2177 : Tree 11 := .close 21 0x304140989062603243819081923184a032a021a0213032a8a285918484a140a1a3819381a081803182a0
private theorem box17503_13_gram2177_checked : box17503_13_gram2177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2176_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2177_run (by decide +kernel)

private def box17503_13_gram2178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2176_right.bind (run row17503Orientation.signs 8 0x934242a121303210a28521a44293923182a03240213093a84298a285a943a981923182a042a093a832a8a285918484a082a0a981a38193814381a08140818031))).map Grid.toRows)
private def box17503_13_gram2178_run0 : Option (Grid 11) := box17503_13_gram2178_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2178_run0_eq : (box17503_13_gram2176_right.bind (run row17503Orientation.signs 8 0x934242a121303210a28521a44293923182a03240213093a84298a285a943a981923182a042a093a832a8a285918484a082a0a981a38193814381a08140818031)) = box17503_13_gram2178_run0 := by decide +kernel

private def box17503_13_gram2178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2178_run0.bind (run row17503Orientation.signs 8 0x934242a121303210a28521a44293923182a03240213093a84298a285a943a981923182a042a093a832a8a285918484a0))).map Grid.toRows)
private def box17503_13_gram2178_run8 : Option (Grid 11) := box17503_13_gram2178_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2178_run8_eq : (box17503_13_gram2178_run0.bind (run row17503Orientation.signs 8 0x934242a121303210a28521a44293923182a03240213093a84298a285a943a981923182a042a093a832a8a285918484a0)) = box17503_13_gram2178_run8 := by decide +kernel

private def box17503_13_gram2178_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2178_run8.bind (run row17503Orientation.signs 8 0x934242a121303210a28521a44293923182a03240213093a84298a285a943a981))).map Grid.toRows)
private def box17503_13_gram2178_run16 : Option (Grid 11) := box17503_13_gram2178_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2178_run16_eq : (box17503_13_gram2178_run8.bind (run row17503Orientation.signs 8 0x934242a121303210a28521a44293923182a03240213093a84298a285a943a981)) = box17503_13_gram2178_run16 := by decide +kernel

private def box17503_13_gram2178_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2178_run16.bind (run row17503Orientation.signs 8 0x934242a121303210a28521a442939231))).map Grid.toRows)
private def box17503_13_gram2178_run24 : Option (Grid 11) := box17503_13_gram2178_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2178_run24_eq : (box17503_13_gram2178_run16.bind (run row17503Orientation.signs 8 0x934242a121303210a28521a442939231)) = box17503_13_gram2178_run24 := by decide +kernel

private theorem box17503_13_gram2178_run : box17503_13_gram2176_right.bind (run row17503Orientation.signs 32 0x934242a121303210a28521a44293923182a03240213093a84298a285a943a981923182a042a093a832a8a285918484a082a0a981a38193814381a08140818031) = box17503_13_gram2178_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x934242a121303210a28521a44293923182a03240213093a84298a285a943a981923182a042a093a832a8a285918484a082a0a981a38193814381a08140818031 box17503_13_gram2178_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x934242a121303210a28521a44293923182a03240213093a84298a285a943a981923182a042a093a832a8a285918484a0 box17503_13_gram2178_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x934242a121303210a28521a44293923182a03240213093a84298a285a943a981 box17503_13_gram2178_run16_eq (box17503_13_gram2178_run24_eq)))

def box17503_13_gram2178 : Tree 11 := .close 32 0x934242a121303210a28521a44293923182a03240213093a84298a285a943a981923182a042a093a832a8a285918484a082a0a981a38193814381a08140818031
private theorem box17503_13_gram2178_checked : box17503_13_gram2178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2176_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2178_run (by decide +kernel)

def box17503_13_gram2176 : Tree 11 := .split 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8 1 8 (140125040652363) box17503_13_gram2177 box17503_13_gram2178
private theorem box17503_13_gram2176_checked : box17503_13_gram2176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2175_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2176_run box17503_13_gram2176_left_eq box17503_13_gram2176_right_eq box17503_13_gram2177_checked box17503_13_gram2178_checked

private def box17503_13_gram2179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2175_right.bind (run row17503Orientation.signs 8 0xa25151a4918484a054a053a851a850a8a285a081))).map Grid.toRows)
private def box17503_13_gram2179_run0 : Option (Grid 11) := box17503_13_gram2179_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2179_run0_eq : (box17503_13_gram2175_right.bind (run row17503Orientation.signs 8 0xa25151a4918484a054a053a851a850a8a285a081)) = box17503_13_gram2179_run0 := by decide +kernel

private def box17503_13_gram2179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2179_run0.bind (run row17503Orientation.signs 2 0xa25151a4))).map Grid.toRows)
private def box17503_13_gram2179_run8 : Option (Grid 11) := box17503_13_gram2179_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2179_run8_eq : (box17503_13_gram2179_run0.bind (run row17503Orientation.signs 2 0xa25151a4)) = box17503_13_gram2179_run8 := by decide +kernel

private theorem box17503_13_gram2179_run : box17503_13_gram2175_right.bind (run row17503Orientation.signs 10 0xa25151a4918484a054a053a851a850a8a285a081) = box17503_13_gram2179_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa25151a4918484a054a053a851a850a8a285a081 box17503_13_gram2179_run0_eq (box17503_13_gram2179_run8_eq)

private def box17503_13_gram2179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2179_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2179_left : Option (Grid 11) := box17503_13_gram2179_leftRows.map Grid.ofRows
private theorem box17503_13_gram2179_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2179_run8 0 0 1 8 (140125040652363) false = box17503_13_gram2179_left := by decide +kernel

private def box17503_13_gram2179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2179_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2179_right : Option (Grid 11) := box17503_13_gram2179_rightRows.map Grid.ofRows
private theorem box17503_13_gram2179_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2179_run8 0 0 1 8 (140125040652363) true = box17503_13_gram2179_right := by decide +kernel

private def box17503_13_gram2180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2179_left.bind (run row17503Orientation.signs 8 0x90626032329192312130321093a890a891842193a94384a032a021a0a3804310328591a440a1a9819381a0819081803182a0))).map Grid.toRows)
private def box17503_13_gram2180_run0 : Option (Grid 11) := box17503_13_gram2180_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2180_run0_eq : (box17503_13_gram2179_left.bind (run row17503Orientation.signs 8 0x90626032329192312130321093a890a891842193a94384a032a021a0a3804310328591a440a1a9819381a0819081803182a0)) = box17503_13_gram2180_run0 := by decide +kernel

private def box17503_13_gram2180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2180_run0.bind (run row17503Orientation.signs 8 0x90626032329192312130321093a890a891842193a94384a032a021a0a38043103285))).map Grid.toRows)
private def box17503_13_gram2180_run8 : Option (Grid 11) := box17503_13_gram2180_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2180_run8_eq : (box17503_13_gram2180_run0.bind (run row17503Orientation.signs 8 0x90626032329192312130321093a890a891842193a94384a032a021a0a38043103285)) = box17503_13_gram2180_run8 := by decide +kernel

private def box17503_13_gram2180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2180_run8.bind (run row17503Orientation.signs 8 0x90626032329192312130321093a890a89184))).map Grid.toRows)
private def box17503_13_gram2180_run16 : Option (Grid 11) := box17503_13_gram2180_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2180_run16_eq : (box17503_13_gram2180_run8.bind (run row17503Orientation.signs 8 0x90626032329192312130321093a890a89184)) = box17503_13_gram2180_run16 := by decide +kernel

private def box17503_13_gram2180_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2180_run16.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_13_gram2180_run24 : Option (Grid 11) := box17503_13_gram2180_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2180_run24_eq : (box17503_13_gram2180_run16.bind (run row17503Orientation.signs 1 0x9062)) = box17503_13_gram2180_run24 := by decide +kernel

private theorem box17503_13_gram2180_run : box17503_13_gram2179_left.bind (run row17503Orientation.signs 25 0x90626032329192312130321093a890a891842193a94384a032a021a0a3804310328591a440a1a9819381a0819081803182a0) = box17503_13_gram2180_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x90626032329192312130321093a890a891842193a94384a032a021a0a3804310328591a440a1a9819381a0819081803182a0 box17503_13_gram2180_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x90626032329192312130321093a890a891842193a94384a032a021a0a38043103285 box17503_13_gram2180_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x90626032329192312130321093a890a89184 box17503_13_gram2180_run16_eq (box17503_13_gram2180_run24_eq)))

def box17503_13_gram2180 : Tree 11 := .close 25 0x90626032329192312130321093a890a891842193a94384a032a021a0a3804310328591a440a1a9819381a0819081803182a0
private theorem box17503_13_gram2180_checked : box17503_13_gram2180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2179_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2180_run (by decide +kernel)

private def box17503_13_gram2181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2179_right.bind (run row17503Orientation.signs 8 0x906292312130321060542193659295819231903154a032a0213032109184a251403184a021a095a893a851a850a8a943a981a38193814381a0818031))).map Grid.toRows)
private def box17503_13_gram2181_run0 : Option (Grid 11) := box17503_13_gram2181_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2181_run0_eq : (box17503_13_gram2179_right.bind (run row17503Orientation.signs 8 0x906292312130321060542193659295819231903154a032a0213032109184a251403184a021a095a893a851a850a8a943a981a38193814381a0818031)) = box17503_13_gram2181_run0 := by decide +kernel

private def box17503_13_gram2181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2181_run0.bind (run row17503Orientation.signs 8 0x906292312130321060542193659295819231903154a032a0213032109184a251403184a021a095a893a851a8))).map Grid.toRows)
private def box17503_13_gram2181_run8 : Option (Grid 11) := box17503_13_gram2181_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2181_run8_eq : (box17503_13_gram2181_run0.bind (run row17503Orientation.signs 8 0x906292312130321060542193659295819231903154a032a0213032109184a251403184a021a095a893a851a8)) = box17503_13_gram2181_run8 := by decide +kernel

private def box17503_13_gram2181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2181_run8.bind (run row17503Orientation.signs 8 0x906292312130321060542193659295819231903154a032a021303210))).map Grid.toRows)
private def box17503_13_gram2181_run16 : Option (Grid 11) := box17503_13_gram2181_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2181_run16_eq : (box17503_13_gram2181_run8.bind (run row17503Orientation.signs 8 0x906292312130321060542193659295819231903154a032a021303210)) = box17503_13_gram2181_run16 := by decide +kernel

private def box17503_13_gram2181_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2181_run16.bind (run row17503Orientation.signs 6 0x906292312130321060542193))).map Grid.toRows)
private def box17503_13_gram2181_run24 : Option (Grid 11) := box17503_13_gram2181_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2181_run24_eq : (box17503_13_gram2181_run16.bind (run row17503Orientation.signs 6 0x906292312130321060542193)) = box17503_13_gram2181_run24 := by decide +kernel

private theorem box17503_13_gram2181_run : box17503_13_gram2179_right.bind (run row17503Orientation.signs 30 0x906292312130321060542193659295819231903154a032a0213032109184a251403184a021a095a893a851a850a8a943a981a38193814381a0818031) = box17503_13_gram2181_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x906292312130321060542193659295819231903154a032a0213032109184a251403184a021a095a893a851a850a8a943a981a38193814381a0818031 box17503_13_gram2181_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x906292312130321060542193659295819231903154a032a0213032109184a251403184a021a095a893a851a8 box17503_13_gram2181_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x906292312130321060542193659295819231903154a032a021303210 box17503_13_gram2181_run16_eq (box17503_13_gram2181_run24_eq)))

def box17503_13_gram2181 : Tree 11 := .close 30 0x906292312130321060542193659295819231903154a032a0213032109184a251403184a021a095a893a851a850a8a943a981a38193814381a0818031
private theorem box17503_13_gram2181_checked : box17503_13_gram2181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2179_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2181_run (by decide +kernel)

def box17503_13_gram2179 : Tree 11 := .split 10 0xa25151a4918484a054a053a851a850a8a285a081 1 8 (140125040652363) box17503_13_gram2180 box17503_13_gram2181
private theorem box17503_13_gram2179_checked : box17503_13_gram2179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2175_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2179_run box17503_13_gram2179_left_eq box17503_13_gram2179_right_eq box17503_13_gram2180_checked box17503_13_gram2181_checked

def box17503_13_gram2175 : Tree 11 := .split 5 0x918484a051a440a1a081 8 10 (-14568752610478) box17503_13_gram2176 box17503_13_gram2179
private theorem box17503_13_gram2175_checked : box17503_13_gram2175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2174_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2175_run box17503_13_gram2175_left_eq box17503_13_gram2175_right_eq box17503_13_gram2176_checked box17503_13_gram2179_checked

private def box17503_13_gram2182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2174_right.bind (run row17503Orientation.signs 4 0x51a454a151a4a041))).map Grid.toRows)
private def box17503_13_gram2182_run0 : Option (Grid 11) := box17503_13_gram2182_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2182_run0_eq : (box17503_13_gram2174_right.bind (run row17503Orientation.signs 4 0x51a454a151a4a041)) = box17503_13_gram2182_run0 := by decide +kernel

private theorem box17503_13_gram2182_run : box17503_13_gram2174_right.bind (run row17503Orientation.signs 4 0x51a454a151a4a041) = box17503_13_gram2182_run0 :=
  box17503_13_gram2182_run0_eq

private def box17503_13_gram2182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2182_run0 0 0 8 10 (-14568752610478) false).map Grid.toRows)
private def box17503_13_gram2182_left : Option (Grid 11) := box17503_13_gram2182_leftRows.map Grid.ofRows
private theorem box17503_13_gram2182_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2182_run0 0 0 8 10 (-14568752610478) false = box17503_13_gram2182_left := by decide +kernel

private def box17503_13_gram2182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2182_run0 0 0 8 10 (-14568752610478) true).map Grid.toRows)
private def box17503_13_gram2182_right : Option (Grid 11) := box17503_13_gram2182_rightRows.map Grid.ofRows
private theorem box17503_13_gram2182_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2182_run0 0 0 8 10 (-14568752610478) true = box17503_13_gram2182_right := by decide +kernel

private def box17503_13_gram2183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2182_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_13_gram2183_run0 : Option (Grid 11) := box17503_13_gram2183_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2183_run0_eq : (box17503_13_gram2182_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8)) = box17503_13_gram2183_run0 := by decide +kernel

private def box17503_13_gram2183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2183_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram2183_run8 : Option (Grid 11) := box17503_13_gram2183_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2183_run8_eq : (box17503_13_gram2183_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_13_gram2183_run8 := by decide +kernel

private def box17503_13_gram2183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2183_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram2183_run16 : Option (Grid 11) := box17503_13_gram2183_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2183_run16_eq : (box17503_13_gram2183_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_13_gram2183_run16 := by decide +kernel

private theorem box17503_13_gram2183_run : box17503_13_gram2182_left.bind (run row17503Orientation.signs 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8) = box17503_13_gram2183_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8 box17503_13_gram2183_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_13_gram2183_run8_eq (box17503_13_gram2183_run16_eq))

private def box17503_13_gram2183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2183_run16 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2183_left : Option (Grid 11) := box17503_13_gram2183_leftRows.map Grid.ofRows
private theorem box17503_13_gram2183_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2183_run16 0 0 1 8 (140125040652363) false = box17503_13_gram2183_left := by decide +kernel

private def box17503_13_gram2183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2183_run16 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2183_right : Option (Grid 11) := box17503_13_gram2183_rightRows.map Grid.ofRows
private theorem box17503_13_gram2183_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2183_run16 0 0 1 8 (140125040652363) true = box17503_13_gram2183_right := by decide +kernel

private def box17503_13_gram2184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2183_left.bind (run row17503Orientation.signs 8 0x321021a432944293923142a021a0431093a84298a28592a3a943a9819381438182a032a0918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2184_run0 : Option (Grid 11) := box17503_13_gram2184_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2184_run0_eq : (box17503_13_gram2183_left.bind (run row17503Orientation.signs 8 0x321021a432944293923142a021a0431093a84298a28592a3a943a9819381438182a032a0918484a140a1a381a0818031)) = box17503_13_gram2184_run0 := by decide +kernel

private def box17503_13_gram2184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2184_run0.bind (run row17503Orientation.signs 8 0x321021a432944293923142a021a0431093a84298a28592a3a943a98193814381))).map Grid.toRows)
private def box17503_13_gram2184_run8 : Option (Grid 11) := box17503_13_gram2184_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2184_run8_eq : (box17503_13_gram2184_run0.bind (run row17503Orientation.signs 8 0x321021a432944293923142a021a0431093a84298a28592a3a943a98193814381)) = box17503_13_gram2184_run8 := by decide +kernel

private def box17503_13_gram2184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2184_run8.bind (run row17503Orientation.signs 8 0x321021a432944293923142a021a04310))).map Grid.toRows)
private def box17503_13_gram2184_run16 : Option (Grid 11) := box17503_13_gram2184_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2184_run16_eq : (box17503_13_gram2184_run8.bind (run row17503Orientation.signs 8 0x321021a432944293923142a021a04310)) = box17503_13_gram2184_run16 := by decide +kernel

private theorem box17503_13_gram2184_run : box17503_13_gram2183_left.bind (run row17503Orientation.signs 24 0x321021a432944293923142a021a0431093a84298a28592a3a943a9819381438182a032a0918484a140a1a381a0818031) = box17503_13_gram2184_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x321021a432944293923142a021a0431093a84298a28592a3a943a9819381438182a032a0918484a140a1a381a0818031 box17503_13_gram2184_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x321021a432944293923142a021a0431093a84298a28592a3a943a98193814381 box17503_13_gram2184_run8_eq (box17503_13_gram2184_run16_eq))

def box17503_13_gram2184 : Tree 11 := .close 24 0x321021a432944293923142a021a0431093a84298a28592a3a943a9819381438182a032a0918484a140a1a381a0818031
private theorem box17503_13_gram2184_checked : box17503_13_gram2184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2183_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2184_run (by decide +kernel)

private def box17503_13_gram2185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2183_right.bind (run row17503Orientation.signs 8 0x934242a143212130321021a44293213092a832a84298a28582a0a28582a042a093a8a2859285a943954354a1a98193814381408182a053a851a8a285918484a1a381a081803182a0))).map Grid.toRows)
private def box17503_13_gram2185_run0 : Option (Grid 11) := box17503_13_gram2185_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2185_run0_eq : (box17503_13_gram2183_right.bind (run row17503Orientation.signs 8 0x934242a143212130321021a44293213092a832a84298a28582a0a28582a042a093a8a2859285a943954354a1a98193814381408182a053a851a8a285918484a1a381a081803182a0)) = box17503_13_gram2185_run0 := by decide +kernel

private def box17503_13_gram2185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2185_run0.bind (run row17503Orientation.signs 8 0x934242a143212130321021a44293213092a832a84298a28582a0a28582a042a093a8a2859285a943954354a1a98193814381408182a053a8))).map Grid.toRows)
private def box17503_13_gram2185_run8 : Option (Grid 11) := box17503_13_gram2185_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2185_run8_eq : (box17503_13_gram2185_run0.bind (run row17503Orientation.signs 8 0x934242a143212130321021a44293213092a832a84298a28582a0a28582a042a093a8a2859285a943954354a1a98193814381408182a053a8)) = box17503_13_gram2185_run8 := by decide +kernel

private def box17503_13_gram2185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2185_run8.bind (run row17503Orientation.signs 8 0x934242a143212130321021a44293213092a832a84298a28582a0a28582a042a093a8a2859285a943))).map Grid.toRows)
private def box17503_13_gram2185_run16 : Option (Grid 11) := box17503_13_gram2185_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2185_run16_eq : (box17503_13_gram2185_run8.bind (run row17503Orientation.signs 8 0x934242a143212130321021a44293213092a832a84298a28582a0a28582a042a093a8a2859285a943)) = box17503_13_gram2185_run16 := by decide +kernel

private def box17503_13_gram2185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2185_run16.bind (run row17503Orientation.signs 8 0x934242a143212130321021a44293213092a832a84298a285))).map Grid.toRows)
private def box17503_13_gram2185_run24 : Option (Grid 11) := box17503_13_gram2185_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2185_run24_eq : (box17503_13_gram2185_run16.bind (run row17503Orientation.signs 8 0x934242a143212130321021a44293213092a832a84298a285)) = box17503_13_gram2185_run24 := by decide +kernel

private def box17503_13_gram2185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2185_run24.bind (run row17503Orientation.signs 4 0x934242a143212130))).map Grid.toRows)
private def box17503_13_gram2185_run32 : Option (Grid 11) := box17503_13_gram2185_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2185_run32_eq : (box17503_13_gram2185_run24.bind (run row17503Orientation.signs 4 0x934242a143212130)) = box17503_13_gram2185_run32 := by decide +kernel

private theorem box17503_13_gram2185_run : box17503_13_gram2183_right.bind (run row17503Orientation.signs 36 0x934242a143212130321021a44293213092a832a84298a28582a0a28582a042a093a8a2859285a943954354a1a98193814381408182a053a851a8a285918484a1a381a081803182a0) = box17503_13_gram2185_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x934242a143212130321021a44293213092a832a84298a28582a0a28582a042a093a8a2859285a943954354a1a98193814381408182a053a851a8a285918484a1a381a081803182a0 box17503_13_gram2185_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x934242a143212130321021a44293213092a832a84298a28582a0a28582a042a093a8a2859285a943954354a1a98193814381408182a053a8 box17503_13_gram2185_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x934242a143212130321021a44293213092a832a84298a28582a0a28582a042a093a8a2859285a943 box17503_13_gram2185_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x934242a143212130321021a44293213092a832a84298a285 box17503_13_gram2185_run24_eq (box17503_13_gram2185_run32_eq))))

def box17503_13_gram2185 : Tree 11 := .close 36 0x934242a143212130321021a44293213092a832a84298a28582a0a28582a042a093a8a2859285a943954354a1a98193814381408182a053a851a8a285918484a1a381a081803182a0
private theorem box17503_13_gram2185_checked : box17503_13_gram2185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2183_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2185_run (by decide +kernel)

def box17503_13_gram2183 : Tree 11 := .split 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8 1 8 (140125040652363) box17503_13_gram2184 box17503_13_gram2185
private theorem box17503_13_gram2183_checked : box17503_13_gram2183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2182_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2183_run box17503_13_gram2183_left_eq box17503_13_gram2183_right_eq box17503_13_gram2184_checked box17503_13_gram2185_checked

private def box17503_13_gram2186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2182_right.bind (run row17503Orientation.signs 8 0x328582a0a2512130328582a0a2512130328582a051a454a1a25151a4918454a184a053a851a8a28540a1a081))).map Grid.toRows)
private def box17503_13_gram2186_run0 : Option (Grid 11) := box17503_13_gram2186_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2186_run0_eq : (box17503_13_gram2182_right.bind (run row17503Orientation.signs 8 0x328582a0a2512130328582a0a2512130328582a051a454a1a25151a4918454a184a053a851a8a28540a1a081)) = box17503_13_gram2186_run0 := by decide +kernel

private def box17503_13_gram2186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2186_run0.bind (run row17503Orientation.signs 8 0x328582a0a2512130328582a0a2512130328582a051a454a1a25151a4))).map Grid.toRows)
private def box17503_13_gram2186_run8 : Option (Grid 11) := box17503_13_gram2186_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2186_run8_eq : (box17503_13_gram2186_run0.bind (run row17503Orientation.signs 8 0x328582a0a2512130328582a0a2512130328582a051a454a1a25151a4)) = box17503_13_gram2186_run8 := by decide +kernel

private def box17503_13_gram2186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2186_run8.bind (run row17503Orientation.signs 6 0x328582a0a2512130328582a0))).map Grid.toRows)
private def box17503_13_gram2186_run16 : Option (Grid 11) := box17503_13_gram2186_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2186_run16_eq : (box17503_13_gram2186_run8.bind (run row17503Orientation.signs 6 0x328582a0a2512130328582a0)) = box17503_13_gram2186_run16 := by decide +kernel

private theorem box17503_13_gram2186_run : box17503_13_gram2182_right.bind (run row17503Orientation.signs 22 0x328582a0a2512130328582a0a2512130328582a051a454a1a25151a4918454a184a053a851a8a28540a1a081) = box17503_13_gram2186_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x328582a0a2512130328582a0a2512130328582a051a454a1a25151a4918454a184a053a851a8a28540a1a081 box17503_13_gram2186_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x328582a0a2512130328582a0a2512130328582a051a454a1a25151a4 box17503_13_gram2186_run8_eq (box17503_13_gram2186_run16_eq))

private def box17503_13_gram2186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2186_run16 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram2186_left : Option (Grid 11) := box17503_13_gram2186_leftRows.map Grid.ofRows
private theorem box17503_13_gram2186_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2186_run16 0 0 1 8 (140125040652363) false = box17503_13_gram2186_left := by decide +kernel

private def box17503_13_gram2186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2186_run16 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram2186_right : Option (Grid 11) := box17503_13_gram2186_rightRows.map Grid.ofRows
private theorem box17503_13_gram2186_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2186_run16 0 0 1 8 (140125040652363) true = box17503_13_gram2186_right := by decide +kernel

private def box17503_13_gram2187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2186_left.bind (run row17503Orientation.signs 8 0x6073639260929062603292312130321093a890a870a891842193a943a9819381908184a032a021a0a3804310918487a384a140a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2187_run0 : Option (Grid 11) := box17503_13_gram2187_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2187_run0_eq : (box17503_13_gram2186_left.bind (run row17503Orientation.signs 8 0x6073639260929062603292312130321093a890a870a891842193a943a9819381908184a032a021a0a3804310918487a384a140a1a381a0818031)) = box17503_13_gram2187_run0 := by decide +kernel

private def box17503_13_gram2187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2187_run0.bind (run row17503Orientation.signs 8 0x6073639260929062603292312130321093a890a870a891842193a943a9819381908184a032a021a0a380))).map Grid.toRows)
private def box17503_13_gram2187_run8 : Option (Grid 11) := box17503_13_gram2187_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2187_run8_eq : (box17503_13_gram2187_run0.bind (run row17503Orientation.signs 8 0x6073639260929062603292312130321093a890a870a891842193a943a9819381908184a032a021a0a380)) = box17503_13_gram2187_run8 := by decide +kernel

private def box17503_13_gram2187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2187_run8.bind (run row17503Orientation.signs 8 0x6073639260929062603292312130321093a890a870a891842193))).map Grid.toRows)
private def box17503_13_gram2187_run16 : Option (Grid 11) := box17503_13_gram2187_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2187_run16_eq : (box17503_13_gram2187_run8.bind (run row17503Orientation.signs 8 0x6073639260929062603292312130321093a890a870a891842193)) = box17503_13_gram2187_run16 := by decide +kernel

private def box17503_13_gram2187_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2187_run16.bind (run row17503Orientation.signs 5 0x60736392609290626032))).map Grid.toRows)
private def box17503_13_gram2187_run24 : Option (Grid 11) := box17503_13_gram2187_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2187_run24_eq : (box17503_13_gram2187_run16.bind (run row17503Orientation.signs 5 0x60736392609290626032)) = box17503_13_gram2187_run24 := by decide +kernel

private theorem box17503_13_gram2187_run : box17503_13_gram2186_left.bind (run row17503Orientation.signs 29 0x6073639260929062603292312130321093a890a870a891842193a943a9819381908184a032a021a0a3804310918487a384a140a1a381a0818031) = box17503_13_gram2187_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x6073639260929062603292312130321093a890a870a891842193a943a9819381908184a032a021a0a3804310918487a384a140a1a381a0818031 box17503_13_gram2187_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x6073639260929062603292312130321093a890a870a891842193a943a9819381908184a032a021a0a380 box17503_13_gram2187_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x6073639260929062603292312130321093a890a870a891842193 box17503_13_gram2187_run16_eq (box17503_13_gram2187_run24_eq)))

def box17503_13_gram2187 : Tree 11 := .close 29 0x6073639260929062603292312130321093a890a870a891842193a943a9819381908184a032a021a0a3804310918487a384a140a1a381a0818031
private theorem box17503_13_gram2187_checked : box17503_13_gram2187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2186_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2187_run (by decide +kernel)

private def box17503_13_gram2188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2186_right.bind (run row17503Orientation.signs 8 0x906260323210219363929231213032109184219384a032a093a890a89184a94384a1a981a38193814381a0819081a25180312130))).map Grid.toRows)
private def box17503_13_gram2188_run0 : Option (Grid 11) := box17503_13_gram2188_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2188_run0_eq : (box17503_13_gram2186_right.bind (run row17503Orientation.signs 8 0x906260323210219363929231213032109184219384a032a093a890a89184a94384a1a981a38193814381a0819081a25180312130)) = box17503_13_gram2188_run0 := by decide +kernel

private def box17503_13_gram2188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2188_run0.bind (run row17503Orientation.signs 8 0x906260323210219363929231213032109184219384a032a093a890a89184a94384a1a981))).map Grid.toRows)
private def box17503_13_gram2188_run8 : Option (Grid 11) := box17503_13_gram2188_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2188_run8_eq : (box17503_13_gram2188_run0.bind (run row17503Orientation.signs 8 0x906260323210219363929231213032109184219384a032a093a890a89184a94384a1a981)) = box17503_13_gram2188_run8 := by decide +kernel

private def box17503_13_gram2188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2188_run8.bind (run row17503Orientation.signs 8 0x9062603232102193639292312130321091842193))).map Grid.toRows)
private def box17503_13_gram2188_run16 : Option (Grid 11) := box17503_13_gram2188_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2188_run16_eq : (box17503_13_gram2188_run8.bind (run row17503Orientation.signs 8 0x9062603232102193639292312130321091842193)) = box17503_13_gram2188_run16 := by decide +kernel

private def box17503_13_gram2188_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2188_run16.bind (run row17503Orientation.signs 2 0x90626032))).map Grid.toRows)
private def box17503_13_gram2188_run24 : Option (Grid 11) := box17503_13_gram2188_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2188_run24_eq : (box17503_13_gram2188_run16.bind (run row17503Orientation.signs 2 0x90626032)) = box17503_13_gram2188_run24 := by decide +kernel

private theorem box17503_13_gram2188_run : box17503_13_gram2186_right.bind (run row17503Orientation.signs 26 0x906260323210219363929231213032109184219384a032a093a890a89184a94384a1a981a38193814381a0819081a25180312130) = box17503_13_gram2188_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x906260323210219363929231213032109184219384a032a093a890a89184a94384a1a981a38193814381a0819081a25180312130 box17503_13_gram2188_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x906260323210219363929231213032109184219384a032a093a890a89184a94384a1a981 box17503_13_gram2188_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9062603232102193639292312130321091842193 box17503_13_gram2188_run16_eq (box17503_13_gram2188_run24_eq)))

def box17503_13_gram2188 : Tree 11 := .close 26 0x906260323210219363929231213032109184219384a032a093a890a89184a94384a1a981a38193814381a0819081a25180312130
private theorem box17503_13_gram2188_checked : box17503_13_gram2188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2186_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2188_run (by decide +kernel)

def box17503_13_gram2186 : Tree 11 := .split 22 0x328582a0a2512130328582a0a2512130328582a051a454a1a25151a4918454a184a053a851a8a28540a1a081 1 8 (140125040652363) box17503_13_gram2187 box17503_13_gram2188
private theorem box17503_13_gram2186_checked : box17503_13_gram2186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2182_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2186_run box17503_13_gram2186_left_eq box17503_13_gram2186_right_eq box17503_13_gram2187_checked box17503_13_gram2188_checked

def box17503_13_gram2182 : Tree 11 := .split 4 0x51a454a151a4a041 8 10 (-14568752610478) box17503_13_gram2183 box17503_13_gram2186
private theorem box17503_13_gram2182_checked : box17503_13_gram2182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2174_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2182_run box17503_13_gram2182_left_eq box17503_13_gram2182_right_eq box17503_13_gram2183_checked box17503_13_gram2186_checked

def box17503_13_gram2174 : Tree 11 := .split 2 0xa0818031 1 10 (163102426405524) box17503_13_gram2175 box17503_13_gram2182
private theorem box17503_13_gram2174_checked : box17503_13_gram2174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2168_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2174_run box17503_13_gram2174_left_eq box17503_13_gram2174_right_eq box17503_13_gram2175_checked box17503_13_gram2182_checked

def box17503_13_gram2168 : Tree 11 := .split 1 0xa285 1 8 (128102879811978) box17503_13_gram2169 box17503_13_gram2174
theorem box17503_13_gram2168_checked : box17503_13_gram2168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2146_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2168_run box17503_13_gram2168_left_eq box17503_13_gram2168_right_eq box17503_13_gram2169_checked box17503_13_gram2174_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
