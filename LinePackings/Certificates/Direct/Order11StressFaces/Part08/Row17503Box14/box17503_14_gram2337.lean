module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram2337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2336_left.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
private def box17503_14_gram2337_run0 : Option (Grid 11) := box17503_14_gram2337_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2337_run0_eq : (box17503_14_gram2336_left.bind (run row17503Orientation.signs 1 0xa083)) = box17503_14_gram2337_run0 := by decide +kernel

private theorem box17503_14_gram2337_run : box17503_14_gram2336_left.bind (run row17503Orientation.signs 1 0xa083) = box17503_14_gram2337_run0 :=
  box17503_14_gram2337_run0_eq

private def box17503_14_gram2337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2337_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram2337_left : Option (Grid 11) := box17503_14_gram2337_leftRows.map Grid.ofRows
private theorem box17503_14_gram2337_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2337_run0 0 0 1 8 (128795131357800) false = box17503_14_gram2337_left := by decide +kernel

private def box17503_14_gram2337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2337_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram2337_right : Option (Grid 11) := box17503_14_gram2337_rightRows.map Grid.ofRows
private theorem box17503_14_gram2337_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2337_run0 0 0 1 8 (128795131357800) true = box17503_14_gram2337_right := by decide +kernel

private def box17503_14_gram2338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2337_left.bind (run row17503Orientation.signs 6 0x9041918484a040a1a0818031))).map Grid.toRows)
private def box17503_14_gram2338_run0 : Option (Grid 11) := box17503_14_gram2338_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2338_run0_eq : (box17503_14_gram2337_left.bind (run row17503Orientation.signs 6 0x9041918484a040a1a0818031)) = box17503_14_gram2338_run0 := by decide +kernel

private theorem box17503_14_gram2338_run : box17503_14_gram2337_left.bind (run row17503Orientation.signs 6 0x9041918484a040a1a0818031) = box17503_14_gram2338_run0 :=
  box17503_14_gram2338_run0_eq

private def box17503_14_gram2338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2338_run0 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram2338_left : Option (Grid 11) := box17503_14_gram2338_leftRows.map Grid.ofRows
private theorem box17503_14_gram2338_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2338_run0 0 0 1 10 (163680793849423) false = box17503_14_gram2338_left := by decide +kernel

private def box17503_14_gram2338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2338_run0 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram2338_right : Option (Grid 11) := box17503_14_gram2338_rightRows.map Grid.ofRows
private theorem box17503_14_gram2338_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2338_run0 0 0 1 10 (163680793849423) true = box17503_14_gram2338_right := by decide +kernel

private def box17503_14_gram2339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2338_left.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a09180324043104298a28590529231403182a042a021a09580324043104298a285958293819081923182a042a032a021a0a28582a0a28582a0a28591849381438184a082a0a250a31050a840a1a081))).map Grid.toRows)
private def box17503_14_gram2339_run0 : Option (Grid 11) := box17503_14_gram2339_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2339_run0_eq : (box17503_14_gram2338_left.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a09180324043104298a28590529231403182a042a021a09580324043104298a285958293819081923182a042a032a021a0a28582a0a28582a0a28591849381438184a082a0a250a31050a840a1a081)) = box17503_14_gram2339_run0 := by decide +kernel

private def box17503_14_gram2339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2339_run0.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a09180324043104298a28590529231403182a042a021a09580324043104298a285958293819081923182a042a032a021a0a28582a0a28582a0a28591849381))).map Grid.toRows)
private def box17503_14_gram2339_run8 : Option (Grid 11) := box17503_14_gram2339_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2339_run8_eq : (box17503_14_gram2339_run0.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a09180324043104298a28590529231403182a042a021a09580324043104298a285958293819081923182a042a032a021a0a28582a0a28582a0a28591849381)) = box17503_14_gram2339_run8 := by decide +kernel

private def box17503_14_gram2339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2339_run8.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a09180324043104298a28590529231403182a042a021a09580324043104298a285958293819081923182a042a032a0))).map Grid.toRows)
private def box17503_14_gram2339_run16 : Option (Grid 11) := box17503_14_gram2339_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2339_run16_eq : (box17503_14_gram2339_run8.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a09180324043104298a28590529231403182a042a021a09580324043104298a285958293819081923182a042a032a0)) = box17503_14_gram2339_run16 := by decide +kernel

private def box17503_14_gram2339_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2339_run16.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a09180324043104298a28590529231403182a042a021a09580324043104298))).map Grid.toRows)
private def box17503_14_gram2339_run24 : Option (Grid 11) := box17503_14_gram2339_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2339_run24_eq : (box17503_14_gram2339_run16.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a09180324043104298a28590529231403182a042a021a09580324043104298)) = box17503_14_gram2339_run24 := by decide +kernel

private def box17503_14_gram2339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2339_run24.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a09180324043104298a28590529231))).map Grid.toRows)
private def box17503_14_gram2339_run32 : Option (Grid 11) := box17503_14_gram2339_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2339_run32_eq : (box17503_14_gram2339_run24.bind (run row17503Orientation.signs 8 0x312021a4329442939381923142a09180324043104298a28590529231)) = box17503_14_gram2339_run32 := by decide +kernel

private def box17503_14_gram2339_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2339_run32.bind (run row17503Orientation.signs 6 0x312021a43294429393819231))).map Grid.toRows)
private def box17503_14_gram2339_run40 : Option (Grid 11) := box17503_14_gram2339_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2339_run40_eq : (box17503_14_gram2339_run32.bind (run row17503Orientation.signs 6 0x312021a43294429393819231)) = box17503_14_gram2339_run40 := by decide +kernel

private theorem box17503_14_gram2339_run : box17503_14_gram2338_left.bind (run row17503Orientation.signs 46 0x312021a4329442939381923142a09180324043104298a28590529231403182a042a021a09580324043104298a285958293819081923182a042a032a021a0a28582a0a28582a0a28591849381438184a082a0a250a31050a840a1a081) = box17503_14_gram2339_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x312021a4329442939381923142a09180324043104298a28590529231403182a042a021a09580324043104298a285958293819081923182a042a032a021a0a28582a0a28582a0a28591849381438184a082a0a250a31050a840a1a081 box17503_14_gram2339_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x312021a4329442939381923142a09180324043104298a28590529231403182a042a021a09580324043104298a285958293819081923182a042a032a021a0a28582a0a28582a0a28591849381 box17503_14_gram2339_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x312021a4329442939381923142a09180324043104298a28590529231403182a042a021a09580324043104298a285958293819081923182a042a032a0 box17503_14_gram2339_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x312021a4329442939381923142a09180324043104298a28590529231403182a042a021a09580324043104298 box17503_14_gram2339_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a4329442939381923142a09180324043104298a28590529231 box17503_14_gram2339_run32_eq (box17503_14_gram2339_run40_eq)))))

def box17503_14_gram2339 : Tree 11 := .close 46 0x312021a4329442939381923142a09180324043104298a28590529231403182a042a021a09580324043104298a285958293819081923182a042a032a021a0a28582a0a28582a0a28591849381438184a082a0a250a31050a840a1a081
private theorem box17503_14_gram2339_checked : box17503_14_gram2339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2338_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2339_run (by decide +kernel)

private def box17503_14_gram2340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2338_right.bind (run row17503Orientation.signs 8 0x90529582924342a032a84298a28582a0a28582a0a285928582a0a28582a0a28582a09580a2859381908182a0a2859184438184a082a0a310431050a840a1a041))).map Grid.toRows)
private def box17503_14_gram2340_run0 : Option (Grid 11) := box17503_14_gram2340_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2340_run0_eq : (box17503_14_gram2338_right.bind (run row17503Orientation.signs 8 0x90529582924342a032a84298a28582a0a28582a0a285928582a0a28582a0a28582a09580a2859381908182a0a2859184438184a082a0a310431050a840a1a041)) = box17503_14_gram2340_run0 := by decide +kernel

private def box17503_14_gram2340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2340_run0.bind (run row17503Orientation.signs 8 0x90529582924342a032a84298a28582a0a28582a0a285928582a0a28582a0a28582a09580a2859381908182a0a2859184))).map Grid.toRows)
private def box17503_14_gram2340_run8 : Option (Grid 11) := box17503_14_gram2340_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2340_run8_eq : (box17503_14_gram2340_run0.bind (run row17503Orientation.signs 8 0x90529582924342a032a84298a28582a0a28582a0a285928582a0a28582a0a28582a09580a2859381908182a0a2859184)) = box17503_14_gram2340_run8 := by decide +kernel

private def box17503_14_gram2340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2340_run8.bind (run row17503Orientation.signs 8 0x90529582924342a032a84298a28582a0a28582a0a285928582a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram2340_run16 : Option (Grid 11) := box17503_14_gram2340_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2340_run16_eq : (box17503_14_gram2340_run8.bind (run row17503Orientation.signs 8 0x90529582924342a032a84298a28582a0a28582a0a285928582a0a28582a0a285)) = box17503_14_gram2340_run16 := by decide +kernel

private def box17503_14_gram2340_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2340_run16.bind (run row17503Orientation.signs 8 0x90529582924342a032a84298a28582a0))).map Grid.toRows)
private def box17503_14_gram2340_run24 : Option (Grid 11) := box17503_14_gram2340_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2340_run24_eq : (box17503_14_gram2340_run16.bind (run row17503Orientation.signs 8 0x90529582924342a032a84298a28582a0)) = box17503_14_gram2340_run24 := by decide +kernel

private theorem box17503_14_gram2340_run : box17503_14_gram2338_right.bind (run row17503Orientation.signs 32 0x90529582924342a032a84298a28582a0a28582a0a285928582a0a28582a0a28582a09580a2859381908182a0a2859184438184a082a0a310431050a840a1a041) = box17503_14_gram2340_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x90529582924342a032a84298a28582a0a28582a0a285928582a0a28582a0a28582a09580a2859381908182a0a2859184438184a082a0a310431050a840a1a041 box17503_14_gram2340_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x90529582924342a032a84298a28582a0a28582a0a285928582a0a28582a0a28582a09580a2859381908182a0a2859184 box17503_14_gram2340_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x90529582924342a032a84298a28582a0a28582a0a285928582a0a28582a0a285 box17503_14_gram2340_run16_eq (box17503_14_gram2340_run24_eq)))

private def box17503_14_gram2340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2340_run24 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram2340_left : Option (Grid 11) := box17503_14_gram2340_leftRows.map Grid.ofRows
private theorem box17503_14_gram2340_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2340_run24 0 0 8 10 (-40397740279893) false = box17503_14_gram2340_left := by decide +kernel

private def box17503_14_gram2340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2340_run24 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram2340_right : Option (Grid 11) := box17503_14_gram2340_rightRows.map Grid.ofRows
private theorem box17503_14_gram2340_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2340_run24 0 0 8 10 (-40397740279893) true = box17503_14_gram2340_right := by decide +kernel

private def box17503_14_gram2341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2340_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a941918091a49052a981908121a09580a92050a8a285918484a0))).map Grid.toRows)
private def box17503_14_gram2341_run0 : Option (Grid 11) := box17503_14_gram2341_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2341_run0_eq : (box17503_14_gram2340_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a941918091a49052a981908121a09580a92050a8a285918484a0)) = box17503_14_gram2341_run0 := by decide +kernel

private def box17503_14_gram2341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2341_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a941918091a49052a981))).map Grid.toRows)
private def box17503_14_gram2341_run8 : Option (Grid 11) := box17503_14_gram2341_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2341_run8_eq : (box17503_14_gram2341_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a941918091a49052a981)) = box17503_14_gram2341_run8 := by decide +kernel

private def box17503_14_gram2341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2341_run8.bind (run row17503Orientation.signs 2 0x90a2a092))).map Grid.toRows)
private def box17503_14_gram2341_run16 : Option (Grid 11) := box17503_14_gram2341_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2341_run16_eq : (box17503_14_gram2341_run8.bind (run row17503Orientation.signs 2 0x90a2a092)) = box17503_14_gram2341_run16 := by decide +kernel

private theorem box17503_14_gram2341_run : box17503_14_gram2340_left.bind (run row17503Orientation.signs 18 0x90a2a092905292a19081a941918091a49052a981908121a09580a92050a8a285918484a0) = box17503_14_gram2341_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x90a2a092905292a19081a941918091a49052a981908121a09580a92050a8a285918484a0 box17503_14_gram2341_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x90a2a092905292a19081a941918091a49052a981 box17503_14_gram2341_run8_eq (box17503_14_gram2341_run16_eq))

def box17503_14_gram2341 : Tree 11 := .close 18 0x90a2a092905292a19081a941918091a49052a981908121a09580a92050a8a285918484a0
private theorem box17503_14_gram2341_checked : box17503_14_gram2341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2340_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2341_run (by decide +kernel)

private def box17503_14_gram2342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2340_right.bind (run row17503Orientation.signs 8 0x814084308410431040989052923184a032a021a09580a31050a8a28591849582a08184a082a0))).map Grid.toRows)
private def box17503_14_gram2342_run0 : Option (Grid 11) := box17503_14_gram2342_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2342_run0_eq : (box17503_14_gram2340_right.bind (run row17503Orientation.signs 8 0x814084308410431040989052923184a032a021a09580a31050a8a28591849582a08184a082a0)) = box17503_14_gram2342_run0 := by decide +kernel

private def box17503_14_gram2342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2342_run0.bind (run row17503Orientation.signs 8 0x814084308410431040989052923184a032a021a09580))).map Grid.toRows)
private def box17503_14_gram2342_run8 : Option (Grid 11) := box17503_14_gram2342_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2342_run8_eq : (box17503_14_gram2342_run0.bind (run row17503Orientation.signs 8 0x814084308410431040989052923184a032a021a09580)) = box17503_14_gram2342_run8 := by decide +kernel

private def box17503_14_gram2342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2342_run8.bind (run row17503Orientation.signs 3 0x814084308410))).map Grid.toRows)
private def box17503_14_gram2342_run16 : Option (Grid 11) := box17503_14_gram2342_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2342_run16_eq : (box17503_14_gram2342_run8.bind (run row17503Orientation.signs 3 0x814084308410)) = box17503_14_gram2342_run16 := by decide +kernel

private theorem box17503_14_gram2342_run : box17503_14_gram2340_right.bind (run row17503Orientation.signs 19 0x814084308410431040989052923184a032a021a09580a31050a8a28591849582a08184a082a0) = box17503_14_gram2342_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x814084308410431040989052923184a032a021a09580a31050a8a28591849582a08184a082a0 box17503_14_gram2342_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x814084308410431040989052923184a032a021a09580 box17503_14_gram2342_run8_eq (box17503_14_gram2342_run16_eq))

def box17503_14_gram2342 : Tree 11 := .close 19 0x814084308410431040989052923184a032a021a09580a31050a8a28591849582a08184a082a0
private theorem box17503_14_gram2342_checked : box17503_14_gram2342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2340_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2342_run (by decide +kernel)

def box17503_14_gram2340 : Tree 11 := .split 32 0x90529582924342a032a84298a28582a0a28582a0a285928582a0a28582a0a28582a09580a2859381908182a0a2859184438184a082a0a310431050a840a1a041 8 10 (-40397740279893) box17503_14_gram2341 box17503_14_gram2342
private theorem box17503_14_gram2340_checked : box17503_14_gram2340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2338_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2340_run box17503_14_gram2340_left_eq box17503_14_gram2340_right_eq box17503_14_gram2341_checked box17503_14_gram2342_checked

def box17503_14_gram2338 : Tree 11 := .split 6 0x9041918484a040a1a0818031 1 10 (163680793849423) box17503_14_gram2339 box17503_14_gram2340
private theorem box17503_14_gram2338_checked : box17503_14_gram2338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2337_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2338_run box17503_14_gram2338_left_eq box17503_14_gram2338_right_eq box17503_14_gram2339_checked box17503_14_gram2340_checked

private def box17503_14_gram2343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2337_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_14_gram2343_run0 : Option (Grid 11) := box17503_14_gram2343_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2343_run0_eq : (box17503_14_gram2337_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_14_gram2343_run0 := by decide +kernel

private theorem box17503_14_gram2343_run : box17503_14_gram2337_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_14_gram2343_run0 :=
  box17503_14_gram2343_run0_eq

private def box17503_14_gram2343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2343_run0 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram2343_left : Option (Grid 11) := box17503_14_gram2343_leftRows.map Grid.ofRows
private theorem box17503_14_gram2343_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2343_run0 0 0 1 10 (163680793849423) false = box17503_14_gram2343_left := by decide +kernel

private def box17503_14_gram2343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2343_run0 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram2343_right : Option (Grid 11) := box17503_14_gram2343_rightRows.map Grid.ofRows
private theorem box17503_14_gram2343_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2343_run0 0 0 1 10 (163680793849423) true = box17503_14_gram2343_right := by decide +kernel

private def box17503_14_gram2344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2343_left.bind (run row17503Orientation.signs 3 0x51a440a1a081))).map Grid.toRows)
private def box17503_14_gram2344_run0 : Option (Grid 11) := box17503_14_gram2344_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2344_run0_eq : (box17503_14_gram2343_left.bind (run row17503Orientation.signs 3 0x51a440a1a081)) = box17503_14_gram2344_run0 := by decide +kernel

private theorem box17503_14_gram2344_run : box17503_14_gram2343_left.bind (run row17503Orientation.signs 3 0x51a440a1a081) = box17503_14_gram2344_run0 :=
  box17503_14_gram2344_run0_eq

private def box17503_14_gram2344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2344_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram2344_left : Option (Grid 11) := box17503_14_gram2344_leftRows.map Grid.ofRows
private theorem box17503_14_gram2344_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2344_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram2344_left := by decide +kernel

private def box17503_14_gram2344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2344_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram2344_right : Option (Grid 11) := box17503_14_gram2344_rightRows.map Grid.ofRows
private theorem box17503_14_gram2344_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2344_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram2344_right := by decide +kernel

private def box17503_14_gram2345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2344_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251904151a8))).map Grid.toRows)
private def box17503_14_gram2345_run0 : Option (Grid 11) := box17503_14_gram2345_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2345_run0_eq : (box17503_14_gram2344_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251904151a8)) = box17503_14_gram2345_run0 := by decide +kernel

private def box17503_14_gram2345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2345_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_14_gram2345_run8 : Option (Grid 11) := box17503_14_gram2345_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2345_run8_eq : (box17503_14_gram2345_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_14_gram2345_run8 := by decide +kernel

private theorem box17503_14_gram2345_run : box17503_14_gram2344_left.bind (run row17503Orientation.signs 11 0xa28582a0a28582a0a28582a0a28582a0a251904151a8) = box17503_14_gram2345_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a0a28582a0a251904151a8 box17503_14_gram2345_run0_eq (box17503_14_gram2345_run8_eq)

private def box17503_14_gram2345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2345_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2345_left : Option (Grid 11) := box17503_14_gram2345_leftRows.map Grid.ofRows
private theorem box17503_14_gram2345_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2345_run8 0 0 1 8 (140773561118213) false = box17503_14_gram2345_left := by decide +kernel

private def box17503_14_gram2345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2345_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2345_right : Option (Grid 11) := box17503_14_gram2345_rightRows.map Grid.ofRows
private theorem box17503_14_gram2345_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2345_run8 0 0 1 8 (140773561118213) true = box17503_14_gram2345_right := by decide +kernel

private def box17503_14_gram2346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2345_left.bind (run row17503Orientation.signs 8 0x40988094905240819285954354a19381438184a082a053a851a850a8a285918484a140a1a381a081803182a0))).map Grid.toRows)
private def box17503_14_gram2346_run0 : Option (Grid 11) := box17503_14_gram2346_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2346_run0_eq : (box17503_14_gram2345_left.bind (run row17503Orientation.signs 8 0x40988094905240819285954354a19381438184a082a053a851a850a8a285918484a140a1a381a081803182a0)) = box17503_14_gram2346_run0 := by decide +kernel

private def box17503_14_gram2346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2346_run0.bind (run row17503Orientation.signs 8 0x40988094905240819285954354a19381438184a082a053a851a850a8))).map Grid.toRows)
private def box17503_14_gram2346_run8 : Option (Grid 11) := box17503_14_gram2346_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2346_run8_eq : (box17503_14_gram2346_run0.bind (run row17503Orientation.signs 8 0x40988094905240819285954354a19381438184a082a053a851a850a8)) = box17503_14_gram2346_run8 := by decide +kernel

private def box17503_14_gram2346_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2346_run8.bind (run row17503Orientation.signs 6 0x409880949052408192859543))).map Grid.toRows)
private def box17503_14_gram2346_run16 : Option (Grid 11) := box17503_14_gram2346_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2346_run16_eq : (box17503_14_gram2346_run8.bind (run row17503Orientation.signs 6 0x409880949052408192859543)) = box17503_14_gram2346_run16 := by decide +kernel

private theorem box17503_14_gram2346_run : box17503_14_gram2345_left.bind (run row17503Orientation.signs 22 0x40988094905240819285954354a19381438184a082a053a851a850a8a285918484a140a1a381a081803182a0) = box17503_14_gram2346_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x40988094905240819285954354a19381438184a082a053a851a850a8a285918484a140a1a381a081803182a0 box17503_14_gram2346_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x40988094905240819285954354a19381438184a082a053a851a850a8 box17503_14_gram2346_run8_eq (box17503_14_gram2346_run16_eq))

def box17503_14_gram2346 : Tree 11 := .close 22 0x40988094905240819285954354a19381438184a082a053a851a850a8a285918484a140a1a381a081803182a0
private theorem box17503_14_gram2346_checked : box17503_14_gram2346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2345_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2346_run (by decide +kernel)

private def box17503_14_gram2347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2345_right.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a94343818490a980a285905282a0a2859285954354a193814381408182a053a851a850a8a2859184908484a1a381a081803182a0))).map Grid.toRows)
private def box17503_14_gram2347_run0 : Option (Grid 11) := box17503_14_gram2347_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2347_run0_eq : (box17503_14_gram2345_right.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a94343818490a980a285905282a0a2859285954354a193814381408182a053a851a850a8a2859184908484a1a381a081803182a0)) = box17503_14_gram2347_run0 := by decide +kernel

private def box17503_14_gram2347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2347_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a94343818490a980a285905282a0a2859285954354a193814381408182a053a851a850a8))).map Grid.toRows)
private def box17503_14_gram2347_run8 : Option (Grid 11) := box17503_14_gram2347_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2347_run8_eq : (box17503_14_gram2347_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a94343818490a980a285905282a0a2859285954354a193814381408182a053a851a850a8)) = box17503_14_gram2347_run8 := by decide +kernel

private def box17503_14_gram2347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2347_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a94343818490a980a285905282a0a28592859543))).map Grid.toRows)
private def box17503_14_gram2347_run16 : Option (Grid 11) := box17503_14_gram2347_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2347_run16_eq : (box17503_14_gram2347_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a891a4a94343818490a980a285905282a0a28592859543)) = box17503_14_gram2347_run16 := by decide +kernel

private def box17503_14_gram2347_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2347_run16.bind (run row17503Orientation.signs 7 0x312032a921a993a891a4a9434381))).map Grid.toRows)
private def box17503_14_gram2347_run24 : Option (Grid 11) := box17503_14_gram2347_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2347_run24_eq : (box17503_14_gram2347_run16.bind (run row17503Orientation.signs 7 0x312032a921a993a891a4a9434381)) = box17503_14_gram2347_run24 := by decide +kernel

private theorem box17503_14_gram2347_run : box17503_14_gram2345_right.bind (run row17503Orientation.signs 31 0x312032a921a993a891a4a94343818490a980a285905282a0a2859285954354a193814381408182a053a851a850a8a2859184908484a1a381a081803182a0) = box17503_14_gram2347_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x312032a921a993a891a4a94343818490a980a285905282a0a2859285954354a193814381408182a053a851a850a8a2859184908484a1a381a081803182a0 box17503_14_gram2347_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x312032a921a993a891a4a94343818490a980a285905282a0a2859285954354a193814381408182a053a851a850a8 box17503_14_gram2347_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a921a993a891a4a94343818490a980a285905282a0a28592859543 box17503_14_gram2347_run16_eq (box17503_14_gram2347_run24_eq)))

def box17503_14_gram2347 : Tree 11 := .close 31 0x312032a921a993a891a4a94343818490a980a285905282a0a2859285954354a193814381408182a053a851a850a8a2859184908484a1a381a081803182a0
private theorem box17503_14_gram2347_checked : box17503_14_gram2347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2345_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2347_run (by decide +kernel)

def box17503_14_gram2345 : Tree 11 := .split 11 0xa28582a0a28582a0a28582a0a28582a0a251904151a8 1 8 (140773561118213) box17503_14_gram2346 box17503_14_gram2347
private theorem box17503_14_gram2345_checked : box17503_14_gram2345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2344_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2345_run box17503_14_gram2345_left_eq box17503_14_gram2345_right_eq box17503_14_gram2346_checked box17503_14_gram2347_checked

private def box17503_14_gram2348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2344_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25151a8a081))).map Grid.toRows)
private def box17503_14_gram2348_run0 : Option (Grid 11) := box17503_14_gram2348_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2348_run0_eq : (box17503_14_gram2344_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25151a8a081)) = box17503_14_gram2348_run0 := by decide +kernel

private def box17503_14_gram2348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2348_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_14_gram2348_run8 : Option (Grid 11) := box17503_14_gram2348_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2348_run8_eq : (box17503_14_gram2348_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_14_gram2348_run8 := by decide +kernel

private theorem box17503_14_gram2348_run : box17503_14_gram2344_right.bind (run row17503Orientation.signs 11 0xa28582a0a28582a0a28582a0a28582a0a25151a8a081) = box17503_14_gram2348_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a0a28582a0a25151a8a081 box17503_14_gram2348_run0_eq (box17503_14_gram2348_run8_eq)

private def box17503_14_gram2348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2348_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2348_left : Option (Grid 11) := box17503_14_gram2348_leftRows.map Grid.ofRows
private theorem box17503_14_gram2348_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2348_run8 0 0 1 8 (140773561118213) false = box17503_14_gram2348_left := by decide +kernel

private def box17503_14_gram2348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2348_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2348_right : Option (Grid 11) := box17503_14_gram2348_rightRows.map Grid.ofRows
private theorem box17503_14_gram2348_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2348_run8 0 0 1 8 (140773561118213) true = box17503_14_gram2348_right := by decide +kernel

private def box17503_14_gram2349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2348_left.bind (run row17503Orientation.signs 8 0x321021a4329442939243938142a021a032404298a28592859184954354a193814381408184a082a042a053a8a28540a1a381a081803182a0))).map Grid.toRows)
private def box17503_14_gram2349_run0 : Option (Grid 11) := box17503_14_gram2349_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2349_run0_eq : (box17503_14_gram2348_left.bind (run row17503Orientation.signs 8 0x321021a4329442939243938142a021a032404298a28592859184954354a193814381408184a082a042a053a8a28540a1a381a081803182a0)) = box17503_14_gram2349_run0 := by decide +kernel

private def box17503_14_gram2349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2349_run0.bind (run row17503Orientation.signs 8 0x321021a4329442939243938142a021a032404298a28592859184954354a193814381408184a082a0))).map Grid.toRows)
private def box17503_14_gram2349_run8 : Option (Grid 11) := box17503_14_gram2349_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2349_run8_eq : (box17503_14_gram2349_run0.bind (run row17503Orientation.signs 8 0x321021a4329442939243938142a021a032404298a28592859184954354a193814381408184a082a0)) = box17503_14_gram2349_run8 := by decide +kernel

private def box17503_14_gram2349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2349_run8.bind (run row17503Orientation.signs 8 0x321021a4329442939243938142a021a032404298a2859285))).map Grid.toRows)
private def box17503_14_gram2349_run16 : Option (Grid 11) := box17503_14_gram2349_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2349_run16_eq : (box17503_14_gram2349_run8.bind (run row17503Orientation.signs 8 0x321021a4329442939243938142a021a032404298a2859285)) = box17503_14_gram2349_run16 := by decide +kernel

private def box17503_14_gram2349_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2349_run16.bind (run row17503Orientation.signs 4 0x321021a432944293))).map Grid.toRows)
private def box17503_14_gram2349_run24 : Option (Grid 11) := box17503_14_gram2349_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2349_run24_eq : (box17503_14_gram2349_run16.bind (run row17503Orientation.signs 4 0x321021a432944293)) = box17503_14_gram2349_run24 := by decide +kernel

private theorem box17503_14_gram2349_run : box17503_14_gram2348_left.bind (run row17503Orientation.signs 28 0x321021a4329442939243938142a021a032404298a28592859184954354a193814381408184a082a042a053a8a28540a1a381a081803182a0) = box17503_14_gram2349_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321021a4329442939243938142a021a032404298a28592859184954354a193814381408184a082a042a053a8a28540a1a381a081803182a0 box17503_14_gram2349_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321021a4329442939243938142a021a032404298a28592859184954354a193814381408184a082a0 box17503_14_gram2349_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a4329442939243938142a021a032404298a2859285 box17503_14_gram2349_run16_eq (box17503_14_gram2349_run24_eq)))

def box17503_14_gram2349 : Tree 11 := .close 28 0x321021a4329442939243938142a021a032404298a28592859184954354a193814381408184a082a042a053a8a28540a1a381a081803182a0
private theorem box17503_14_gram2349_checked : box17503_14_gram2349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2348_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2349_run (by decide +kernel)

private def box17503_14_gram2350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2348_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a09381438153a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2350_run0 : Option (Grid 11) := box17503_14_gram2350_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2350_run0_eq : (box17503_14_gram2348_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a09381438153a8918484a1a381a0818031)) = box17503_14_gram2350_run0 := by decide +kernel

private def box17503_14_gram2350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2350_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2350_run8 : Option (Grid 11) := box17503_14_gram2350_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2350_run8_eq : (box17503_14_gram2350_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_14_gram2350_run8 := by decide +kernel

private theorem box17503_14_gram2350_run : box17503_14_gram2348_right.bind (run row17503Orientation.signs 12 0xa28582a0a28582a09381438153a8918484a1a381a0818031) = box17503_14_gram2350_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a09381438153a8918484a1a381a0818031 box17503_14_gram2350_run0_eq (box17503_14_gram2350_run8_eq)

private def box17503_14_gram2350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2350_run8 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2350_left : Option (Grid 11) := box17503_14_gram2350_leftRows.map Grid.ofRows
private theorem box17503_14_gram2350_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2350_run8 0 0 1 10 (157516641170946) false = box17503_14_gram2350_left := by decide +kernel

private def box17503_14_gram2350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2350_run8 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2350_right : Option (Grid 11) := box17503_14_gram2350_rightRows.map Grid.ofRows
private theorem box17503_14_gram2350_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2350_run8 0 0 1 10 (157516641170946) true = box17503_14_gram2350_right := by decide +kernel

private def box17503_14_gram2351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2350_left.bind (run row17503Orientation.signs 8 0x8094905292859543958254a14381923182a021a093a832a851a850a8918484a140a1a981a381a081))).map Grid.toRows)
private def box17503_14_gram2351_run0 : Option (Grid 11) := box17503_14_gram2351_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2351_run0_eq : (box17503_14_gram2350_left.bind (run row17503Orientation.signs 8 0x8094905292859543958254a14381923182a021a093a832a851a850a8918484a140a1a981a381a081)) = box17503_14_gram2351_run0 := by decide +kernel

private def box17503_14_gram2351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2351_run0.bind (run row17503Orientation.signs 8 0x8094905292859543958254a14381923182a021a093a832a8))).map Grid.toRows)
private def box17503_14_gram2351_run8 : Option (Grid 11) := box17503_14_gram2351_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2351_run8_eq : (box17503_14_gram2351_run0.bind (run row17503Orientation.signs 8 0x8094905292859543958254a14381923182a021a093a832a8)) = box17503_14_gram2351_run8 := by decide +kernel

private def box17503_14_gram2351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2351_run8.bind (run row17503Orientation.signs 4 0x8094905292859543))).map Grid.toRows)
private def box17503_14_gram2351_run16 : Option (Grid 11) := box17503_14_gram2351_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2351_run16_eq : (box17503_14_gram2351_run8.bind (run row17503Orientation.signs 4 0x8094905292859543)) = box17503_14_gram2351_run16 := by decide +kernel

private theorem box17503_14_gram2351_run : box17503_14_gram2350_left.bind (run row17503Orientation.signs 20 0x8094905292859543958254a14381923182a021a093a832a851a850a8918484a140a1a981a381a081) = box17503_14_gram2351_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292859543958254a14381923182a021a093a832a851a850a8918484a140a1a981a381a081 box17503_14_gram2351_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292859543958254a14381923182a021a093a832a8 box17503_14_gram2351_run8_eq (box17503_14_gram2351_run16_eq))

def box17503_14_gram2351 : Tree 11 := .close 20 0x8094905292859543958254a14381923182a021a093a832a851a850a8918484a140a1a981a381a081
private theorem box17503_14_gram2351_checked : box17503_14_gram2351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2350_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2351_run (by decide +kernel)

private def box17503_14_gram2352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2350_right.bind (run row17503Orientation.signs 8 0x321021a432944293438142a021a0324093a892a84298a2859285a943954384a154a140a1a981a381a04182a042a0))).map Grid.toRows)
private def box17503_14_gram2352_run0 : Option (Grid 11) := box17503_14_gram2352_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2352_run0_eq : (box17503_14_gram2350_right.bind (run row17503Orientation.signs 8 0x321021a432944293438142a021a0324093a892a84298a2859285a943954384a154a140a1a981a381a04182a042a0)) = box17503_14_gram2352_run0 := by decide +kernel

private def box17503_14_gram2352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2352_run0.bind (run row17503Orientation.signs 8 0x321021a432944293438142a021a0324093a892a84298a2859285a9439543))).map Grid.toRows)
private def box17503_14_gram2352_run8 : Option (Grid 11) := box17503_14_gram2352_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2352_run8_eq : (box17503_14_gram2352_run0.bind (run row17503Orientation.signs 8 0x321021a432944293438142a021a0324093a892a84298a2859285a9439543)) = box17503_14_gram2352_run8 := by decide +kernel

private def box17503_14_gram2352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2352_run8.bind (run row17503Orientation.signs 7 0x321021a432944293438142a021a0))).map Grid.toRows)
private def box17503_14_gram2352_run16 : Option (Grid 11) := box17503_14_gram2352_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2352_run16_eq : (box17503_14_gram2352_run8.bind (run row17503Orientation.signs 7 0x321021a432944293438142a021a0)) = box17503_14_gram2352_run16 := by decide +kernel

private theorem box17503_14_gram2352_run : box17503_14_gram2350_right.bind (run row17503Orientation.signs 23 0x321021a432944293438142a021a0324093a892a84298a2859285a943954384a154a140a1a981a381a04182a042a0) = box17503_14_gram2352_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321021a432944293438142a021a0324093a892a84298a2859285a943954384a154a140a1a981a381a04182a042a0 box17503_14_gram2352_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a432944293438142a021a0324093a892a84298a2859285a9439543 box17503_14_gram2352_run8_eq (box17503_14_gram2352_run16_eq))

def box17503_14_gram2352 : Tree 11 := .close 23 0x321021a432944293438142a021a0324093a892a84298a2859285a943954384a154a140a1a981a381a04182a042a0
private theorem box17503_14_gram2352_checked : box17503_14_gram2352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2350_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2352_run (by decide +kernel)

def box17503_14_gram2350 : Tree 11 := .split 12 0xa28582a0a28582a09381438153a8918484a1a381a0818031 1 10 (157516641170946) box17503_14_gram2351 box17503_14_gram2352
private theorem box17503_14_gram2350_checked : box17503_14_gram2350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2348_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2350_run box17503_14_gram2350_left_eq box17503_14_gram2350_right_eq box17503_14_gram2351_checked box17503_14_gram2352_checked

def box17503_14_gram2348 : Tree 11 := .split 11 0xa28582a0a28582a0a28582a0a28582a0a25151a8a081 1 8 (140773561118213) box17503_14_gram2349 box17503_14_gram2350
private theorem box17503_14_gram2348_checked : box17503_14_gram2348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2344_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2348_run box17503_14_gram2348_left_eq box17503_14_gram2348_right_eq box17503_14_gram2349_checked box17503_14_gram2350_checked

def box17503_14_gram2344 : Tree 11 := .split 3 0x51a440a1a081 8 10 (-40397740279893) box17503_14_gram2345 box17503_14_gram2348
private theorem box17503_14_gram2344_checked : box17503_14_gram2344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2343_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2344_run box17503_14_gram2344_left_eq box17503_14_gram2344_right_eq box17503_14_gram2345_checked box17503_14_gram2348_checked

private def box17503_14_gram2353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2343_right.bind (run row17503Orientation.signs 3 0x51a440a1a041))).map Grid.toRows)
private def box17503_14_gram2353_run0 : Option (Grid 11) := box17503_14_gram2353_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2353_run0_eq : (box17503_14_gram2343_right.bind (run row17503Orientation.signs 3 0x51a440a1a041)) = box17503_14_gram2353_run0 := by decide +kernel

private theorem box17503_14_gram2353_run : box17503_14_gram2343_right.bind (run row17503Orientation.signs 3 0x51a440a1a041) = box17503_14_gram2353_run0 :=
  box17503_14_gram2353_run0_eq

private def box17503_14_gram2353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2353_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram2353_left : Option (Grid 11) := box17503_14_gram2353_leftRows.map Grid.ofRows
private theorem box17503_14_gram2353_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2353_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram2353_left := by decide +kernel

private def box17503_14_gram2353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2353_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram2353_right : Option (Grid 11) := box17503_14_gram2353_rightRows.map Grid.ofRows
private theorem box17503_14_gram2353_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2353_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram2353_right := by decide +kernel

private def box17503_14_gram2354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2353_left.bind (run row17503Orientation.signs 5 0xa251904151a891a4a981))).map Grid.toRows)
private def box17503_14_gram2354_run0 : Option (Grid 11) := box17503_14_gram2354_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2354_run0_eq : (box17503_14_gram2353_left.bind (run row17503Orientation.signs 5 0xa251904151a891a4a981)) = box17503_14_gram2354_run0 := by decide +kernel

private theorem box17503_14_gram2354_run : box17503_14_gram2353_left.bind (run row17503Orientation.signs 5 0xa251904151a891a4a981) = box17503_14_gram2354_run0 :=
  box17503_14_gram2354_run0_eq

private def box17503_14_gram2354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2354_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2354_left : Option (Grid 11) := box17503_14_gram2354_leftRows.map Grid.ofRows
private theorem box17503_14_gram2354_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2354_run0 0 0 1 8 (140773561118213) false = box17503_14_gram2354_left := by decide +kernel

private def box17503_14_gram2354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2354_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2354_right : Option (Grid 11) := box17503_14_gram2354_rightRows.map Grid.ofRows
private theorem box17503_14_gram2354_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2354_run0 0 0 1 8 (140773561118213) true = box17503_14_gram2354_right := by decide +kernel

private def box17503_14_gram2355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2354_left.bind (run row17503Orientation.signs 8 0x90a2a0929081a941918092a8a285905282a092a8a2859285a943954382a093a8a285a94354a1a98193814381908182a053a851a850a89184908484a140a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2355_run0 : Option (Grid 11) := box17503_14_gram2355_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2355_run0_eq : (box17503_14_gram2354_left.bind (run row17503Orientation.signs 8 0x90a2a0929081a941918092a8a285905282a092a8a2859285a943954382a093a8a285a94354a1a98193814381908182a053a851a850a89184908484a140a1a381a0818031)) = box17503_14_gram2355_run0 := by decide +kernel

private def box17503_14_gram2355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2355_run0.bind (run row17503Orientation.signs 8 0x90a2a0929081a941918092a8a285905282a092a8a2859285a943954382a093a8a285a94354a1a98193814381908182a053a851a8))).map Grid.toRows)
private def box17503_14_gram2355_run8 : Option (Grid 11) := box17503_14_gram2355_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2355_run8_eq : (box17503_14_gram2355_run0.bind (run row17503Orientation.signs 8 0x90a2a0929081a941918092a8a285905282a092a8a2859285a943954382a093a8a285a94354a1a98193814381908182a053a851a8)) = box17503_14_gram2355_run8 := by decide +kernel

private def box17503_14_gram2355_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2355_run8.bind (run row17503Orientation.signs 8 0x90a2a0929081a941918092a8a285905282a092a8a2859285a943954382a093a8a285a943))).map Grid.toRows)
private def box17503_14_gram2355_run16 : Option (Grid 11) := box17503_14_gram2355_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2355_run16_eq : (box17503_14_gram2355_run8.bind (run row17503Orientation.signs 8 0x90a2a0929081a941918092a8a285905282a092a8a2859285a943954382a093a8a285a943)) = box17503_14_gram2355_run16 := by decide +kernel

private def box17503_14_gram2355_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2355_run16.bind (run row17503Orientation.signs 8 0x90a2a0929081a941918092a8a285905282a092a8))).map Grid.toRows)
private def box17503_14_gram2355_run24 : Option (Grid 11) := box17503_14_gram2355_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2355_run24_eq : (box17503_14_gram2355_run16.bind (run row17503Orientation.signs 8 0x90a2a0929081a941918092a8a285905282a092a8)) = box17503_14_gram2355_run24 := by decide +kernel

private def box17503_14_gram2355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2355_run24.bind (run row17503Orientation.signs 2 0x90a2a092))).map Grid.toRows)
private def box17503_14_gram2355_run32 : Option (Grid 11) := box17503_14_gram2355_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2355_run32_eq : (box17503_14_gram2355_run24.bind (run row17503Orientation.signs 2 0x90a2a092)) = box17503_14_gram2355_run32 := by decide +kernel

private theorem box17503_14_gram2355_run : box17503_14_gram2354_left.bind (run row17503Orientation.signs 34 0x90a2a0929081a941918092a8a285905282a092a8a2859285a943954382a093a8a285a94354a1a98193814381908182a053a851a850a89184908484a140a1a381a0818031) = box17503_14_gram2355_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x90a2a0929081a941918092a8a285905282a092a8a2859285a943954382a093a8a285a94354a1a98193814381908182a053a851a850a89184908484a140a1a381a0818031 box17503_14_gram2355_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x90a2a0929081a941918092a8a285905282a092a8a2859285a943954382a093a8a285a94354a1a98193814381908182a053a851a8 box17503_14_gram2355_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x90a2a0929081a941918092a8a285905282a092a8a2859285a943954382a093a8a285a943 box17503_14_gram2355_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x90a2a0929081a941918092a8a285905282a092a8 box17503_14_gram2355_run24_eq (box17503_14_gram2355_run32_eq))))

def box17503_14_gram2355 : Tree 11 := .close 34 0x90a2a0929081a941918092a8a285905282a092a8a2859285a943954382a093a8a285a94354a1a98193814381908182a053a851a850a89184908484a140a1a381a0818031
private theorem box17503_14_gram2355_checked : box17503_14_gram2355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2354_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2355_run (by decide +kernel)

private def box17503_14_gram2356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2354_right.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a285928582a0a285a943954382a093a8a285a94354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2356_run0 : Option (Grid 11) := box17503_14_gram2356_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2356_run0_eq : (box17503_14_gram2354_right.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a285928582a0a285a943954382a093a8a285a94354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_14_gram2356_run0 := by decide +kernel

private def box17503_14_gram2356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2356_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a285928582a0a285a943954382a093a8a285a94354a1a981938143814081))).map Grid.toRows)
private def box17503_14_gram2356_run8 : Option (Grid 11) := box17503_14_gram2356_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2356_run8_eq : (box17503_14_gram2356_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a285928582a0a285a943954382a093a8a285a94354a1a981938143814081)) = box17503_14_gram2356_run8 := by decide +kernel

private def box17503_14_gram2356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2356_run8.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a285928582a0a285a943954382a0))).map Grid.toRows)
private def box17503_14_gram2356_run16 : Option (Grid 11) := box17503_14_gram2356_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2356_run16_eq : (box17503_14_gram2356_run8.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a285928582a0a285a943954382a0)) = box17503_14_gram2356_run16 := by decide +kernel

private def box17503_14_gram2356_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2356_run16.bind (run row17503Orientation.signs 4 0xa840841040989052))).map Grid.toRows)
private def box17503_14_gram2356_run24 : Option (Grid 11) := box17503_14_gram2356_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2356_run24_eq : (box17503_14_gram2356_run16.bind (run row17503Orientation.signs 4 0xa840841040989052)) = box17503_14_gram2356_run24 := by decide +kernel

private theorem box17503_14_gram2356_run : box17503_14_gram2354_right.bind (run row17503Orientation.signs 28 0xa84084104098905292a8a285928582a0a285a943954382a093a8a285a94354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_14_gram2356_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa84084104098905292a8a285928582a0a285a943954382a093a8a285a94354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_14_gram2356_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa84084104098905292a8a285928582a0a285a943954382a093a8a285a94354a1a981938143814081 box17503_14_gram2356_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa84084104098905292a8a285928582a0a285a943954382a0 box17503_14_gram2356_run16_eq (box17503_14_gram2356_run24_eq)))

def box17503_14_gram2356 : Tree 11 := .close 28 0xa84084104098905292a8a285928582a0a285a943954382a093a8a285a94354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_14_gram2356_checked : box17503_14_gram2356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2354_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2356_run (by decide +kernel)

def box17503_14_gram2354 : Tree 11 := .split 5 0xa251904151a891a4a981 1 8 (140773561118213) box17503_14_gram2355 box17503_14_gram2356
private theorem box17503_14_gram2354_checked : box17503_14_gram2354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2353_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2354_run box17503_14_gram2354_left_eq box17503_14_gram2354_right_eq box17503_14_gram2355_checked box17503_14_gram2356_checked

private def box17503_14_gram2357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2353_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a251904195a851a8a081))).map Grid.toRows)
private def box17503_14_gram2357_run0 : Option (Grid 11) := box17503_14_gram2357_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2357_run0_eq : (box17503_14_gram2353_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a251904195a851a8a081)) = box17503_14_gram2357_run0 := by decide +kernel

private def box17503_14_gram2357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2357_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram2357_run8 : Option (Grid 11) := box17503_14_gram2357_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2357_run8_eq : (box17503_14_gram2357_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_14_gram2357_run8 := by decide +kernel

private theorem box17503_14_gram2357_run : box17503_14_gram2353_right.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a28582a0a28582a0a28582a0a251904195a851a8a081) = box17503_14_gram2357_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a28582a0a28582a0a251904195a851a8a081 box17503_14_gram2357_run0_eq (box17503_14_gram2357_run8_eq)

private def box17503_14_gram2357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2357_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2357_left : Option (Grid 11) := box17503_14_gram2357_leftRows.map Grid.ofRows
private theorem box17503_14_gram2357_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2357_run8 0 0 1 8 (140773561118213) false = box17503_14_gram2357_left := by decide +kernel

private def box17503_14_gram2357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2357_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2357_right : Option (Grid 11) := box17503_14_gram2357_rightRows.map Grid.ofRows
private theorem box17503_14_gram2357_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2357_run8 0 0 1 8 (140773561118213) true = box17503_14_gram2357_right := by decide +kernel

private def box17503_14_gram2358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2357_left.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943a981938182a0a2859184954354a19381438184a082a053a851a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram2358_run0 : Option (Grid 11) := box17503_14_gram2358_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2358_run0_eq : (box17503_14_gram2357_left.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943a981938182a0a2859184954354a19381438184a082a053a851a850a8918484a140a1a381a0818031)) = box17503_14_gram2358_run0 := by decide +kernel

private def box17503_14_gram2358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2358_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943a981938182a0a2859184954354a19381438184a082a053a8))).map Grid.toRows)
private def box17503_14_gram2358_run8 : Option (Grid 11) := box17503_14_gram2358_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2358_run8_eq : (box17503_14_gram2358_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943a981938182a0a2859184954354a19381438184a082a053a8)) = box17503_14_gram2358_run8 := by decide +kernel

private def box17503_14_gram2358_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2358_run8.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943a981938182a0a285))).map Grid.toRows)
private def box17503_14_gram2358_run16 : Option (Grid 11) := box17503_14_gram2358_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2358_run16_eq : (box17503_14_gram2358_run8.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943a981938182a0a285)) = box17503_14_gram2358_run16 := by decide +kernel

private def box17503_14_gram2358_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2358_run16.bind (run row17503Orientation.signs 3 0x431040989052))).map Grid.toRows)
private def box17503_14_gram2358_run24 : Option (Grid 11) := box17503_14_gram2358_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2358_run24_eq : (box17503_14_gram2358_run16.bind (run row17503Orientation.signs 3 0x431040989052)) = box17503_14_gram2358_run24 := by decide +kernel

private theorem box17503_14_gram2358_run : box17503_14_gram2357_left.bind (run row17503Orientation.signs 27 0x43104098905292a8a2859285a943a981938182a0a2859184954354a19381438184a082a053a851a850a8918484a140a1a381a0818031) = box17503_14_gram2358_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x43104098905292a8a2859285a943a981938182a0a2859184954354a19381438184a082a053a851a850a8918484a140a1a381a0818031 box17503_14_gram2358_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x43104098905292a8a2859285a943a981938182a0a2859184954354a19381438184a082a053a8 box17503_14_gram2358_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x43104098905292a8a2859285a943a981938182a0a285 box17503_14_gram2358_run16_eq (box17503_14_gram2358_run24_eq)))

def box17503_14_gram2358 : Tree 11 := .close 27 0x43104098905292a8a2859285a943a981938182a0a2859184954354a19381438184a082a053a851a850a8918484a140a1a381a0818031
private theorem box17503_14_gram2358_checked : box17503_14_gram2358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2357_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2358_run (by decide +kernel)

private def box17503_14_gram2359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2357_right.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a9819381438182a053a851a8a285918484a1a381a081803182a0))).map Grid.toRows)
private def box17503_14_gram2359_run0 : Option (Grid 11) := box17503_14_gram2359_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2359_run0_eq : (box17503_14_gram2357_right.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a9819381438182a053a851a8a285918484a1a381a081803182a0)) = box17503_14_gram2359_run0 := by decide +kernel

private def box17503_14_gram2359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2359_run0.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a9819381438182a053a8))).map Grid.toRows)
private def box17503_14_gram2359_run8 : Option (Grid 11) := box17503_14_gram2359_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2359_run8_eq : (box17503_14_gram2359_run0.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a9819381438182a053a8)) = box17503_14_gram2359_run8 := by decide +kernel

private def box17503_14_gram2359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2359_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram2359_run16 : Option (Grid 11) := box17503_14_gram2359_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2359_run16_eq : (box17503_14_gram2359_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram2359_run16 := by decide +kernel

private theorem box17503_14_gram2359_run : box17503_14_gram2357_right.bind (run row17503Orientation.signs 17 0xa28582a093a8a285a9819381438182a053a851a8a285918484a1a381a081803182a0) = box17503_14_gram2359_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa28582a093a8a285a9819381438182a053a851a8a285918484a1a381a081803182a0 box17503_14_gram2359_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a093a8a285a9819381438182a053a8 box17503_14_gram2359_run8_eq (box17503_14_gram2359_run16_eq))

private def box17503_14_gram2359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2359_run16 0 0 1 10 (169844946527899) false).map Grid.toRows)
private def box17503_14_gram2359_left : Option (Grid 11) := box17503_14_gram2359_leftRows.map Grid.ofRows
private theorem box17503_14_gram2359_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2359_run16 0 0 1 10 (169844946527899) false = box17503_14_gram2359_left := by decide +kernel

private def box17503_14_gram2359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2359_run16 0 0 1 10 (169844946527899) true).map Grid.toRows)
private def box17503_14_gram2359_right : Option (Grid 11) := box17503_14_gram2359_rightRows.map Grid.ofRows
private theorem box17503_14_gram2359_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2359_run16 0 0 1 10 (169844946527899) true = box17503_14_gram2359_right := by decide +kernel

private def box17503_14_gram2360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2359_left.bind (run row17503Orientation.signs 8 0x431040989052438192a850a89285a943954384a154a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2360_run0 : Option (Grid 11) := box17503_14_gram2360_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2360_run0_eq : (box17503_14_gram2359_left.bind (run row17503Orientation.signs 8 0x431040989052438192a850a89285a943954384a154a140a1a381a081)) = box17503_14_gram2360_run0 := by decide +kernel

private def box17503_14_gram2360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2360_run0.bind (run row17503Orientation.signs 6 0x431040989052438192a850a8))).map Grid.toRows)
private def box17503_14_gram2360_run8 : Option (Grid 11) := box17503_14_gram2360_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2360_run8_eq : (box17503_14_gram2360_run0.bind (run row17503Orientation.signs 6 0x431040989052438192a850a8)) = box17503_14_gram2360_run8 := by decide +kernel

private theorem box17503_14_gram2360_run : box17503_14_gram2359_left.bind (run row17503Orientation.signs 14 0x431040989052438192a850a89285a943954384a154a140a1a381a081) = box17503_14_gram2360_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x431040989052438192a850a89285a943954384a154a140a1a381a081 box17503_14_gram2360_run0_eq (box17503_14_gram2360_run8_eq)

def box17503_14_gram2360 : Tree 11 := .close 14 0x431040989052438192a850a89285a943954384a154a140a1a381a081
private theorem box17503_14_gram2360_checked : box17503_14_gram2360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2359_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2360_run (by decide +kernel)

private def box17503_14_gram2361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2359_right.bind (run row17503Orientation.signs 8 0x4098905292a850a89285a943954384a154a140a1a381a041))).map Grid.toRows)
private def box17503_14_gram2361_run0 : Option (Grid 11) := box17503_14_gram2361_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2361_run0_eq : (box17503_14_gram2359_right.bind (run row17503Orientation.signs 8 0x4098905292a850a89285a943954384a154a140a1a381a041)) = box17503_14_gram2361_run0 := by decide +kernel

private def box17503_14_gram2361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2361_run0.bind (run row17503Orientation.signs 4 0x4098905292a850a8))).map Grid.toRows)
private def box17503_14_gram2361_run8 : Option (Grid 11) := box17503_14_gram2361_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2361_run8_eq : (box17503_14_gram2361_run0.bind (run row17503Orientation.signs 4 0x4098905292a850a8)) = box17503_14_gram2361_run8 := by decide +kernel

private theorem box17503_14_gram2361_run : box17503_14_gram2359_right.bind (run row17503Orientation.signs 12 0x4098905292a850a89285a943954384a154a140a1a381a041) = box17503_14_gram2361_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x4098905292a850a89285a943954384a154a140a1a381a041 box17503_14_gram2361_run0_eq (box17503_14_gram2361_run8_eq)

def box17503_14_gram2361 : Tree 11 := .close 12 0x4098905292a850a89285a943954384a154a140a1a381a041
private theorem box17503_14_gram2361_checked : box17503_14_gram2361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2359_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2361_run (by decide +kernel)

def box17503_14_gram2359 : Tree 11 := .split 17 0xa28582a093a8a285a9819381438182a053a851a8a285918484a1a381a081803182a0 1 10 (169844946527899) box17503_14_gram2360 box17503_14_gram2361
private theorem box17503_14_gram2359_checked : box17503_14_gram2359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2357_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2359_run box17503_14_gram2359_left_eq box17503_14_gram2359_right_eq box17503_14_gram2360_checked box17503_14_gram2361_checked

def box17503_14_gram2357 : Tree 11 := .split 15 0xa28582a0a28582a0a28582a0a28582a0a28582a0a251904195a851a8a081 1 8 (140773561118213) box17503_14_gram2358 box17503_14_gram2359
private theorem box17503_14_gram2357_checked : box17503_14_gram2357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2353_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2357_run box17503_14_gram2357_left_eq box17503_14_gram2357_right_eq box17503_14_gram2358_checked box17503_14_gram2359_checked

def box17503_14_gram2353 : Tree 11 := .split 3 0x51a440a1a041 8 10 (-40397740279893) box17503_14_gram2354 box17503_14_gram2357
private theorem box17503_14_gram2353_checked : box17503_14_gram2353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2343_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2353_run box17503_14_gram2353_left_eq box17503_14_gram2353_right_eq box17503_14_gram2354_checked box17503_14_gram2357_checked

def box17503_14_gram2343 : Tree 11 := .split 2 0xa0818031 1 10 (163680793849423) box17503_14_gram2344 box17503_14_gram2353
private theorem box17503_14_gram2343_checked : box17503_14_gram2343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2337_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2343_run box17503_14_gram2343_left_eq box17503_14_gram2343_right_eq box17503_14_gram2344_checked box17503_14_gram2353_checked

def box17503_14_gram2337 : Tree 11 := .split 1 0xa083 1 8 (128795131357800) box17503_14_gram2338 box17503_14_gram2343
theorem box17503_14_gram2337_checked : box17503_14_gram2337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2336_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2337_run box17503_14_gram2337_left_eq box17503_14_gram2337_right_eq box17503_14_gram2338_checked box17503_14_gram2343_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
