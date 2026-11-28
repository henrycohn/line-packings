module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram615_right.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_1_gram643_run0 : Option (Grid 12) := box27686_1_gram643_run0Rows.map Grid.ofRows
private theorem box27686_1_gram643_run0_eq : (box27686_1_gram615_right.bind (run row27686Orientation.signs 1 0x7531)) = box27686_1_gram643_run0 := by decide +kernel

private theorem box27686_1_gram643_run : box27686_1_gram615_right.bind (run row27686Orientation.signs 1 0x7531) = box27686_1_gram643_run0 :=
  box27686_1_gram643_run0_eq

private def box27686_1_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram643_run0 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram643_left : Option (Grid 12) := box27686_1_gram643_leftRows.map Grid.ofRows
private theorem box27686_1_gram643_left_eq : splitChild? row27686Orientation.signs box27686_1_gram643_run0 0 0 1 7 (-85399659460456) false = box27686_1_gram643_left := by decide +kernel

private def box27686_1_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram643_run0 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram643_right : Option (Grid 12) := box27686_1_gram643_rightRows.map Grid.ofRows
private theorem box27686_1_gram643_right_eq : splitChild? row27686Orientation.signs box27686_1_gram643_run0 0 0 1 7 (-85399659460456) true = box27686_1_gram643_right := by decide +kernel

private def box27686_1_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram643_left.bind (run row27686Orientation.signs 4 0x753171a575a17531))).map Grid.toRows)
private def box27686_1_gram644_run0 : Option (Grid 12) := box27686_1_gram644_run0Rows.map Grid.ofRows
private theorem box27686_1_gram644_run0_eq : (box27686_1_gram643_left.bind (run row27686Orientation.signs 4 0x753171a575a17531)) = box27686_1_gram644_run0 := by decide +kernel

private theorem box27686_1_gram644_run : box27686_1_gram643_left.bind (run row27686Orientation.signs 4 0x753171a575a17531) = box27686_1_gram644_run0 :=
  box27686_1_gram644_run0_eq

def box27686_1_gram644 : Tree 12 := .close 4 0x753171a575a17531
private theorem box27686_1_gram644_checked : box27686_1_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram643_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram644_run (by decide +kernel)

private def box27686_1_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram643_right.bind (run row27686Orientation.signs 4 0x9541437197318731))).map Grid.toRows)
private def box27686_1_gram645_run0 : Option (Grid 12) := box27686_1_gram645_run0Rows.map Grid.ofRows
private theorem box27686_1_gram645_run0_eq : (box27686_1_gram643_right.bind (run row27686Orientation.signs 4 0x9541437197318731)) = box27686_1_gram645_run0 := by decide +kernel

private theorem box27686_1_gram645_run : box27686_1_gram643_right.bind (run row27686Orientation.signs 4 0x9541437197318731) = box27686_1_gram645_run0 :=
  box27686_1_gram645_run0_eq

private def box27686_1_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram645_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram645_left : Option (Grid 12) := box27686_1_gram645_leftRows.map Grid.ofRows
private theorem box27686_1_gram645_left_eq : splitChild? row27686Orientation.signs box27686_1_gram645_run0 0 0 1 10 (132902723294452) false = box27686_1_gram645_left := by decide +kernel

private def box27686_1_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram645_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram645_right : Option (Grid 12) := box27686_1_gram645_rightRows.map Grid.ofRows
private theorem box27686_1_gram645_right_eq : splitChild? row27686Orientation.signs box27686_1_gram645_run0 0 0 1 10 (132902723294452) true = box27686_1_gram645_right := by decide +kernel

private def box27686_1_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram645_left.bind (run row27686Orientation.signs 10 0xa0518493507343517051534184a775a154a1a471))).map Grid.toRows)
private def box27686_1_gram646_run0 : Option (Grid 12) := box27686_1_gram646_run0Rows.map Grid.ofRows
private theorem box27686_1_gram646_run0_eq : (box27686_1_gram645_left.bind (run row27686Orientation.signs 10 0xa0518493507343517051534184a775a154a1a471)) = box27686_1_gram646_run0 := by decide +kernel

private theorem box27686_1_gram646_run : box27686_1_gram645_left.bind (run row27686Orientation.signs 10 0xa0518493507343517051534184a775a154a1a471) = box27686_1_gram646_run0 :=
  box27686_1_gram646_run0_eq

private def box27686_1_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram646_run0 0 0 3 7 (94865629216979) false).map Grid.toRows)
private def box27686_1_gram646_left : Option (Grid 12) := box27686_1_gram646_leftRows.map Grid.ofRows
private theorem box27686_1_gram646_left_eq : splitChild? row27686Orientation.signs box27686_1_gram646_run0 0 0 3 7 (94865629216979) false = box27686_1_gram646_left := by decide +kernel

private def box27686_1_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram646_run0 0 0 3 7 (94865629216979) true).map Grid.toRows)
private def box27686_1_gram646_right : Option (Grid 12) := box27686_1_gram646_rightRows.map Grid.ofRows
private theorem box27686_1_gram646_right_eq : splitChild? row27686Orientation.signs box27686_1_gram646_run0 0 0 3 7 (94865629216979) true = box27686_1_gram646_right := by decide +kernel

private def box27686_1_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram646_left.bind (run row27686Orientation.signs 10 0x984084a0849340319840a0738073a37143717031))).map Grid.toRows)
private def box27686_1_gram647_run0 : Option (Grid 12) := box27686_1_gram647_run0Rows.map Grid.ofRows
private theorem box27686_1_gram647_run0_eq : (box27686_1_gram646_left.bind (run row27686Orientation.signs 10 0x984084a0849340319840a0738073a37143717031)) = box27686_1_gram647_run0 := by decide +kernel

private theorem box27686_1_gram647_run : box27686_1_gram646_left.bind (run row27686Orientation.signs 10 0x984084a0849340319840a0738073a37143717031) = box27686_1_gram647_run0 :=
  box27686_1_gram647_run0_eq

private def box27686_1_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram647_run0 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram647_left : Option (Grid 12) := box27686_1_gram647_leftRows.map Grid.ofRows
private theorem box27686_1_gram647_left_eq : splitChild? row27686Orientation.signs box27686_1_gram647_run0 0 0 1 7 (-73523893501957) false = box27686_1_gram647_left := by decide +kernel

private def box27686_1_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram647_run0 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram647_right : Option (Grid 12) := box27686_1_gram647_rightRows.map Grid.ofRows
private theorem box27686_1_gram647_right_eq : splitChild? row27686Orientation.signs box27686_1_gram647_run0 0 0 1 7 (-73523893501957) true = box27686_1_gram647_right := by decide +kernel

private def box27686_1_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram647_left.bind (run row27686Orientation.signs 10 0x87a1873080a4a08487a38493a471a37143717031))).map Grid.toRows)
private def box27686_1_gram648_run0 : Option (Grid 12) := box27686_1_gram648_run0Rows.map Grid.ofRows
private theorem box27686_1_gram648_run0_eq : (box27686_1_gram647_left.bind (run row27686Orientation.signs 10 0x87a1873080a4a08487a38493a471a37143717031)) = box27686_1_gram648_run0 := by decide +kernel

private theorem box27686_1_gram648_run : box27686_1_gram647_left.bind (run row27686Orientation.signs 10 0x87a1873080a4a08487a38493a471a37143717031) = box27686_1_gram648_run0 :=
  box27686_1_gram648_run0_eq

def box27686_1_gram648 : Tree 12 := .close 10 0x87a1873080a4a08487a38493a471a37143717031
private theorem box27686_1_gram648_checked : box27686_1_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram647_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram648_run (by decide +kernel)

private def box27686_1_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram647_right.bind (run row27686Orientation.signs 19 0xa084a083807387a184a1403184a080a4a08487a380a384938193a0739143a471a37143717031))).map Grid.toRows)
private def box27686_1_gram649_run0 : Option (Grid 12) := box27686_1_gram649_run0Rows.map Grid.ofRows
private theorem box27686_1_gram649_run0_eq : (box27686_1_gram647_right.bind (run row27686Orientation.signs 19 0xa084a083807387a184a1403184a080a4a08487a380a384938193a0739143a471a37143717031)) = box27686_1_gram649_run0 := by decide +kernel

private theorem box27686_1_gram649_run : box27686_1_gram647_right.bind (run row27686Orientation.signs 19 0xa084a083807387a184a1403184a080a4a08487a380a384938193a0739143a471a37143717031) = box27686_1_gram649_run0 :=
  box27686_1_gram649_run0_eq

def box27686_1_gram649 : Tree 12 := .close 19 0xa084a083807387a184a1403184a080a4a08487a380a384938193a0739143a471a37143717031
private theorem box27686_1_gram649_checked : box27686_1_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram647_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram649_run (by decide +kernel)

def box27686_1_gram647 : Tree 12 := .split 10 0x984084a0849340319840a0738073a37143717031 1 7 (-73523893501957) box27686_1_gram648 box27686_1_gram649
private theorem box27686_1_gram647_checked : box27686_1_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram646_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram647_run box27686_1_gram647_left_eq box27686_1_gram647_right_eq box27686_1_gram648_checked box27686_1_gram649_checked

private def box27686_1_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram646_right.bind (run row27686Orientation.signs 31 0xa980a94090a8a084807387a187a084a08490a980a9408073403187a0a983a0738073435187a0984084a7a375a07380735471a37153714371873175317031))).map Grid.toRows)
private def box27686_1_gram650_run0 : Option (Grid 12) := box27686_1_gram650_run0Rows.map Grid.ofRows
private theorem box27686_1_gram650_run0_eq : (box27686_1_gram646_right.bind (run row27686Orientation.signs 31 0xa980a94090a8a084807387a187a084a08490a980a9408073403187a0a983a0738073435187a0984084a7a375a07380735471a37153714371873175317031)) = box27686_1_gram650_run0 := by decide +kernel

private theorem box27686_1_gram650_run : box27686_1_gram646_right.bind (run row27686Orientation.signs 31 0xa980a94090a8a084807387a187a084a08490a980a9408073403187a0a983a0738073435187a0984084a7a375a07380735471a37153714371873175317031) = box27686_1_gram650_run0 :=
  box27686_1_gram650_run0_eq

def box27686_1_gram650 : Tree 12 := .close 31 0xa980a94090a8a084807387a187a084a08490a980a9408073403187a0a983a0738073435187a0984084a7a375a07380735471a37153714371873175317031
private theorem box27686_1_gram650_checked : box27686_1_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram646_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram650_run (by decide +kernel)

def box27686_1_gram646 : Tree 12 := .split 10 0xa0518493507343517051534184a775a154a1a471 3 7 (94865629216979) box27686_1_gram647 box27686_1_gram650
private theorem box27686_1_gram646_checked : box27686_1_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram645_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram646_run box27686_1_gram646_left_eq box27686_1_gram646_right_eq box27686_1_gram647_checked box27686_1_gram650_checked

private def box27686_1_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram645_right.bind (run row27686Orientation.signs 5 0x84a761a5507375a1a471))).map Grid.toRows)
private def box27686_1_gram651_run0 : Option (Grid 12) := box27686_1_gram651_run0Rows.map Grid.ofRows
private theorem box27686_1_gram651_run0_eq : (box27686_1_gram645_right.bind (run row27686Orientation.signs 5 0x84a761a5507375a1a471)) = box27686_1_gram651_run0 := by decide +kernel

private theorem box27686_1_gram651_run : box27686_1_gram645_right.bind (run row27686Orientation.signs 5 0x84a761a5507375a1a471) = box27686_1_gram651_run0 :=
  box27686_1_gram651_run0_eq

private def box27686_1_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram651_run0 0 0 3 7 (94865629216979) false).map Grid.toRows)
private def box27686_1_gram651_left : Option (Grid 12) := box27686_1_gram651_leftRows.map Grid.ofRows
private theorem box27686_1_gram651_left_eq : splitChild? row27686Orientation.signs box27686_1_gram651_run0 0 0 3 7 (94865629216979) false = box27686_1_gram651_left := by decide +kernel

private def box27686_1_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram651_run0 0 0 3 7 (94865629216979) true).map Grid.toRows)
private def box27686_1_gram651_right : Option (Grid 12) := box27686_1_gram651_rightRows.map Grid.ofRows
private theorem box27686_1_gram651_right_eq : splitChild? row27686Orientation.signs box27686_1_gram651_run0 0 0 3 7 (94865629216979) true = box27686_1_gram651_right := by decide +kernel

private def box27686_1_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram651_left.bind (run row27686Orientation.signs 3 0xa05150315371))).map Grid.toRows)
private def box27686_1_gram652_run0 : Option (Grid 12) := box27686_1_gram652_run0Rows.map Grid.ofRows
private theorem box27686_1_gram652_run0_eq : (box27686_1_gram651_left.bind (run row27686Orientation.signs 3 0xa05150315371)) = box27686_1_gram652_run0 := by decide +kernel

private theorem box27686_1_gram652_run : box27686_1_gram651_left.bind (run row27686Orientation.signs 3 0xa05150315371) = box27686_1_gram652_run0 :=
  box27686_1_gram652_run0_eq

private def box27686_1_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram652_run0 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram652_left : Option (Grid 12) := box27686_1_gram652_leftRows.map Grid.ofRows
private theorem box27686_1_gram652_left_eq : splitChild? row27686Orientation.signs box27686_1_gram652_run0 0 0 1 7 (-73523893501957) false = box27686_1_gram652_left := by decide +kernel

private def box27686_1_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram652_run0 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram652_right : Option (Grid 12) := box27686_1_gram652_rightRows.map Grid.ofRows
private theorem box27686_1_gram652_right_eq : splitChild? row27686Orientation.signs box27686_1_gram652_run0 0 0 1 7 (-73523893501957) true = box27686_1_gram652_right := by decide +kernel

private def box27686_1_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram652_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_1_gram653_run0 : Option (Grid 12) := box27686_1_gram653_run0Rows.map Grid.ofRows
private theorem box27686_1_gram653_run0_eq : (box27686_1_gram652_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_1_gram653_run0 := by decide +kernel

private theorem box27686_1_gram653_run : box27686_1_gram652_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_1_gram653_run0 :=
  box27686_1_gram653_run0_eq

def box27686_1_gram653 : Tree 12 := .close 2 0x71a57531
private theorem box27686_1_gram653_checked : box27686_1_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram652_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram653_run (by decide +kernel)

private def box27686_1_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram652_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759543967195718621762182a098409740632082a761a58193914376a287414031a62184a043a761a584938193a2739143a372a45154314031a6219840213043a732a78493a273a372a351403132709840a2735371705184a0327032a7a073807375a1a4715471a371437170517031))).map Grid.toRows)
private def box27686_1_gram654_run0 : Option (Grid 12) := box27686_1_gram654_run0Rows.map Grid.ofRows
private theorem box27686_1_gram654_run0_eq : (box27686_1_gram652_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759543967195718621762182a098409740632082a761a58193914376a287414031a62184a043a761a584938193a2739143a372a45154314031a6219840213043a732a78493a273a372a351403132709840a2735371705184a0327032a7a073807375a1a4715471a371437170517031)) = box27686_1_gram654_run0 := by decide +kernel

private def box27686_1_gram654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram654_run0.bind (run row27686Orientation.signs 29 0x63b996b8b39898b6967563759543967195718621762182a098409740632082a761a58193914376a287414031a62184a043a761a584938193a273))).map Grid.toRows)
private def box27686_1_gram654_run32 : Option (Grid 12) := box27686_1_gram654_run32Rows.map Grid.ofRows
private theorem box27686_1_gram654_run32_eq : (box27686_1_gram654_run0.bind (run row27686Orientation.signs 29 0x63b996b8b39898b6967563759543967195718621762182a098409740632082a761a58193914376a287414031a62184a043a761a584938193a273)) = box27686_1_gram654_run32 := by decide +kernel

private theorem box27686_1_gram654_run : box27686_1_gram652_right.bind (run row27686Orientation.signs 61 0x63b996b8b39898b6967563759543967195718621762182a098409740632082a761a58193914376a287414031a62184a043a761a584938193a2739143a372a45154314031a6219840213043a732a78493a273a372a351403132709840a2735371705184a0327032a7a073807375a1a4715471a371437170517031) = box27686_1_gram654_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x63b996b8b39898b6967563759543967195718621762182a098409740632082a761a58193914376a287414031a62184a043a761a584938193a2739143a372a45154314031a6219840213043a732a78493a273a372a351403132709840a2735371705184a0327032a7a073807375a1a4715471a371437170517031 box27686_1_gram654_run0_eq (box27686_1_gram654_run32_eq)

def box27686_1_gram654 : Tree 12 := .close 61 0x63b996b8b39898b6967563759543967195718621762182a098409740632082a761a58193914376a287414031a62184a043a761a584938193a2739143a372a45154314031a6219840213043a732a78493a273a372a351403132709840a2735371705184a0327032a7a073807375a1a4715471a371437170517031
private theorem box27686_1_gram654_checked : box27686_1_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram652_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram654_run (by decide +kernel)

def box27686_1_gram652 : Tree 12 := .split 3 0xa05150315371 1 7 (-73523893501957) box27686_1_gram653 box27686_1_gram654
private theorem box27686_1_gram652_checked : box27686_1_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram651_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram652_run box27686_1_gram652_left_eq box27686_1_gram652_right_eq box27686_1_gram653_checked box27686_1_gram654_checked

private def box27686_1_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram651_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_1_gram655_run0 : Option (Grid 12) := box27686_1_gram655_run0Rows.map Grid.ofRows
private theorem box27686_1_gram655_run0_eq : (box27686_1_gram651_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_1_gram655_run0 := by decide +kernel

private theorem box27686_1_gram655_run : box27686_1_gram651_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_1_gram655_run0 :=
  box27686_1_gram655_run0_eq

def box27686_1_gram655 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_1_gram655_checked : box27686_1_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram651_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram655_run (by decide +kernel)

def box27686_1_gram651 : Tree 12 := .split 5 0x84a761a5507375a1a471 3 7 (94865629216979) box27686_1_gram652 box27686_1_gram655
private theorem box27686_1_gram651_checked : box27686_1_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram645_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram651_run box27686_1_gram651_left_eq box27686_1_gram651_right_eq box27686_1_gram652_checked box27686_1_gram655_checked

def box27686_1_gram645 : Tree 12 := .split 4 0x9541437197318731 1 10 (132902723294452) box27686_1_gram646 box27686_1_gram651
private theorem box27686_1_gram645_checked : box27686_1_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram643_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram645_run box27686_1_gram645_left_eq box27686_1_gram645_right_eq box27686_1_gram646_checked box27686_1_gram651_checked

def box27686_1_gram643 : Tree 12 := .split 1 0x7531 1 7 (-85399659460456) box27686_1_gram644 box27686_1_gram645
theorem box27686_1_gram643_checked : box27686_1_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram615_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram643_run box27686_1_gram643_left_eq box27686_1_gram643_right_eq box27686_1_gram644_checked box27686_1_gram645_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
