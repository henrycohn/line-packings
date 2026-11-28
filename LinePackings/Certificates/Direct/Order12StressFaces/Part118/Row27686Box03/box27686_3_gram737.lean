module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram707_right.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_3_gram737_run0 : Option (Grid 12) := box27686_3_gram737_run0Rows.map Grid.ofRows
private theorem box27686_3_gram737_run0_eq : (box27686_3_gram707_right.bind (run row27686Orientation.signs 1 0x7531)) = box27686_3_gram737_run0 := by decide +kernel

private theorem box27686_3_gram737_run : box27686_3_gram707_right.bind (run row27686Orientation.signs 1 0x7531) = box27686_3_gram737_run0 :=
  box27686_3_gram737_run0_eq

private def box27686_3_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram737_run0 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram737_left : Option (Grid 12) := box27686_3_gram737_leftRows.map Grid.ofRows
private theorem box27686_3_gram737_left_eq : splitChild? row27686Orientation.signs box27686_3_gram737_run0 0 0 1 7 (-86208089128673) false = box27686_3_gram737_left := by decide +kernel

private def box27686_3_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram737_run0 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram737_right : Option (Grid 12) := box27686_3_gram737_rightRows.map Grid.ofRows
private theorem box27686_3_gram737_right_eq : splitChild? row27686Orientation.signs box27686_3_gram737_run0 0 0 1 7 (-86208089128673) true = box27686_3_gram737_right := by decide +kernel

private def box27686_3_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram737_left.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_3_gram738_run0 : Option (Grid 12) := box27686_3_gram738_run0Rows.map Grid.ofRows
private theorem box27686_3_gram738_run0_eq : (box27686_3_gram737_left.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_3_gram738_run0 := by decide +kernel

private theorem box27686_3_gram738_run : box27686_3_gram737_left.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_3_gram738_run0 :=
  box27686_3_gram738_run0_eq

def box27686_3_gram738 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_3_gram738_checked : box27686_3_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram737_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram738_run (by decide +kernel)

private def box27686_3_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram737_right.bind (run row27686Orientation.signs 3 0x437197318731))).map Grid.toRows)
private def box27686_3_gram739_run0 : Option (Grid 12) := box27686_3_gram739_run0Rows.map Grid.ofRows
private theorem box27686_3_gram739_run0_eq : (box27686_3_gram737_right.bind (run row27686Orientation.signs 3 0x437197318731)) = box27686_3_gram739_run0 := by decide +kernel

private theorem box27686_3_gram739_run : box27686_3_gram737_right.bind (run row27686Orientation.signs 3 0x437197318731) = box27686_3_gram739_run0 :=
  box27686_3_gram739_run0_eq

private def box27686_3_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram739_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram739_left : Option (Grid 12) := box27686_3_gram739_leftRows.map Grid.ofRows
private theorem box27686_3_gram739_left_eq : splitChild? row27686Orientation.signs box27686_3_gram739_run0 0 0 1 10 (133535555458154) false = box27686_3_gram739_left := by decide +kernel

private def box27686_3_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram739_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram739_right : Option (Grid 12) := box27686_3_gram739_rightRows.map Grid.ofRows
private theorem box27686_3_gram739_right_eq : splitChild? row27686Orientation.signs box27686_3_gram739_run0 0 0 1 10 (133535555458154) true = box27686_3_gram739_right := by decide +kernel

private def box27686_3_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram739_left.bind (run row27686Orientation.signs 10 0xa0518493507353714351705184a775a154a1a471))).map Grid.toRows)
private def box27686_3_gram740_run0 : Option (Grid 12) := box27686_3_gram740_run0Rows.map Grid.ofRows
private theorem box27686_3_gram740_run0_eq : (box27686_3_gram739_left.bind (run row27686Orientation.signs 10 0xa0518493507353714351705184a775a154a1a471)) = box27686_3_gram740_run0 := by decide +kernel

private theorem box27686_3_gram740_run : box27686_3_gram739_left.bind (run row27686Orientation.signs 10 0xa0518493507353714351705184a775a154a1a471) = box27686_3_gram740_run0 :=
  box27686_3_gram740_run0_eq

private def box27686_3_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram740_run0 0 0 3 7 (95474591658269) false).map Grid.toRows)
private def box27686_3_gram740_left : Option (Grid 12) := box27686_3_gram740_leftRows.map Grid.ofRows
private theorem box27686_3_gram740_left_eq : splitChild? row27686Orientation.signs box27686_3_gram740_run0 0 0 3 7 (95474591658269) false = box27686_3_gram740_left := by decide +kernel

private def box27686_3_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram740_run0 0 0 3 7 (95474591658269) true).map Grid.toRows)
private def box27686_3_gram740_right : Option (Grid 12) := box27686_3_gram740_rightRows.map Grid.ofRows
private theorem box27686_3_gram740_right_eq : splitChild? row27686Orientation.signs box27686_3_gram740_run0 0 0 3 7 (95474591658269) true = box27686_3_gram740_right := by decide +kernel

private def box27686_3_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram740_left.bind (run row27686Orientation.signs 10 0x984084a0849340319840a0738073a37143717031))).map Grid.toRows)
private def box27686_3_gram741_run0 : Option (Grid 12) := box27686_3_gram741_run0Rows.map Grid.ofRows
private theorem box27686_3_gram741_run0_eq : (box27686_3_gram740_left.bind (run row27686Orientation.signs 10 0x984084a0849340319840a0738073a37143717031)) = box27686_3_gram741_run0 := by decide +kernel

private theorem box27686_3_gram741_run : box27686_3_gram740_left.bind (run row27686Orientation.signs 10 0x984084a0849340319840a0738073a37143717031) = box27686_3_gram741_run0 :=
  box27686_3_gram741_run0_eq

private def box27686_3_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram741_run0 0 0 1 7 (-74376222546302) false).map Grid.toRows)
private def box27686_3_gram741_left : Option (Grid 12) := box27686_3_gram741_leftRows.map Grid.ofRows
private theorem box27686_3_gram741_left_eq : splitChild? row27686Orientation.signs box27686_3_gram741_run0 0 0 1 7 (-74376222546302) false = box27686_3_gram741_left := by decide +kernel

private def box27686_3_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram741_run0 0 0 1 7 (-74376222546302) true).map Grid.toRows)
private def box27686_3_gram741_right : Option (Grid 12) := box27686_3_gram741_rightRows.map Grid.ofRows
private theorem box27686_3_gram741_right_eq : splitChild? row27686Orientation.signs box27686_3_gram741_run0 0 0 1 7 (-74376222546302) true = box27686_3_gram741_right := by decide +kernel

private def box27686_3_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram741_left.bind (run row27686Orientation.signs 13 0x87a1873080a4a08487a3849381939143a471a371437170517531))).map Grid.toRows)
private def box27686_3_gram742_run0 : Option (Grid 12) := box27686_3_gram742_run0Rows.map Grid.ofRows
private theorem box27686_3_gram742_run0_eq : (box27686_3_gram741_left.bind (run row27686Orientation.signs 13 0x87a1873080a4a08487a3849381939143a471a371437170517531)) = box27686_3_gram742_run0 := by decide +kernel

private theorem box27686_3_gram742_run : box27686_3_gram741_left.bind (run row27686Orientation.signs 13 0x87a1873080a4a08487a3849381939143a471a371437170517531) = box27686_3_gram742_run0 :=
  box27686_3_gram742_run0_eq

def box27686_3_gram742 : Tree 12 := .close 13 0x87a1873080a4a08487a3849381939143a471a371437170517531
private theorem box27686_3_gram742_checked : box27686_3_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram741_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram742_run (by decide +kernel)

private def box27686_3_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram741_right.bind (run row27686Orientation.signs 23 0x409884a7a48780a48073984387a184a1a4818741403184a080a487a380a384938193a0739143a471a37143717031))).map Grid.toRows)
private def box27686_3_gram743_run0 : Option (Grid 12) := box27686_3_gram743_run0Rows.map Grid.ofRows
private theorem box27686_3_gram743_run0_eq : (box27686_3_gram741_right.bind (run row27686Orientation.signs 23 0x409884a7a48780a48073984387a184a1a4818741403184a080a487a380a384938193a0739143a471a37143717031)) = box27686_3_gram743_run0 := by decide +kernel

private theorem box27686_3_gram743_run : box27686_3_gram741_right.bind (run row27686Orientation.signs 23 0x409884a7a48780a48073984387a184a1a4818741403184a080a487a380a384938193a0739143a471a37143717031) = box27686_3_gram743_run0 :=
  box27686_3_gram743_run0_eq

def box27686_3_gram743 : Tree 12 := .close 23 0x409884a7a48780a48073984387a184a1a4818741403184a080a487a380a384938193a0739143a471a37143717031
private theorem box27686_3_gram743_checked : box27686_3_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram741_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram743_run (by decide +kernel)

def box27686_3_gram741 : Tree 12 := .split 10 0x984084a0849340319840a0738073a37143717031 1 7 (-74376222546302) box27686_3_gram742 box27686_3_gram743
private theorem box27686_3_gram741_checked : box27686_3_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram740_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram741_run box27686_3_gram741_left_eq box27686_3_gram741_right_eq box27686_3_gram742_checked box27686_3_gram743_checked

private def box27686_3_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram740_right.bind (run row27686Orientation.signs 30 0xa174a490a980984080a4a084807387a187a084a0a4908490a98098408073403184a087a3a0738073a3514351a375a9835471a3715371437175317031))).map Grid.toRows)
private def box27686_3_gram744_run0 : Option (Grid 12) := box27686_3_gram744_run0Rows.map Grid.ofRows
private theorem box27686_3_gram744_run0_eq : (box27686_3_gram740_right.bind (run row27686Orientation.signs 30 0xa174a490a980984080a4a084807387a187a084a0a4908490a98098408073403184a087a3a0738073a3514351a375a9835471a3715371437175317031)) = box27686_3_gram744_run0 := by decide +kernel

private theorem box27686_3_gram744_run : box27686_3_gram740_right.bind (run row27686Orientation.signs 30 0xa174a490a980984080a4a084807387a187a084a0a4908490a98098408073403184a087a3a0738073a3514351a375a9835471a3715371437175317031) = box27686_3_gram744_run0 :=
  box27686_3_gram744_run0_eq

def box27686_3_gram744 : Tree 12 := .close 30 0xa174a490a980984080a4a084807387a187a084a0a4908490a98098408073403184a087a3a0738073a3514351a375a9835471a3715371437175317031
private theorem box27686_3_gram744_checked : box27686_3_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram740_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram744_run (by decide +kernel)

def box27686_3_gram740 : Tree 12 := .split 10 0xa0518493507353714351705184a775a154a1a471 3 7 (95474591658269) box27686_3_gram741 box27686_3_gram744
private theorem box27686_3_gram740_checked : box27686_3_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram739_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram740_run box27686_3_gram740_left_eq box27686_3_gram740_right_eq box27686_3_gram741_checked box27686_3_gram744_checked

private def box27686_3_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram739_right.bind (run row27686Orientation.signs 4 0x61a5507375a1a471))).map Grid.toRows)
private def box27686_3_gram745_run0 : Option (Grid 12) := box27686_3_gram745_run0Rows.map Grid.ofRows
private theorem box27686_3_gram745_run0_eq : (box27686_3_gram739_right.bind (run row27686Orientation.signs 4 0x61a5507375a1a471)) = box27686_3_gram745_run0 := by decide +kernel

private theorem box27686_3_gram745_run : box27686_3_gram739_right.bind (run row27686Orientation.signs 4 0x61a5507375a1a471) = box27686_3_gram745_run0 :=
  box27686_3_gram745_run0_eq

private def box27686_3_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram745_run0 0 0 3 7 (95474591658269) false).map Grid.toRows)
private def box27686_3_gram745_left : Option (Grid 12) := box27686_3_gram745_leftRows.map Grid.ofRows
private theorem box27686_3_gram745_left_eq : splitChild? row27686Orientation.signs box27686_3_gram745_run0 0 0 3 7 (95474591658269) false = box27686_3_gram745_left := by decide +kernel

private def box27686_3_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram745_run0 0 0 3 7 (95474591658269) true).map Grid.toRows)
private def box27686_3_gram745_right : Option (Grid 12) := box27686_3_gram745_rightRows.map Grid.ofRows
private theorem box27686_3_gram745_right_eq : splitChild? row27686Orientation.signs box27686_3_gram745_run0 0 0 3 7 (95474591658269) true = box27686_3_gram745_right := by decide +kernel

private def box27686_3_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram745_left.bind (run row27686Orientation.signs 10 0x43a7a451543143a7a451a351a051543150315371))).map Grid.toRows)
private def box27686_3_gram746_run0 : Option (Grid 12) := box27686_3_gram746_run0Rows.map Grid.ofRows
private theorem box27686_3_gram746_run0_eq : (box27686_3_gram745_left.bind (run row27686Orientation.signs 10 0x43a7a451543143a7a451a351a051543150315371)) = box27686_3_gram746_run0 := by decide +kernel

private theorem box27686_3_gram746_run : box27686_3_gram745_left.bind (run row27686Orientation.signs 10 0x43a7a451543143a7a451a351a051543150315371) = box27686_3_gram746_run0 :=
  box27686_3_gram746_run0_eq

private def box27686_3_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram746_run0 0 0 1 7 (-74376222546302) false).map Grid.toRows)
private def box27686_3_gram746_left : Option (Grid 12) := box27686_3_gram746_leftRows.map Grid.ofRows
private theorem box27686_3_gram746_left_eq : splitChild? row27686Orientation.signs box27686_3_gram746_run0 0 0 1 7 (-74376222546302) false = box27686_3_gram746_left := by decide +kernel

private def box27686_3_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram746_run0 0 0 1 7 (-74376222546302) true).map Grid.toRows)
private def box27686_3_gram746_right : Option (Grid 12) := box27686_3_gram746_rightRows.map Grid.ofRows
private theorem box27686_3_gram746_right_eq : splitChild? row27686Orientation.signs box27686_3_gram746_run0 0 0 1 7 (-74376222546302) true = box27686_3_gram746_right := by decide +kernel

private def box27686_3_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram746_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_3_gram747_run0 : Option (Grid 12) := box27686_3_gram747_run0Rows.map Grid.ofRows
private theorem box27686_3_gram747_run0_eq : (box27686_3_gram746_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_3_gram747_run0 := by decide +kernel

private theorem box27686_3_gram747_run : box27686_3_gram746_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_3_gram747_run0 :=
  box27686_3_gram747_run0_eq

def box27686_3_gram747 : Tree 12 := .close 2 0xa1757531
private theorem box27686_3_gram747_checked : box27686_3_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram746_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram747_run (by decide +kernel)

private def box27686_3_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram746_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375954395718621762182a082a761a58193a27391438741a6219840974043a761a5a62184a0213032a784938193a27376539143a3726372a451a351a051543150314031327043a7a27354715371a4517051543198a03270a94043a732a7a073807375a1a471a3714371705170314031))).map Grid.toRows)
private def box27686_3_gram748_run0 : Option (Grid 12) := box27686_3_gram748_run0Rows.map Grid.ofRows
private theorem box27686_3_gram748_run0_eq : (box27686_3_gram746_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375954395718621762182a082a761a58193a27391438741a6219840974043a761a5a62184a0213032a784938193a27376539143a3726372a451a351a051543150314031327043a7a27354715371a4517051543198a03270a94043a732a7a073807375a1a471a3714371705170314031)) = box27686_3_gram748_run0 := by decide +kernel

private def box27686_3_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram748_run0.bind (run row27686Orientation.signs 29 0x63b996b8b39898b696756375954395718621762182a082a761a58193a27391438741a6219840974043a761a5a62184a0213032a784938193a273))).map Grid.toRows)
private def box27686_3_gram748_run32 : Option (Grid 12) := box27686_3_gram748_run32Rows.map Grid.ofRows
private theorem box27686_3_gram748_run32_eq : (box27686_3_gram748_run0.bind (run row27686Orientation.signs 29 0x63b996b8b39898b696756375954395718621762182a082a761a58193a27391438741a6219840974043a761a5a62184a0213032a784938193a273)) = box27686_3_gram748_run32 := by decide +kernel

private theorem box27686_3_gram748_run : box27686_3_gram746_right.bind (run row27686Orientation.signs 61 0x63b996b8b39898b696756375954395718621762182a082a761a58193a27391438741a6219840974043a761a5a62184a0213032a784938193a27376539143a3726372a451a351a051543150314031327043a7a27354715371a4517051543198a03270a94043a732a7a073807375a1a471a3714371705170314031) = box27686_3_gram748_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x63b996b8b39898b696756375954395718621762182a082a761a58193a27391438741a6219840974043a761a5a62184a0213032a784938193a27376539143a3726372a451a351a051543150314031327043a7a27354715371a4517051543198a03270a94043a732a7a073807375a1a471a3714371705170314031 box27686_3_gram748_run0_eq (box27686_3_gram748_run32_eq)

def box27686_3_gram748 : Tree 12 := .close 61 0x63b996b8b39898b696756375954395718621762182a082a761a58193a27391438741a6219840974043a761a5a62184a0213032a784938193a27376539143a3726372a451a351a051543150314031327043a7a27354715371a4517051543198a03270a94043a732a7a073807375a1a471a3714371705170314031
private theorem box27686_3_gram748_checked : box27686_3_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram746_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram748_run (by decide +kernel)

def box27686_3_gram746 : Tree 12 := .split 10 0x43a7a451543143a7a451a351a051543150315371 1 7 (-74376222546302) box27686_3_gram747 box27686_3_gram748
private theorem box27686_3_gram746_checked : box27686_3_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram745_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram746_run box27686_3_gram746_left_eq box27686_3_gram746_right_eq box27686_3_gram747_checked box27686_3_gram748_checked

private def box27686_3_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram745_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_3_gram749_run0 : Option (Grid 12) := box27686_3_gram749_run0Rows.map Grid.ofRows
private theorem box27686_3_gram749_run0_eq : (box27686_3_gram745_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_3_gram749_run0 := by decide +kernel

private theorem box27686_3_gram749_run : box27686_3_gram745_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_3_gram749_run0 :=
  box27686_3_gram749_run0_eq

def box27686_3_gram749 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_3_gram749_checked : box27686_3_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram745_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram749_run (by decide +kernel)

def box27686_3_gram745 : Tree 12 := .split 4 0x61a5507375a1a471 3 7 (95474591658269) box27686_3_gram746 box27686_3_gram749
private theorem box27686_3_gram745_checked : box27686_3_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram739_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram745_run box27686_3_gram745_left_eq box27686_3_gram745_right_eq box27686_3_gram746_checked box27686_3_gram749_checked

def box27686_3_gram739 : Tree 12 := .split 3 0x437197318731 1 10 (133535555458154) box27686_3_gram740 box27686_3_gram745
private theorem box27686_3_gram739_checked : box27686_3_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram737_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram739_run box27686_3_gram739_left_eq box27686_3_gram739_right_eq box27686_3_gram740_checked box27686_3_gram745_checked

def box27686_3_gram737 : Tree 12 := .split 1 0x7531 1 7 (-86208089128673) box27686_3_gram738 box27686_3_gram739
theorem box27686_3_gram737_checked : box27686_3_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram707_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram737_run box27686_3_gram737_left_eq box27686_3_gram737_right_eq box27686_3_gram738_checked box27686_3_gram739_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
