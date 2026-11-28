module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.Bounds

/-! # Gram checks for row 27658 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram25_left.bind (run row27658Orientation.signs 12 0xb083405140314350a175b384507354714371807150717310))).map Grid.toRows)
private def box27658_5_gram26_run0 : Option (Grid 12) := box27658_5_gram26_run0Rows.map Grid.ofRows
private theorem box27658_5_gram26_run0_eq : (box27658_5_gram25_left.bind (run row27658Orientation.signs 12 0xb083405140314350a175b384507354714371807150717310)) = box27658_5_gram26_run0 := by decide +kernel

private theorem box27658_5_gram26_run : box27658_5_gram25_left.bind (run row27658Orientation.signs 12 0xb083405140314350a175b384507354714371807150717310) = box27658_5_gram26_run0 :=
  box27658_5_gram26_run0_eq

private def box27658_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram26_run0 0 0 0 7 (77427599344693) false).map Grid.toRows)
private def box27658_5_gram26_left : Option (Grid 12) := box27658_5_gram26_leftRows.map Grid.ofRows
private theorem box27658_5_gram26_left_eq : splitChild? row27658Orientation.signs box27658_5_gram26_run0 0 0 0 7 (77427599344693) false = box27658_5_gram26_left := by decide +kernel

private def box27658_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram26_run0 0 0 0 7 (77427599344693) true).map Grid.toRows)
private def box27658_5_gram26_right : Option (Grid 12) := box27658_5_gram26_rightRows.map Grid.ofRows
private theorem box27658_5_gram26_right_eq : splitChild? row27658Orientation.signs box27658_5_gram26_run0 0 0 0 7 (77427599344693) true = box27658_5_gram26_right := by decide +kernel

private def box27658_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram26_left.bind (run row27658Orientation.signs 32 0x6397b38476329740b5409540639790734031b290437092709740b184b084b19390734051403143709170974021306120b38491739073807360737632547143715071403143703270974071307310))).map Grid.toRows)
private def box27658_5_gram27_run0 : Option (Grid 12) := box27658_5_gram27_run0Rows.map Grid.ofRows
private theorem box27658_5_gram27_run0_eq : (box27658_5_gram26_left.bind (run row27658Orientation.signs 32 0x6397b38476329740b5409540639790734031b290437092709740b184b084b19390734051403143709170974021306120b38491739073807360737632547143715071403143703270974071307310)) = box27658_5_gram27_run0 := by decide +kernel

private def box27658_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram27_run0.bind (run row27658Orientation.signs 7 0x6397b38476329740b54095406397))).map Grid.toRows)
private def box27658_5_gram27_run32 : Option (Grid 12) := box27658_5_gram27_run32Rows.map Grid.ofRows
private theorem box27658_5_gram27_run32_eq : (box27658_5_gram27_run0.bind (run row27658Orientation.signs 7 0x6397b38476329740b54095406397)) = box27658_5_gram27_run32 := by decide +kernel

private theorem box27658_5_gram27_run : box27658_5_gram26_left.bind (run row27658Orientation.signs 39 0x6397b38476329740b5409540639790734031b290437092709740b184b084b19390734051403143709170974021306120b38491739073807360737632547143715071403143703270974071307310) = box27658_5_gram27_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x6397b38476329740b5409540639790734031b290437092709740b184b084b19390734051403143709170974021306120b38491739073807360737632547143715071403143703270974071307310 box27658_5_gram27_run0_eq (box27658_5_gram27_run32_eq)

private def box27658_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram27_run32 0 0 1 7 (-130695249541853) false).map Grid.toRows)
private def box27658_5_gram27_left : Option (Grid 12) := box27658_5_gram27_leftRows.map Grid.ofRows
private theorem box27658_5_gram27_left_eq : splitChild? row27658Orientation.signs box27658_5_gram27_run32 0 0 1 7 (-130695249541853) false = box27658_5_gram27_left := by decide +kernel

private def box27658_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram27_run32 0 0 1 7 (-130695249541853) true).map Grid.toRows)
private def box27658_5_gram27_right : Option (Grid 12) := box27658_5_gram27_rightRows.map Grid.ofRows
private theorem box27658_5_gram27_right_eq : splitChild? row27658Orientation.signs box27658_5_gram27_run32 0 0 1 7 (-130695249541853) true = box27658_5_gram27_right := by decide +kernel

private def box27658_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram27_left.bind (run row27658Orientation.signs 32 0xa8b4a893a493a952a452a3524371a861a261a4514251534142318621b49098703270974071307310a3b9a9b6b6a5a165b384b084b593987386739573657382735273617321739073807376326532613254714371327180714071a3515341703140314370327071307310))).map Grid.toRows)
private def box27658_5_gram28_run0 : Option (Grid 12) := box27658_5_gram28_run0Rows.map Grid.ofRows
private theorem box27658_5_gram28_run0_eq : (box27658_5_gram27_left.bind (run row27658Orientation.signs 32 0xa8b4a893a493a952a452a3524371a861a261a4514251534142318621b49098703270974071307310a3b9a9b6b6a5a165b384b084b593987386739573657382735273617321739073807376326532613254714371327180714071a3515341703140314370327071307310)) = box27658_5_gram28_run0 := by decide +kernel

private def box27658_5_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram28_run0.bind (run row27658Orientation.signs 21 0xa8b4a893a493a952a452a3524371a861a261a4514251534142318621b49098703270974071307310a3b9))).map Grid.toRows)
private def box27658_5_gram28_run32 : Option (Grid 12) := box27658_5_gram28_run32Rows.map Grid.ofRows
private theorem box27658_5_gram28_run32_eq : (box27658_5_gram28_run0.bind (run row27658Orientation.signs 21 0xa8b4a893a493a952a452a3524371a861a261a4514251534142318621b49098703270974071307310a3b9)) = box27658_5_gram28_run32 := by decide +kernel

private theorem box27658_5_gram28_run : box27658_5_gram27_left.bind (run row27658Orientation.signs 53 0xa8b4a893a493a952a452a3524371a861a261a4514251534142318621b49098703270974071307310a3b9a9b6b6a5a165b384b084b593987386739573657382735273617321739073807376326532613254714371327180714071a3515341703140314370327071307310) = box27658_5_gram28_run32 :=
  run_from_eq row27658Orientation.signs 32 21 0xa8b4a893a493a952a452a3524371a861a261a4514251534142318621b49098703270974071307310a3b9a9b6b6a5a165b384b084b593987386739573657382735273617321739073807376326532613254714371327180714071a3515341703140314370327071307310 box27658_5_gram28_run0_eq (box27658_5_gram28_run32_eq)

def box27658_5_gram28 : Tree 12 := .close 53 0xa8b4a893a493a952a452a3524371a861a261a4514251534142318621b49098703270974071307310a3b9a9b6b6a5a165b384b084b593987386739573657382735273617321739073807376326532613254714371327180714071a3515341703140314370327071307310
private theorem box27658_5_gram28_checked : box27658_5_gram28.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram28_run (by decide +kernel)

private def box27658_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram27_right.bind (run row27658Orientation.signs 22 0x639776326397763263979740954065bab38490739740b5404310b08450734051534140317632547143715071))).map Grid.toRows)
private def box27658_5_gram29_run0 : Option (Grid 12) := box27658_5_gram29_run0Rows.map Grid.ofRows
private theorem box27658_5_gram29_run0_eq : (box27658_5_gram27_right.bind (run row27658Orientation.signs 22 0x639776326397763263979740954065bab38490739740b5404310b08450734051534140317632547143715071)) = box27658_5_gram29_run0 := by decide +kernel

private theorem box27658_5_gram29_run : box27658_5_gram27_right.bind (run row27658Orientation.signs 22 0x639776326397763263979740954065bab38490739740b5404310b08450734051534140317632547143715071) = box27658_5_gram29_run0 :=
  box27658_5_gram29_run0_eq

private def box27658_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram29_run0 0 0 0 7 (71583194833992) false).map Grid.toRows)
private def box27658_5_gram29_left : Option (Grid 12) := box27658_5_gram29_leftRows.map Grid.ofRows
private theorem box27658_5_gram29_left_eq : splitChild? row27658Orientation.signs box27658_5_gram29_run0 0 0 0 7 (71583194833992) false = box27658_5_gram29_left := by decide +kernel

private def box27658_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram29_run0 0 0 0 7 (71583194833992) true).map Grid.toRows)
private def box27658_5_gram29_right : Option (Grid 12) := box27658_5_gram29_rightRows.map Grid.ofRows
private theorem box27658_5_gram29_right_eq : splitChild? row27658Orientation.signs box27658_5_gram29_run0 0 0 0 7 (71583194833992) true = box27658_5_gram29_right := by decide +kernel

private def box27658_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram29_left.bind (run row27658Orientation.signs 32 0x21bab287a296b7a5a975a175b593b193a9739573a763a753a752b352a3527632b261a2615341a321b790437092708270917021709740b54095402130a3b96397a9b6b296b6a5a265a165b384b0849174b5939573657352736173907380735073763261324371a3515341403143709270327097407310))).map Grid.toRows)
private def box27658_5_gram30_run0 : Option (Grid 12) := box27658_5_gram30_run0Rows.map Grid.ofRows
private theorem box27658_5_gram30_run0_eq : (box27658_5_gram29_left.bind (run row27658Orientation.signs 32 0x21bab287a296b7a5a975a175b593b193a9739573a763a753a752b352a3527632b261a2615341a321b790437092708270917021709740b54095402130a3b96397a9b6b296b6a5a265a165b384b0849174b5939573657352736173907380735073763261324371a3515341403143709270327097407310)) = box27658_5_gram30_run0 := by decide +kernel

private def box27658_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram30_run0.bind (run row27658Orientation.signs 27 0x21bab287a296b7a5a975a175b593b193a9739573a763a753a752b352a3527632b261a2615341a321b790437092708270917021709740))).map Grid.toRows)
private def box27658_5_gram30_run32 : Option (Grid 12) := box27658_5_gram30_run32Rows.map Grid.ofRows
private theorem box27658_5_gram30_run32_eq : (box27658_5_gram30_run0.bind (run row27658Orientation.signs 27 0x21bab287a296b7a5a975a175b593b193a9739573a763a753a752b352a3527632b261a2615341a321b790437092708270917021709740)) = box27658_5_gram30_run32 := by decide +kernel

private theorem box27658_5_gram30_run : box27658_5_gram29_left.bind (run row27658Orientation.signs 59 0x21bab287a296b7a5a975a175b593b193a9739573a763a753a752b352a3527632b261a2615341a321b790437092708270917021709740b54095402130a3b96397a9b6b296b6a5a265a165b384b0849174b5939573657352736173907380735073763261324371a3515341403143709270327097407310) = box27658_5_gram30_run32 :=
  run_from_eq row27658Orientation.signs 32 27 0x21bab287a296b7a5a975a175b593b193a9739573a763a753a752b352a3527632b261a2615341a321b790437092708270917021709740b54095402130a3b96397a9b6b296b6a5a265a165b384b0849174b5939573657352736173907380735073763261324371a3515341403143709270327097407310 box27658_5_gram30_run0_eq (box27658_5_gram30_run32_eq)

def box27658_5_gram30 : Tree 12 := .close 59 0x21bab287a296b7a5a975a175b593b193a9739573a763a753a752b352a3527632b261a2615341a321b790437092708270917021709740b54095402130a3b96397a9b6b296b6a5a265a165b384b0849174b5939573657352736173907380735073763261324371a3515341403143709270327097407310
private theorem box27658_5_gram30_checked : box27658_5_gram30.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram30_run (by decide +kernel)

private def box27658_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram29_right.bind (run row27658Orientation.signs 26 0xa65365a2a3526532a26153412130a3b96397a9b6b6a5a165b384b593957365735273617376326132437153414370327097407310))).map Grid.toRows)
private def box27658_5_gram31_run0 : Option (Grid 12) := box27658_5_gram31_run0Rows.map Grid.ofRows
private theorem box27658_5_gram31_run0_eq : (box27658_5_gram29_right.bind (run row27658Orientation.signs 26 0xa65365a2a3526532a26153412130a3b96397a9b6b6a5a165b384b593957365735273617376326132437153414370327097407310)) = box27658_5_gram31_run0 := by decide +kernel

private theorem box27658_5_gram31_run : box27658_5_gram29_right.bind (run row27658Orientation.signs 26 0xa65365a2a3526532a26153412130a3b96397a9b6b6a5a165b384b593957365735273617376326132437153414370327097407310) = box27658_5_gram31_run0 :=
  box27658_5_gram31_run0_eq

def box27658_5_gram31 : Tree 12 := .close 26 0xa65365a2a3526532a26153412130a3b96397a9b6b6a5a165b384b593957365735273617376326132437153414370327097407310
private theorem box27658_5_gram31_checked : box27658_5_gram31.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram31_run (by decide +kernel)

def box27658_5_gram29 : Tree 12 := .split 22 0x639776326397763263979740954065bab38490739740b5404310b08450734051534140317632547143715071 0 7 (71583194833992) box27658_5_gram30 box27658_5_gram31
private theorem box27658_5_gram29_checked : box27658_5_gram29.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram29_run box27658_5_gram29_left_eq box27658_5_gram29_right_eq box27658_5_gram30_checked box27658_5_gram31_checked

def box27658_5_gram27 : Tree 12 := .split 39 0x6397b38476329740b5409540639790734031b290437092709740b184b084b19390734051403143709170974021306120b38491739073807360737632547143715071403143703270974071307310 1 7 (-130695249541853) box27658_5_gram28 box27658_5_gram29
private theorem box27658_5_gram27_checked : box27658_5_gram27.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram27_run box27658_5_gram27_left_eq box27658_5_gram27_right_eq box27658_5_gram28_checked box27658_5_gram29_checked

private def box27658_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram26_right.bind (run row27658Orientation.signs 32 0xa065a0b4b0a4b084a4936573847380736073507365a2a952a452a352a052763243715071a261a4515341423170314031b49092703270a9509540713073106397a165b0846573527361732173907380735073a05276325471537143715071a35153417031403143703270974071307310))).map Grid.toRows)
private def box27658_5_gram32_run0 : Option (Grid 12) := box27658_5_gram32_run0Rows.map Grid.ofRows
private theorem box27658_5_gram32_run0_eq : (box27658_5_gram26_right.bind (run row27658Orientation.signs 32 0xa065a0b4b0a4b084a4936573847380736073507365a2a952a452a352a052763243715071a261a4515341423170314031b49092703270a9509540713073106397a165b0846573527361732173907380735073a05276325471537143715071a35153417031403143703270974071307310)) = box27658_5_gram32_run0 := by decide +kernel

private def box27658_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram32_run0.bind (run row27658Orientation.signs 24 0xa065a0b4b0a4b084a4936573847380736073507365a2a952a452a352a052763243715071a261a4515341423170314031))).map Grid.toRows)
private def box27658_5_gram32_run32 : Option (Grid 12) := box27658_5_gram32_run32Rows.map Grid.ofRows
private theorem box27658_5_gram32_run32_eq : (box27658_5_gram32_run0.bind (run row27658Orientation.signs 24 0xa065a0b4b0a4b084a4936573847380736073507365a2a952a452a352a052763243715071a261a4515341423170314031)) = box27658_5_gram32_run32 := by decide +kernel

private theorem box27658_5_gram32_run : box27658_5_gram26_right.bind (run row27658Orientation.signs 56 0xa065a0b4b0a4b084a4936573847380736073507365a2a952a452a352a052763243715071a261a4515341423170314031b49092703270a9509540713073106397a165b0846573527361732173907380735073a05276325471537143715071a35153417031403143703270974071307310) = box27658_5_gram32_run32 :=
  run_from_eq row27658Orientation.signs 32 24 0xa065a0b4b0a4b084a4936573847380736073507365a2a952a452a352a052763243715071a261a4515341423170314031b49092703270a9509540713073106397a165b0846573527361732173907380735073a05276325471537143715071a35153417031403143703270974071307310 box27658_5_gram32_run0_eq (box27658_5_gram32_run32_eq)

def box27658_5_gram32 : Tree 12 := .close 56 0xa065a0b4b0a4b084a4936573847380736073507365a2a952a452a352a052763243715071a261a4515341423170314031b49092703270a9509540713073106397a165b0846573527361732173907380735073a05276325471537143715071a35153417031403143703270974071307310
private theorem box27658_5_gram32_checked : box27658_5_gram32.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram32_run (by decide +kernel)

def box27658_5_gram26 : Tree 12 := .split 12 0xb083405140314350a175b384507354714371807150717310 0 7 (77427599344693) box27658_5_gram27 box27658_5_gram32
theorem box27658_5_gram26_checked : box27658_5_gram26.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram26_run box27658_5_gram26_left_eq box27658_5_gram26_right_eq box27658_5_gram27_checked box27658_5_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
