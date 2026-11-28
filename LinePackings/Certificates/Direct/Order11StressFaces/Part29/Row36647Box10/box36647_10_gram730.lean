module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_10_gram730_run : box36647_10_gram702_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram702_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram702_right

private def box36647_10_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram702_right 0 0 5 6 (148844954453673) false).map Grid.toRows)
private def box36647_10_gram730_left : Option (Grid 11) := box36647_10_gram730_leftRows.map Grid.ofRows
private theorem box36647_10_gram730_left_eq : splitChild? row36647Orientation.signs box36647_10_gram702_right 0 0 5 6 (148844954453673) false = box36647_10_gram730_left := by decide +kernel

private def box36647_10_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram702_right 0 0 5 6 (148844954453673) true).map Grid.toRows)
private def box36647_10_gram730_right : Option (Grid 11) := box36647_10_gram730_rightRows.map Grid.ofRows
private theorem box36647_10_gram730_right_eq : splitChild? row36647Orientation.signs box36647_10_gram702_right 0 0 5 6 (148844954453673) true = box36647_10_gram730_right := by decide +kernel

private def box36647_10_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram730_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
private def box36647_10_gram731_run0 : Option (Grid 11) := box36647_10_gram731_run0Rows.map Grid.ofRows
private theorem box36647_10_gram731_run0_eq : (box36647_10_gram730_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_10_gram731_run0 := by decide +kernel

private theorem box36647_10_gram731_run : box36647_10_gram730_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_10_gram731_run0 :=
  box36647_10_gram731_run0_eq

private def box36647_10_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram731_run0 0 0 4 6 (-123794306852361) false).map Grid.toRows)
private def box36647_10_gram731_left : Option (Grid 11) := box36647_10_gram731_leftRows.map Grid.ofRows
private theorem box36647_10_gram731_left_eq : splitChild? row36647Orientation.signs box36647_10_gram731_run0 0 0 4 6 (-123794306852361) false = box36647_10_gram731_left := by decide +kernel

private def box36647_10_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram731_run0 0 0 4 6 (-123794306852361) true).map Grid.toRows)
private def box36647_10_gram731_right : Option (Grid 11) := box36647_10_gram731_rightRows.map Grid.ofRows
private theorem box36647_10_gram731_right_eq : splitChild? row36647Orientation.signs box36647_10_gram731_run0 0 0 4 6 (-123794306852361) true = box36647_10_gram731_right := by decide +kernel

private theorem box36647_10_gram732_run : box36647_10_gram731_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram731_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram731_left

private def box36647_10_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram731_left 0 0 4 5 (123794306852360) false).map Grid.toRows)
private def box36647_10_gram732_left : Option (Grid 11) := box36647_10_gram732_leftRows.map Grid.ofRows
private theorem box36647_10_gram732_left_eq : splitChild? row36647Orientation.signs box36647_10_gram731_left 0 0 4 5 (123794306852360) false = box36647_10_gram732_left := by decide +kernel

private def box36647_10_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram731_left 0 0 4 5 (123794306852360) true).map Grid.toRows)
private def box36647_10_gram732_right : Option (Grid 11) := box36647_10_gram732_rightRows.map Grid.ofRows
private theorem box36647_10_gram732_right_eq : splitChild? row36647Orientation.signs box36647_10_gram731_left 0 0 4 5 (123794306852360) true = box36647_10_gram732_right := by decide +kernel

private def box36647_10_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram732_left.bind (run row36647Orientation.signs 4 0x61949154a9649564))).map Grid.toRows)
private def box36647_10_gram733_run0 : Option (Grid 11) := box36647_10_gram733_run0Rows.map Grid.ofRows
private theorem box36647_10_gram733_run0_eq : (box36647_10_gram732_left.bind (run row36647Orientation.signs 4 0x61949154a9649564)) = box36647_10_gram733_run0 := by decide +kernel

private theorem box36647_10_gram733_run : box36647_10_gram732_left.bind (run row36647Orientation.signs 4 0x61949154a9649564) = box36647_10_gram733_run0 :=
  box36647_10_gram733_run0_eq

private def box36647_10_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram733_run0 0 0 5 6 (123794306852360) false).map Grid.toRows)
private def box36647_10_gram733_left : Option (Grid 11) := box36647_10_gram733_leftRows.map Grid.ofRows
private theorem box36647_10_gram733_left_eq : splitChild? row36647Orientation.signs box36647_10_gram733_run0 0 0 5 6 (123794306852360) false = box36647_10_gram733_left := by decide +kernel

private def box36647_10_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram733_run0 0 0 5 6 (123794306852360) true).map Grid.toRows)
private def box36647_10_gram733_right : Option (Grid 11) := box36647_10_gram733_rightRows.map Grid.ofRows
private theorem box36647_10_gram733_right_eq : splitChild? row36647Orientation.signs box36647_10_gram733_run0 0 0 5 6 (123794306852360) true = box36647_10_gram733_right := by decide +kernel

private def box36647_10_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram733_left.bind (run row36647Orientation.signs 8 0xa654a4625462a4526542425142a621a6a465a265))).map Grid.toRows)
private def box36647_10_gram734_run0 : Option (Grid 11) := box36647_10_gram734_run0Rows.map Grid.ofRows
private theorem box36647_10_gram734_run0_eq : (box36647_10_gram733_left.bind (run row36647Orientation.signs 8 0xa654a4625462a4526542425142a621a6a465a265)) = box36647_10_gram734_run0 := by decide +kernel

private def box36647_10_gram734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram734_run0.bind (run row36647Orientation.signs 2 0xa654a462))).map Grid.toRows)
private def box36647_10_gram734_run8 : Option (Grid 11) := box36647_10_gram734_run8Rows.map Grid.ofRows
private theorem box36647_10_gram734_run8_eq : (box36647_10_gram734_run0.bind (run row36647Orientation.signs 2 0xa654a462)) = box36647_10_gram734_run8 := by decide +kernel

private theorem box36647_10_gram734_run : box36647_10_gram733_left.bind (run row36647Orientation.signs 10 0xa654a4625462a4526542425142a621a6a465a265) = box36647_10_gram734_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa654a4625462a4526542425142a621a6a465a265 box36647_10_gram734_run0_eq (box36647_10_gram734_run8_eq)

def box36647_10_gram734 : Tree 11 := .close 10 0xa654a4625462a4526542425142a621a6a465a265
private theorem box36647_10_gram734_checked : box36647_10_gram734.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram733_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram734_run (by decide +kernel)

private def box36647_10_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram733_right.bind (run row36647Orientation.signs 8 0xa294a264a492a462a94292a1a961425121a942966194a9649154a452615292a1425121a942a69276a26595647652))).map Grid.toRows)
private def box36647_10_gram735_run0 : Option (Grid 11) := box36647_10_gram735_run0Rows.map Grid.ofRows
private theorem box36647_10_gram735_run0_eq : (box36647_10_gram733_right.bind (run row36647Orientation.signs 8 0xa294a264a492a462a94292a1a961425121a942966194a9649154a452615292a1425121a942a69276a26595647652)) = box36647_10_gram735_run0 := by decide +kernel

private def box36647_10_gram735_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram735_run0.bind (run row36647Orientation.signs 8 0xa294a264a492a462a94292a1a961425121a942966194a9649154a4526152))).map Grid.toRows)
private def box36647_10_gram735_run8 : Option (Grid 11) := box36647_10_gram735_run8Rows.map Grid.ofRows
private theorem box36647_10_gram735_run8_eq : (box36647_10_gram735_run0.bind (run row36647Orientation.signs 8 0xa294a264a492a462a94292a1a961425121a942966194a9649154a4526152)) = box36647_10_gram735_run8 := by decide +kernel

private def box36647_10_gram735_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram735_run8.bind (run row36647Orientation.signs 7 0xa294a264a492a462a94292a1a961))).map Grid.toRows)
private def box36647_10_gram735_run16 : Option (Grid 11) := box36647_10_gram735_run16Rows.map Grid.ofRows
private theorem box36647_10_gram735_run16_eq : (box36647_10_gram735_run8.bind (run row36647Orientation.signs 7 0xa294a264a492a462a94292a1a961)) = box36647_10_gram735_run16 := by decide +kernel

private theorem box36647_10_gram735_run : box36647_10_gram733_right.bind (run row36647Orientation.signs 23 0xa294a264a492a462a94292a1a961425121a942966194a9649154a452615292a1425121a942a69276a26595647652) = box36647_10_gram735_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa294a264a492a462a94292a1a961425121a942966194a9649154a452615292a1425121a942a69276a26595647652 box36647_10_gram735_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa294a264a492a462a94292a1a961425121a942966194a9649154a4526152 box36647_10_gram735_run8_eq (box36647_10_gram735_run16_eq))

def box36647_10_gram735 : Tree 11 := .close 23 0xa294a264a492a462a94292a1a961425121a942966194a9649154a452615292a1425121a942a69276a26595647652
private theorem box36647_10_gram735_checked : box36647_10_gram735.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram733_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram735_run (by decide +kernel)

def box36647_10_gram733 : Tree 11 := .split 4 0x61949154a9649564 5 6 (123794306852360) box36647_10_gram734 box36647_10_gram735
private theorem box36647_10_gram733_checked : box36647_10_gram733.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram732_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram733_run box36647_10_gram733_left_eq box36647_10_gram733_right_eq box36647_10_gram734_checked box36647_10_gram735_checked

private def box36647_10_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram732_right.bind (run row36647Orientation.signs 8 0x42969264429692a4a264a462425121a9429692a1a96161949164615221a961949154a9649564a451))).map Grid.toRows)
private def box36647_10_gram736_run0 : Option (Grid 11) := box36647_10_gram736_run0Rows.map Grid.ofRows
private theorem box36647_10_gram736_run0_eq : (box36647_10_gram732_right.bind (run row36647Orientation.signs 8 0x42969264429692a4a264a462425121a9429692a1a96161949164615221a961949154a9649564a451)) = box36647_10_gram736_run0 := by decide +kernel

private def box36647_10_gram736_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram736_run0.bind (run row36647Orientation.signs 8 0x42969264429692a4a264a462425121a9429692a1a9616194))).map Grid.toRows)
private def box36647_10_gram736_run8 : Option (Grid 11) := box36647_10_gram736_run8Rows.map Grid.ofRows
private theorem box36647_10_gram736_run8_eq : (box36647_10_gram736_run0.bind (run row36647Orientation.signs 8 0x42969264429692a4a264a462425121a9429692a1a9616194)) = box36647_10_gram736_run8 := by decide +kernel

private def box36647_10_gram736_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram736_run8.bind (run row36647Orientation.signs 4 0x42969264429692a4))).map Grid.toRows)
private def box36647_10_gram736_run16 : Option (Grid 11) := box36647_10_gram736_run16Rows.map Grid.ofRows
private theorem box36647_10_gram736_run16_eq : (box36647_10_gram736_run8.bind (run row36647Orientation.signs 4 0x42969264429692a4)) = box36647_10_gram736_run16 := by decide +kernel

private theorem box36647_10_gram736_run : box36647_10_gram732_right.bind (run row36647Orientation.signs 20 0x42969264429692a4a264a462425121a9429692a1a96161949164615221a961949154a9649564a451) = box36647_10_gram736_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x42969264429692a4a264a462425121a9429692a1a96161949164615221a961949154a9649564a451 box36647_10_gram736_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x42969264429692a4a264a462425121a9429692a1a9616194 box36647_10_gram736_run8_eq (box36647_10_gram736_run16_eq))

def box36647_10_gram736 : Tree 11 := .close 20 0x42969264429692a4a264a462425121a9429692a1a96161949164615221a961949154a9649564a451
private theorem box36647_10_gram736_checked : box36647_10_gram736.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram732_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram736_run (by decide +kernel)

def box36647_10_gram732 : Tree 11 := .split 0 0x0 4 5 (123794306852360) box36647_10_gram733 box36647_10_gram736
private theorem box36647_10_gram732_checked : box36647_10_gram732.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram731_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram732_run box36647_10_gram732_left_eq box36647_10_gram732_right_eq box36647_10_gram733_checked box36647_10_gram736_checked

private def box36647_10_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram731_right.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_10_gram737_run0 : Option (Grid 11) := box36647_10_gram737_run0Rows.map Grid.ofRows
private theorem box36647_10_gram737_run0_eq : (box36647_10_gram731_right.bind (run row36647Orientation.signs 1 0x9564)) = box36647_10_gram737_run0 := by decide +kernel

private theorem box36647_10_gram737_run : box36647_10_gram731_right.bind (run row36647Orientation.signs 1 0x9564) = box36647_10_gram737_run0 :=
  box36647_10_gram737_run0_eq

private def box36647_10_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram737_run0 0 0 4 5 (123794306852360) false).map Grid.toRows)
private def box36647_10_gram737_left : Option (Grid 11) := box36647_10_gram737_leftRows.map Grid.ofRows
private theorem box36647_10_gram737_left_eq : splitChild? row36647Orientation.signs box36647_10_gram737_run0 0 0 4 5 (123794306852360) false = box36647_10_gram737_left := by decide +kernel

private def box36647_10_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram737_run0 0 0 4 5 (123794306852360) true).map Grid.toRows)
private def box36647_10_gram737_right : Option (Grid 11) := box36647_10_gram737_rightRows.map Grid.ofRows
private theorem box36647_10_gram737_right_eq : splitChild? row36647Orientation.signs box36647_10_gram737_run0 0 0 4 5 (123794306852360) true = box36647_10_gram737_right := by decide +kernel

private def box36647_10_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram737_left.bind (run row36647Orientation.signs 8 0x6254546264526542425121a942a6a265a964a4526542425121a661949154615242a621a6a465619495649154))).map Grid.toRows)
private def box36647_10_gram738_run0 : Option (Grid 11) := box36647_10_gram738_run0Rows.map Grid.ofRows
private theorem box36647_10_gram738_run0_eq : (box36647_10_gram737_left.bind (run row36647Orientation.signs 8 0x6254546264526542425121a942a6a265a964a4526542425121a661949154615242a621a6a465619495649154)) = box36647_10_gram738_run0 := by decide +kernel

private def box36647_10_gram738_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram738_run0.bind (run row36647Orientation.signs 8 0x6254546264526542425121a942a6a265a964a4526542425121a66194))).map Grid.toRows)
private def box36647_10_gram738_run8 : Option (Grid 11) := box36647_10_gram738_run8Rows.map Grid.ofRows
private theorem box36647_10_gram738_run8_eq : (box36647_10_gram738_run0.bind (run row36647Orientation.signs 8 0x6254546264526542425121a942a6a265a964a4526542425121a66194)) = box36647_10_gram738_run8 := by decide +kernel

private def box36647_10_gram738_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram738_run8.bind (run row36647Orientation.signs 6 0x6254546264526542425121a9))).map Grid.toRows)
private def box36647_10_gram738_run16 : Option (Grid 11) := box36647_10_gram738_run16Rows.map Grid.ofRows
private theorem box36647_10_gram738_run16_eq : (box36647_10_gram738_run8.bind (run row36647Orientation.signs 6 0x6254546264526542425121a9)) = box36647_10_gram738_run16 := by decide +kernel

private theorem box36647_10_gram738_run : box36647_10_gram737_left.bind (run row36647Orientation.signs 22 0x6254546264526542425121a942a6a265a964a4526542425121a661949154615242a621a6a465619495649154) = box36647_10_gram738_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x6254546264526542425121a942a6a265a964a4526542425121a661949154615242a621a6a465619495649154 box36647_10_gram738_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x6254546264526542425121a942a6a265a964a4526542425121a66194 box36647_10_gram738_run8_eq (box36647_10_gram738_run16_eq))

def box36647_10_gram738 : Tree 11 := .close 22 0x6254546264526542425121a942a6a265a964a4526542425121a661949154615242a621a6a465619495649154
private theorem box36647_10_gram738_checked : box36647_10_gram738.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram737_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram738_run (by decide +kernel)

private def box36647_10_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram737_right.bind (run row36647Orientation.signs 8 0x429692a4a264a462425121a99164615221a942a66194a9649154a451))).map Grid.toRows)
private def box36647_10_gram739_run0 : Option (Grid 11) := box36647_10_gram739_run0Rows.map Grid.ofRows
private theorem box36647_10_gram739_run0_eq : (box36647_10_gram737_right.bind (run row36647Orientation.signs 8 0x429692a4a264a462425121a99164615221a942a66194a9649154a451)) = box36647_10_gram739_run0 := by decide +kernel

private def box36647_10_gram739_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram739_run0.bind (run row36647Orientation.signs 6 0x429692a4a264a462425121a9))).map Grid.toRows)
private def box36647_10_gram739_run8 : Option (Grid 11) := box36647_10_gram739_run8Rows.map Grid.ofRows
private theorem box36647_10_gram739_run8_eq : (box36647_10_gram739_run0.bind (run row36647Orientation.signs 6 0x429692a4a264a462425121a9)) = box36647_10_gram739_run8 := by decide +kernel

private theorem box36647_10_gram739_run : box36647_10_gram737_right.bind (run row36647Orientation.signs 14 0x429692a4a264a462425121a99164615221a942a66194a9649154a451) = box36647_10_gram739_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x429692a4a264a462425121a99164615221a942a66194a9649154a451 box36647_10_gram739_run0_eq (box36647_10_gram739_run8_eq)

def box36647_10_gram739 : Tree 11 := .close 14 0x429692a4a264a462425121a99164615221a942a66194a9649154a451
private theorem box36647_10_gram739_checked : box36647_10_gram739.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram737_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram739_run (by decide +kernel)

def box36647_10_gram737 : Tree 11 := .split 1 0x9564 4 5 (123794306852360) box36647_10_gram738 box36647_10_gram739
private theorem box36647_10_gram737_checked : box36647_10_gram737.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram731_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram737_run box36647_10_gram737_left_eq box36647_10_gram737_right_eq box36647_10_gram738_checked box36647_10_gram739_checked

def box36647_10_gram731 : Tree 11 := .split 3 0x615221a5a265 4 6 (-123794306852361) box36647_10_gram732 box36647_10_gram737
private theorem box36647_10_gram731_checked : box36647_10_gram731.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram730_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram731_run box36647_10_gram731_left_eq box36647_10_gram731_right_eq box36647_10_gram732_checked box36647_10_gram737_checked

private def box36647_10_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram730_right.bind (run row36647Orientation.signs 5 0x425121a57465a2657652))).map Grid.toRows)
private def box36647_10_gram740_run0 : Option (Grid 11) := box36647_10_gram740_run0Rows.map Grid.ofRows
private theorem box36647_10_gram740_run0_eq : (box36647_10_gram730_right.bind (run row36647Orientation.signs 5 0x425121a57465a2657652)) = box36647_10_gram740_run0 := by decide +kernel

private theorem box36647_10_gram740_run : box36647_10_gram730_right.bind (run row36647Orientation.signs 5 0x425121a57465a2657652) = box36647_10_gram740_run0 :=
  box36647_10_gram740_run0_eq

private def box36647_10_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram740_run0 0 0 4 6 (-123794306852361) false).map Grid.toRows)
private def box36647_10_gram740_left : Option (Grid 11) := box36647_10_gram740_leftRows.map Grid.ofRows
private theorem box36647_10_gram740_left_eq : splitChild? row36647Orientation.signs box36647_10_gram740_run0 0 0 4 6 (-123794306852361) false = box36647_10_gram740_left := by decide +kernel

private def box36647_10_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram740_run0 0 0 4 6 (-123794306852361) true).map Grid.toRows)
private def box36647_10_gram740_right : Option (Grid 11) := box36647_10_gram740_rightRows.map Grid.ofRows
private theorem box36647_10_gram740_right_eq : splitChild? row36647Orientation.signs box36647_10_gram740_run0 0 0 4 6 (-123794306852361) true = box36647_10_gram740_right := by decide +kernel

private def box36647_10_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram740_left.bind (run row36647Orientation.signs 5 0x429692a19154a9649564))).map Grid.toRows)
private def box36647_10_gram741_run0 : Option (Grid 11) := box36647_10_gram741_run0Rows.map Grid.ofRows
private theorem box36647_10_gram741_run0_eq : (box36647_10_gram740_left.bind (run row36647Orientation.signs 5 0x429692a19154a9649564)) = box36647_10_gram741_run0 := by decide +kernel

private theorem box36647_10_gram741_run : box36647_10_gram740_left.bind (run row36647Orientation.signs 5 0x429692a19154a9649564) = box36647_10_gram741_run0 :=
  box36647_10_gram741_run0_eq

private def box36647_10_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram741_run0 0 0 5 6 (173895602054986) false).map Grid.toRows)
private def box36647_10_gram741_left : Option (Grid 11) := box36647_10_gram741_leftRows.map Grid.ofRows
private theorem box36647_10_gram741_left_eq : splitChild? row36647Orientation.signs box36647_10_gram741_run0 0 0 5 6 (173895602054986) false = box36647_10_gram741_left := by decide +kernel

private def box36647_10_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram741_run0 0 0 5 6 (173895602054986) true).map Grid.toRows)
private def box36647_10_gram741_right : Option (Grid 11) := box36647_10_gram741_rightRows.map Grid.ofRows
private theorem box36647_10_gram741_right_eq : splitChild? row36647Orientation.signs box36647_10_gram741_run0 0 0 5 6 (173895602054986) true = box36647_10_gram741_right := by decide +kernel

private def box36647_10_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram741_left.bind (run row36647Orientation.signs 8 0x42969264425121a9429692a1a961619491549562615292a121a5a265))).map Grid.toRows)
private def box36647_10_gram742_run0 : Option (Grid 11) := box36647_10_gram742_run0Rows.map Grid.ofRows
private theorem box36647_10_gram742_run0_eq : (box36647_10_gram741_left.bind (run row36647Orientation.signs 8 0x42969264425121a9429692a1a961619491549562615292a121a5a265)) = box36647_10_gram742_run0 := by decide +kernel

private def box36647_10_gram742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram742_run0.bind (run row36647Orientation.signs 6 0x42969264425121a9429692a1))).map Grid.toRows)
private def box36647_10_gram742_run8 : Option (Grid 11) := box36647_10_gram742_run8Rows.map Grid.ofRows
private theorem box36647_10_gram742_run8_eq : (box36647_10_gram742_run0.bind (run row36647Orientation.signs 6 0x42969264425121a9429692a1)) = box36647_10_gram742_run8 := by decide +kernel

private theorem box36647_10_gram742_run : box36647_10_gram741_left.bind (run row36647Orientation.signs 14 0x42969264425121a9429692a1a961619491549562615292a121a5a265) = box36647_10_gram742_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x42969264425121a9429692a1a961619491549562615292a121a5a265 box36647_10_gram742_run0_eq (box36647_10_gram742_run8_eq)

def box36647_10_gram742 : Tree 11 := .close 14 0x42969264425121a9429692a1a961619491549562615292a121a5a265
private theorem box36647_10_gram742_checked : box36647_10_gram742.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram741_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram742_run (by decide +kernel)

private def box36647_10_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram741_right.bind (run row36647Orientation.signs 8 0x4296926492a1425121a9429692a4a9649154a452425121a5a2659564))).map Grid.toRows)
private def box36647_10_gram743_run0 : Option (Grid 11) := box36647_10_gram743_run0Rows.map Grid.ofRows
private theorem box36647_10_gram743_run0_eq : (box36647_10_gram741_right.bind (run row36647Orientation.signs 8 0x4296926492a1425121a9429692a4a9649154a452425121a5a2659564)) = box36647_10_gram743_run0 := by decide +kernel

private def box36647_10_gram743_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram743_run0.bind (run row36647Orientation.signs 6 0x4296926492a1425121a94296))).map Grid.toRows)
private def box36647_10_gram743_run8 : Option (Grid 11) := box36647_10_gram743_run8Rows.map Grid.ofRows
private theorem box36647_10_gram743_run8_eq : (box36647_10_gram743_run0.bind (run row36647Orientation.signs 6 0x4296926492a1425121a94296)) = box36647_10_gram743_run8 := by decide +kernel

private theorem box36647_10_gram743_run : box36647_10_gram741_right.bind (run row36647Orientation.signs 14 0x4296926492a1425121a9429692a4a9649154a452425121a5a2659564) = box36647_10_gram743_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x4296926492a1425121a9429692a4a9649154a452425121a5a2659564 box36647_10_gram743_run0_eq (box36647_10_gram743_run8_eq)

def box36647_10_gram743 : Tree 11 := .close 14 0x4296926492a1425121a9429692a4a9649154a452425121a5a2659564
private theorem box36647_10_gram743_checked : box36647_10_gram743.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram741_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram743_run (by decide +kernel)

def box36647_10_gram741 : Tree 11 := .split 5 0x429692a19154a9649564 5 6 (173895602054986) box36647_10_gram742 box36647_10_gram743
private theorem box36647_10_gram741_checked : box36647_10_gram741.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram740_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram741_run box36647_10_gram741_left_eq box36647_10_gram741_right_eq box36647_10_gram742_checked box36647_10_gram743_checked

private def box36647_10_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram740_right.bind (run row36647Orientation.signs 5 0x429692a19154a9649564))).map Grid.toRows)
private def box36647_10_gram744_run0 : Option (Grid 11) := box36647_10_gram744_run0Rows.map Grid.ofRows
private theorem box36647_10_gram744_run0_eq : (box36647_10_gram740_right.bind (run row36647Orientation.signs 5 0x429692a19154a9649564)) = box36647_10_gram744_run0 := by decide +kernel

private theorem box36647_10_gram744_run : box36647_10_gram740_right.bind (run row36647Orientation.signs 5 0x429692a19154a9649564) = box36647_10_gram744_run0 :=
  box36647_10_gram744_run0_eq

private def box36647_10_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram744_run0 0 0 5 6 (173895602054986) false).map Grid.toRows)
private def box36647_10_gram744_left : Option (Grid 11) := box36647_10_gram744_leftRows.map Grid.ofRows
private theorem box36647_10_gram744_left_eq : splitChild? row36647Orientation.signs box36647_10_gram744_run0 0 0 5 6 (173895602054986) false = box36647_10_gram744_left := by decide +kernel

private def box36647_10_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram744_run0 0 0 5 6 (173895602054986) true).map Grid.toRows)
private def box36647_10_gram744_right : Option (Grid 11) := box36647_10_gram744_rightRows.map Grid.ofRows
private theorem box36647_10_gram744_right_eq : splitChild? row36647Orientation.signs box36647_10_gram744_run0 0 0 5 6 (173895602054986) true = box36647_10_gram744_right := by decide +kernel

private def box36647_10_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram744_left.bind (run row36647Orientation.signs 8 0x92646472764292a1425121a942767694a964915495627462a45292a1425142a621a57465a265))).map Grid.toRows)
private def box36647_10_gram745_run0 : Option (Grid 11) := box36647_10_gram745_run0Rows.map Grid.ofRows
private theorem box36647_10_gram745_run0_eq : (box36647_10_gram744_left.bind (run row36647Orientation.signs 8 0x92646472764292a1425121a942767694a964915495627462a45292a1425142a621a57465a265)) = box36647_10_gram745_run0 := by decide +kernel

private def box36647_10_gram745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram745_run0.bind (run row36647Orientation.signs 8 0x92646472764292a1425121a942767694a96491549562))).map Grid.toRows)
private def box36647_10_gram745_run8 : Option (Grid 11) := box36647_10_gram745_run8Rows.map Grid.ofRows
private theorem box36647_10_gram745_run8_eq : (box36647_10_gram745_run0.bind (run row36647Orientation.signs 8 0x92646472764292a1425121a942767694a96491549562)) = box36647_10_gram745_run8 := by decide +kernel

private def box36647_10_gram745_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram745_run8.bind (run row36647Orientation.signs 3 0x926464727642))).map Grid.toRows)
private def box36647_10_gram745_run16 : Option (Grid 11) := box36647_10_gram745_run16Rows.map Grid.ofRows
private theorem box36647_10_gram745_run16_eq : (box36647_10_gram745_run8.bind (run row36647Orientation.signs 3 0x926464727642)) = box36647_10_gram745_run16 := by decide +kernel

private theorem box36647_10_gram745_run : box36647_10_gram744_left.bind (run row36647Orientation.signs 19 0x92646472764292a1425121a942767694a964915495627462a45292a1425142a621a57465a265) = box36647_10_gram745_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x92646472764292a1425121a942767694a964915495627462a45292a1425142a621a57465a265 box36647_10_gram745_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x92646472764292a1425121a942767694a96491549562 box36647_10_gram745_run8_eq (box36647_10_gram745_run16_eq))

def box36647_10_gram745 : Tree 11 := .close 19 0x92646472764292a1425121a942767694a964915495627462a45292a1425142a621a57465a265
private theorem box36647_10_gram745_checked : box36647_10_gram745.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram744_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram745_run (by decide +kernel)

private def box36647_10_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram744_right.bind (run row36647Orientation.signs 8 0x429692747264746276424251427621a5a26574627652))).map Grid.toRows)
private def box36647_10_gram746_run0 : Option (Grid 11) := box36647_10_gram746_run0Rows.map Grid.ofRows
private theorem box36647_10_gram746_run0_eq : (box36647_10_gram744_right.bind (run row36647Orientation.signs 8 0x429692747264746276424251427621a5a26574627652)) = box36647_10_gram746_run0 := by decide +kernel

private def box36647_10_gram746_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram746_run0.bind (run row36647Orientation.signs 3 0x429692747264))).map Grid.toRows)
private def box36647_10_gram746_run8 : Option (Grid 11) := box36647_10_gram746_run8Rows.map Grid.ofRows
private theorem box36647_10_gram746_run8_eq : (box36647_10_gram746_run0.bind (run row36647Orientation.signs 3 0x429692747264)) = box36647_10_gram746_run8 := by decide +kernel

private theorem box36647_10_gram746_run : box36647_10_gram744_right.bind (run row36647Orientation.signs 11 0x429692747264746276424251427621a5a26574627652) = box36647_10_gram746_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x429692747264746276424251427621a5a26574627652 box36647_10_gram746_run0_eq (box36647_10_gram746_run8_eq)

def box36647_10_gram746 : Tree 11 := .close 11 0x429692747264746276424251427621a5a26574627652
private theorem box36647_10_gram746_checked : box36647_10_gram746.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram744_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram746_run (by decide +kernel)

def box36647_10_gram744 : Tree 11 := .split 5 0x429692a19154a9649564 5 6 (173895602054986) box36647_10_gram745 box36647_10_gram746
private theorem box36647_10_gram744_checked : box36647_10_gram744.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram740_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram744_run box36647_10_gram744_left_eq box36647_10_gram744_right_eq box36647_10_gram745_checked box36647_10_gram746_checked

def box36647_10_gram740 : Tree 11 := .split 5 0x425121a57465a2657652 4 6 (-123794306852361) box36647_10_gram741 box36647_10_gram744
private theorem box36647_10_gram740_checked : box36647_10_gram740.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram730_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram740_run box36647_10_gram740_left_eq box36647_10_gram740_right_eq box36647_10_gram741_checked box36647_10_gram744_checked

def box36647_10_gram730 : Tree 11 := .split 0 0x0 5 6 (148844954453673) box36647_10_gram731 box36647_10_gram740
theorem box36647_10_gram730_checked : box36647_10_gram730.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram702_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram730_run box36647_10_gram730_left_eq box36647_10_gram730_right_eq box36647_10_gram731_checked box36647_10_gram740_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
