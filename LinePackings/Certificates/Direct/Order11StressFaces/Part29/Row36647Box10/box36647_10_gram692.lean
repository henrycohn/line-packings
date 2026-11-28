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
private def box36647_10_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram664_right.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_10_gram692_run0 : Option (Grid 11) := box36647_10_gram692_run0Rows.map Grid.ofRows
private theorem box36647_10_gram692_run0_eq : (box36647_10_gram664_right.bind (run row36647Orientation.signs 1 0xa964)) = box36647_10_gram692_run0 := by decide +kernel

private theorem box36647_10_gram692_run : box36647_10_gram664_right.bind (run row36647Orientation.signs 1 0xa964) = box36647_10_gram692_run0 :=
  box36647_10_gram692_run0_eq

private def box36647_10_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram692_run0 0 0 5 6 (48642364048420) false).map Grid.toRows)
private def box36647_10_gram692_left : Option (Grid 11) := box36647_10_gram692_leftRows.map Grid.ofRows
private theorem box36647_10_gram692_left_eq : splitChild? row36647Orientation.signs box36647_10_gram692_run0 0 0 5 6 (48642364048420) false = box36647_10_gram692_left := by decide +kernel

private def box36647_10_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram692_run0 0 0 5 6 (48642364048420) true).map Grid.toRows)
private def box36647_10_gram692_right : Option (Grid 11) := box36647_10_gram692_rightRows.map Grid.ofRows
private theorem box36647_10_gram692_right_eq : splitChild? row36647Orientation.signs box36647_10_gram692_run0 0 0 5 6 (48642364048420) true = box36647_10_gram692_right := by decide +kernel

private def box36647_10_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram692_left.bind (run row36647Orientation.signs 4 0xa26565a261a5a265))).map Grid.toRows)
private def box36647_10_gram693_run0 : Option (Grid 11) := box36647_10_gram693_run0Rows.map Grid.ofRows
private theorem box36647_10_gram693_run0_eq : (box36647_10_gram692_left.bind (run row36647Orientation.signs 4 0xa26565a261a5a265)) = box36647_10_gram693_run0 := by decide +kernel

private theorem box36647_10_gram693_run : box36647_10_gram692_left.bind (run row36647Orientation.signs 4 0xa26565a261a5a265) = box36647_10_gram693_run0 :=
  box36647_10_gram693_run0_eq

private def box36647_10_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram693_run0 0 0 4 5 (173895602054986) false).map Grid.toRows)
private def box36647_10_gram693_left : Option (Grid 11) := box36647_10_gram693_leftRows.map Grid.ofRows
private theorem box36647_10_gram693_left_eq : splitChild? row36647Orientation.signs box36647_10_gram693_run0 0 0 4 5 (173895602054986) false = box36647_10_gram693_left := by decide +kernel

private def box36647_10_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram693_run0 0 0 4 5 (173895602054986) true).map Grid.toRows)
private def box36647_10_gram693_right : Option (Grid 11) := box36647_10_gram693_rightRows.map Grid.ofRows
private theorem box36647_10_gram693_right_eq : splitChild? row36647Orientation.signs box36647_10_gram693_run0 0 0 4 5 (173895602054986) true = box36647_10_gram693_right := by decide +kernel

private def box36647_10_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram693_left.bind (run row36647Orientation.signs 8 0x514242514265216521a4619491646451425142a621a6a4656194915465a2))).map Grid.toRows)
private def box36647_10_gram694_run0 : Option (Grid 11) := box36647_10_gram694_run0Rows.map Grid.ofRows
private theorem box36647_10_gram694_run0_eq : (box36647_10_gram693_left.bind (run row36647Orientation.signs 8 0x514242514265216521a4619491646451425142a621a6a4656194915465a2)) = box36647_10_gram694_run0 := by decide +kernel

private def box36647_10_gram694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram694_run0.bind (run row36647Orientation.signs 7 0x514242514265216521a461949164))).map Grid.toRows)
private def box36647_10_gram694_run8 : Option (Grid 11) := box36647_10_gram694_run8Rows.map Grid.ofRows
private theorem box36647_10_gram694_run8_eq : (box36647_10_gram694_run0.bind (run row36647Orientation.signs 7 0x514242514265216521a461949164)) = box36647_10_gram694_run8 := by decide +kernel

private theorem box36647_10_gram694_run : box36647_10_gram693_left.bind (run row36647Orientation.signs 15 0x514242514265216521a4619491646451425142a621a6a4656194915465a2) = box36647_10_gram694_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x514242514265216521a4619491646451425142a621a6a4656194915465a2 box36647_10_gram694_run0_eq (box36647_10_gram694_run8_eq)

def box36647_10_gram694 : Tree 11 := .close 15 0x514242514265216521a4619491646451425142a621a6a4656194915465a2
private theorem box36647_10_gram694_checked : box36647_10_gram694.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram693_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram694_run (by decide +kernel)

private def box36647_10_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram693_right.bind (run row36647Orientation.signs 8 0x516461545461645161a4619491a4a964a451))).map Grid.toRows)
private def box36647_10_gram695_run0 : Option (Grid 11) := box36647_10_gram695_run0Rows.map Grid.ofRows
private theorem box36647_10_gram695_run0_eq : (box36647_10_gram693_right.bind (run row36647Orientation.signs 8 0x516461545461645161a4619491a4a964a451)) = box36647_10_gram695_run0 := by decide +kernel

private def box36647_10_gram695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram695_run0.bind (run row36647Orientation.signs 1 0x5164))).map Grid.toRows)
private def box36647_10_gram695_run8 : Option (Grid 11) := box36647_10_gram695_run8Rows.map Grid.ofRows
private theorem box36647_10_gram695_run8_eq : (box36647_10_gram695_run0.bind (run row36647Orientation.signs 1 0x5164)) = box36647_10_gram695_run8 := by decide +kernel

private theorem box36647_10_gram695_run : box36647_10_gram693_right.bind (run row36647Orientation.signs 9 0x516461545461645161a4619491a4a964a451) = box36647_10_gram695_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x516461545461645161a4619491a4a964a451 box36647_10_gram695_run0_eq (box36647_10_gram695_run8_eq)

def box36647_10_gram695 : Tree 11 := .close 9 0x516461545461645161a4619491a4a964a451
private theorem box36647_10_gram695_checked : box36647_10_gram695.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram693_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram695_run (by decide +kernel)

def box36647_10_gram693 : Tree 11 := .split 4 0xa26565a261a5a265 4 5 (173895602054986) box36647_10_gram694 box36647_10_gram695
private theorem box36647_10_gram693_checked : box36647_10_gram693.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram692_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram693_run box36647_10_gram693_left_eq box36647_10_gram693_right_eq box36647_10_gram694_checked box36647_10_gram695_checked

private def box36647_10_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram692_right.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_10_gram696_run0 : Option (Grid 11) := box36647_10_gram696_run0Rows.map Grid.ofRows
private theorem box36647_10_gram696_run0_eq : (box36647_10_gram692_right.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_10_gram696_run0 := by decide +kernel

private theorem box36647_10_gram696_run : box36647_10_gram692_right.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_10_gram696_run0 :=
  box36647_10_gram696_run0_eq

private def box36647_10_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram696_run0 0 0 4 5 (173895602054986) false).map Grid.toRows)
private def box36647_10_gram696_left : Option (Grid 11) := box36647_10_gram696_leftRows.map Grid.ofRows
private theorem box36647_10_gram696_left_eq : splitChild? row36647Orientation.signs box36647_10_gram696_run0 0 0 4 5 (173895602054986) false = box36647_10_gram696_left := by decide +kernel

private def box36647_10_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram696_run0 0 0 4 5 (173895602054986) true).map Grid.toRows)
private def box36647_10_gram696_right : Option (Grid 11) := box36647_10_gram696_rightRows.map Grid.ofRows
private theorem box36647_10_gram696_right_eq : splitChild? row36647Orientation.signs box36647_10_gram696_run0 0 0 4 5 (173895602054986) true = box36647_10_gram696_right := by decide +kernel

private def box36647_10_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram696_left.bind (run row36647Orientation.signs 8 0xa9614251615221a6619491a4a961745161947154615221a691a461949154))).map Grid.toRows)
private def box36647_10_gram697_run0 : Option (Grid 11) := box36647_10_gram697_run0Rows.map Grid.ofRows
private theorem box36647_10_gram697_run0_eq : (box36647_10_gram696_left.bind (run row36647Orientation.signs 8 0xa9614251615221a6619491a4a961745161947154615221a691a461949154)) = box36647_10_gram697_run0 := by decide +kernel

private def box36647_10_gram697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram697_run0.bind (run row36647Orientation.signs 7 0xa9614251615221a6619491a4a961))).map Grid.toRows)
private def box36647_10_gram697_run8 : Option (Grid 11) := box36647_10_gram697_run8Rows.map Grid.ofRows
private theorem box36647_10_gram697_run8_eq : (box36647_10_gram697_run0.bind (run row36647Orientation.signs 7 0xa9614251615221a6619491a4a961)) = box36647_10_gram697_run8 := by decide +kernel

private theorem box36647_10_gram697_run : box36647_10_gram696_left.bind (run row36647Orientation.signs 15 0xa9614251615221a6619491a4a961745161947154615221a691a461949154) = box36647_10_gram697_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa9614251615221a6619491a4a961745161947154615221a691a461949154 box36647_10_gram697_run0_eq (box36647_10_gram697_run8_eq)

private def box36647_10_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram697_run8 0 0 4 6 (-123794306852361) false).map Grid.toRows)
private def box36647_10_gram697_left : Option (Grid 11) := box36647_10_gram697_leftRows.map Grid.ofRows
private theorem box36647_10_gram697_left_eq : splitChild? row36647Orientation.signs box36647_10_gram697_run8 0 0 4 6 (-123794306852361) false = box36647_10_gram697_left := by decide +kernel

private def box36647_10_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram697_run8 0 0 4 6 (-123794306852361) true).map Grid.toRows)
private def box36647_10_gram697_right : Option (Grid 11) := box36647_10_gram697_rightRows.map Grid.ofRows
private theorem box36647_10_gram697_right_eq : splitChild? row36647Orientation.signs box36647_10_gram697_run8 0 0 4 6 (-123794306852361) true = box36647_10_gram697_right := by decide +kernel

private def box36647_10_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram697_left.bind (run row36647Orientation.signs 8 0x437243624251321031a963a874969376217672858675716543826372a34287327691a9613120321082a6317621767165637276918541324063a8716591a461a481648254437274627691a391a961a461425140518641312021a686a491a461a45042a961a461425121a6618481a9769498649164))).map Grid.toRows)
private def box36647_10_gram698_run0 : Option (Grid 11) := box36647_10_gram698_run0Rows.map Grid.ofRows
private theorem box36647_10_gram698_run0_eq : (box36647_10_gram697_left.bind (run row36647Orientation.signs 8 0x437243624251321031a963a874969376217672858675716543826372a34287327691a9613120321082a6317621767165637276918541324063a8716591a461a481648254437274627691a391a961a461425140518641312021a686a491a461a45042a961a461425121a6618481a9769498649164)) = box36647_10_gram698_run0 := by decide +kernel

private def box36647_10_gram698_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram698_run0.bind (run row36647Orientation.signs 8 0x437243624251321031a963a874969376217672858675716543826372a34287327691a9613120321082a6317621767165637276918541324063a8716591a461a481648254437274627691a391a961a461425140518641312021a686a491a461a45042a961))).map Grid.toRows)
private def box36647_10_gram698_run8 : Option (Grid 11) := box36647_10_gram698_run8Rows.map Grid.ofRows
private theorem box36647_10_gram698_run8_eq : (box36647_10_gram698_run0.bind (run row36647Orientation.signs 8 0x437243624251321031a963a874969376217672858675716543826372a34287327691a9613120321082a6317621767165637276918541324063a8716591a461a481648254437274627691a391a961a461425140518641312021a686a491a461a45042a961)) = box36647_10_gram698_run8 := by decide +kernel

private def box36647_10_gram698_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram698_run8.bind (run row36647Orientation.signs 8 0x437243624251321031a963a874969376217672858675716543826372a34287327691a9613120321082a6317621767165637276918541324063a8716591a461a481648254437274627691a391a961a46142514051))).map Grid.toRows)
private def box36647_10_gram698_run16 : Option (Grid 11) := box36647_10_gram698_run16Rows.map Grid.ofRows
private theorem box36647_10_gram698_run16_eq : (box36647_10_gram698_run8.bind (run row36647Orientation.signs 8 0x437243624251321031a963a874969376217672858675716543826372a34287327691a9613120321082a6317621767165637276918541324063a8716591a461a481648254437274627691a391a961a46142514051)) = box36647_10_gram698_run16 := by decide +kernel

private def box36647_10_gram698_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram698_run16.bind (run row36647Orientation.signs 8 0x437243624251321031a963a874969376217672858675716543826372a34287327691a9613120321082a6317621767165637276918541324063a8716591a461a481648254))).map Grid.toRows)
private def box36647_10_gram698_run24 : Option (Grid 11) := box36647_10_gram698_run24Rows.map Grid.ofRows
private theorem box36647_10_gram698_run24_eq : (box36647_10_gram698_run16.bind (run row36647Orientation.signs 8 0x437243624251321031a963a874969376217672858675716543826372a34287327691a9613120321082a6317621767165637276918541324063a8716591a461a481648254)) = box36647_10_gram698_run24 := by decide +kernel

private def box36647_10_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram698_run24.bind (run row36647Orientation.signs 8 0x437243624251321031a963a874969376217672858675716543826372a34287327691a9613120321082a631762176716563727691))).map Grid.toRows)
private def box36647_10_gram698_run32 : Option (Grid 11) := box36647_10_gram698_run32Rows.map Grid.ofRows
private theorem box36647_10_gram698_run32_eq : (box36647_10_gram698_run24.bind (run row36647Orientation.signs 8 0x437243624251321031a963a874969376217672858675716543826372a34287327691a9613120321082a631762176716563727691)) = box36647_10_gram698_run32 := by decide +kernel

private def box36647_10_gram698_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram698_run32.bind (run row36647Orientation.signs 8 0x437243624251321031a963a874969376217672858675716543826372a34287327691a961))).map Grid.toRows)
private def box36647_10_gram698_run40 : Option (Grid 11) := box36647_10_gram698_run40Rows.map Grid.ofRows
private theorem box36647_10_gram698_run40_eq : (box36647_10_gram698_run32.bind (run row36647Orientation.signs 8 0x437243624251321031a963a874969376217672858675716543826372a34287327691a961)) = box36647_10_gram698_run40 := by decide +kernel

private def box36647_10_gram698_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram698_run40.bind (run row36647Orientation.signs 8 0x437243624251321031a963a87496937621767285))).map Grid.toRows)
private def box36647_10_gram698_run48 : Option (Grid 11) := box36647_10_gram698_run48Rows.map Grid.ofRows
private theorem box36647_10_gram698_run48_eq : (box36647_10_gram698_run40.bind (run row36647Orientation.signs 8 0x437243624251321031a963a87496937621767285)) = box36647_10_gram698_run48 := by decide +kernel

private def box36647_10_gram698_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram698_run48.bind (run row36647Orientation.signs 2 0x43724362))).map Grid.toRows)
private def box36647_10_gram698_run56 : Option (Grid 11) := box36647_10_gram698_run56Rows.map Grid.ofRows
private theorem box36647_10_gram698_run56_eq : (box36647_10_gram698_run48.bind (run row36647Orientation.signs 2 0x43724362)) = box36647_10_gram698_run56 := by decide +kernel

private theorem box36647_10_gram698_run : box36647_10_gram697_left.bind (run row36647Orientation.signs 58 0x437243624251321031a963a874969376217672858675716543826372a34287327691a9613120321082a6317621767165637276918541324063a8716591a461a481648254437274627691a391a961a461425140518641312021a686a491a461a45042a961a461425121a6618481a9769498649164) = box36647_10_gram698_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x437243624251321031a963a874969376217672858675716543826372a34287327691a9613120321082a6317621767165637276918541324063a8716591a461a481648254437274627691a391a961a461425140518641312021a686a491a461a45042a961a461425121a6618481a9769498649164 box36647_10_gram698_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x437243624251321031a963a874969376217672858675716543826372a34287327691a9613120321082a6317621767165637276918541324063a8716591a461a481648254437274627691a391a961a461425140518641312021a686a491a461a45042a961 box36647_10_gram698_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x437243624251321031a963a874969376217672858675716543826372a34287327691a9613120321082a6317621767165637276918541324063a8716591a461a481648254437274627691a391a961a46142514051 box36647_10_gram698_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x437243624251321031a963a874969376217672858675716543826372a34287327691a9613120321082a6317621767165637276918541324063a8716591a461a481648254 box36647_10_gram698_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x437243624251321031a963a874969376217672858675716543826372a34287327691a9613120321082a631762176716563727691 box36647_10_gram698_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x437243624251321031a963a874969376217672858675716543826372a34287327691a961 box36647_10_gram698_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x437243624251321031a963a87496937621767285 box36647_10_gram698_run48_eq (box36647_10_gram698_run56_eq)))))))

def box36647_10_gram698 : Tree 11 := .close 58 0x437243624251321031a963a874969376217672858675716543826372a34287327691a9613120321082a6317621767165637276918541324063a8716591a461a481648254437274627691a391a961a461425140518641312021a686a491a461a45042a961a461425121a6618481a9769498649164
private theorem box36647_10_gram698_checked : box36647_10_gram698.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram697_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram698_run (by decide +kernel)

private def box36647_10_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram697_right.bind (run row36647Orientation.signs 2 0xa264a462))).map Grid.toRows)
private def box36647_10_gram699_run0 : Option (Grid 11) := box36647_10_gram699_run0Rows.map Grid.ofRows
private theorem box36647_10_gram699_run0_eq : (box36647_10_gram697_right.bind (run row36647Orientation.signs 2 0xa264a462)) = box36647_10_gram699_run0 := by decide +kernel

private theorem box36647_10_gram699_run : box36647_10_gram697_right.bind (run row36647Orientation.signs 2 0xa264a462) = box36647_10_gram699_run0 :=
  box36647_10_gram699_run0_eq

def box36647_10_gram699 : Tree 11 := .close 2 0xa264a462
private theorem box36647_10_gram699_checked : box36647_10_gram699.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram697_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram699_run (by decide +kernel)

def box36647_10_gram697 : Tree 11 := .split 15 0xa9614251615221a6619491a4a961745161947154615221a691a461949154 4 6 (-123794306852361) box36647_10_gram698 box36647_10_gram699
private theorem box36647_10_gram697_checked : box36647_10_gram697.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram696_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram697_run box36647_10_gram697_left_eq box36647_10_gram697_right_eq box36647_10_gram698_checked box36647_10_gram699_checked

private def box36647_10_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram696_right.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a46142519541312063a821a6716586a491a461a47691a391a961a461312021a6716591a461a461527691a961a46121a691a461a4619471546152a961745121a9927691a476946194a96491547154a45174519541))).map Grid.toRows)
private def box36647_10_gram700_run0 : Option (Grid 11) := box36647_10_gram700_run0Rows.map Grid.ofRows
private theorem box36647_10_gram700_run0_eq : (box36647_10_gram696_right.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a46142519541312063a821a6716586a491a461a47691a391a961a461312021a6716591a461a461527691a961a46121a691a461a4619471546152a961745121a9927691a476946194a96491547154a45174519541)) = box36647_10_gram700_run0 := by decide +kernel

private def box36647_10_gram700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram700_run0.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a46142519541312063a821a6716586a491a461a47691a391a961a461312021a6716591a461a461527691a961a46121a691a461a4619471546152a961745121a9927691a4))).map Grid.toRows)
private def box36647_10_gram700_run8 : Option (Grid 11) := box36647_10_gram700_run8Rows.map Grid.ofRows
private theorem box36647_10_gram700_run8_eq : (box36647_10_gram700_run0.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a46142519541312063a821a6716586a491a461a47691a391a961a461312021a6716591a461a461527691a961a46121a691a461a4619471546152a961745121a9927691a4)) = box36647_10_gram700_run8 := by decide +kernel

private def box36647_10_gram700_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram700_run8.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a46142519541312063a821a6716586a491a461a47691a391a961a461312021a6716591a461a461527691a961a46121a691a461a4))).map Grid.toRows)
private def box36647_10_gram700_run16 : Option (Grid 11) := box36647_10_gram700_run16Rows.map Grid.ofRows
private theorem box36647_10_gram700_run16_eq : (box36647_10_gram700_run8.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a46142519541312063a821a6716586a491a461a47691a391a961a461312021a6716591a461a461527691a961a46121a691a461a4)) = box36647_10_gram700_run16 := by decide +kernel

private def box36647_10_gram700_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram700_run16.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a46142519541312063a821a6716586a491a461a47691a391a961a461312021a6716591a4))).map Grid.toRows)
private def box36647_10_gram700_run24 : Option (Grid 11) := box36647_10_gram700_run24Rows.map Grid.ofRows
private theorem box36647_10_gram700_run24_eq : (box36647_10_gram700_run16.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a46142519541312063a821a6716586a491a461a47691a391a961a461312021a6716591a4)) = box36647_10_gram700_run24 := by decide +kernel

private def box36647_10_gram700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram700_run24.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a46142519541312063a821a6716586a491a461a4))).map Grid.toRows)
private def box36647_10_gram700_run32 : Option (Grid 11) := box36647_10_gram700_run32Rows.map Grid.ofRows
private theorem box36647_10_gram700_run32_eq : (box36647_10_gram700_run24.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a46142519541312063a821a6716586a491a461a4)) = box36647_10_gram700_run32 := by decide +kernel

private def box36647_10_gram700_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram700_run32.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a4614251))).map Grid.toRows)
private def box36647_10_gram700_run40 : Option (Grid 11) := box36647_10_gram700_run40Rows.map Grid.ofRows
private theorem box36647_10_gram700_run40_eq : (box36647_10_gram700_run32.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a4614251)) = box36647_10_gram700_run40 := by decide +kernel

private def box36647_10_gram700_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram700_run40.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594))).map Grid.toRows)
private def box36647_10_gram700_run48 : Option (Grid 11) := box36647_10_gram700_run48Rows.map Grid.ofRows
private theorem box36647_10_gram700_run48_eq : (box36647_10_gram700_run40.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594)) = box36647_10_gram700_run48 := by decide +kernel

private def box36647_10_gram700_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram700_run48.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a8))).map Grid.toRows)
private def box36647_10_gram700_run56 : Option (Grid 11) := box36647_10_gram700_run56Rows.map Grid.ofRows
private theorem box36647_10_gram700_run56_eq : (box36647_10_gram700_run48.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a8)) = box36647_10_gram700_run56 := by decide +kernel

private def box36647_10_gram700_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram700_run56.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a3428732))).map Grid.toRows)
private def box36647_10_gram700_run64 : Option (Grid 11) := box36647_10_gram700_run64Rows.map Grid.ofRows
private theorem box36647_10_gram700_run64_eq : (box36647_10_gram700_run56.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a3428732)) = box36647_10_gram700_run64 := by decide +kernel

private def box36647_10_gram700_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram700_run64.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a8827631762176))).map Grid.toRows)
private def box36647_10_gram700_run72 : Option (Grid 11) := box36647_10_gram700_run72Rows.map Grid.ofRows
private theorem box36647_10_gram700_run72_eq : (box36647_10_gram700_run64.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372873295a17691321063a8827631762176)) = box36647_10_gram700_run72 := by decide +kernel

private def box36647_10_gram700_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram700_run72.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372))).map Grid.toRows)
private def box36647_10_gram700_run80 : Option (Grid 11) := box36647_10_gram700_run80Rows.map Grid.ofRows
private theorem box36647_10_gram700_run80_eq : (box36647_10_gram700_run72.bind (run row36647Orientation.signs 8 0x82767685728582758765859472636372)) = box36647_10_gram700_run80 := by decide +kernel

private theorem box36647_10_gram700_run : box36647_10_gram696_right.bind (run row36647Orientation.signs 88 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a46142519541312063a821a6716586a491a461a47691a391a961a461312021a6716591a461a461527691a961a46121a691a461a4619471546152a961745121a9927691a476946194a96491547154a45174519541) = box36647_10_gram700_run80 :=
  run_from_eq row36647Orientation.signs 8 80 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a46142519541312063a821a6716586a491a461a47691a391a961a461312021a6716591a461a461527691a961a46121a691a461a4619471546152a961745121a9927691a476946194a96491547154a45174519541 box36647_10_gram700_run0_eq (run_from_eq row36647Orientation.signs 8 72 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a46142519541312063a821a6716586a491a461a47691a391a961a461312021a6716591a461a461527691a961a46121a691a461a4619471546152a961745121a9927691a4 box36647_10_gram700_run8_eq (run_from_eq row36647Orientation.signs 8 64 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a46142519541312063a821a6716586a491a461a47691a391a961a461312021a6716591a461a461527691a961a46121a691a461a4 box36647_10_gram700_run16_eq (run_from_eq row36647Orientation.signs 8 56 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a46142519541312063a821a6716586a491a461a47691a391a961a461312021a6716591a4 box36647_10_gram700_run24_eq (run_from_eq row36647Orientation.signs 8 48 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a46142519541312063a821a6716586a491a461a4 box36647_10_gram700_run32_eq (run_from_eq row36647Orientation.signs 8 40 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a4614251 box36647_10_gram700_run40_eq (run_from_eq row36647Orientation.signs 8 32 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594 box36647_10_gram700_run48_eq (run_from_eq row36647Orientation.signs 8 24 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a8 box36647_10_gram700_run56_eq (run_from_eq row36647Orientation.signs 8 16 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a3428732 box36647_10_gram700_run64_eq (run_from_eq row36647Orientation.signs 8 8 0x82767685728582758765859472636372873295a17691321063a8827631762176 box36647_10_gram700_run72_eq (box36647_10_gram700_run80_eq))))))))))

def box36647_10_gram700 : Tree 11 := .close 88 0x82767685728582758765859472636372873295a17691321063a882763176217686758765716598a491a46372a342873276914391a461936142513120321063a882a631762176716586a491a461a48594825463727691a391a9619561a46142519541312063a821a6716586a491a461a47691a391a961a461312021a6716591a461a461527691a961a46121a691a461a4619471546152a961745121a9927691a476946194a96491547154a45174519541
private theorem box36647_10_gram700_checked : box36647_10_gram700.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram696_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram700_run (by decide +kernel)

def box36647_10_gram696 : Tree 11 := .split 3 0x42a6a2656152 4 5 (173895602054986) box36647_10_gram697 box36647_10_gram700
private theorem box36647_10_gram696_checked : box36647_10_gram696.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram692_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram696_run box36647_10_gram696_left_eq box36647_10_gram696_right_eq box36647_10_gram697_checked box36647_10_gram700_checked

def box36647_10_gram692 : Tree 11 := .split 1 0xa964 5 6 (48642364048420) box36647_10_gram693 box36647_10_gram696
theorem box36647_10_gram692_checked : box36647_10_gram692.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram664_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram692_run box36647_10_gram692_left_eq box36647_10_gram692_right_eq box36647_10_gram693_checked box36647_10_gram696_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
