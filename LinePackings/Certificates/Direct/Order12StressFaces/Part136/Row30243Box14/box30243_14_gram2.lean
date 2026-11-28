module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box14.Bounds

/-! # Gram checks for row 30243 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30243_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram1_left.bind (run row30243Orientation.signs 5 0x31848453543131848453))).map Grid.toRows)
private def box30243_14_gram2_run0 : Option (Grid 12) := box30243_14_gram2_run0Rows.map Grid.ofRows
private theorem box30243_14_gram2_run0_eq : (box30243_14_gram1_left.bind (run row30243Orientation.signs 5 0x31848453543131848453)) = box30243_14_gram2_run0 := by decide +kernel

private theorem box30243_14_gram2_run : box30243_14_gram1_left.bind (run row30243Orientation.signs 5 0x31848453543131848453) = box30243_14_gram2_run0 :=
  box30243_14_gram2_run0_eq

private def box30243_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram2_run0 0 0 3 4 (-29029244359904) false).map Grid.toRows)
private def box30243_14_gram2_left : Option (Grid 12) := box30243_14_gram2_leftRows.map Grid.ofRows
private theorem box30243_14_gram2_left_eq : splitChild? row30243Orientation.signs box30243_14_gram2_run0 0 0 3 4 (-29029244359904) false = box30243_14_gram2_left := by decide +kernel

private def box30243_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram2_run0 0 0 3 4 (-29029244359904) true).map Grid.toRows)
private def box30243_14_gram2_right : Option (Grid 12) := box30243_14_gram2_rightRows.map Grid.ofRows
private theorem box30243_14_gram2_right_eq : splitChild? row30243Orientation.signs box30243_14_gram2_run0 0 0 3 4 (-29029244359904) true = box30243_14_gram2_right := by decide +kernel

private def box30243_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram2_left.bind (run row30243Orientation.signs 32 0x32877286728582658264326476538453864365434381425165316431543142702170612064a861a860a8218581758265a1843184a0845483a06384537453715360538043a6816481a38143814081a041504165315431803140316430613061a8a18431847154748354838453814380435431))).map Grid.toRows)
private def box30243_14_gram3_run0 : Option (Grid 12) := box30243_14_gram3_run0Rows.map Grid.ofRows
private theorem box30243_14_gram3_run0_eq : (box30243_14_gram2_left.bind (run row30243Orientation.signs 32 0x32877286728582658264326476538453864365434381425165316431543142702170612064a861a860a8218581758265a1843184a0845483a06384537453715360538043a6816481a38143814081a041504165315431803140316430613061a8a18431847154748354838453814380435431)) = box30243_14_gram3_run0 := by decide +kernel

private def box30243_14_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram3_run0.bind (run row30243Orientation.signs 25 0x32877286728582658264326476538453864365434381425165316431543142702170612064a861a860a8218581758265a184))).map Grid.toRows)
private def box30243_14_gram3_run32 : Option (Grid 12) := box30243_14_gram3_run32Rows.map Grid.ofRows
private theorem box30243_14_gram3_run32_eq : (box30243_14_gram3_run0.bind (run row30243Orientation.signs 25 0x32877286728582658264326476538453864365434381425165316431543142702170612064a861a860a8218581758265a184)) = box30243_14_gram3_run32 := by decide +kernel

private theorem box30243_14_gram3_run : box30243_14_gram2_left.bind (run row30243Orientation.signs 57 0x32877286728582658264326476538453864365434381425165316431543142702170612064a861a860a8218581758265a1843184a0845483a06384537453715360538043a6816481a38143814081a041504165315431803140316430613061a8a18431847154748354838453814380435431) = box30243_14_gram3_run32 :=
  run_from_eq row30243Orientation.signs 32 25 0x32877286728582658264326476538453864365434381425165316431543142702170612064a861a860a8218581758265a1843184a0845483a06384537453715360538043a6816481a38143814081a041504165315431803140316430613061a8a18431847154748354838453814380435431 box30243_14_gram3_run0_eq (box30243_14_gram3_run32_eq)

def box30243_14_gram3 : Tree 12 := .close 57 0x32877286728582658264326476538453864365434381425165316431543142702170612064a861a860a8218581758265a1843184a0845483a06384537453715360538043a6816481a38143814081a041504165315431803140316430613061a8a18431847154748354838453814380435431
private theorem box30243_14_gram3_checked : box30243_14_gram3.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box30243_14_gram3_run (by decide +kernel)

private def box30243_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram2_right.bind (run row30243Orientation.signs 5 0x64303184845371534031))).map Grid.toRows)
private def box30243_14_gram4_run0 : Option (Grid 12) := box30243_14_gram4_run0Rows.map Grid.ofRows
private theorem box30243_14_gram4_run0_eq : (box30243_14_gram2_right.bind (run row30243Orientation.signs 5 0x64303184845371534031)) = box30243_14_gram4_run0 := by decide +kernel

private theorem box30243_14_gram4_run : box30243_14_gram2_right.bind (run row30243Orientation.signs 5 0x64303184845371534031) = box30243_14_gram4_run0 :=
  box30243_14_gram4_run0_eq

private def box30243_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram4_run0 0 0 1 3 (62079065832530) false).map Grid.toRows)
private def box30243_14_gram4_left : Option (Grid 12) := box30243_14_gram4_leftRows.map Grid.ofRows
private theorem box30243_14_gram4_left_eq : splitChild? row30243Orientation.signs box30243_14_gram4_run0 0 0 1 3 (62079065832530) false = box30243_14_gram4_left := by decide +kernel

private def box30243_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram4_run0 0 0 1 3 (62079065832530) true).map Grid.toRows)
private def box30243_14_gram4_right : Option (Grid 12) := box30243_14_gram4_rightRows.map Grid.ofRows
private theorem box30243_14_gram4_right_eq : splitChild? row30243Orientation.signs box30243_14_gram4_run0 0 0 1 3 (62079065832530) true = box30243_14_gram4_right := by decide +kernel

private def box30243_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram4_left.bind (run row30243Orientation.signs 32 0x6152653164a8864365436152a6816531643164a8a186864365436152a6816531643164a8864365436152a6816531643164a8864365436152a6816431612064a8a18660844063605386436543a68164a8a1848031217064ba817571538043a6816431643061a8b497a1847183845374538153543140316130))).map Grid.toRows)
private def box30243_14_gram5_run0 : Option (Grid 12) := box30243_14_gram5_run0Rows.map Grid.ofRows
private theorem box30243_14_gram5_run0_eq : (box30243_14_gram4_left.bind (run row30243Orientation.signs 32 0x6152653164a8864365436152a6816531643164a8a186864365436152a6816531643164a8864365436152a6816531643164a8864365436152a6816431612064a8a18660844063605386436543a68164a8a1848031217064ba817571538043a6816431643061a8b497a1847183845374538153543140316130)) = box30243_14_gram5_run0 := by decide +kernel

private def box30243_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram5_run0.bind (run row30243Orientation.signs 28 0x6152653164a8864365436152a6816531643164a8a186864365436152a6816531643164a8864365436152a6816531643164a8864365436152))).map Grid.toRows)
private def box30243_14_gram5_run32 : Option (Grid 12) := box30243_14_gram5_run32Rows.map Grid.ofRows
private theorem box30243_14_gram5_run32_eq : (box30243_14_gram5_run0.bind (run row30243Orientation.signs 28 0x6152653164a8864365436152a6816531643164a8a186864365436152a6816531643164a8864365436152a6816531643164a8864365436152)) = box30243_14_gram5_run32 := by decide +kernel

private theorem box30243_14_gram5_run : box30243_14_gram4_left.bind (run row30243Orientation.signs 60 0x6152653164a8864365436152a6816531643164a8a186864365436152a6816531643164a8864365436152a6816531643164a8864365436152a6816431612064a8a18660844063605386436543a68164a8a1848031217064ba817571538043a6816431643061a8b497a1847183845374538153543140316130) = box30243_14_gram5_run32 :=
  run_from_eq row30243Orientation.signs 32 28 0x6152653164a8864365436152a6816531643164a8a186864365436152a6816531643164a8864365436152a6816531643164a8864365436152a6816431612064a8a18660844063605386436543a68164a8a1848031217064ba817571538043a6816431643061a8b497a1847183845374538153543140316130 box30243_14_gram5_run0_eq (box30243_14_gram5_run32_eq)

private def box30243_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram5_run32 0 0 3 4 (-12003625352589) false).map Grid.toRows)
private def box30243_14_gram5_left : Option (Grid 12) := box30243_14_gram5_leftRows.map Grid.ofRows
private theorem box30243_14_gram5_left_eq : splitChild? row30243Orientation.signs box30243_14_gram5_run32 0 0 3 4 (-12003625352589) false = box30243_14_gram5_left := by decide +kernel

private def box30243_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram5_run32 0 0 3 4 (-12003625352589) true).map Grid.toRows)
private def box30243_14_gram5_right : Option (Grid 12) := box30243_14_gram5_rightRows.map Grid.ofRows
private theorem box30243_14_gram5_right_eq : splitChild? row30243Orientation.signs box30243_14_gram5_run32 0 0 3 4 (-12003625352589) true = box30243_14_gram5_right := by decide +kernel

private def box30243_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram5_left.bind (run row30243Orientation.signs 20 0x6143615265426431612064a842868265a68484538643654360434251653184316431543140314270))).map Grid.toRows)
private def box30243_14_gram6_run0 : Option (Grid 12) := box30243_14_gram6_run0Rows.map Grid.ofRows
private theorem box30243_14_gram6_run0_eq : (box30243_14_gram5_left.bind (run row30243Orientation.signs 20 0x6143615265426431612064a842868265a68484538643654360434251653184316431543140314270)) = box30243_14_gram6_run0 := by decide +kernel

private theorem box30243_14_gram6_run : box30243_14_gram5_left.bind (run row30243Orientation.signs 20 0x6143615265426431612064a842868265a68484538643654360434251653184316431543140314270) = box30243_14_gram6_run0 :=
  box30243_14_gram6_run0_eq

def box30243_14_gram6 : Tree 12 := .close 20 0x6143615265426431612064a842868265a68484538643654360434251653184316431543140314270
private theorem box30243_14_gram6_checked : box30243_14_gram6.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box30243_14_gram6_run (by decide +kernel)

private def box30243_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram5_right.bind (run row30243Orientation.signs 32 0x32767285826576a48264326432548673765384537453654365425461653164315431421064ba4286b476826576a43164867376534053764365436143506261526052a6816531643164a8a186b7a486436543604350436152a68164a8b497a18440638453745386436543643154314270))).map Grid.toRows)
private def box30243_14_gram7_run0 : Option (Grid 12) := box30243_14_gram7_run0Rows.map Grid.ofRows
private theorem box30243_14_gram7_run0_eq : (box30243_14_gram5_right.bind (run row30243Orientation.signs 32 0x32767285826576a48264326432548673765384537453654365425461653164315431421064ba4286b476826576a43164867376534053764365436143506261526052a6816531643164a8a186b7a486436543604350436152a68164a8b497a18440638453745386436543643154314270)) = box30243_14_gram7_run0 := by decide +kernel

private def box30243_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram7_run0.bind (run row30243Orientation.signs 24 0x32767285826576a48264326432548673765384537453654365425461653164315431421064ba4286b476826576a43164))).map Grid.toRows)
private def box30243_14_gram7_run32 : Option (Grid 12) := box30243_14_gram7_run32Rows.map Grid.ofRows
private theorem box30243_14_gram7_run32_eq : (box30243_14_gram7_run0.bind (run row30243Orientation.signs 24 0x32767285826576a48264326432548673765384537453654365425461653164315431421064ba4286b476826576a43164)) = box30243_14_gram7_run32 := by decide +kernel

private theorem box30243_14_gram7_run : box30243_14_gram5_right.bind (run row30243Orientation.signs 56 0x32767285826576a48264326432548673765384537453654365425461653164315431421064ba4286b476826576a43164867376534053764365436143506261526052a6816531643164a8a186b7a486436543604350436152a68164a8b497a18440638453745386436543643154314270) = box30243_14_gram7_run32 :=
  run_from_eq row30243Orientation.signs 32 24 0x32767285826576a48264326432548673765384537453654365425461653164315431421064ba4286b476826576a43164867376534053764365436143506261526052a6816531643164a8a186b7a486436543604350436152a68164a8b497a18440638453745386436543643154314270 box30243_14_gram7_run0_eq (box30243_14_gram7_run32_eq)

def box30243_14_gram7 : Tree 12 := .close 56 0x32767285826576a48264326432548673765384537453654365425461653164315431421064ba4286b476826576a43164867376534053764365436143506261526052a6816531643164a8a186b7a486436543604350436152a68164a8b497a18440638453745386436543643154314270
private theorem box30243_14_gram7_checked : box30243_14_gram7.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box30243_14_gram7_run (by decide +kernel)

def box30243_14_gram5 : Tree 12 := .split 60 0x6152653164a8864365436152a6816531643164a8a186864365436152a6816531643164a8864365436152a6816531643164a8864365436152a6816431612064a8a18660844063605386436543a68164a8a1848031217064ba817571538043a6816431643061a8b497a1847183845374538153543140316130 3 4 (-12003625352589) box30243_14_gram6 box30243_14_gram7
private theorem box30243_14_gram5_checked : box30243_14_gram5.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box30243_14_gram5_run box30243_14_gram5_left_eq box30243_14_gram5_right_eq box30243_14_gram6_checked box30243_14_gram7_checked

private def box30243_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram4_right.bind (run row30243Orientation.signs 12 0x86a4a6848673765384536453a68176816451653154316130))).map Grid.toRows)
private def box30243_14_gram8_run0 : Option (Grid 12) := box30243_14_gram8_run0Rows.map Grid.ofRows
private theorem box30243_14_gram8_run0_eq : (box30243_14_gram4_right.bind (run row30243Orientation.signs 12 0x86a4a6848673765384536453a68176816451653154316130)) = box30243_14_gram8_run0 := by decide +kernel

private theorem box30243_14_gram8_run : box30243_14_gram4_right.bind (run row30243Orientation.signs 12 0x86a4a6848673765384536453a68176816451653154316130) = box30243_14_gram8_run0 :=
  box30243_14_gram8_run0_eq

def box30243_14_gram8 : Tree 12 := .close 12 0x86a4a6848673765384536453a68176816451653154316130
private theorem box30243_14_gram8_checked : box30243_14_gram8.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box30243_14_gram8_run (by decide +kernel)

def box30243_14_gram4 : Tree 12 := .split 5 0x64303184845371534031 1 3 (62079065832530) box30243_14_gram5 box30243_14_gram8
private theorem box30243_14_gram4_checked : box30243_14_gram4.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box30243_14_gram4_run box30243_14_gram4_left_eq box30243_14_gram4_right_eq box30243_14_gram5_checked box30243_14_gram8_checked

def box30243_14_gram2 : Tree 12 := .split 5 0x31848453543131848453 3 4 (-29029244359904) box30243_14_gram3 box30243_14_gram4
theorem box30243_14_gram2_checked : box30243_14_gram2.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box30243_14_gram2_run box30243_14_gram2_left_eq box30243_14_gram2_right_eq box30243_14_gram3_checked box30243_14_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
