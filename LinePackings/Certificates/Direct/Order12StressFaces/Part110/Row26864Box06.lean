module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26864 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26864_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26864Pattern row26864Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box26864_6_start : Option (Grid 12) := box26864_6_startRows.map Grid.ofRows
private theorem box26864_6_start_eq : (some (angleStart row26864Pattern row26864Cuts (206004498580110, 206373934487043))) = box26864_6_start := by decide +kernel

private def box26864_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_start.bind (run row26864Orientation.signs 10 0x823032102130321021303210a184904380438041))).map Grid.toRows)
private def box26864_6_gram0_run0 : Option (Grid 12) := box26864_6_gram0_run0Rows.map Grid.ofRows
private theorem box26864_6_gram0_run0_eq : (box26864_6_start.bind (run row26864Orientation.signs 10 0x823032102130321021303210a184904380438041)) = box26864_6_gram0_run0 := by decide +kernel

private theorem box26864_6_gram0_run : box26864_6_start.bind (run row26864Orientation.signs 10 0x823032102130321021303210a184904380438041) = box26864_6_gram0_run0 :=
  box26864_6_gram0_run0_eq

private def box26864_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_6_gram0_run0 0 0 1 7 (-39807089060938) false).map Grid.toRows)
private def box26864_6_gram0_left : Option (Grid 12) := box26864_6_gram0_leftRows.map Grid.ofRows
private theorem box26864_6_gram0_left_eq : splitChild? row26864Orientation.signs box26864_6_gram0_run0 0 0 1 7 (-39807089060938) false = box26864_6_gram0_left := by decide +kernel

private def box26864_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_6_gram0_run0 0 0 1 7 (-39807089060938) true).map Grid.toRows)
private def box26864_6_gram0_right : Option (Grid 12) := box26864_6_gram0_rightRows.map Grid.ofRows
private theorem box26864_6_gram0_right_eq : splitChild? row26864Orientation.signs box26864_6_gram0_run0 0 0 1 7 (-39807089060938) true = box26864_6_gram0_right := by decide +kernel

private def box26864_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram0_left.bind (run row26864Orientation.signs 2 0x87407081))).map Grid.toRows)
private def box26864_6_gram1_run0 : Option (Grid 12) := box26864_6_gram1_run0Rows.map Grid.ofRows
private theorem box26864_6_gram1_run0_eq : (box26864_6_gram0_left.bind (run row26864Orientation.signs 2 0x87407081)) = box26864_6_gram1_run0 := by decide +kernel

private theorem box26864_6_gram1_run : box26864_6_gram0_left.bind (run row26864Orientation.signs 2 0x87407081) = box26864_6_gram1_run0 :=
  box26864_6_gram1_run0_eq

private def box26864_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_6_gram1_run0 0 0 1 10 (104095320998795) false).map Grid.toRows)
private def box26864_6_gram1_left : Option (Grid 12) := box26864_6_gram1_leftRows.map Grid.ofRows
private theorem box26864_6_gram1_left_eq : splitChild? row26864Orientation.signs box26864_6_gram1_run0 0 0 1 10 (104095320998795) false = box26864_6_gram1_left := by decide +kernel

private def box26864_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_6_gram1_run0 0 0 1 10 (104095320998795) true).map Grid.toRows)
private def box26864_6_gram1_right : Option (Grid 12) := box26864_6_gram1_rightRows.map Grid.ofRows
private theorem box26864_6_gram1_right_eq : splitChild? row26864Orientation.signs box26864_6_gram1_run0 0 0 1 10 (104095320998795) true = box26864_6_gram1_right := by decide +kernel

private def box26864_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341))).map Grid.toRows)
private def box26864_6_gram2_run0 : Option (Grid 12) := box26864_6_gram2_run0Rows.map Grid.ofRows
private theorem box26864_6_gram2_run0_eq : (box26864_6_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341)) = box26864_6_gram2_run0 := by decide +kernel

private theorem box26864_6_gram2_run : box26864_6_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341) = box26864_6_gram2_run0 :=
  box26864_6_gram2_run0_eq

private def box26864_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_6_gram2_run0 0 0 1 7 (-105096563419647) false).map Grid.toRows)
private def box26864_6_gram2_left : Option (Grid 12) := box26864_6_gram2_leftRows.map Grid.ofRows
private theorem box26864_6_gram2_left_eq : splitChild? row26864Orientation.signs box26864_6_gram2_run0 0 0 1 7 (-105096563419647) false = box26864_6_gram2_left := by decide +kernel

private def box26864_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_6_gram2_run0 0 0 1 7 (-105096563419647) true).map Grid.toRows)
private def box26864_6_gram2_right : Option (Grid 12) := box26864_6_gram2_rightRows.map Grid.ofRows
private theorem box26864_6_gram2_right_eq : splitChild? row26864Orientation.signs box26864_6_gram2_run0 0 0 1 7 (-105096563419647) true = box26864_6_gram2_right := by decide +kernel

private def box26864_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram2_left.bind (run row26864Orientation.signs 5 0x42103210218082707081))).map Grid.toRows)
private def box26864_6_gram3_run0 : Option (Grid 12) := box26864_6_gram3_run0Rows.map Grid.ofRows
private theorem box26864_6_gram3_run0_eq : (box26864_6_gram2_left.bind (run row26864Orientation.signs 5 0x42103210218082707081)) = box26864_6_gram3_run0 := by decide +kernel

private theorem box26864_6_gram3_run : box26864_6_gram2_left.bind (run row26864Orientation.signs 5 0x42103210218082707081) = box26864_6_gram3_run0 :=
  box26864_6_gram3_run0_eq

private def box26864_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_6_gram3_run0 0 0 1 10 (62079714542386) false).map Grid.toRows)
private def box26864_6_gram3_left : Option (Grid 12) := box26864_6_gram3_leftRows.map Grid.ofRows
private theorem box26864_6_gram3_left_eq : splitChild? row26864Orientation.signs box26864_6_gram3_run0 0 0 1 10 (62079714542386) false = box26864_6_gram3_left := by decide +kernel

private def box26864_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_6_gram3_run0 0 0 1 10 (62079714542386) true).map Grid.toRows)
private def box26864_6_gram3_right : Option (Grid 12) := box26864_6_gram3_rightRows.map Grid.ofRows
private theorem box26864_6_gram3_right_eq : splitChild? row26864Orientation.signs box26864_6_gram3_run0 0 0 1 10 (62079714542386) true = box26864_6_gram3_right := by decide +kernel

private def box26864_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram3_left.bind (run row26864Orientation.signs 10 0x70a47094907474a07490a48074a990a7a081a041))).map Grid.toRows)
private def box26864_6_gram4_run0 : Option (Grid 12) := box26864_6_gram4_run0Rows.map Grid.ofRows
private theorem box26864_6_gram4_run0_eq : (box26864_6_gram3_left.bind (run row26864Orientation.signs 10 0x70a47094907474a07490a48074a990a7a081a041)) = box26864_6_gram4_run0 := by decide +kernel

private theorem box26864_6_gram4_run : box26864_6_gram3_left.bind (run row26864Orientation.signs 10 0x70a47094907474a07490a48074a990a7a081a041) = box26864_6_gram4_run0 :=
  box26864_6_gram4_run0_eq

def box26864_6_gram4 : Tree 12 := .close 10 0x70a47094907474a07490a48074a990a7a081a041
private theorem box26864_6_gram4_checked : box26864_6_gram4.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box26864_6_gram4_run (by decide +kernel)

private def box26864_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram3_right.bind (run row26864Orientation.signs 20 0x429792b6b95392314231748095a491a4a97454a187a074a0a480b21074a9b0a8b1a5ba81a081a051))).map Grid.toRows)
private def box26864_6_gram5_run0 : Option (Grid 12) := box26864_6_gram5_run0Rows.map Grid.ofRows
private theorem box26864_6_gram5_run0_eq : (box26864_6_gram3_right.bind (run row26864Orientation.signs 20 0x429792b6b95392314231748095a491a4a97454a187a074a0a480b21074a9b0a8b1a5ba81a081a051)) = box26864_6_gram5_run0 := by decide +kernel

private theorem box26864_6_gram5_run : box26864_6_gram3_right.bind (run row26864Orientation.signs 20 0x429792b6b95392314231748095a491a4a97454a187a074a0a480b21074a9b0a8b1a5ba81a081a051) = box26864_6_gram5_run0 :=
  box26864_6_gram5_run0_eq

def box26864_6_gram5 : Tree 12 := .close 20 0x429792b6b95392314231748095a491a4a97454a187a074a0a480b21074a9b0a8b1a5ba81a081a051
private theorem box26864_6_gram5_checked : box26864_6_gram5.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box26864_6_gram5_run (by decide +kernel)

def box26864_6_gram3 : Tree 12 := .split 5 0x42103210218082707081 1 10 (62079714542386) box26864_6_gram4 box26864_6_gram5
private theorem box26864_6_gram3_checked : box26864_6_gram3.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box26864_6_gram3_run box26864_6_gram3_left_eq box26864_6_gram3_right_eq box26864_6_gram4_checked box26864_6_gram5_checked

private theorem box26864_6_gram6_run : box26864_6_gram2_right.bind (run row26864Orientation.signs 0 0x0) = box26864_6_gram2_right :=
  run_from_zero row26864Orientation.signs 0 box26864_6_gram2_right

private def box26864_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_6_gram2_right 0 0 1 10 (62079714542386) false).map Grid.toRows)
private def box26864_6_gram6_left : Option (Grid 12) := box26864_6_gram6_leftRows.map Grid.ofRows
private theorem box26864_6_gram6_left_eq : splitChild? row26864Orientation.signs box26864_6_gram2_right 0 0 1 10 (62079714542386) false = box26864_6_gram6_left := by decide +kernel

private def box26864_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_6_gram2_right 0 0 1 10 (62079714542386) true).map Grid.toRows)
private def box26864_6_gram6_right : Option (Grid 12) := box26864_6_gram6_rightRows.map Grid.ofRows
private theorem box26864_6_gram6_right_eq : splitChild? row26864Orientation.signs box26864_6_gram2_right 0 0 1 10 (62079714542386) true = box26864_6_gram6_right := by decide +kernel

private def box26864_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram6_left.bind (run row26864Orientation.signs 25 0x742042977094907292a1a97142a074a9a28790a49174a971748021808270421091747081a480748074a987a182a1a081a041))).map Grid.toRows)
private def box26864_6_gram7_run0 : Option (Grid 12) := box26864_6_gram7_run0Rows.map Grid.ofRows
private theorem box26864_6_gram7_run0_eq : (box26864_6_gram6_left.bind (run row26864Orientation.signs 25 0x742042977094907292a1a97142a074a9a28790a49174a971748021808270421091747081a480748074a987a182a1a081a041)) = box26864_6_gram7_run0 := by decide +kernel

private theorem box26864_6_gram7_run : box26864_6_gram6_left.bind (run row26864Orientation.signs 25 0x742042977094907292a1a97142a074a9a28790a49174a971748021808270421091747081a480748074a987a182a1a081a041) = box26864_6_gram7_run0 :=
  box26864_6_gram7_run0_eq

def box26864_6_gram7 : Tree 12 := .close 25 0x742042977094907292a1a97142a074a9a28790a49174a971748021808270421091747081a480748074a987a182a1a081a041
private theorem box26864_6_gram7_checked : box26864_6_gram7.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box26864_6_gram7_run (by decide +kernel)

private def box26864_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram6_right.bind (run row26864Orientation.signs 32 0x21808230321021808230321074a9a97474a9a287a97474813280218082304210321074a998a491a4a97487a1a38187a082a0a4802180a34074a982a1a081a051))).map Grid.toRows)
private def box26864_6_gram8_run0 : Option (Grid 12) := box26864_6_gram8_run0Rows.map Grid.ofRows
private theorem box26864_6_gram8_run0_eq : (box26864_6_gram6_right.bind (run row26864Orientation.signs 32 0x21808230321021808230321074a9a97474a9a287a97474813280218082304210321074a998a491a4a97487a1a38187a082a0a4802180a34074a982a1a081a051)) = box26864_6_gram8_run0 := by decide +kernel

private theorem box26864_6_gram8_run : box26864_6_gram6_right.bind (run row26864Orientation.signs 32 0x21808230321021808230321074a9a97474a9a287a97474813280218082304210321074a998a491a4a97487a1a38187a082a0a4802180a34074a982a1a081a051) = box26864_6_gram8_run0 :=
  box26864_6_gram8_run0_eq

private def box26864_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_6_gram8_run0 0 0 1 7 (-72451826240293) false).map Grid.toRows)
private def box26864_6_gram8_left : Option (Grid 12) := box26864_6_gram8_leftRows.map Grid.ofRows
private theorem box26864_6_gram8_left_eq : splitChild? row26864Orientation.signs box26864_6_gram8_run0 0 0 1 7 (-72451826240293) false = box26864_6_gram8_left := by decide +kernel

private def box26864_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_6_gram8_run0 0 0 1 7 (-72451826240293) true).map Grid.toRows)
private def box26864_6_gram8_right : Option (Grid 12) := box26864_6_gram8_rightRows.map Grid.ofRows
private theorem box26864_6_gram8_right_eq : splitChild? row26864Orientation.signs box26864_6_gram8_run0 0 0 1 7 (-72451826240293) true = box26864_6_gram8_right := by decide +kernel

private def box26864_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram8_left.bind (run row26864Orientation.signs 32 0x9872984282a1829192814281a27182719821918021809870827098408240429790a4a974917492a39072748192817081a97142a074a9a974917487a174a1a271))).map Grid.toRows)
private def box26864_6_gram9_run0 : Option (Grid 12) := box26864_6_gram9_run0Rows.map Grid.ofRows
private theorem box26864_6_gram9_run0_eq : (box26864_6_gram8_left.bind (run row26864Orientation.signs 32 0x9872984282a1829192814281a27182719821918021809870827098408240429790a4a974917492a39072748192817081a97142a074a9a974917487a174a1a271)) = box26864_6_gram9_run0 := by decide +kernel

private theorem box26864_6_gram9_run : box26864_6_gram8_left.bind (run row26864Orientation.signs 32 0x9872984282a1829192814281a27182719821918021809870827098408240429790a4a974917492a39072748192817081a97142a074a9a974917487a174a1a271) = box26864_6_gram9_run0 :=
  box26864_6_gram9_run0_eq

def box26864_6_gram9 : Tree 12 := .close 32 0x9872984282a1829192814281a27182719821918021809870827098408240429790a4a974917492a39072748192817081a97142a074a9a974917487a174a1a271
private theorem box26864_6_gram9_checked : box26864_6_gram9.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box26864_6_gram9_run (by decide +kernel)

private def box26864_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram8_right.bind (run row26864Orientation.signs 31 0x10949174749291729072704292814281708182718721218098408240913042979174907292a174817081a971a27182a042a02180917487a17481a2718271))).map Grid.toRows)
private def box26864_6_gram10_run0 : Option (Grid 12) := box26864_6_gram10_run0Rows.map Grid.ofRows
private theorem box26864_6_gram10_run0_eq : (box26864_6_gram8_right.bind (run row26864Orientation.signs 31 0x10949174749291729072704292814281708182718721218098408240913042979174907292a174817081a971a27182a042a02180917487a17481a2718271)) = box26864_6_gram10_run0 := by decide +kernel

private theorem box26864_6_gram10_run : box26864_6_gram8_right.bind (run row26864Orientation.signs 31 0x10949174749291729072704292814281708182718721218098408240913042979174907292a174817081a971a27182a042a02180917487a17481a2718271) = box26864_6_gram10_run0 :=
  box26864_6_gram10_run0_eq

def box26864_6_gram10 : Tree 12 := .close 31 0x10949174749291729072704292814281708182718721218098408240913042979174907292a174817081a971a27182a042a02180917487a17481a2718271
private theorem box26864_6_gram10_checked : box26864_6_gram10.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box26864_6_gram10_run (by decide +kernel)

def box26864_6_gram8 : Tree 12 := .split 32 0x21808230321021808230321074a9a97474a9a287a97474813280218082304210321074a998a491a4a97487a1a38187a082a0a4802180a34074a982a1a081a051 1 7 (-72451826240293) box26864_6_gram9 box26864_6_gram10
private theorem box26864_6_gram8_checked : box26864_6_gram8.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box26864_6_gram8_run box26864_6_gram8_left_eq box26864_6_gram8_right_eq box26864_6_gram9_checked box26864_6_gram10_checked

def box26864_6_gram6 : Tree 12 := .split 0 0x0 1 10 (62079714542386) box26864_6_gram7 box26864_6_gram8
private theorem box26864_6_gram6_checked : box26864_6_gram6.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box26864_6_gram6_run box26864_6_gram6_left_eq box26864_6_gram6_right_eq box26864_6_gram7_checked box26864_6_gram8_checked

def box26864_6_gram2 : Tree 12 := .split 2 0xa083a341 1 7 (-105096563419647) box26864_6_gram3 box26864_6_gram6
private theorem box26864_6_gram2_checked : box26864_6_gram2.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box26864_6_gram2_run box26864_6_gram2_left_eq box26864_6_gram2_right_eq box26864_6_gram3_checked box26864_6_gram6_checked

private def box26864_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram1_right.bind (run row26864Orientation.signs 32 0xb16261526542b2504250215052405210b0a8429792b652a450a4b984a05454a3ba5354a1b481a381b28182a0218074a9b4a842a8b1a5a184a08482a1ba81a451a041))).map Grid.toRows)
private def box26864_6_gram11_run0 : Option (Grid 12) := box26864_6_gram11_run0Rows.map Grid.ofRows
private theorem box26864_6_gram11_run0_eq : (box26864_6_gram1_right.bind (run row26864Orientation.signs 32 0xb16261526542b2504250215052405210b0a8429792b652a450a4b984a05454a3ba5354a1b481a381b28182a0218074a9b4a842a8b1a5a184a08482a1ba81a451a041)) = box26864_6_gram11_run0 := by decide +kernel

private def box26864_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram11_run0.bind (run row26864Orientation.signs 1 0xb162))).map Grid.toRows)
private def box26864_6_gram11_run32 : Option (Grid 12) := box26864_6_gram11_run32Rows.map Grid.ofRows
private theorem box26864_6_gram11_run32_eq : (box26864_6_gram11_run0.bind (run row26864Orientation.signs 1 0xb162)) = box26864_6_gram11_run32 := by decide +kernel

private theorem box26864_6_gram11_run : box26864_6_gram1_right.bind (run row26864Orientation.signs 33 0xb16261526542b2504250215052405210b0a8429792b652a450a4b984a05454a3ba5354a1b481a381b28182a0218074a9b4a842a8b1a5a184a08482a1ba81a451a041) = box26864_6_gram11_run32 :=
  run_from_eq row26864Orientation.signs 32 1 0xb16261526542b2504250215052405210b0a8429792b652a450a4b984a05454a3ba5354a1b481a381b28182a0218074a9b4a842a8b1a5a184a08482a1ba81a451a041 box26864_6_gram11_run0_eq (box26864_6_gram11_run32_eq)

def box26864_6_gram11 : Tree 12 := .close 33 0xb16261526542b2504250215052405210b0a8429792b652a450a4b984a05454a3ba5354a1b481a381b28182a0218074a9b4a842a8b1a5a184a08482a1ba81a451a041
private theorem box26864_6_gram11_checked : box26864_6_gram11.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box26864_6_gram11_run (by decide +kernel)

def box26864_6_gram1 : Tree 12 := .split 2 0x87407081 1 10 (104095320998795) box26864_6_gram2 box26864_6_gram11
private theorem box26864_6_gram1_checked : box26864_6_gram1.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box26864_6_gram1_run box26864_6_gram1_left_eq box26864_6_gram1_right_eq box26864_6_gram2_checked box26864_6_gram11_checked

private def box26864_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram0_right.bind (run row26864Orientation.signs 1 0x71a4))).map Grid.toRows)
private def box26864_6_gram12_run0 : Option (Grid 12) := box26864_6_gram12_run0Rows.map Grid.ofRows
private theorem box26864_6_gram12_run0_eq : (box26864_6_gram0_right.bind (run row26864Orientation.signs 1 0x71a4)) = box26864_6_gram12_run0 := by decide +kernel

private theorem box26864_6_gram12_run : box26864_6_gram0_right.bind (run row26864Orientation.signs 1 0x71a4) = box26864_6_gram12_run0 :=
  box26864_6_gram12_run0_eq

private def box26864_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_6_gram12_run0 0 0 1 7 (25470707102617) false).map Grid.toRows)
private def box26864_6_gram12_left : Option (Grid 12) := box26864_6_gram12_leftRows.map Grid.ofRows
private theorem box26864_6_gram12_left_eq : splitChild? row26864Orientation.signs box26864_6_gram12_run0 0 0 1 7 (25470707102617) false = box26864_6_gram12_left := by decide +kernel

private def box26864_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_6_gram12_run0 0 0 1 7 (25470707102617) true).map Grid.toRows)
private def box26864_6_gram12_right : Option (Grid 12) := box26864_6_gram12_rightRows.map Grid.ofRows
private theorem box26864_6_gram12_right_eq : splitChild? row26864Orientation.signs box26864_6_gram12_run0 0 0 1 7 (25470707102617) true = box26864_6_gram12_right := by decide +kernel

private def box26864_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram12_left.bind (run row26864Orientation.signs 10 0xa072708187407081874070818740917474817081))).map Grid.toRows)
private def box26864_6_gram13_run0 : Option (Grid 12) := box26864_6_gram13_run0Rows.map Grid.ofRows
private theorem box26864_6_gram13_run0_eq : (box26864_6_gram12_left.bind (run row26864Orientation.signs 10 0xa072708187407081874070818740917474817081)) = box26864_6_gram13_run0 := by decide +kernel

private theorem box26864_6_gram13_run : box26864_6_gram12_left.bind (run row26864Orientation.signs 10 0xa072708187407081874070818740917474817081) = box26864_6_gram13_run0 :=
  box26864_6_gram13_run0_eq

private def box26864_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_6_gram13_run0 0 0 1 10 (80322266422256) false).map Grid.toRows)
private def box26864_6_gram13_left : Option (Grid 12) := box26864_6_gram13_leftRows.map Grid.ofRows
private theorem box26864_6_gram13_left_eq : splitChild? row26864Orientation.signs box26864_6_gram13_run0 0 0 1 10 (80322266422256) false = box26864_6_gram13_left := by decide +kernel

private def box26864_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_6_gram13_run0 0 0 1 10 (80322266422256) true).map Grid.toRows)
private def box26864_6_gram13_right : Option (Grid 12) := box26864_6_gram13_rightRows.map Grid.ofRows
private theorem box26864_6_gram13_right_eq : splitChild? row26864Orientation.signs box26864_6_gram13_run0 0 0 1 10 (80322266422256) true = box26864_6_gram13_right := by decide +kernel

private def box26864_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram13_left.bind (run row26864Orientation.signs 12 0x21a0a27121802130a287428332808270708182a087a1a081))).map Grid.toRows)
private def box26864_6_gram14_run0 : Option (Grid 12) := box26864_6_gram14_run0Rows.map Grid.ofRows
private theorem box26864_6_gram14_run0_eq : (box26864_6_gram13_left.bind (run row26864Orientation.signs 12 0x21a0a27121802130a287428332808270708182a087a1a081)) = box26864_6_gram14_run0 := by decide +kernel

private theorem box26864_6_gram14_run : box26864_6_gram13_left.bind (run row26864Orientation.signs 12 0x21a0a27121802130a287428332808270708182a087a1a081) = box26864_6_gram14_run0 :=
  box26864_6_gram14_run0_eq

private def box26864_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_6_gram14_run0 0 0 1 7 (-7168190979161) false).map Grid.toRows)
private def box26864_6_gram14_left : Option (Grid 12) := box26864_6_gram14_leftRows.map Grid.ofRows
private theorem box26864_6_gram14_left_eq : splitChild? row26864Orientation.signs box26864_6_gram14_run0 0 0 1 7 (-7168190979161) false = box26864_6_gram14_left := by decide +kernel

private def box26864_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_6_gram14_run0 0 0 1 7 (-7168190979161) true).map Grid.toRows)
private def box26864_6_gram14_right : Option (Grid 12) := box26864_6_gram14_rightRows.map Grid.ofRows
private theorem box26864_6_gram14_right_eq : splitChild? row26864Orientation.signs box26864_6_gram14_run0 0 0 1 7 (-7168190979161) true = box26864_6_gram14_right := by decide +kernel

private def box26864_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram14_left.bind (run row26864Orientation.signs 13 0x7240742042977481708192a042a0907287a192a17081a971a271))).map Grid.toRows)
private def box26864_6_gram15_run0 : Option (Grid 12) := box26864_6_gram15_run0Rows.map Grid.ofRows
private theorem box26864_6_gram15_run0_eq : (box26864_6_gram14_left.bind (run row26864Orientation.signs 13 0x7240742042977481708192a042a0907287a192a17081a971a271)) = box26864_6_gram15_run0 := by decide +kernel

private theorem box26864_6_gram15_run : box26864_6_gram14_left.bind (run row26864Orientation.signs 13 0x7240742042977481708192a042a0907287a192a17081a971a271) = box26864_6_gram15_run0 :=
  box26864_6_gram15_run0_eq

def box26864_6_gram15 : Tree 12 := .close 13 0x7240742042977481708192a042a0907287a192a17081a971a271
private theorem box26864_6_gram15_checked : box26864_6_gram15.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box26864_6_gram15_run (by decide +kernel)

private def box26864_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram14_right.bind (run row26864Orientation.signs 32 0x60846493869263926092637260727381928182719841934190417380328021809840914082967692907292719841904192a082a086902180984091408296907292a19081a971a271984191802180a940984082a798a491749072607287a192a17481a971a271903182a0a480a180218082a7917470a2a07287a174817081a2718271))).map Grid.toRows)
private def box26864_6_gram16_run0 : Option (Grid 12) := box26864_6_gram16_run0Rows.map Grid.ofRows
private theorem box26864_6_gram16_run0_eq : (box26864_6_gram14_right.bind (run row26864Orientation.signs 32 0x60846493869263926092637260727381928182719841934190417380328021809840914082967692907292719841904192a082a086902180984091408296907292a19081a971a271984191802180a940984082a798a491749072607287a192a17481a971a271903182a0a480a180218082a7917470a2a07287a174817081a2718271)) = box26864_6_gram16_run0 := by decide +kernel

private def box26864_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram16_run0.bind (run row26864Orientation.signs 32 0x60846493869263926092637260727381928182719841934190417380328021809840914082967692907292719841904192a082a086902180984091408296907292a1))).map Grid.toRows)
private def box26864_6_gram16_run32 : Option (Grid 12) := box26864_6_gram16_run32Rows.map Grid.ofRows
private theorem box26864_6_gram16_run32_eq : (box26864_6_gram16_run0.bind (run row26864Orientation.signs 32 0x60846493869263926092637260727381928182719841934190417380328021809840914082967692907292719841904192a082a086902180984091408296907292a1)) = box26864_6_gram16_run32 := by decide +kernel

private def box26864_6_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram16_run32.bind (run row26864Orientation.signs 1 0x6084))).map Grid.toRows)
private def box26864_6_gram16_run64 : Option (Grid 12) := box26864_6_gram16_run64Rows.map Grid.ofRows
private theorem box26864_6_gram16_run64_eq : (box26864_6_gram16_run32.bind (run row26864Orientation.signs 1 0x6084)) = box26864_6_gram16_run64 := by decide +kernel

private theorem box26864_6_gram16_run : box26864_6_gram14_right.bind (run row26864Orientation.signs 65 0x60846493869263926092637260727381928182719841934190417380328021809840914082967692907292719841904192a082a086902180984091408296907292a19081a971a271984191802180a940984082a798a491749072607287a192a17481a971a271903182a0a480a180218082a7917470a2a07287a174817081a2718271) = box26864_6_gram16_run64 :=
  run_from_eq row26864Orientation.signs 32 33 0x60846493869263926092637260727381928182719841934190417380328021809840914082967692907292719841904192a082a086902180984091408296907292a19081a971a271984191802180a940984082a798a491749072607287a192a17481a971a271903182a0a480a180218082a7917470a2a07287a174817081a2718271 box26864_6_gram16_run0_eq (run_from_eq row26864Orientation.signs 32 1 0x60846493869263926092637260727381928182719841934190417380328021809840914082967692907292719841904192a082a086902180984091408296907292a1 box26864_6_gram16_run32_eq (box26864_6_gram16_run64_eq))

def box26864_6_gram16 : Tree 12 := .close 65 0x60846493869263926092637260727381928182719841934190417380328021809840914082967692907292719841904192a082a086902180984091408296907292a19081a971a271984191802180a940984082a798a491749072607287a192a17481a971a271903182a0a480a180218082a7917470a2a07287a174817081a2718271
private theorem box26864_6_gram16_checked : box26864_6_gram16.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box26864_6_gram16_run (by decide +kernel)

def box26864_6_gram14 : Tree 12 := .split 12 0x21a0a27121802130a287428332808270708182a087a1a081 1 7 (-7168190979161) box26864_6_gram15 box26864_6_gram16
private theorem box26864_6_gram14_checked : box26864_6_gram14.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box26864_6_gram14_run box26864_6_gram14_left_eq box26864_6_gram14_right_eq box26864_6_gram15_checked box26864_6_gram16_checked

private def box26864_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram13_right.bind (run row26864Orientation.signs 32 0xb296b962b981b28192818271918021809840907282b1b2818271923198a082a0218082708740b210b0a882a7b1a591a4917470a287a174a1ba81a281a081a451a180))).map Grid.toRows)
private def box26864_6_gram17_run0 : Option (Grid 12) := box26864_6_gram17_run0Rows.map Grid.ofRows
private theorem box26864_6_gram17_run0_eq : (box26864_6_gram13_right.bind (run row26864Orientation.signs 32 0xb296b962b981b28192818271918021809840907282b1b2818271923198a082a0218082708740b210b0a882a7b1a591a4917470a287a174a1ba81a281a081a451a180)) = box26864_6_gram17_run0 := by decide +kernel

private def box26864_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram17_run0.bind (run row26864Orientation.signs 1 0xb296))).map Grid.toRows)
private def box26864_6_gram17_run32 : Option (Grid 12) := box26864_6_gram17_run32Rows.map Grid.ofRows
private theorem box26864_6_gram17_run32_eq : (box26864_6_gram17_run0.bind (run row26864Orientation.signs 1 0xb296)) = box26864_6_gram17_run32 := by decide +kernel

private theorem box26864_6_gram17_run : box26864_6_gram13_right.bind (run row26864Orientation.signs 33 0xb296b962b981b28192818271918021809840907282b1b2818271923198a082a0218082708740b210b0a882a7b1a591a4917470a287a174a1ba81a281a081a451a180) = box26864_6_gram17_run32 :=
  run_from_eq row26864Orientation.signs 32 1 0xb296b962b981b28192818271918021809840907282b1b2818271923198a082a0218082708740b210b0a882a7b1a591a4917470a287a174a1ba81a281a081a451a180 box26864_6_gram17_run0_eq (box26864_6_gram17_run32_eq)

def box26864_6_gram17 : Tree 12 := .close 33 0xb296b962b981b28192818271918021809840907282b1b2818271923198a082a0218082708740b210b0a882a7b1a591a4917470a287a174a1ba81a281a081a451a180
private theorem box26864_6_gram17_checked : box26864_6_gram17.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box26864_6_gram17_run (by decide +kernel)

def box26864_6_gram13 : Tree 12 := .split 10 0xa072708187407081874070818740917474817081 1 10 (80322266422256) box26864_6_gram14 box26864_6_gram17
private theorem box26864_6_gram13_checked : box26864_6_gram13.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box26864_6_gram13_run box26864_6_gram13_left_eq box26864_6_gram13_right_eq box26864_6_gram14_checked box26864_6_gram17_checked

private def box26864_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram12_right.bind (run row26864Orientation.signs 32 0x60846493869263926092908198419341923132809180218098408240632082104210321021a74297917490727481a27198419231423190313280a18071802180827082a791744283a072607287a17481a281708182718741))).map Grid.toRows)
private def box26864_6_gram18_run0 : Option (Grid 12) := box26864_6_gram18_run0Rows.map Grid.ofRows
private theorem box26864_6_gram18_run0_eq : (box26864_6_gram12_right.bind (run row26864Orientation.signs 32 0x60846493869263926092908198419341923132809180218098408240632082104210321021a74297917490727481a27198419231423190313280a18071802180827082a791744283a072607287a17481a281708182718741)) = box26864_6_gram18_run0 := by decide +kernel

private def box26864_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_6_gram18_run0.bind (run row26864Orientation.signs 12 0x608464938692639260929081984193419231328091802180))).map Grid.toRows)
private def box26864_6_gram18_run32 : Option (Grid 12) := box26864_6_gram18_run32Rows.map Grid.ofRows
private theorem box26864_6_gram18_run32_eq : (box26864_6_gram18_run0.bind (run row26864Orientation.signs 12 0x608464938692639260929081984193419231328091802180)) = box26864_6_gram18_run32 := by decide +kernel

private theorem box26864_6_gram18_run : box26864_6_gram12_right.bind (run row26864Orientation.signs 44 0x60846493869263926092908198419341923132809180218098408240632082104210321021a74297917490727481a27198419231423190313280a18071802180827082a791744283a072607287a17481a281708182718741) = box26864_6_gram18_run32 :=
  run_from_eq row26864Orientation.signs 32 12 0x60846493869263926092908198419341923132809180218098408240632082104210321021a74297917490727481a27198419231423190313280a18071802180827082a791744283a072607287a17481a281708182718741 box26864_6_gram18_run0_eq (box26864_6_gram18_run32_eq)

def box26864_6_gram18 : Tree 12 := .close 44 0x60846493869263926092908198419341923132809180218098408240632082104210321021a74297917490727481a27198419231423190313280a18071802180827082a791744283a072607287a17481a281708182718741
private theorem box26864_6_gram18_checked : box26864_6_gram18.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box26864_6_gram18_run (by decide +kernel)

def box26864_6_gram12 : Tree 12 := .split 1 0x71a4 1 7 (25470707102617) box26864_6_gram13 box26864_6_gram18
private theorem box26864_6_gram12_checked : box26864_6_gram12.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box26864_6_gram12_run box26864_6_gram12_left_eq box26864_6_gram12_right_eq box26864_6_gram13_checked box26864_6_gram18_checked

def box26864_6_gram0 : Tree 12 := .split 10 0x823032102130321021303210a184904380438041 1 7 (-39807089060938) box26864_6_gram1 box26864_6_gram12
private theorem box26864_6_gram0_checked : box26864_6_gram0.checkToFrom row26864Orientation.signs (fun _ => false) box26864_6_start = true :=
  Tree.checkToFrom_split_eq box26864_6_gram0_run box26864_6_gram0_left_eq box26864_6_gram0_right_eq box26864_6_gram1_checked box26864_6_gram12_checked

def box26864_6 : CoherenceTree 12 := .box box26864_6_gram0

theorem box26864_6_checked : box26864_6.withAngles row26864Pattern row26864Orientation.signs row26864Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26864Pattern) (s := row26864Orientation.signs) (cuts := row26864Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box26864_6_gram0)
    box26864_6_start_eq box26864_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
