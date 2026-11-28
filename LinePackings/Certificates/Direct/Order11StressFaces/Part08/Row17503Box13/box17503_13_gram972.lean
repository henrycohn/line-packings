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
private def box17503_13_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram971_left.bind (run row17503Orientation.signs 3 0x91a882a5a285))).map Grid.toRows)
private def box17503_13_gram972_run0 : Option (Grid 11) := box17503_13_gram972_run0Rows.map Grid.ofRows
private theorem box17503_13_gram972_run0_eq : (box17503_13_gram971_left.bind (run row17503Orientation.signs 3 0x91a882a5a285)) = box17503_13_gram972_run0 := by decide +kernel

private theorem box17503_13_gram972_run : box17503_13_gram971_left.bind (run row17503Orientation.signs 3 0x91a882a5a285) = box17503_13_gram972_run0 :=
  box17503_13_gram972_run0_eq

private def box17503_13_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram972_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram972_left : Option (Grid 11) := box17503_13_gram972_leftRows.map Grid.ofRows
private theorem box17503_13_gram972_left_eq : splitChild? row17503Orientation.signs box17503_13_gram972_run0 0 0 1 8 (128102879811978) false = box17503_13_gram972_left := by decide +kernel

private def box17503_13_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram972_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram972_right : Option (Grid 11) := box17503_13_gram972_rightRows.map Grid.ofRows
private theorem box17503_13_gram972_right_eq : splitChild? row17503Orientation.signs box17503_13_gram972_run0 0 0 1 8 (128102879811978) true = box17503_13_gram972_right := by decide +kernel

private def box17503_13_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram972_left.bind (run row17503Orientation.signs 3 0x903193818031))).map Grid.toRows)
private def box17503_13_gram973_run0 : Option (Grid 11) := box17503_13_gram973_run0Rows.map Grid.ofRows
private theorem box17503_13_gram973_run0_eq : (box17503_13_gram972_left.bind (run row17503Orientation.signs 3 0x903193818031)) = box17503_13_gram973_run0 := by decide +kernel

private theorem box17503_13_gram973_run : box17503_13_gram972_left.bind (run row17503Orientation.signs 3 0x903193818031) = box17503_13_gram973_run0 :=
  box17503_13_gram973_run0_eq

private def box17503_13_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram973_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram973_left : Option (Grid 11) := box17503_13_gram973_leftRows.map Grid.ofRows
private theorem box17503_13_gram973_left_eq : splitChild? row17503Orientation.signs box17503_13_gram973_run0 0 0 1 10 (138346814106349) false = box17503_13_gram973_left := by decide +kernel

private def box17503_13_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram973_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram973_right : Option (Grid 11) := box17503_13_gram973_rightRows.map Grid.ofRows
private theorem box17503_13_gram973_right_eq : splitChild? row17503Orientation.signs box17503_13_gram973_run0 0 0 1 10 (138346814106349) true = box17503_13_gram973_right := by decide +kernel

private def box17503_13_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram973_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_13_gram974_run0 : Option (Grid 11) := box17503_13_gram974_run0Rows.map Grid.ofRows
private theorem box17503_13_gram974_run0_eq : (box17503_13_gram973_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_13_gram974_run0 := by decide +kernel

private theorem box17503_13_gram974_run : box17503_13_gram973_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_13_gram974_run0 :=
  box17503_13_gram974_run0_eq

private def box17503_13_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram974_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram974_left : Option (Grid 11) := box17503_13_gram974_leftRows.map Grid.ofRows
private theorem box17503_13_gram974_left_eq : splitChild? row17503Orientation.signs box17503_13_gram974_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram974_left := by decide +kernel

private def box17503_13_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram974_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram974_right : Option (Grid 11) := box17503_13_gram974_rightRows.map Grid.ofRows
private theorem box17503_13_gram974_right_eq : splitChild? row17503Orientation.signs box17503_13_gram974_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram974_right := by decide +kernel

private def box17503_13_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram974_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_13_gram975_run0 : Option (Grid 11) := box17503_13_gram975_run0Rows.map Grid.ofRows
private theorem box17503_13_gram975_run0_eq : (box17503_13_gram974_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_13_gram975_run0 := by decide +kernel

private theorem box17503_13_gram975_run : box17503_13_gram974_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_13_gram975_run0 :=
  box17503_13_gram975_run0_eq

private def box17503_13_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram975_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram975_left : Option (Grid 11) := box17503_13_gram975_leftRows.map Grid.ofRows
private theorem box17503_13_gram975_left_eq : splitChild? row17503Orientation.signs box17503_13_gram975_run0 0 0 1 8 (116080718971593) false = box17503_13_gram975_left := by decide +kernel

private def box17503_13_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram975_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram975_right : Option (Grid 11) := box17503_13_gram975_rightRows.map Grid.ofRows
private theorem box17503_13_gram975_right_eq : splitChild? row17503Orientation.signs box17503_13_gram975_run0 0 0 1 8 (116080718971593) true = box17503_13_gram975_right := by decide +kernel

private def box17503_13_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram975_left.bind (run row17503Orientation.signs 8 0xa2717261a2902180a940824061304296a2856194609491a290a2905292a142a182a064806380a2856052408182a042a0a9809580218050a884a1a08190818031))).map Grid.toRows)
private def box17503_13_gram976_run0 : Option (Grid 11) := box17503_13_gram976_run0Rows.map Grid.ofRows
private theorem box17503_13_gram976_run0_eq : (box17503_13_gram975_left.bind (run row17503Orientation.signs 8 0xa2717261a2902180a940824061304296a2856194609491a290a2905292a142a182a064806380a2856052408182a042a0a9809580218050a884a1a08190818031)) = box17503_13_gram976_run0 := by decide +kernel

private def box17503_13_gram976_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram976_run0.bind (run row17503Orientation.signs 8 0xa2717261a2902180a940824061304296a2856194609491a290a2905292a142a182a064806380a2856052408182a042a0))).map Grid.toRows)
private def box17503_13_gram976_run8 : Option (Grid 11) := box17503_13_gram976_run8Rows.map Grid.ofRows
private theorem box17503_13_gram976_run8_eq : (box17503_13_gram976_run0.bind (run row17503Orientation.signs 8 0xa2717261a2902180a940824061304296a2856194609491a290a2905292a142a182a064806380a2856052408182a042a0)) = box17503_13_gram976_run8 := by decide +kernel

private def box17503_13_gram976_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram976_run8.bind (run row17503Orientation.signs 8 0xa2717261a2902180a940824061304296a2856194609491a290a2905292a142a1))).map Grid.toRows)
private def box17503_13_gram976_run16 : Option (Grid 11) := box17503_13_gram976_run16Rows.map Grid.ofRows
private theorem box17503_13_gram976_run16_eq : (box17503_13_gram976_run8.bind (run row17503Orientation.signs 8 0xa2717261a2902180a940824061304296a2856194609491a290a2905292a142a1)) = box17503_13_gram976_run16 := by decide +kernel

private def box17503_13_gram976_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram976_run16.bind (run row17503Orientation.signs 8 0xa2717261a2902180a940824061304296))).map Grid.toRows)
private def box17503_13_gram976_run24 : Option (Grid 11) := box17503_13_gram976_run24Rows.map Grid.ofRows
private theorem box17503_13_gram976_run24_eq : (box17503_13_gram976_run16.bind (run row17503Orientation.signs 8 0xa2717261a2902180a940824061304296)) = box17503_13_gram976_run24 := by decide +kernel

private theorem box17503_13_gram976_run : box17503_13_gram975_left.bind (run row17503Orientation.signs 32 0xa2717261a2902180a940824061304296a2856194609491a290a2905292a142a182a064806380a2856052408182a042a0a9809580218050a884a1a08190818031) = box17503_13_gram976_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa2717261a2902180a940824061304296a2856194609491a290a2905292a142a182a064806380a2856052408182a042a0a9809580218050a884a1a08190818031 box17503_13_gram976_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa2717261a2902180a940824061304296a2856194609491a290a2905292a142a182a064806380a2856052408182a042a0 box17503_13_gram976_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa2717261a2902180a940824061304296a2856194609491a290a2905292a142a1 box17503_13_gram976_run16_eq (box17503_13_gram976_run24_eq)))

def box17503_13_gram976 : Tree 11 := .close 32 0xa2717261a2902180a940824061304296a2856194609491a290a2905292a142a182a064806380a2856052408182a042a0a9809580218050a884a1a08190818031
private theorem box17503_13_gram976_checked : box17503_13_gram976.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram975_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram976_run (by decide +kernel)

private def box17503_13_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram975_right.bind (run row17503Orientation.signs 8 0x618086308610631061946094906260526571637164806120605286716571612061946480608486716194648086716120619464806052867150a8619475a14081a041849064a951a8519895a392a1938140818490a98075a853a891a8718387a184a1a381a08190818031))).map Grid.toRows)
private def box17503_13_gram977_run0 : Option (Grid 11) := box17503_13_gram977_run0Rows.map Grid.ofRows
private theorem box17503_13_gram977_run0_eq : (box17503_13_gram975_right.bind (run row17503Orientation.signs 8 0x618086308610631061946094906260526571637164806120605286716571612061946480608486716194648086716120619464806052867150a8619475a14081a041849064a951a8519895a392a1938140818490a98075a853a891a8718387a184a1a381a08190818031)) = box17503_13_gram977_run0 := by decide +kernel

private def box17503_13_gram977_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram977_run0.bind (run row17503Orientation.signs 8 0x618086308610631061946094906260526571637164806120605286716571612061946480608486716194648086716120619464806052867150a8619475a14081a041849064a951a8519895a392a1938140818490a98075a853a8))).map Grid.toRows)
private def box17503_13_gram977_run8 : Option (Grid 11) := box17503_13_gram977_run8Rows.map Grid.ofRows
private theorem box17503_13_gram977_run8_eq : (box17503_13_gram977_run0.bind (run row17503Orientation.signs 8 0x618086308610631061946094906260526571637164806120605286716571612061946480608486716194648086716120619464806052867150a8619475a14081a041849064a951a8519895a392a1938140818490a98075a853a8)) = box17503_13_gram977_run8 := by decide +kernel

private def box17503_13_gram977_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram977_run8.bind (run row17503Orientation.signs 8 0x618086308610631061946094906260526571637164806120605286716571612061946480608486716194648086716120619464806052867150a8619475a14081a041849064a951a85198))).map Grid.toRows)
private def box17503_13_gram977_run16 : Option (Grid 11) := box17503_13_gram977_run16Rows.map Grid.ofRows
private theorem box17503_13_gram977_run16_eq : (box17503_13_gram977_run8.bind (run row17503Orientation.signs 8 0x618086308610631061946094906260526571637164806120605286716571612061946480608486716194648086716120619464806052867150a8619475a14081a041849064a951a85198)) = box17503_13_gram977_run16 := by decide +kernel

private def box17503_13_gram977_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram977_run16.bind (run row17503Orientation.signs 8 0x618086308610631061946094906260526571637164806120605286716571612061946480608486716194648086716120619464806052867150a8))).map Grid.toRows)
private def box17503_13_gram977_run24 : Option (Grid 11) := box17503_13_gram977_run24Rows.map Grid.ofRows
private theorem box17503_13_gram977_run24_eq : (box17503_13_gram977_run16.bind (run row17503Orientation.signs 8 0x618086308610631061946094906260526571637164806120605286716571612061946480608486716194648086716120619464806052867150a8)) = box17503_13_gram977_run24 := by decide +kernel

private def box17503_13_gram977_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram977_run24.bind (run row17503Orientation.signs 8 0x618086308610631061946094906260526571637164806120605286716571612061946480608486716194))).map Grid.toRows)
private def box17503_13_gram977_run32 : Option (Grid 11) := box17503_13_gram977_run32Rows.map Grid.ofRows
private theorem box17503_13_gram977_run32_eq : (box17503_13_gram977_run24.bind (run row17503Orientation.signs 8 0x618086308610631061946094906260526571637164806120605286716571612061946480608486716194)) = box17503_13_gram977_run32 := by decide +kernel

private def box17503_13_gram977_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram977_run32.bind (run row17503Orientation.signs 8 0x6180863086106310619460949062605265716371648061206052))).map Grid.toRows)
private def box17503_13_gram977_run40 : Option (Grid 11) := box17503_13_gram977_run40Rows.map Grid.ofRows
private theorem box17503_13_gram977_run40_eq : (box17503_13_gram977_run32.bind (run row17503Orientation.signs 8 0x6180863086106310619460949062605265716371648061206052)) = box17503_13_gram977_run40 := by decide +kernel

private def box17503_13_gram977_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram977_run40.bind (run row17503Orientation.signs 5 0x61808630861063106194))).map Grid.toRows)
private def box17503_13_gram977_run48 : Option (Grid 11) := box17503_13_gram977_run48Rows.map Grid.ofRows
private theorem box17503_13_gram977_run48_eq : (box17503_13_gram977_run40.bind (run row17503Orientation.signs 5 0x61808630861063106194)) = box17503_13_gram977_run48 := by decide +kernel

private theorem box17503_13_gram977_run : box17503_13_gram975_right.bind (run row17503Orientation.signs 53 0x618086308610631061946094906260526571637164806120605286716571612061946480608486716194648086716120619464806052867150a8619475a14081a041849064a951a8519895a392a1938140818490a98075a853a891a8718387a184a1a381a08190818031) = box17503_13_gram977_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x618086308610631061946094906260526571637164806120605286716571612061946480608486716194648086716120619464806052867150a8619475a14081a041849064a951a8519895a392a1938140818490a98075a853a891a8718387a184a1a381a08190818031 box17503_13_gram977_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x618086308610631061946094906260526571637164806120605286716571612061946480608486716194648086716120619464806052867150a8619475a14081a041849064a951a8519895a392a1938140818490a98075a853a8 box17503_13_gram977_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x618086308610631061946094906260526571637164806120605286716571612061946480608486716194648086716120619464806052867150a8619475a14081a041849064a951a85198 box17503_13_gram977_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x618086308610631061946094906260526571637164806120605286716571612061946480608486716194648086716120619464806052867150a8 box17503_13_gram977_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x618086308610631061946094906260526571637164806120605286716571612061946480608486716194 box17503_13_gram977_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x6180863086106310619460949062605265716371648061206052 box17503_13_gram977_run40_eq (box17503_13_gram977_run48_eq))))))

def box17503_13_gram977 : Tree 11 := .close 53 0x618086308610631061946094906260526571637164806120605286716571612061946480608486716194648086716120619464806052867150a8619475a14081a041849064a951a8519895a392a1938140818490a98075a853a891a8718387a184a1a381a08190818031
private theorem box17503_13_gram977_checked : box17503_13_gram977.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram975_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram977_run (by decide +kernel)

def box17503_13_gram975 : Tree 11 := .split 2 0x82a5a285 1 8 (116080718971593) box17503_13_gram976 box17503_13_gram977
private theorem box17503_13_gram975_checked : box17503_13_gram975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram974_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram975_run box17503_13_gram975_left_eq box17503_13_gram975_right_eq box17503_13_gram976_checked box17503_13_gram977_checked

private theorem box17503_13_gram978_run : box17503_13_gram974_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram974_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram974_right

private def box17503_13_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram974_right 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram978_left : Option (Grid 11) := box17503_13_gram978_leftRows.map Grid.ofRows
private theorem box17503_13_gram978_left_eq : splitChild? row17503Orientation.signs box17503_13_gram974_right 0 0 1 8 (116080718971593) false = box17503_13_gram978_left := by decide +kernel

private def box17503_13_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram974_right 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram978_right : Option (Grid 11) := box17503_13_gram978_rightRows.map Grid.ofRows
private theorem box17503_13_gram978_right_eq : splitChild? row17503Orientation.signs box17503_13_gram974_right 0 0 1 8 (116080718971593) true = box17503_13_gram978_right := by decide +kernel

private def box17503_13_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram978_left.bind (run row17503Orientation.signs 8 0x84104098809490a2905292a12180a285954354a14381408184a082a0a980215053a851a850a8a081908140818031))).map Grid.toRows)
private def box17503_13_gram979_run0 : Option (Grid 11) := box17503_13_gram979_run0Rows.map Grid.ofRows
private theorem box17503_13_gram979_run0_eq : (box17503_13_gram978_left.bind (run row17503Orientation.signs 8 0x84104098809490a2905292a12180a285954354a14381408184a082a0a980215053a851a850a8a081908140818031)) = box17503_13_gram979_run0 := by decide +kernel

private def box17503_13_gram979_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram979_run0.bind (run row17503Orientation.signs 8 0x84104098809490a2905292a12180a285954354a14381408184a082a0a980))).map Grid.toRows)
private def box17503_13_gram979_run8 : Option (Grid 11) := box17503_13_gram979_run8Rows.map Grid.ofRows
private theorem box17503_13_gram979_run8_eq : (box17503_13_gram979_run0.bind (run row17503Orientation.signs 8 0x84104098809490a2905292a12180a285954354a14381408184a082a0a980)) = box17503_13_gram979_run8 := by decide +kernel

private def box17503_13_gram979_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram979_run8.bind (run row17503Orientation.signs 7 0x84104098809490a2905292a12180))).map Grid.toRows)
private def box17503_13_gram979_run16 : Option (Grid 11) := box17503_13_gram979_run16Rows.map Grid.ofRows
private theorem box17503_13_gram979_run16_eq : (box17503_13_gram979_run8.bind (run row17503Orientation.signs 7 0x84104098809490a2905292a12180)) = box17503_13_gram979_run16 := by decide +kernel

private theorem box17503_13_gram979_run : box17503_13_gram978_left.bind (run row17503Orientation.signs 23 0x84104098809490a2905292a12180a285954354a14381408184a082a0a980215053a851a850a8a081908140818031) = box17503_13_gram979_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x84104098809490a2905292a12180a285954354a14381408184a082a0a980215053a851a850a8a081908140818031 box17503_13_gram979_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x84104098809490a2905292a12180a285954354a14381408184a082a0a980 box17503_13_gram979_run8_eq (box17503_13_gram979_run16_eq))

def box17503_13_gram979 : Tree 11 := .close 23 0x84104098809490a2905292a12180a285954354a14381408184a082a0a980215053a851a850a8a081908140818031
private theorem box17503_13_gram979_checked : box17503_13_gram979.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram978_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram979_run (by decide +kernel)

private def box17503_13_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram978_right.bind (run row17503Orientation.signs 8 0xa194a980918090a2905292a1a28582a021a0a28582a0a980958050a8a08190818031))).map Grid.toRows)
private def box17503_13_gram980_run0 : Option (Grid 11) := box17503_13_gram980_run0Rows.map Grid.ofRows
private theorem box17503_13_gram980_run0_eq : (box17503_13_gram978_right.bind (run row17503Orientation.signs 8 0xa194a980918090a2905292a1a28582a021a0a28582a0a980958050a8a08190818031)) = box17503_13_gram980_run0 := by decide +kernel

private def box17503_13_gram980_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram980_run0.bind (run row17503Orientation.signs 8 0xa194a980918090a2905292a1a28582a021a0))).map Grid.toRows)
private def box17503_13_gram980_run8 : Option (Grid 11) := box17503_13_gram980_run8Rows.map Grid.ofRows
private theorem box17503_13_gram980_run8_eq : (box17503_13_gram980_run0.bind (run row17503Orientation.signs 8 0xa194a980918090a2905292a1a28582a021a0)) = box17503_13_gram980_run8 := by decide +kernel

private def box17503_13_gram980_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram980_run8.bind (run row17503Orientation.signs 1 0xa194))).map Grid.toRows)
private def box17503_13_gram980_run16 : Option (Grid 11) := box17503_13_gram980_run16Rows.map Grid.ofRows
private theorem box17503_13_gram980_run16_eq : (box17503_13_gram980_run8.bind (run row17503Orientation.signs 1 0xa194)) = box17503_13_gram980_run16 := by decide +kernel

private theorem box17503_13_gram980_run : box17503_13_gram978_right.bind (run row17503Orientation.signs 17 0xa194a980918090a2905292a1a28582a021a0a28582a0a980958050a8a08190818031) = box17503_13_gram980_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa194a980918090a2905292a1a28582a021a0a28582a0a980958050a8a08190818031 box17503_13_gram980_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa194a980918090a2905292a1a28582a021a0 box17503_13_gram980_run8_eq (box17503_13_gram980_run16_eq))

def box17503_13_gram980 : Tree 11 := .close 17 0xa194a980918090a2905292a1a28582a021a0a28582a0a980958050a8a08190818031
private theorem box17503_13_gram980_checked : box17503_13_gram980.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram978_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram980_run (by decide +kernel)

def box17503_13_gram978 : Tree 11 := .split 0 0x0 1 8 (116080718971593) box17503_13_gram979 box17503_13_gram980
private theorem box17503_13_gram978_checked : box17503_13_gram978.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram974_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram978_run box17503_13_gram978_left_eq box17503_13_gram978_right_eq box17503_13_gram979_checked box17503_13_gram980_checked

def box17503_13_gram974 : Tree 11 := .split 3 0xa041408184a1 8 10 (-138346814106351) box17503_13_gram975 box17503_13_gram978
private theorem box17503_13_gram974_checked : box17503_13_gram974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram973_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram974_run box17503_13_gram974_left_eq box17503_13_gram974_right_eq box17503_13_gram975_checked box17503_13_gram978_checked

private def box17503_13_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram973_right.bind (run row17503Orientation.signs 8 0xa041504343814081849053a854a19081a37191a451a4718387a184a1))).map Grid.toRows)
private def box17503_13_gram981_run0 : Option (Grid 11) := box17503_13_gram981_run0Rows.map Grid.ofRows
private theorem box17503_13_gram981_run0_eq : (box17503_13_gram973_right.bind (run row17503Orientation.signs 8 0xa041504343814081849053a854a19081a37191a451a4718387a184a1)) = box17503_13_gram981_run0 := by decide +kernel

private def box17503_13_gram981_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram981_run0.bind (run row17503Orientation.signs 6 0xa041504343814081849053a8))).map Grid.toRows)
private def box17503_13_gram981_run8 : Option (Grid 11) := box17503_13_gram981_run8Rows.map Grid.ofRows
private theorem box17503_13_gram981_run8_eq : (box17503_13_gram981_run0.bind (run row17503Orientation.signs 6 0xa041504343814081849053a8)) = box17503_13_gram981_run8 := by decide +kernel

private theorem box17503_13_gram981_run : box17503_13_gram973_right.bind (run row17503Orientation.signs 14 0xa041504343814081849053a854a19081a37191a451a4718387a184a1) = box17503_13_gram981_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa041504343814081849053a854a19081a37191a451a4718387a184a1 box17503_13_gram981_run0_eq (box17503_13_gram981_run8_eq)

private def box17503_13_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram981_run8 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram981_left : Option (Grid 11) := box17503_13_gram981_leftRows.map Grid.ofRows
private theorem box17503_13_gram981_left_eq : splitChild? row17503Orientation.signs box17503_13_gram981_run8 0 0 8 10 (-138346814106351) false = box17503_13_gram981_left := by decide +kernel

private def box17503_13_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram981_run8 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram981_right : Option (Grid 11) := box17503_13_gram981_rightRows.map Grid.ofRows
private theorem box17503_13_gram981_right_eq : splitChild? row17503Orientation.signs box17503_13_gram981_run8 0 0 8 10 (-138346814106351) true = box17503_13_gram981_right := by decide +kernel

private def box17503_13_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram981_left.bind (run row17503Orientation.signs 8 0x619464a96052a94191a850a8a09882a5718387a1a081))).map Grid.toRows)
private def box17503_13_gram982_run0 : Option (Grid 11) := box17503_13_gram982_run0Rows.map Grid.ofRows
private theorem box17503_13_gram982_run0_eq : (box17503_13_gram981_left.bind (run row17503Orientation.signs 8 0x619464a96052a94191a850a8a09882a5718387a1a081)) = box17503_13_gram982_run0 := by decide +kernel

private def box17503_13_gram982_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram982_run0.bind (run row17503Orientation.signs 3 0x619464a96052))).map Grid.toRows)
private def box17503_13_gram982_run8 : Option (Grid 11) := box17503_13_gram982_run8Rows.map Grid.ofRows
private theorem box17503_13_gram982_run8_eq : (box17503_13_gram982_run0.bind (run row17503Orientation.signs 3 0x619464a96052)) = box17503_13_gram982_run8 := by decide +kernel

private theorem box17503_13_gram982_run : box17503_13_gram981_left.bind (run row17503Orientation.signs 11 0x619464a96052a94191a850a8a09882a5718387a1a081) = box17503_13_gram982_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x619464a96052a94191a850a8a09882a5718387a1a081 box17503_13_gram982_run0_eq (box17503_13_gram982_run8_eq)

private def box17503_13_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram982_run8 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram982_left : Option (Grid 11) := box17503_13_gram982_leftRows.map Grid.ofRows
private theorem box17503_13_gram982_left_eq : splitChild? row17503Orientation.signs box17503_13_gram982_run8 0 0 1 8 (116080718971593) false = box17503_13_gram982_left := by decide +kernel

private def box17503_13_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram982_run8 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram982_right : Option (Grid 11) := box17503_13_gram982_rightRows.map Grid.ofRows
private theorem box17503_13_gram982_right_eq : splitChild? row17503Orientation.signs box17503_13_gram982_run8 0 0 1 8 (116080718971593) true = box17503_13_gram982_right := by decide +kernel

private def box17503_13_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram982_left.bind (run row17503Orientation.signs 8 0x829192818290928091802180824042969062605292a1428142516480218050a85198a098608495a354a384a1a3814381a0819081408186718031))).map Grid.toRows)
private def box17503_13_gram983_run0 : Option (Grid 11) := box17503_13_gram983_run0Rows.map Grid.ofRows
private theorem box17503_13_gram983_run0_eq : (box17503_13_gram982_left.bind (run row17503Orientation.signs 8 0x829192818290928091802180824042969062605292a1428142516480218050a85198a098608495a354a384a1a3814381a0819081408186718031)) = box17503_13_gram983_run0 := by decide +kernel

private def box17503_13_gram983_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram983_run0.bind (run row17503Orientation.signs 8 0x829192818290928091802180824042969062605292a1428142516480218050a85198a098608495a354a3))).map Grid.toRows)
private def box17503_13_gram983_run8 : Option (Grid 11) := box17503_13_gram983_run8Rows.map Grid.ofRows
private theorem box17503_13_gram983_run8_eq : (box17503_13_gram983_run0.bind (run row17503Orientation.signs 8 0x829192818290928091802180824042969062605292a1428142516480218050a85198a098608495a354a3)) = box17503_13_gram983_run8 := by decide +kernel

private def box17503_13_gram983_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram983_run8.bind (run row17503Orientation.signs 8 0x829192818290928091802180824042969062605292a142814251))).map Grid.toRows)
private def box17503_13_gram983_run16 : Option (Grid 11) := box17503_13_gram983_run16Rows.map Grid.ofRows
private theorem box17503_13_gram983_run16_eq : (box17503_13_gram983_run8.bind (run row17503Orientation.signs 8 0x829192818290928091802180824042969062605292a142814251)) = box17503_13_gram983_run16 := by decide +kernel

private def box17503_13_gram983_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram983_run16.bind (run row17503Orientation.signs 5 0x82919281829092809180))).map Grid.toRows)
private def box17503_13_gram983_run24 : Option (Grid 11) := box17503_13_gram983_run24Rows.map Grid.ofRows
private theorem box17503_13_gram983_run24_eq : (box17503_13_gram983_run16.bind (run row17503Orientation.signs 5 0x82919281829092809180)) = box17503_13_gram983_run24 := by decide +kernel

private theorem box17503_13_gram983_run : box17503_13_gram982_left.bind (run row17503Orientation.signs 29 0x829192818290928091802180824042969062605292a1428142516480218050a85198a098608495a354a384a1a3814381a0819081408186718031) = box17503_13_gram983_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x829192818290928091802180824042969062605292a1428142516480218050a85198a098608495a354a384a1a3814381a0819081408186718031 box17503_13_gram983_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x829192818290928091802180824042969062605292a1428142516480218050a85198a098608495a354a3 box17503_13_gram983_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x829192818290928091802180824042969062605292a142814251 box17503_13_gram983_run16_eq (box17503_13_gram983_run24_eq)))

def box17503_13_gram983 : Tree 11 := .close 29 0x829192818290928091802180824042969062605292a1428142516480218050a85198a098608495a354a384a1a3814381a0819081408186718031
private theorem box17503_13_gram983_checked : box17503_13_gram983.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram982_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram983_run (by decide +kernel)

private def box17503_13_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram982_right.bind (run row17503Orientation.signs 8 0x6052608165718621869021808240652061204296619460849052605275a192a140818671a2514251849064802180215075a891a851a850a85198a09895a354a3718387a184a1a981a38193814381a0819081408186718031))).map Grid.toRows)
private def box17503_13_gram984_run0 : Option (Grid 11) := box17503_13_gram984_run0Rows.map Grid.ofRows
private theorem box17503_13_gram984_run0_eq : (box17503_13_gram982_right.bind (run row17503Orientation.signs 8 0x6052608165718621869021808240652061204296619460849052605275a192a140818671a2514251849064802180215075a891a851a850a85198a09895a354a3718387a184a1a981a38193814381a0819081408186718031)) = box17503_13_gram984_run0 := by decide +kernel

private def box17503_13_gram984_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram984_run0.bind (run row17503Orientation.signs 8 0x6052608165718621869021808240652061204296619460849052605275a192a140818671a2514251849064802180215075a891a851a850a85198a09895a354a3718387a184a1a981))).map Grid.toRows)
private def box17503_13_gram984_run8 : Option (Grid 11) := box17503_13_gram984_run8Rows.map Grid.ofRows
private theorem box17503_13_gram984_run8_eq : (box17503_13_gram984_run0.bind (run row17503Orientation.signs 8 0x6052608165718621869021808240652061204296619460849052605275a192a140818671a2514251849064802180215075a891a851a850a85198a09895a354a3718387a184a1a981)) = box17503_13_gram984_run8 := by decide +kernel

private def box17503_13_gram984_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram984_run8.bind (run row17503Orientation.signs 8 0x6052608165718621869021808240652061204296619460849052605275a192a140818671a2514251849064802180215075a891a851a850a8))).map Grid.toRows)
private def box17503_13_gram984_run16 : Option (Grid 11) := box17503_13_gram984_run16Rows.map Grid.ofRows
private theorem box17503_13_gram984_run16_eq : (box17503_13_gram984_run8.bind (run row17503Orientation.signs 8 0x6052608165718621869021808240652061204296619460849052605275a192a140818671a2514251849064802180215075a891a851a850a8)) = box17503_13_gram984_run16 := by decide +kernel

private def box17503_13_gram984_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram984_run16.bind (run row17503Orientation.signs 8 0x6052608165718621869021808240652061204296619460849052605275a192a140818671a2514251))).map Grid.toRows)
private def box17503_13_gram984_run24 : Option (Grid 11) := box17503_13_gram984_run24Rows.map Grid.ofRows
private theorem box17503_13_gram984_run24_eq : (box17503_13_gram984_run16.bind (run row17503Orientation.signs 8 0x6052608165718621869021808240652061204296619460849052605275a192a140818671a2514251)) = box17503_13_gram984_run24 := by decide +kernel

private def box17503_13_gram984_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram984_run24.bind (run row17503Orientation.signs 8 0x605260816571862186902180824065206120429661946084))).map Grid.toRows)
private def box17503_13_gram984_run32 : Option (Grid 11) := box17503_13_gram984_run32Rows.map Grid.ofRows
private theorem box17503_13_gram984_run32_eq : (box17503_13_gram984_run24.bind (run row17503Orientation.signs 8 0x605260816571862186902180824065206120429661946084)) = box17503_13_gram984_run32 := by decide +kernel

private def box17503_13_gram984_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram984_run32.bind (run row17503Orientation.signs 4 0x6052608165718621))).map Grid.toRows)
private def box17503_13_gram984_run40 : Option (Grid 11) := box17503_13_gram984_run40Rows.map Grid.ofRows
private theorem box17503_13_gram984_run40_eq : (box17503_13_gram984_run32.bind (run row17503Orientation.signs 4 0x6052608165718621)) = box17503_13_gram984_run40 := by decide +kernel

private theorem box17503_13_gram984_run : box17503_13_gram982_right.bind (run row17503Orientation.signs 44 0x6052608165718621869021808240652061204296619460849052605275a192a140818671a2514251849064802180215075a891a851a850a85198a09895a354a3718387a184a1a981a38193814381a0819081408186718031) = box17503_13_gram984_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x6052608165718621869021808240652061204296619460849052605275a192a140818671a2514251849064802180215075a891a851a850a85198a09895a354a3718387a184a1a981a38193814381a0819081408186718031 box17503_13_gram984_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x6052608165718621869021808240652061204296619460849052605275a192a140818671a2514251849064802180215075a891a851a850a85198a09895a354a3718387a184a1a981 box17503_13_gram984_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x6052608165718621869021808240652061204296619460849052605275a192a140818671a2514251849064802180215075a891a851a850a8 box17503_13_gram984_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x6052608165718621869021808240652061204296619460849052605275a192a140818671a2514251 box17503_13_gram984_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x605260816571862186902180824065206120429661946084 box17503_13_gram984_run32_eq (box17503_13_gram984_run40_eq)))))

def box17503_13_gram984 : Tree 11 := .close 44 0x6052608165718621869021808240652061204296619460849052605275a192a140818671a2514251849064802180215075a891a851a850a85198a09895a354a3718387a184a1a981a38193814381a0819081408186718031
private theorem box17503_13_gram984_checked : box17503_13_gram984.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram982_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram984_run (by decide +kernel)

def box17503_13_gram982 : Tree 11 := .split 11 0x619464a96052a94191a850a8a09882a5718387a1a081 1 8 (116080718971593) box17503_13_gram983 box17503_13_gram984
private theorem box17503_13_gram982_checked : box17503_13_gram982.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram981_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram982_run box17503_13_gram982_left_eq box17503_13_gram982_right_eq box17503_13_gram983_checked box17503_13_gram984_checked

private theorem box17503_13_gram985_run : box17503_13_gram981_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram981_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram981_right

private def box17503_13_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram981_right 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram985_left : Option (Grid 11) := box17503_13_gram985_leftRows.map Grid.ofRows
private theorem box17503_13_gram985_left_eq : splitChild? row17503Orientation.signs box17503_13_gram981_right 0 0 1 8 (116080718971593) false = box17503_13_gram985_left := by decide +kernel

private def box17503_13_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram981_right 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram985_right : Option (Grid 11) := box17503_13_gram985_rightRows.map Grid.ofRows
private theorem box17503_13_gram985_right_eq : splitChild? row17503Orientation.signs box17503_13_gram981_right 0 0 1 8 (116080718971593) true = box17503_13_gram985_right := by decide +kernel

private def box17503_13_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram985_left.bind (run row17503Orientation.signs 8 0xa940a920a28590a2905292a182a02180a285408182a0a9809580215051a850a884a1a08190818031))).map Grid.toRows)
private def box17503_13_gram986_run0 : Option (Grid 11) := box17503_13_gram986_run0Rows.map Grid.ofRows
private theorem box17503_13_gram986_run0_eq : (box17503_13_gram985_left.bind (run row17503Orientation.signs 8 0xa940a920a28590a2905292a182a02180a285408182a0a9809580215051a850a884a1a08190818031)) = box17503_13_gram986_run0 := by decide +kernel

private def box17503_13_gram986_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram986_run0.bind (run row17503Orientation.signs 8 0xa940a920a28590a2905292a182a02180a285408182a0a980))).map Grid.toRows)
private def box17503_13_gram986_run8 : Option (Grid 11) := box17503_13_gram986_run8Rows.map Grid.ofRows
private theorem box17503_13_gram986_run8_eq : (box17503_13_gram986_run0.bind (run row17503Orientation.signs 8 0xa940a920a28590a2905292a182a02180a285408182a0a980)) = box17503_13_gram986_run8 := by decide +kernel

private def box17503_13_gram986_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram986_run8.bind (run row17503Orientation.signs 4 0xa940a920a28590a2))).map Grid.toRows)
private def box17503_13_gram986_run16 : Option (Grid 11) := box17503_13_gram986_run16Rows.map Grid.ofRows
private theorem box17503_13_gram986_run16_eq : (box17503_13_gram986_run8.bind (run row17503Orientation.signs 4 0xa940a920a28590a2)) = box17503_13_gram986_run16 := by decide +kernel

private theorem box17503_13_gram986_run : box17503_13_gram985_left.bind (run row17503Orientation.signs 20 0xa940a920a28590a2905292a182a02180a285408182a0a9809580215051a850a884a1a08190818031) = box17503_13_gram986_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa940a920a28590a2905292a182a02180a285408182a0a9809580215051a850a884a1a08190818031 box17503_13_gram986_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa940a920a28590a2905292a182a02180a285408182a0a980 box17503_13_gram986_run8_eq (box17503_13_gram986_run16_eq))

def box17503_13_gram986 : Tree 11 := .close 20 0xa940a920a28590a2905292a182a02180a285408182a0a9809580215051a850a884a1a08190818031
private theorem box17503_13_gram986_checked : box17503_13_gram986.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram985_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram986_run (by decide +kernel)

private def box17503_13_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram985_right.bind (run row17503Orientation.signs 8 0x61946084867164806120619486716480619486716480619460528671648050a8519861948671a041648064a9619495436052938143814081a941849064a975a893a853a891a851a850a8a09886a754a3718387a184a1a981a3814381a08190818031))).map Grid.toRows)
private def box17503_13_gram987_run0 : Option (Grid 11) := box17503_13_gram987_run0Rows.map Grid.ofRows
private theorem box17503_13_gram987_run0_eq : (box17503_13_gram985_right.bind (run row17503Orientation.signs 8 0x61946084867164806120619486716480619486716480619460528671648050a8519861948671a041648064a9619495436052938143814081a941849064a975a893a853a891a851a850a8a09886a754a3718387a184a1a981a3814381a08190818031)) = box17503_13_gram987_run0 := by decide +kernel

private def box17503_13_gram987_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram987_run0.bind (run row17503Orientation.signs 8 0x61946084867164806120619486716480619486716480619460528671648050a8519861948671a041648064a9619495436052938143814081a941849064a975a893a853a891a851a850a8a09886a754a37183))).map Grid.toRows)
private def box17503_13_gram987_run8 : Option (Grid 11) := box17503_13_gram987_run8Rows.map Grid.ofRows
private theorem box17503_13_gram987_run8_eq : (box17503_13_gram987_run0.bind (run row17503Orientation.signs 8 0x61946084867164806120619486716480619486716480619460528671648050a8519861948671a041648064a9619495436052938143814081a941849064a975a893a853a891a851a850a8a09886a754a37183)) = box17503_13_gram987_run8 := by decide +kernel

private def box17503_13_gram987_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram987_run8.bind (run row17503Orientation.signs 8 0x61946084867164806120619486716480619486716480619460528671648050a8519861948671a041648064a9619495436052938143814081a941849064a975a893a8))).map Grid.toRows)
private def box17503_13_gram987_run16 : Option (Grid 11) := box17503_13_gram987_run16Rows.map Grid.ofRows
private theorem box17503_13_gram987_run16_eq : (box17503_13_gram987_run8.bind (run row17503Orientation.signs 8 0x61946084867164806120619486716480619486716480619460528671648050a8519861948671a041648064a9619495436052938143814081a941849064a975a893a8)) = box17503_13_gram987_run16 := by decide +kernel

private def box17503_13_gram987_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram987_run16.bind (run row17503Orientation.signs 8 0x61946084867164806120619486716480619486716480619460528671648050a8519861948671a041648064a9619495436052))).map Grid.toRows)
private def box17503_13_gram987_run24 : Option (Grid 11) := box17503_13_gram987_run24Rows.map Grid.ofRows
private theorem box17503_13_gram987_run24_eq : (box17503_13_gram987_run16.bind (run row17503Orientation.signs 8 0x61946084867164806120619486716480619486716480619460528671648050a8519861948671a041648064a9619495436052)) = box17503_13_gram987_run24 := by decide +kernel

private def box17503_13_gram987_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram987_run24.bind (run row17503Orientation.signs 8 0x61946084867164806120619486716480619486716480619460528671648050a85198))).map Grid.toRows)
private def box17503_13_gram987_run32 : Option (Grid 11) := box17503_13_gram987_run32Rows.map Grid.ofRows
private theorem box17503_13_gram987_run32_eq : (box17503_13_gram987_run24.bind (run row17503Orientation.signs 8 0x61946084867164806120619486716480619486716480619460528671648050a85198)) = box17503_13_gram987_run32 := by decide +kernel

private def box17503_13_gram987_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram987_run32.bind (run row17503Orientation.signs 8 0x619460848671648061206194867164806194))).map Grid.toRows)
private def box17503_13_gram987_run40 : Option (Grid 11) := box17503_13_gram987_run40Rows.map Grid.ofRows
private theorem box17503_13_gram987_run40_eq : (box17503_13_gram987_run32.bind (run row17503Orientation.signs 8 0x619460848671648061206194867164806194)) = box17503_13_gram987_run40 := by decide +kernel

private def box17503_13_gram987_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram987_run40.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_13_gram987_run48 : Option (Grid 11) := box17503_13_gram987_run48Rows.map Grid.ofRows
private theorem box17503_13_gram987_run48_eq : (box17503_13_gram987_run40.bind (run row17503Orientation.signs 1 0x6194)) = box17503_13_gram987_run48 := by decide +kernel

private theorem box17503_13_gram987_run : box17503_13_gram985_right.bind (run row17503Orientation.signs 49 0x61946084867164806120619486716480619486716480619460528671648050a8519861948671a041648064a9619495436052938143814081a941849064a975a893a853a891a851a850a8a09886a754a3718387a184a1a981a3814381a08190818031) = box17503_13_gram987_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x61946084867164806120619486716480619486716480619460528671648050a8519861948671a041648064a9619495436052938143814081a941849064a975a893a853a891a851a850a8a09886a754a3718387a184a1a981a3814381a08190818031 box17503_13_gram987_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x61946084867164806120619486716480619486716480619460528671648050a8519861948671a041648064a9619495436052938143814081a941849064a975a893a853a891a851a850a8a09886a754a37183 box17503_13_gram987_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x61946084867164806120619486716480619486716480619460528671648050a8519861948671a041648064a9619495436052938143814081a941849064a975a893a8 box17503_13_gram987_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x61946084867164806120619486716480619486716480619460528671648050a8519861948671a041648064a9619495436052 box17503_13_gram987_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x61946084867164806120619486716480619486716480619460528671648050a85198 box17503_13_gram987_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x619460848671648061206194867164806194 box17503_13_gram987_run40_eq (box17503_13_gram987_run48_eq))))))

private def box17503_13_gram987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram987_run48 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram987_left : Option (Grid 11) := box17503_13_gram987_leftRows.map Grid.ofRows
private theorem box17503_13_gram987_left_eq : splitChild? row17503Orientation.signs box17503_13_gram987_run48 0 0 1 10 (144535717181143) false = box17503_13_gram987_left := by decide +kernel

private def box17503_13_gram987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram987_run48 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram987_right : Option (Grid 11) := box17503_13_gram987_rightRows.map Grid.ofRows
private theorem box17503_13_gram987_right_eq : splitChild? row17503Orientation.signs box17503_13_gram987_run48 0 0 1 10 (144535717181143) true = box17503_13_gram987_right := by decide +kernel

private def box17503_13_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram987_left.bind (run row17503Orientation.signs 8 0x9062605292a16571a2512150652051a850a861946084718387a175a184a140a1a081867164806120))).map Grid.toRows)
private def box17503_13_gram988_run0 : Option (Grid 11) := box17503_13_gram988_run0Rows.map Grid.ofRows
private theorem box17503_13_gram988_run0_eq : (box17503_13_gram987_left.bind (run row17503Orientation.signs 8 0x9062605292a16571a2512150652051a850a861946084718387a175a184a140a1a081867164806120)) = box17503_13_gram988_run0 := by decide +kernel

private def box17503_13_gram988_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram988_run0.bind (run row17503Orientation.signs 8 0x9062605292a16571a2512150652051a850a8619460847183))).map Grid.toRows)
private def box17503_13_gram988_run8 : Option (Grid 11) := box17503_13_gram988_run8Rows.map Grid.ofRows
private theorem box17503_13_gram988_run8_eq : (box17503_13_gram988_run0.bind (run row17503Orientation.signs 8 0x9062605292a16571a2512150652051a850a8619460847183)) = box17503_13_gram988_run8 := by decide +kernel

private def box17503_13_gram988_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram988_run8.bind (run row17503Orientation.signs 4 0x9062605292a16571))).map Grid.toRows)
private def box17503_13_gram988_run16 : Option (Grid 11) := box17503_13_gram988_run16Rows.map Grid.ofRows
private theorem box17503_13_gram988_run16_eq : (box17503_13_gram988_run8.bind (run row17503Orientation.signs 4 0x9062605292a16571)) = box17503_13_gram988_run16 := by decide +kernel

private theorem box17503_13_gram988_run : box17503_13_gram987_left.bind (run row17503Orientation.signs 20 0x9062605292a16571a2512150652051a850a861946084718387a175a184a140a1a081867164806120) = box17503_13_gram988_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9062605292a16571a2512150652051a850a861946084718387a175a184a140a1a081867164806120 box17503_13_gram988_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9062605292a16571a2512150652051a850a8619460847183 box17503_13_gram988_run8_eq (box17503_13_gram988_run16_eq))

def box17503_13_gram988 : Tree 11 := .close 20 0x9062605292a16571a2512150652051a850a861946084718387a175a184a140a1a081867164806120
private theorem box17503_13_gram988_checked : box17503_13_gram988.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram987_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram988_run (by decide +kernel)

private def box17503_13_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram987_right.bind (run row17503Orientation.signs 8 0x7261725161802180215082406130509842966194609495439062605275a154a192a193814381a25142512150652053a891a851a850a8519891a46084954384a154a140a1a381a0818671))).map Grid.toRows)
private def box17503_13_gram989_run0 : Option (Grid 11) := box17503_13_gram989_run0Rows.map Grid.ofRows
private theorem box17503_13_gram989_run0_eq : (box17503_13_gram987_right.bind (run row17503Orientation.signs 8 0x7261725161802180215082406130509842966194609495439062605275a154a192a193814381a25142512150652053a891a851a850a8519891a46084954384a154a140a1a381a0818671)) = box17503_13_gram989_run0 := by decide +kernel

private def box17503_13_gram989_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram989_run0.bind (run row17503Orientation.signs 8 0x7261725161802180215082406130509842966194609495439062605275a154a192a193814381a25142512150652053a891a851a850a8519891a4))).map Grid.toRows)
private def box17503_13_gram989_run8 : Option (Grid 11) := box17503_13_gram989_run8Rows.map Grid.ofRows
private theorem box17503_13_gram989_run8_eq : (box17503_13_gram989_run0.bind (run row17503Orientation.signs 8 0x7261725161802180215082406130509842966194609495439062605275a154a192a193814381a25142512150652053a891a851a850a8519891a4)) = box17503_13_gram989_run8 := by decide +kernel

private def box17503_13_gram989_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram989_run8.bind (run row17503Orientation.signs 8 0x7261725161802180215082406130509842966194609495439062605275a154a192a193814381a2514251))).map Grid.toRows)
private def box17503_13_gram989_run16 : Option (Grid 11) := box17503_13_gram989_run16Rows.map Grid.ofRows
private theorem box17503_13_gram989_run16_eq : (box17503_13_gram989_run8.bind (run row17503Orientation.signs 8 0x7261725161802180215082406130509842966194609495439062605275a154a192a193814381a2514251)) = box17503_13_gram989_run16 := by decide +kernel

private def box17503_13_gram989_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram989_run16.bind (run row17503Orientation.signs 8 0x7261725161802180215082406130509842966194609495439062))).map Grid.toRows)
private def box17503_13_gram989_run24 : Option (Grid 11) := box17503_13_gram989_run24Rows.map Grid.ofRows
private theorem box17503_13_gram989_run24_eq : (box17503_13_gram989_run16.bind (run row17503Orientation.signs 8 0x7261725161802180215082406130509842966194609495439062)) = box17503_13_gram989_run24 := by decide +kernel

private def box17503_13_gram989_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram989_run24.bind (run row17503Orientation.signs 5 0x72617251618021802150))).map Grid.toRows)
private def box17503_13_gram989_run32 : Option (Grid 11) := box17503_13_gram989_run32Rows.map Grid.ofRows
private theorem box17503_13_gram989_run32_eq : (box17503_13_gram989_run24.bind (run row17503Orientation.signs 5 0x72617251618021802150)) = box17503_13_gram989_run32 := by decide +kernel

private theorem box17503_13_gram989_run : box17503_13_gram987_right.bind (run row17503Orientation.signs 37 0x7261725161802180215082406130509842966194609495439062605275a154a192a193814381a25142512150652053a891a851a850a8519891a46084954384a154a140a1a381a0818671) = box17503_13_gram989_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x7261725161802180215082406130509842966194609495439062605275a154a192a193814381a25142512150652053a891a851a850a8519891a46084954384a154a140a1a381a0818671 box17503_13_gram989_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x7261725161802180215082406130509842966194609495439062605275a154a192a193814381a25142512150652053a891a851a850a8519891a4 box17503_13_gram989_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x7261725161802180215082406130509842966194609495439062605275a154a192a193814381a2514251 box17503_13_gram989_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x7261725161802180215082406130509842966194609495439062 box17503_13_gram989_run24_eq (box17503_13_gram989_run32_eq))))

def box17503_13_gram989 : Tree 11 := .close 37 0x7261725161802180215082406130509842966194609495439062605275a154a192a193814381a25142512150652053a891a851a850a8519891a46084954384a154a140a1a381a0818671
private theorem box17503_13_gram989_checked : box17503_13_gram989.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram987_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram989_run (by decide +kernel)

def box17503_13_gram987 : Tree 11 := .split 49 0x61946084867164806120619486716480619486716480619460528671648050a8519861948671a041648064a9619495436052938143814081a941849064a975a893a853a891a851a850a8a09886a754a3718387a184a1a981a3814381a08190818031 1 10 (144535717181143) box17503_13_gram988 box17503_13_gram989
private theorem box17503_13_gram987_checked : box17503_13_gram987.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram985_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram987_run box17503_13_gram987_left_eq box17503_13_gram987_right_eq box17503_13_gram988_checked box17503_13_gram989_checked

def box17503_13_gram985 : Tree 11 := .split 0 0x0 1 8 (116080718971593) box17503_13_gram986 box17503_13_gram987
private theorem box17503_13_gram985_checked : box17503_13_gram985.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram981_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram985_run box17503_13_gram985_left_eq box17503_13_gram985_right_eq box17503_13_gram986_checked box17503_13_gram987_checked

def box17503_13_gram981 : Tree 11 := .split 14 0xa041504343814081849053a854a19081a37191a451a4718387a184a1 8 10 (-138346814106351) box17503_13_gram982 box17503_13_gram985
private theorem box17503_13_gram981_checked : box17503_13_gram981.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram973_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram981_run box17503_13_gram981_left_eq box17503_13_gram981_right_eq box17503_13_gram982_checked box17503_13_gram985_checked

def box17503_13_gram973 : Tree 11 := .split 3 0x903193818031 1 10 (138346814106349) box17503_13_gram974 box17503_13_gram981
private theorem box17503_13_gram973_checked : box17503_13_gram973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram972_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram973_run box17503_13_gram973_left_eq box17503_13_gram973_right_eq box17503_13_gram974_checked box17503_13_gram981_checked

private def box17503_13_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram972_right.bind (run row17503Orientation.signs 7 0x9081903191a8718387a193818031))).map Grid.toRows)
private def box17503_13_gram990_run0 : Option (Grid 11) := box17503_13_gram990_run0Rows.map Grid.ofRows
private theorem box17503_13_gram990_run0_eq : (box17503_13_gram972_right.bind (run row17503Orientation.signs 7 0x9081903191a8718387a193818031)) = box17503_13_gram990_run0 := by decide +kernel

private theorem box17503_13_gram990_run : box17503_13_gram972_right.bind (run row17503Orientation.signs 7 0x9081903191a8718387a193818031) = box17503_13_gram990_run0 :=
  box17503_13_gram990_run0_eq

private def box17503_13_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram990_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram990_left : Option (Grid 11) := box17503_13_gram990_leftRows.map Grid.ofRows
private theorem box17503_13_gram990_left_eq : splitChild? row17503Orientation.signs box17503_13_gram990_run0 0 0 1 10 (138346814106349) false = box17503_13_gram990_left := by decide +kernel

private def box17503_13_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram990_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram990_right : Option (Grid 11) := box17503_13_gram990_rightRows.map Grid.ofRows
private theorem box17503_13_gram990_right_eq : splitChild? row17503Orientation.signs box17503_13_gram990_run0 0 0 1 10 (138346814106349) true = box17503_13_gram990_right := by decide +kernel

private def box17503_13_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram990_left.bind (run row17503Orientation.signs 4 0x4031438184a1a371))).map Grid.toRows)
private def box17503_13_gram991_run0 : Option (Grid 11) := box17503_13_gram991_run0Rows.map Grid.ofRows
private theorem box17503_13_gram991_run0_eq : (box17503_13_gram990_left.bind (run row17503Orientation.signs 4 0x4031438184a1a371)) = box17503_13_gram991_run0 := by decide +kernel

private theorem box17503_13_gram991_run : box17503_13_gram990_left.bind (run row17503Orientation.signs 4 0x4031438184a1a371) = box17503_13_gram991_run0 :=
  box17503_13_gram991_run0_eq

private def box17503_13_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram991_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram991_left : Option (Grid 11) := box17503_13_gram991_leftRows.map Grid.ofRows
private theorem box17503_13_gram991_left_eq : splitChild? row17503Orientation.signs box17503_13_gram991_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram991_left := by decide +kernel

private def box17503_13_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram991_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram991_right : Option (Grid 11) := box17503_13_gram991_rightRows.map Grid.ofRows
private theorem box17503_13_gram991_right_eq : splitChild? row17503Orientation.signs box17503_13_gram991_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram991_right := by decide +kernel

private def box17503_13_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram991_left.bind (run row17503Orientation.signs 8 0xa098a096907680a5a08590855062605260a1a6716571613050986194608490626052657163716480638061206084605275a1867165715198619475a1403164a961a995a850a85198a69795a3504397a154a192a193814381a371a94195a853a891a851a8a098a285718387a184a1a081))).map Grid.toRows)
private def box17503_13_gram992_run0 : Option (Grid 11) := box17503_13_gram992_run0Rows.map Grid.ofRows
private theorem box17503_13_gram992_run0_eq : (box17503_13_gram991_left.bind (run row17503Orientation.signs 8 0xa098a096907680a5a08590855062605260a1a6716571613050986194608490626052657163716480638061206084605275a1867165715198619475a1403164a961a995a850a85198a69795a3504397a154a192a193814381a371a94195a853a891a851a8a098a285718387a184a1a081)) = box17503_13_gram992_run0 := by decide +kernel

private def box17503_13_gram992_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram992_run0.bind (run row17503Orientation.signs 8 0xa098a096907680a5a08590855062605260a1a6716571613050986194608490626052657163716480638061206084605275a1867165715198619475a1403164a961a995a850a85198a69795a3504397a154a192a193814381a371a94195a853a8))).map Grid.toRows)
private def box17503_13_gram992_run8 : Option (Grid 11) := box17503_13_gram992_run8Rows.map Grid.ofRows
private theorem box17503_13_gram992_run8_eq : (box17503_13_gram992_run0.bind (run row17503Orientation.signs 8 0xa098a096907680a5a08590855062605260a1a6716571613050986194608490626052657163716480638061206084605275a1867165715198619475a1403164a961a995a850a85198a69795a3504397a154a192a193814381a371a94195a853a8)) = box17503_13_gram992_run8 := by decide +kernel

private def box17503_13_gram992_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram992_run8.bind (run row17503Orientation.signs 8 0xa098a096907680a5a08590855062605260a1a6716571613050986194608490626052657163716480638061206084605275a1867165715198619475a1403164a961a995a850a85198a69795a3504397a1))).map Grid.toRows)
private def box17503_13_gram992_run16 : Option (Grid 11) := box17503_13_gram992_run16Rows.map Grid.ofRows
private theorem box17503_13_gram992_run16_eq : (box17503_13_gram992_run8.bind (run row17503Orientation.signs 8 0xa098a096907680a5a08590855062605260a1a6716571613050986194608490626052657163716480638061206084605275a1867165715198619475a1403164a961a995a850a85198a69795a3504397a1)) = box17503_13_gram992_run16 := by decide +kernel

private def box17503_13_gram992_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram992_run16.bind (run row17503Orientation.signs 8 0xa098a096907680a5a08590855062605260a1a6716571613050986194608490626052657163716480638061206084605275a1867165715198619475a1403164a9))).map Grid.toRows)
private def box17503_13_gram992_run24 : Option (Grid 11) := box17503_13_gram992_run24Rows.map Grid.ofRows
private theorem box17503_13_gram992_run24_eq : (box17503_13_gram992_run16.bind (run row17503Orientation.signs 8 0xa098a096907680a5a08590855062605260a1a6716571613050986194608490626052657163716480638061206084605275a1867165715198619475a1403164a9)) = box17503_13_gram992_run24 := by decide +kernel

private def box17503_13_gram992_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram992_run24.bind (run row17503Orientation.signs 8 0xa098a096907680a5a08590855062605260a1a67165716130509861946084906260526571637164806380612060846052))).map Grid.toRows)
private def box17503_13_gram992_run32 : Option (Grid 11) := box17503_13_gram992_run32Rows.map Grid.ofRows
private theorem box17503_13_gram992_run32_eq : (box17503_13_gram992_run24.bind (run row17503Orientation.signs 8 0xa098a096907680a5a08590855062605260a1a67165716130509861946084906260526571637164806380612060846052)) = box17503_13_gram992_run32 := by decide +kernel

private def box17503_13_gram992_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram992_run32.bind (run row17503Orientation.signs 8 0xa098a096907680a5a08590855062605260a1a671657161305098619460849062))).map Grid.toRows)
private def box17503_13_gram992_run40 : Option (Grid 11) := box17503_13_gram992_run40Rows.map Grid.ofRows
private theorem box17503_13_gram992_run40_eq : (box17503_13_gram992_run32.bind (run row17503Orientation.signs 8 0xa098a096907680a5a08590855062605260a1a671657161305098619460849062)) = box17503_13_gram992_run40 := by decide +kernel

private def box17503_13_gram992_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram992_run40.bind (run row17503Orientation.signs 8 0xa098a096907680a5a085908550626052))).map Grid.toRows)
private def box17503_13_gram992_run48 : Option (Grid 11) := box17503_13_gram992_run48Rows.map Grid.ofRows
private theorem box17503_13_gram992_run48_eq : (box17503_13_gram992_run40.bind (run row17503Orientation.signs 8 0xa098a096907680a5a085908550626052)) = box17503_13_gram992_run48 := by decide +kernel

private theorem box17503_13_gram992_run : box17503_13_gram991_left.bind (run row17503Orientation.signs 56 0xa098a096907680a5a08590855062605260a1a6716571613050986194608490626052657163716480638061206084605275a1867165715198619475a1403164a961a995a850a85198a69795a3504397a154a192a193814381a371a94195a853a891a851a8a098a285718387a184a1a081) = box17503_13_gram992_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0xa098a096907680a5a08590855062605260a1a6716571613050986194608490626052657163716480638061206084605275a1867165715198619475a1403164a961a995a850a85198a69795a3504397a154a192a193814381a371a94195a853a891a851a8a098a285718387a184a1a081 box17503_13_gram992_run0_eq (run_from_eq row17503Orientation.signs 8 40 0xa098a096907680a5a08590855062605260a1a6716571613050986194608490626052657163716480638061206084605275a1867165715198619475a1403164a961a995a850a85198a69795a3504397a154a192a193814381a371a94195a853a8 box17503_13_gram992_run8_eq (run_from_eq row17503Orientation.signs 8 32 0xa098a096907680a5a08590855062605260a1a6716571613050986194608490626052657163716480638061206084605275a1867165715198619475a1403164a961a995a850a85198a69795a3504397a1 box17503_13_gram992_run16_eq (run_from_eq row17503Orientation.signs 8 24 0xa098a096907680a5a08590855062605260a1a6716571613050986194608490626052657163716480638061206084605275a1867165715198619475a1403164a9 box17503_13_gram992_run24_eq (run_from_eq row17503Orientation.signs 8 16 0xa098a096907680a5a08590855062605260a1a67165716130509861946084906260526571637164806380612060846052 box17503_13_gram992_run32_eq (run_from_eq row17503Orientation.signs 8 8 0xa098a096907680a5a08590855062605260a1a671657161305098619460849062 box17503_13_gram992_run40_eq (box17503_13_gram992_run48_eq))))))

def box17503_13_gram992 : Tree 11 := .close 56 0xa098a096907680a5a08590855062605260a1a6716571613050986194608490626052657163716480638061206084605275a1867165715198619475a1403164a961a995a850a85198a69795a3504397a154a192a193814381a371a94195a853a891a851a8a098a285718387a184a1a081
private theorem box17503_13_gram992_checked : box17503_13_gram992.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram991_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram992_run (by decide +kernel)

private def box17503_13_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram991_right.bind (run row17503Orientation.signs 8 0x619464a9504354a1a94153a891a851a8))).map Grid.toRows)
private def box17503_13_gram993_run0 : Option (Grid 11) := box17503_13_gram993_run0Rows.map Grid.ofRows
private theorem box17503_13_gram993_run0_eq : (box17503_13_gram991_right.bind (run row17503Orientation.signs 8 0x619464a9504354a1a94153a891a851a8)) = box17503_13_gram993_run0 := by decide +kernel

private theorem box17503_13_gram993_run : box17503_13_gram991_right.bind (run row17503Orientation.signs 8 0x619464a9504354a1a94153a891a851a8) = box17503_13_gram993_run0 :=
  box17503_13_gram993_run0_eq

private def box17503_13_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram993_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram993_left : Option (Grid 11) := box17503_13_gram993_leftRows.map Grid.ofRows
private theorem box17503_13_gram993_left_eq : splitChild? row17503Orientation.signs box17503_13_gram993_run0 0 0 1 8 (140125040652363) false = box17503_13_gram993_left := by decide +kernel

private def box17503_13_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram993_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram993_right : Option (Grid 11) := box17503_13_gram993_rightRows.map Grid.ofRows
private theorem box17503_13_gram993_right_eq : splitChild? row17503Orientation.signs box17503_13_gram993_run0 0 0 1 8 (140125040652363) true = box17503_13_gram993_right := by decide +kernel

private def box17503_13_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram993_left.bind (run row17503Orientation.signs 8 0x4381408153a851a8519895a384a1a38193818031))).map Grid.toRows)
private def box17503_13_gram994_run0 : Option (Grid 11) := box17503_13_gram994_run0Rows.map Grid.ofRows
private theorem box17503_13_gram994_run0_eq : (box17503_13_gram993_left.bind (run row17503Orientation.signs 8 0x4381408153a851a8519895a384a1a38193818031)) = box17503_13_gram994_run0 := by decide +kernel

private def box17503_13_gram994_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram994_run0.bind (run row17503Orientation.signs 2 0x43814081))).map Grid.toRows)
private def box17503_13_gram994_run8 : Option (Grid 11) := box17503_13_gram994_run8Rows.map Grid.ofRows
private theorem box17503_13_gram994_run8_eq : (box17503_13_gram994_run0.bind (run row17503Orientation.signs 2 0x43814081)) = box17503_13_gram994_run8 := by decide +kernel

private theorem box17503_13_gram994_run : box17503_13_gram993_left.bind (run row17503Orientation.signs 10 0x4381408153a851a8519895a384a1a38193818031) = box17503_13_gram994_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x4381408153a851a8519895a384a1a38193818031 box17503_13_gram994_run0_eq (box17503_13_gram994_run8_eq)

private def box17503_13_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram994_run8 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram994_left : Option (Grid 11) := box17503_13_gram994_leftRows.map Grid.ofRows
private theorem box17503_13_gram994_left_eq : splitChild? row17503Orientation.signs box17503_13_gram994_run8 0 0 1 10 (132157911031555) false = box17503_13_gram994_left := by decide +kernel

private def box17503_13_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram994_run8 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram994_right : Option (Grid 11) := box17503_13_gram994_rightRows.map Grid.ofRows
private theorem box17503_13_gram994_right_eq : splitChild? row17503Orientation.signs box17503_13_gram994_run8 0 0 1 10 (132157911031555) true = box17503_13_gram994_right := by decide +kernel

private def box17503_13_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram994_left.bind (run row17503Orientation.signs 8 0x429342534392935254a192a1a25121a0428042505120a210321021a942969276a285954354a192a142a1a2517251425182a021a053a851a850a897a175a140a1a381a081a941a041))).map Grid.toRows)
private def box17503_13_gram995_run0 : Option (Grid 11) := box17503_13_gram995_run0Rows.map Grid.ofRows
private theorem box17503_13_gram995_run0_eq : (box17503_13_gram994_left.bind (run row17503Orientation.signs 8 0x429342534392935254a192a1a25121a0428042505120a210321021a942969276a285954354a192a142a1a2517251425182a021a053a851a850a897a175a140a1a381a081a941a041)) = box17503_13_gram995_run0 := by decide +kernel

private def box17503_13_gram995_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram995_run0.bind (run row17503Orientation.signs 8 0x429342534392935254a192a1a25121a0428042505120a210321021a942969276a285954354a192a142a1a2517251425182a021a053a851a8))).map Grid.toRows)
private def box17503_13_gram995_run8 : Option (Grid 11) := box17503_13_gram995_run8Rows.map Grid.ofRows
private theorem box17503_13_gram995_run8_eq : (box17503_13_gram995_run0.bind (run row17503Orientation.signs 8 0x429342534392935254a192a1a25121a0428042505120a210321021a942969276a285954354a192a142a1a2517251425182a021a053a851a8)) = box17503_13_gram995_run8 := by decide +kernel

private def box17503_13_gram995_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram995_run8.bind (run row17503Orientation.signs 8 0x429342534392935254a192a1a25121a0428042505120a210321021a942969276a285954354a192a1))).map Grid.toRows)
private def box17503_13_gram995_run16 : Option (Grid 11) := box17503_13_gram995_run16Rows.map Grid.ofRows
private theorem box17503_13_gram995_run16_eq : (box17503_13_gram995_run8.bind (run row17503Orientation.signs 8 0x429342534392935254a192a1a25121a0428042505120a210321021a942969276a285954354a192a1)) = box17503_13_gram995_run16 := by decide +kernel

private def box17503_13_gram995_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram995_run16.bind (run row17503Orientation.signs 8 0x429342534392935254a192a1a25121a0428042505120a210))).map Grid.toRows)
private def box17503_13_gram995_run24 : Option (Grid 11) := box17503_13_gram995_run24Rows.map Grid.ofRows
private theorem box17503_13_gram995_run24_eq : (box17503_13_gram995_run16.bind (run row17503Orientation.signs 8 0x429342534392935254a192a1a25121a0428042505120a210)) = box17503_13_gram995_run24 := by decide +kernel

private def box17503_13_gram995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram995_run24.bind (run row17503Orientation.signs 4 0x4293425343929352))).map Grid.toRows)
private def box17503_13_gram995_run32 : Option (Grid 11) := box17503_13_gram995_run32Rows.map Grid.ofRows
private theorem box17503_13_gram995_run32_eq : (box17503_13_gram995_run24.bind (run row17503Orientation.signs 4 0x4293425343929352)) = box17503_13_gram995_run32 := by decide +kernel

private theorem box17503_13_gram995_run : box17503_13_gram994_left.bind (run row17503Orientation.signs 36 0x429342534392935254a192a1a25121a0428042505120a210321021a942969276a285954354a192a142a1a2517251425182a021a053a851a850a897a175a140a1a381a081a941a041) = box17503_13_gram995_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x429342534392935254a192a1a25121a0428042505120a210321021a942969276a285954354a192a142a1a2517251425182a021a053a851a850a897a175a140a1a381a081a941a041 box17503_13_gram995_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x429342534392935254a192a1a25121a0428042505120a210321021a942969276a285954354a192a142a1a2517251425182a021a053a851a8 box17503_13_gram995_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x429342534392935254a192a1a25121a0428042505120a210321021a942969276a285954354a192a1 box17503_13_gram995_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x429342534392935254a192a1a25121a0428042505120a210 box17503_13_gram995_run24_eq (box17503_13_gram995_run32_eq))))

def box17503_13_gram995 : Tree 11 := .close 36 0x429342534392935254a192a1a25121a0428042505120a210321021a942969276a285954354a192a142a1a2517251425182a021a053a851a850a897a175a140a1a381a081a941a041
private theorem box17503_13_gram995_checked : box17503_13_gram995.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram994_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram995_run (by decide +kernel)

private def box17503_13_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram994_right.bind (run row17503Orientation.signs 8 0x321032a9927621766194a25361526571a251725121a06480612032106194605297a175a193818671a251a94121a064a953a891a851a850a8519891a47183954387a154a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_13_gram996_run0 : Option (Grid 11) := box17503_13_gram996_run0Rows.map Grid.ofRows
private theorem box17503_13_gram996_run0_eq : (box17503_13_gram994_right.bind (run row17503Orientation.signs 8 0x321032a9927621766194a25361526571a251725121a06480612032106194605297a175a193818671a251a94121a064a953a891a851a850a8519891a47183954387a154a140a1a381a081a941a031)) = box17503_13_gram996_run0 := by decide +kernel

private def box17503_13_gram996_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram996_run0.bind (run row17503Orientation.signs 8 0x321032a9927621766194a25361526571a251725121a06480612032106194605297a175a193818671a251a94121a064a953a891a851a850a8519891a47183))).map Grid.toRows)
private def box17503_13_gram996_run8 : Option (Grid 11) := box17503_13_gram996_run8Rows.map Grid.ofRows
private theorem box17503_13_gram996_run8_eq : (box17503_13_gram996_run0.bind (run row17503Orientation.signs 8 0x321032a9927621766194a25361526571a251725121a06480612032106194605297a175a193818671a251a94121a064a953a891a851a850a8519891a47183)) = box17503_13_gram996_run8 := by decide +kernel

private def box17503_13_gram996_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram996_run8.bind (run row17503Orientation.signs 8 0x321032a9927621766194a25361526571a251725121a06480612032106194605297a175a193818671a251a94121a0))).map Grid.toRows)
private def box17503_13_gram996_run16 : Option (Grid 11) := box17503_13_gram996_run16Rows.map Grid.ofRows
private theorem box17503_13_gram996_run16_eq : (box17503_13_gram996_run8.bind (run row17503Orientation.signs 8 0x321032a9927621766194a25361526571a251725121a06480612032106194605297a175a193818671a251a94121a0)) = box17503_13_gram996_run16 := by decide +kernel

private def box17503_13_gram996_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram996_run16.bind (run row17503Orientation.signs 8 0x321032a9927621766194a25361526571a251725121a06480612032106194))).map Grid.toRows)
private def box17503_13_gram996_run24 : Option (Grid 11) := box17503_13_gram996_run24Rows.map Grid.ofRows
private theorem box17503_13_gram996_run24_eq : (box17503_13_gram996_run16.bind (run row17503Orientation.signs 8 0x321032a9927621766194a25361526571a251725121a06480612032106194)) = box17503_13_gram996_run24 := by decide +kernel

private def box17503_13_gram996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram996_run24.bind (run row17503Orientation.signs 7 0x321032a9927621766194a2536152))).map Grid.toRows)
private def box17503_13_gram996_run32 : Option (Grid 11) := box17503_13_gram996_run32Rows.map Grid.ofRows
private theorem box17503_13_gram996_run32_eq : (box17503_13_gram996_run24.bind (run row17503Orientation.signs 7 0x321032a9927621766194a2536152)) = box17503_13_gram996_run32 := by decide +kernel

private theorem box17503_13_gram996_run : box17503_13_gram994_right.bind (run row17503Orientation.signs 39 0x321032a9927621766194a25361526571a251725121a06480612032106194605297a175a193818671a251a94121a064a953a891a851a850a8519891a47183954387a154a140a1a381a081a941a031) = box17503_13_gram996_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x321032a9927621766194a25361526571a251725121a06480612032106194605297a175a193818671a251a94121a064a953a891a851a850a8519891a47183954387a154a140a1a381a081a941a031 box17503_13_gram996_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a9927621766194a25361526571a251725121a06480612032106194605297a175a193818671a251a94121a064a953a891a851a850a8519891a47183 box17503_13_gram996_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a9927621766194a25361526571a251725121a06480612032106194605297a175a193818671a251a94121a0 box17503_13_gram996_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a9927621766194a25361526571a251725121a06480612032106194 box17503_13_gram996_run24_eq (box17503_13_gram996_run32_eq))))

def box17503_13_gram996 : Tree 11 := .close 39 0x321032a9927621766194a25361526571a251725121a06480612032106194605297a175a193818671a251a94121a064a953a891a851a850a8519891a47183954387a154a140a1a381a081a941a031
private theorem box17503_13_gram996_checked : box17503_13_gram996.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram994_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram996_run (by decide +kernel)

def box17503_13_gram994 : Tree 11 := .split 10 0x4381408153a851a8519895a384a1a38193818031 1 10 (132157911031555) box17503_13_gram995 box17503_13_gram996
private theorem box17503_13_gram994_checked : box17503_13_gram994.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram993_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram994_run box17503_13_gram994_left_eq box17503_13_gram994_right_eq box17503_13_gram995_checked box17503_13_gram996_checked

private def box17503_13_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram993_right.bind (run row17503Orientation.signs 8 0x605260816571869065206120509890766084605275a18671657121505198619475a14081849064a961a995a85198954397a154a19381438170814081a941703191a851a850a85198a09895a3718387a184a1a9819381a08190818031))).map Grid.toRows)
private def box17503_13_gram997_run0 : Option (Grid 11) := box17503_13_gram997_run0Rows.map Grid.ofRows
private theorem box17503_13_gram997_run0_eq : (box17503_13_gram993_right.bind (run row17503Orientation.signs 8 0x605260816571869065206120509890766084605275a18671657121505198619475a14081849064a961a995a85198954397a154a19381438170814081a941703191a851a850a85198a09895a3718387a184a1a9819381a08190818031)) = box17503_13_gram997_run0 := by decide +kernel

private def box17503_13_gram997_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram997_run0.bind (run row17503Orientation.signs 8 0x605260816571869065206120509890766084605275a18671657121505198619475a14081849064a961a995a85198954397a154a19381438170814081a941703191a851a850a85198a09895a3))).map Grid.toRows)
private def box17503_13_gram997_run8 : Option (Grid 11) := box17503_13_gram997_run8Rows.map Grid.ofRows
private theorem box17503_13_gram997_run8_eq : (box17503_13_gram997_run0.bind (run row17503Orientation.signs 8 0x605260816571869065206120509890766084605275a18671657121505198619475a14081849064a961a995a85198954397a154a19381438170814081a941703191a851a850a85198a09895a3)) = box17503_13_gram997_run8 := by decide +kernel

private def box17503_13_gram997_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram997_run8.bind (run row17503Orientation.signs 8 0x605260816571869065206120509890766084605275a18671657121505198619475a14081849064a961a995a85198954397a154a19381438170814081))).map Grid.toRows)
private def box17503_13_gram997_run16 : Option (Grid 11) := box17503_13_gram997_run16Rows.map Grid.ofRows
private theorem box17503_13_gram997_run16_eq : (box17503_13_gram997_run8.bind (run row17503Orientation.signs 8 0x605260816571869065206120509890766084605275a18671657121505198619475a14081849064a961a995a85198954397a154a19381438170814081)) = box17503_13_gram997_run16 := by decide +kernel

private def box17503_13_gram997_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram997_run16.bind (run row17503Orientation.signs 8 0x605260816571869065206120509890766084605275a18671657121505198619475a14081849064a961a995a8))).map Grid.toRows)
private def box17503_13_gram997_run24 : Option (Grid 11) := box17503_13_gram997_run24Rows.map Grid.ofRows
private theorem box17503_13_gram997_run24_eq : (box17503_13_gram997_run16.bind (run row17503Orientation.signs 8 0x605260816571869065206120509890766084605275a18671657121505198619475a14081849064a961a995a8)) = box17503_13_gram997_run24 := by decide +kernel

private def box17503_13_gram997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram997_run24.bind (run row17503Orientation.signs 8 0x605260816571869065206120509890766084605275a1867165712150))).map Grid.toRows)
private def box17503_13_gram997_run32 : Option (Grid 11) := box17503_13_gram997_run32Rows.map Grid.ofRows
private theorem box17503_13_gram997_run32_eq : (box17503_13_gram997_run24.bind (run row17503Orientation.signs 8 0x605260816571869065206120509890766084605275a1867165712150)) = box17503_13_gram997_run32 := by decide +kernel

private def box17503_13_gram997_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram997_run32.bind (run row17503Orientation.signs 6 0x605260816571869065206120))).map Grid.toRows)
private def box17503_13_gram997_run40 : Option (Grid 11) := box17503_13_gram997_run40Rows.map Grid.ofRows
private theorem box17503_13_gram997_run40_eq : (box17503_13_gram997_run32.bind (run row17503Orientation.signs 6 0x605260816571869065206120)) = box17503_13_gram997_run40 := by decide +kernel

private theorem box17503_13_gram997_run : box17503_13_gram993_right.bind (run row17503Orientation.signs 46 0x605260816571869065206120509890766084605275a18671657121505198619475a14081849064a961a995a85198954397a154a19381438170814081a941703191a851a850a85198a09895a3718387a184a1a9819381a08190818031) = box17503_13_gram997_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x605260816571869065206120509890766084605275a18671657121505198619475a14081849064a961a995a85198954397a154a19381438170814081a941703191a851a850a85198a09895a3718387a184a1a9819381a08190818031 box17503_13_gram997_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x605260816571869065206120509890766084605275a18671657121505198619475a14081849064a961a995a85198954397a154a19381438170814081a941703191a851a850a85198a09895a3 box17503_13_gram997_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x605260816571869065206120509890766084605275a18671657121505198619475a14081849064a961a995a85198954397a154a19381438170814081 box17503_13_gram997_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x605260816571869065206120509890766084605275a18671657121505198619475a14081849064a961a995a8 box17503_13_gram997_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x605260816571869065206120509890766084605275a1867165712150 box17503_13_gram997_run32_eq (box17503_13_gram997_run40_eq)))))

def box17503_13_gram997 : Tree 11 := .close 46 0x605260816571869065206120509890766084605275a18671657121505198619475a14081849064a961a995a85198954397a154a19381438170814081a941703191a851a850a85198a09895a3718387a184a1a9819381a08190818031
private theorem box17503_13_gram997_checked : box17503_13_gram997.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram993_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram997_run (by decide +kernel)

def box17503_13_gram993 : Tree 11 := .split 8 0x619464a9504354a1a94153a891a851a8 1 8 (140125040652363) box17503_13_gram994 box17503_13_gram997
private theorem box17503_13_gram993_checked : box17503_13_gram993.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram991_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram993_run box17503_13_gram993_left_eq box17503_13_gram993_right_eq box17503_13_gram994_checked box17503_13_gram997_checked

def box17503_13_gram991 : Tree 11 := .split 4 0x4031438184a1a371 8 10 (-138346814106351) box17503_13_gram992 box17503_13_gram993
private theorem box17503_13_gram991_checked : box17503_13_gram991.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram990_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram991_run box17503_13_gram991_left_eq box17503_13_gram991_right_eq box17503_13_gram992_checked box17503_13_gram993_checked

private def box17503_13_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram990_right.bind (run row17503Orientation.signs 8 0x86715198619450434381849064a961a995a895a354a354a192a143819081a371a94175a853a891a891a4718387a184a140a1a081a371a031))).map Grid.toRows)
private def box17503_13_gram998_run0 : Option (Grid 11) := box17503_13_gram998_run0Rows.map Grid.ofRows
private theorem box17503_13_gram998_run0_eq : (box17503_13_gram990_right.bind (run row17503Orientation.signs 8 0x86715198619450434381849064a961a995a895a354a354a192a143819081a371a94175a853a891a891a4718387a184a140a1a081a371a031)) = box17503_13_gram998_run0 := by decide +kernel

private def box17503_13_gram998_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram998_run0.bind (run row17503Orientation.signs 8 0x86715198619450434381849064a961a995a895a354a354a192a143819081a371a94175a853a891a8))).map Grid.toRows)
private def box17503_13_gram998_run8 : Option (Grid 11) := box17503_13_gram998_run8Rows.map Grid.ofRows
private theorem box17503_13_gram998_run8_eq : (box17503_13_gram998_run0.bind (run row17503Orientation.signs 8 0x86715198619450434381849064a961a995a895a354a354a192a143819081a371a94175a853a891a8)) = box17503_13_gram998_run8 := by decide +kernel

private def box17503_13_gram998_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram998_run8.bind (run row17503Orientation.signs 8 0x86715198619450434381849064a961a995a895a354a354a1))).map Grid.toRows)
private def box17503_13_gram998_run16 : Option (Grid 11) := box17503_13_gram998_run16Rows.map Grid.ofRows
private theorem box17503_13_gram998_run16_eq : (box17503_13_gram998_run8.bind (run row17503Orientation.signs 8 0x86715198619450434381849064a961a995a895a354a354a1)) = box17503_13_gram998_run16 := by decide +kernel

private def box17503_13_gram998_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram998_run16.bind (run row17503Orientation.signs 4 0x8671519861945043))).map Grid.toRows)
private def box17503_13_gram998_run24 : Option (Grid 11) := box17503_13_gram998_run24Rows.map Grid.ofRows
private theorem box17503_13_gram998_run24_eq : (box17503_13_gram998_run16.bind (run row17503Orientation.signs 4 0x8671519861945043)) = box17503_13_gram998_run24 := by decide +kernel

private theorem box17503_13_gram998_run : box17503_13_gram990_right.bind (run row17503Orientation.signs 28 0x86715198619450434381849064a961a995a895a354a354a192a143819081a371a94175a853a891a891a4718387a184a140a1a081a371a031) = box17503_13_gram998_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x86715198619450434381849064a961a995a895a354a354a192a143819081a371a94175a853a891a891a4718387a184a140a1a081a371a031 box17503_13_gram998_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x86715198619450434381849064a961a995a895a354a354a192a143819081a371a94175a853a891a8 box17503_13_gram998_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x86715198619450434381849064a961a995a895a354a354a1 box17503_13_gram998_run16_eq (box17503_13_gram998_run24_eq)))

private def box17503_13_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram998_run24 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram998_left : Option (Grid 11) := box17503_13_gram998_leftRows.map Grid.ofRows
private theorem box17503_13_gram998_left_eq : splitChild? row17503Orientation.signs box17503_13_gram998_run24 0 0 8 10 (-138346814106351) false = box17503_13_gram998_left := by decide +kernel

private def box17503_13_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram998_run24 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram998_right : Option (Grid 11) := box17503_13_gram998_rightRows.map Grid.ofRows
private theorem box17503_13_gram998_right_eq : splitChild? row17503Orientation.signs box17503_13_gram998_run24 0 0 8 10 (-138346814106351) true = box17503_13_gram998_right := by decide +kernel

private def box17503_13_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram998_left.bind (run row17503Orientation.signs 8 0x9085508495a354a3409390625062605292a140a18491a39143919381608186716571a94121a061a995a875a853a891a851a850a8a098a285608487a1a981a081))).map Grid.toRows)
private def box17503_13_gram999_run0 : Option (Grid 11) := box17503_13_gram999_run0Rows.map Grid.ofRows
private theorem box17503_13_gram999_run0_eq : (box17503_13_gram998_left.bind (run row17503Orientation.signs 8 0x9085508495a354a3409390625062605292a140a18491a39143919381608186716571a94121a061a995a875a853a891a851a850a8a098a285608487a1a981a081)) = box17503_13_gram999_run0 := by decide +kernel

private def box17503_13_gram999_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram999_run0.bind (run row17503Orientation.signs 8 0x9085508495a354a3409390625062605292a140a18491a39143919381608186716571a94121a061a995a875a853a891a8))).map Grid.toRows)
private def box17503_13_gram999_run8 : Option (Grid 11) := box17503_13_gram999_run8Rows.map Grid.ofRows
private theorem box17503_13_gram999_run8_eq : (box17503_13_gram999_run0.bind (run row17503Orientation.signs 8 0x9085508495a354a3409390625062605292a140a18491a39143919381608186716571a94121a061a995a875a853a891a8)) = box17503_13_gram999_run8 := by decide +kernel

private def box17503_13_gram999_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram999_run8.bind (run row17503Orientation.signs 8 0x9085508495a354a3409390625062605292a140a18491a3914391938160818671))).map Grid.toRows)
private def box17503_13_gram999_run16 : Option (Grid 11) := box17503_13_gram999_run16Rows.map Grid.ofRows
private theorem box17503_13_gram999_run16_eq : (box17503_13_gram999_run8.bind (run row17503Orientation.signs 8 0x9085508495a354a3409390625062605292a140a18491a3914391938160818671)) = box17503_13_gram999_run16 := by decide +kernel

private def box17503_13_gram999_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram999_run16.bind (run row17503Orientation.signs 8 0x9085508495a354a34093906250626052))).map Grid.toRows)
private def box17503_13_gram999_run24 : Option (Grid 11) := box17503_13_gram999_run24Rows.map Grid.ofRows
private theorem box17503_13_gram999_run24_eq : (box17503_13_gram999_run16.bind (run row17503Orientation.signs 8 0x9085508495a354a34093906250626052)) = box17503_13_gram999_run24 := by decide +kernel

private theorem box17503_13_gram999_run : box17503_13_gram998_left.bind (run row17503Orientation.signs 32 0x9085508495a354a3409390625062605292a140a18491a39143919381608186716571a94121a061a995a875a853a891a851a850a8a098a285608487a1a981a081) = box17503_13_gram999_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9085508495a354a3409390625062605292a140a18491a39143919381608186716571a94121a061a995a875a853a891a851a850a8a098a285608487a1a981a081 box17503_13_gram999_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9085508495a354a3409390625062605292a140a18491a39143919381608186716571a94121a061a995a875a853a891a8 box17503_13_gram999_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9085508495a354a3409390625062605292a140a18491a3914391938160818671 box17503_13_gram999_run16_eq (box17503_13_gram999_run24_eq)))

def box17503_13_gram999 : Tree 11 := .close 32 0x9085508495a354a3409390625062605292a140a18491a39143919381608186716571a94121a061a995a875a853a891a851a850a8a098a285608487a1a981a081
private theorem box17503_13_gram999_checked : box17503_13_gram999.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram998_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram999_run (by decide +kernel)

private def box17503_13_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram998_right.bind (run row17503Orientation.signs 8 0xa08550626081657186906130631050986084906260528671657163716194608464805043605254a16571519875a195a853a850a8))).map Grid.toRows)
private def box17503_13_gram1000_run0 : Option (Grid 11) := box17503_13_gram1000_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1000_run0_eq : (box17503_13_gram998_right.bind (run row17503Orientation.signs 8 0xa08550626081657186906130631050986084906260528671657163716194608464805043605254a16571519875a195a853a850a8)) = box17503_13_gram1000_run0 := by decide +kernel

private def box17503_13_gram1000_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1000_run0.bind (run row17503Orientation.signs 8 0xa08550626081657186906130631050986084906260528671657163716194608464805043))).map Grid.toRows)
private def box17503_13_gram1000_run8 : Option (Grid 11) := box17503_13_gram1000_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1000_run8_eq : (box17503_13_gram1000_run0.bind (run row17503Orientation.signs 8 0xa08550626081657186906130631050986084906260528671657163716194608464805043)) = box17503_13_gram1000_run8 := by decide +kernel

private def box17503_13_gram1000_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1000_run8.bind (run row17503Orientation.signs 8 0xa085506260816571869061306310509860849062))).map Grid.toRows)
private def box17503_13_gram1000_run16 : Option (Grid 11) := box17503_13_gram1000_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1000_run16_eq : (box17503_13_gram1000_run8.bind (run row17503Orientation.signs 8 0xa085506260816571869061306310509860849062)) = box17503_13_gram1000_run16 := by decide +kernel

private def box17503_13_gram1000_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1000_run16.bind (run row17503Orientation.signs 2 0xa0855062))).map Grid.toRows)
private def box17503_13_gram1000_run24 : Option (Grid 11) := box17503_13_gram1000_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1000_run24_eq : (box17503_13_gram1000_run16.bind (run row17503Orientation.signs 2 0xa0855062)) = box17503_13_gram1000_run24 := by decide +kernel

private theorem box17503_13_gram1000_run : box17503_13_gram998_right.bind (run row17503Orientation.signs 26 0xa08550626081657186906130631050986084906260528671657163716194608464805043605254a16571519875a195a853a850a8) = box17503_13_gram1000_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa08550626081657186906130631050986084906260528671657163716194608464805043605254a16571519875a195a853a850a8 box17503_13_gram1000_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa08550626081657186906130631050986084906260528671657163716194608464805043 box17503_13_gram1000_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa085506260816571869061306310509860849062 box17503_13_gram1000_run16_eq (box17503_13_gram1000_run24_eq)))

def box17503_13_gram1000 : Tree 11 := .close 26 0xa08550626081657186906130631050986084906260528671657163716194608464805043605254a16571519875a195a853a850a8
private theorem box17503_13_gram1000_checked : box17503_13_gram1000.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram998_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1000_run (by decide +kernel)

def box17503_13_gram998 : Tree 11 := .split 28 0x86715198619450434381849064a961a995a895a354a354a192a143819081a371a94175a853a891a891a4718387a184a140a1a081a371a031 8 10 (-138346814106351) box17503_13_gram999 box17503_13_gram1000
private theorem box17503_13_gram998_checked : box17503_13_gram998.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram990_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram998_run box17503_13_gram998_left_eq box17503_13_gram998_right_eq box17503_13_gram999_checked box17503_13_gram1000_checked

def box17503_13_gram990 : Tree 11 := .split 7 0x9081903191a8718387a193818031 1 10 (138346814106349) box17503_13_gram991 box17503_13_gram998
private theorem box17503_13_gram990_checked : box17503_13_gram990.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram972_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram990_run box17503_13_gram990_left_eq box17503_13_gram990_right_eq box17503_13_gram991_checked box17503_13_gram998_checked

def box17503_13_gram972 : Tree 11 := .split 3 0x91a882a5a285 1 8 (128102879811978) box17503_13_gram973 box17503_13_gram990
theorem box17503_13_gram972_checked : box17503_13_gram972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram971_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram972_run box17503_13_gram972_left_eq box17503_13_gram972_right_eq box17503_13_gram973_checked box17503_13_gram990_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
