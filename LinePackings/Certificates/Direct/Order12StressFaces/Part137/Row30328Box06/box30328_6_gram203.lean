module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

/-! # Gram checks for row 30328 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_6_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram79_right.bind (run row30328Orientation.signs 6 0x605265b7a3b765a771b5ba75))).map Grid.toRows)
private def box30328_6_gram203_run0 : Option (Grid 12) := box30328_6_gram203_run0Rows.map Grid.ofRows
private theorem box30328_6_gram203_run0_eq : (box30328_6_gram79_right.bind (run row30328Orientation.signs 6 0x605265b7a3b765a771b5ba75)) = box30328_6_gram203_run0 := by decide +kernel

private theorem box30328_6_gram203_run : box30328_6_gram79_right.bind (run row30328Orientation.signs 6 0x605265b7a3b765a771b5ba75) = box30328_6_gram203_run0 :=
  box30328_6_gram203_run0_eq

private def box30328_6_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram203_run0 0 0 0 5 (158017747898744) false).map Grid.toRows)
private def box30328_6_gram203_left : Option (Grid 12) := box30328_6_gram203_leftRows.map Grid.ofRows
private theorem box30328_6_gram203_left_eq : splitChild? row30328Orientation.signs box30328_6_gram203_run0 0 0 0 5 (158017747898744) false = box30328_6_gram203_left := by decide +kernel

private def box30328_6_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram203_run0 0 0 0 5 (158017747898744) true).map Grid.toRows)
private def box30328_6_gram203_right : Option (Grid 12) := box30328_6_gram203_rightRows.map Grid.ofRows
private theorem box30328_6_gram203_right_eq : splitChild? row30328Orientation.signs box30328_6_gram203_run0 0 0 0 5 (158017747898744) true = box30328_6_gram203_right := by decide +kernel

private def box30328_6_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram203_left.bind (run row30328Orientation.signs 20 0x75a0756070a6a0765076a6b5ba756052a05165707560a120a0765076a6b5a0626052a05165702150))).map Grid.toRows)
private def box30328_6_gram204_run0 : Option (Grid 12) := box30328_6_gram204_run0Rows.map Grid.ofRows
private theorem box30328_6_gram204_run0_eq : (box30328_6_gram203_left.bind (run row30328Orientation.signs 20 0x75a0756070a6a0765076a6b5ba756052a05165707560a120a0765076a6b5a0626052a05165702150)) = box30328_6_gram204_run0 := by decide +kernel

private theorem box30328_6_gram204_run : box30328_6_gram203_left.bind (run row30328Orientation.signs 20 0x75a0756070a6a0765076a6b5ba756052a05165707560a120a0765076a6b5a0626052a05165702150) = box30328_6_gram204_run0 :=
  box30328_6_gram204_run0_eq

def box30328_6_gram204 : Tree 12 := .close 20 0x75a0756070a6a0765076a6b5ba756052a05165707560a120a0765076a6b5a0626052a05165702150
private theorem box30328_6_gram204_checked : box30328_6_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram203_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram204_run (by decide +kernel)

private def box30328_6_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram203_right.bind (run row30328Orientation.signs 4 0x61206052a0512150))).map Grid.toRows)
private def box30328_6_gram205_run0 : Option (Grid 12) := box30328_6_gram205_run0Rows.map Grid.ofRows
private theorem box30328_6_gram205_run0_eq : (box30328_6_gram203_right.bind (run row30328Orientation.signs 4 0x61206052a0512150)) = box30328_6_gram205_run0 := by decide +kernel

private theorem box30328_6_gram205_run : box30328_6_gram203_right.bind (run row30328Orientation.signs 4 0x61206052a0512150) = box30328_6_gram205_run0 :=
  box30328_6_gram205_run0_eq

private def box30328_6_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram205_run0 0 0 0 7 (63891426070676) false).map Grid.toRows)
private def box30328_6_gram205_left : Option (Grid 12) := box30328_6_gram205_leftRows.map Grid.ofRows
private theorem box30328_6_gram205_left_eq : splitChild? row30328Orientation.signs box30328_6_gram205_run0 0 0 0 7 (63891426070676) false = box30328_6_gram205_left := by decide +kernel

private def box30328_6_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram205_run0 0 0 0 7 (63891426070676) true).map Grid.toRows)
private def box30328_6_gram205_right : Option (Grid 12) := box30328_6_gram205_rightRows.map Grid.ofRows
private theorem box30328_6_gram205_right_eq : splitChild? row30328Orientation.signs box30328_6_gram205_run0 0 0 0 7 (63891426070676) true = box30328_6_gram205_right := by decide +kernel

private def box30328_6_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram205_left.bind (run row30328Orientation.signs 17 0x6051657061707650652071a5a1655062605265706170756065205062605265707130))).map Grid.toRows)
private def box30328_6_gram206_run0 : Option (Grid 12) := box30328_6_gram206_run0Rows.map Grid.ofRows
private theorem box30328_6_gram206_run0_eq : (box30328_6_gram205_left.bind (run row30328Orientation.signs 17 0x6051657061707650652071a5a1655062605265706170756065205062605265707130)) = box30328_6_gram206_run0 := by decide +kernel

private theorem box30328_6_gram206_run : box30328_6_gram205_left.bind (run row30328Orientation.signs 17 0x6051657061707650652071a5a1655062605265706170756065205062605265707130) = box30328_6_gram206_run0 :=
  box30328_6_gram206_run0_eq

def box30328_6_gram206 : Tree 12 := .close 17 0x6051657061707650652071a5a1655062605265706170756065205062605265707130
private theorem box30328_6_gram206_checked : box30328_6_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram205_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram206_run (by decide +kernel)

private def box30328_6_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram205_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_6_gram207_run0 : Option (Grid 12) := box30328_6_gram207_run0Rows.map Grid.ofRows
private theorem box30328_6_gram207_run0_eq : (box30328_6_gram205_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_6_gram207_run0 := by decide +kernel

private theorem box30328_6_gram207_run : box30328_6_gram205_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_6_gram207_run0 :=
  box30328_6_gram207_run0_eq

private def box30328_6_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram207_run0 0 0 5 7 (-72981370729288) false).map Grid.toRows)
private def box30328_6_gram207_left : Option (Grid 12) := box30328_6_gram207_leftRows.map Grid.ofRows
private theorem box30328_6_gram207_left_eq : splitChild? row30328Orientation.signs box30328_6_gram207_run0 0 0 5 7 (-72981370729288) false = box30328_6_gram207_left := by decide +kernel

private def box30328_6_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram207_run0 0 0 5 7 (-72981370729288) true).map Grid.toRows)
private def box30328_6_gram207_right : Option (Grid 12) := box30328_6_gram207_rightRows.map Grid.ofRows
private theorem box30328_6_gram207_right_eq : splitChild? row30328Orientation.signs box30328_6_gram207_run0 0 0 5 7 (-72981370729288) true = box30328_6_gram207_right := by decide +kernel

private def box30328_6_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram207_left.bind (run row30328Orientation.signs 9 0xb2a672b5a6b765b7b3a7b2a687b5a6b5ba75))).map Grid.toRows)
private def box30328_6_gram208_run0 : Option (Grid 12) := box30328_6_gram208_run0Rows.map Grid.ofRows
private theorem box30328_6_gram208_run0_eq : (box30328_6_gram207_left.bind (run row30328Orientation.signs 9 0xb2a672b5a6b765b7b3a7b2a687b5a6b5ba75)) = box30328_6_gram208_run0 := by decide +kernel

private theorem box30328_6_gram208_run : box30328_6_gram207_left.bind (run row30328Orientation.signs 9 0xb2a672b5a6b765b7b3a7b2a687b5a6b5ba75) = box30328_6_gram208_run0 :=
  box30328_6_gram208_run0_eq

private def box30328_6_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram208_run0 0 0 0 5 (181549328355761) false).map Grid.toRows)
private def box30328_6_gram208_left : Option (Grid 12) := box30328_6_gram208_leftRows.map Grid.ofRows
private theorem box30328_6_gram208_left_eq : splitChild? row30328Orientation.signs box30328_6_gram208_run0 0 0 0 5 (181549328355761) false = box30328_6_gram208_left := by decide +kernel

private def box30328_6_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram208_run0 0 0 0 5 (181549328355761) true).map Grid.toRows)
private def box30328_6_gram208_right : Option (Grid 12) := box30328_6_gram208_rightRows.map Grid.ofRows
private theorem box30328_6_gram208_right_eq : splitChild? row30328Orientation.signs box30328_6_gram208_run0 0 0 0 5 (181549328355761) true = box30328_6_gram208_right := by decide +kernel

private def box30328_6_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram208_left.bind (run row30328Orientation.signs 9 0x6052652060526520a07671a5a15260522150))).map Grid.toRows)
private def box30328_6_gram209_run0 : Option (Grid 12) := box30328_6_gram209_run0Rows.map Grid.ofRows
private theorem box30328_6_gram209_run0_eq : (box30328_6_gram208_left.bind (run row30328Orientation.signs 9 0x6052652060526520a07671a5a15260522150)) = box30328_6_gram209_run0 := by decide +kernel

private theorem box30328_6_gram209_run : box30328_6_gram208_left.bind (run row30328Orientation.signs 9 0x6052652060526520a07671a5a15260522150) = box30328_6_gram209_run0 :=
  box30328_6_gram209_run0_eq

private def box30328_6_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram209_run0 0 0 0 7 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram209_left : Option (Grid 12) := box30328_6_gram209_leftRows.map Grid.ofRows
private theorem box30328_6_gram209_left_eq : splitChild? row30328Orientation.signs box30328_6_gram209_run0 0 0 0 7 (87423006527693) false = box30328_6_gram209_left := by decide +kernel

private def box30328_6_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram209_run0 0 0 0 7 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram209_right : Option (Grid 12) := box30328_6_gram209_rightRows.map Grid.ofRows
private theorem box30328_6_gram209_right_eq : splitChild? row30328Orientation.signs box30328_6_gram209_run0 0 0 0 7 (87423006527693) true = box30328_6_gram209_right := by decide +kernel

private def box30328_6_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram209_left.bind (run row30328Orientation.signs 11 0x715075207120721072a671a57265a165657061707120))).map Grid.toRows)
private def box30328_6_gram210_run0 : Option (Grid 12) := box30328_6_gram210_run0Rows.map Grid.ofRows
private theorem box30328_6_gram210_run0_eq : (box30328_6_gram209_left.bind (run row30328Orientation.signs 11 0x715075207120721072a671a57265a165657061707120)) = box30328_6_gram210_run0 := by decide +kernel

private theorem box30328_6_gram210_run : box30328_6_gram209_left.bind (run row30328Orientation.signs 11 0x715075207120721072a671a57265a165657061707120) = box30328_6_gram210_run0 :=
  box30328_6_gram210_run0_eq

def box30328_6_gram210 : Tree 12 := .close 11 0x715075207120721072a671a57265a165657061707120
private theorem box30328_6_gram210_checked : box30328_6_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram209_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram210_run (by decide +kernel)

private def box30328_6_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram209_right.bind (run row30328Orientation.signs 23 0x763063b8b3768670637087306372805282a063b8a8b782b672858670873080528230327082b672a08670a0738073))).map Grid.toRows)
private def box30328_6_gram211_run0 : Option (Grid 12) := box30328_6_gram211_run0Rows.map Grid.ofRows
private theorem box30328_6_gram211_run0_eq : (box30328_6_gram209_right.bind (run row30328Orientation.signs 23 0x763063b8b3768670637087306372805282a063b8a8b782b672858670873080528230327082b672a08670a0738073)) = box30328_6_gram211_run0 := by decide +kernel

private theorem box30328_6_gram211_run : box30328_6_gram209_right.bind (run row30328Orientation.signs 23 0x763063b8b3768670637087306372805282a063b8a8b782b672858670873080528230327082b672a08670a0738073) = box30328_6_gram211_run0 :=
  box30328_6_gram211_run0_eq

def box30328_6_gram211 : Tree 12 := .close 23 0x763063b8b3768670637087306372805282a063b8a8b782b672858670873080528230327082b672a08670a0738073
private theorem box30328_6_gram211_checked : box30328_6_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram209_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram211_run (by decide +kernel)

def box30328_6_gram209 : Tree 12 := .split 9 0x6052652060526520a07671a5a15260522150 0 7 (87423006527693) box30328_6_gram210 box30328_6_gram211
private theorem box30328_6_gram209_checked : box30328_6_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram208_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram209_run box30328_6_gram209_left_eq box30328_6_gram209_right_eq box30328_6_gram210_checked box30328_6_gram211_checked

private def box30328_6_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram208_right.bind (run row30328Orientation.signs 11 0x87656520605265206052652072b5a0526052b2512150))).map Grid.toRows)
private def box30328_6_gram212_run0 : Option (Grid 12) := box30328_6_gram212_run0Rows.map Grid.ofRows
private theorem box30328_6_gram212_run0_eq : (box30328_6_gram208_right.bind (run row30328Orientation.signs 11 0x87656520605265206052652072b5a0526052b2512150)) = box30328_6_gram212_run0 := by decide +kernel

private theorem box30328_6_gram212_run : box30328_6_gram208_right.bind (run row30328Orientation.signs 11 0x87656520605265206052652072b5a0526052b2512150) = box30328_6_gram212_run0 :=
  box30328_6_gram212_run0_eq

private def box30328_6_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram212_run0 0 0 0 7 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram212_left : Option (Grid 12) := box30328_6_gram212_leftRows.map Grid.ofRows
private theorem box30328_6_gram212_left_eq : splitChild? row30328Orientation.signs box30328_6_gram212_run0 0 0 0 7 (87423006527693) false = box30328_6_gram212_left := by decide +kernel

private def box30328_6_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram212_run0 0 0 0 7 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram212_right : Option (Grid 12) := box30328_6_gram212_rightRows.map Grid.ofRows
private theorem box30328_6_gram212_right_eq : splitChild? row30328Orientation.signs box30328_6_gram212_run0 0 0 0 7 (87423006527693) true = box30328_6_gram212_right := by decide +kernel

private def box30328_6_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram212_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_6_gram213_run0 : Option (Grid 12) := box30328_6_gram213_run0Rows.map Grid.ofRows
private theorem box30328_6_gram213_run0_eq : (box30328_6_gram212_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_6_gram213_run0 := by decide +kernel

private theorem box30328_6_gram213_run : box30328_6_gram212_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_6_gram213_run0 :=
  box30328_6_gram213_run0_eq

private def box30328_6_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram213_run0 0 0 5 7 (-93726986262336) false).map Grid.toRows)
private def box30328_6_gram213_left : Option (Grid 12) := box30328_6_gram213_leftRows.map Grid.ofRows
private theorem box30328_6_gram213_left_eq : splitChild? row30328Orientation.signs box30328_6_gram213_run0 0 0 5 7 (-93726986262336) false = box30328_6_gram213_left := by decide +kernel

private def box30328_6_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram213_run0 0 0 5 7 (-93726986262336) true).map Grid.toRows)
private def box30328_6_gram213_right : Option (Grid 12) := box30328_6_gram213_rightRows.map Grid.ofRows
private theorem box30328_6_gram213_right_eq : splitChild? row30328Orientation.signs box30328_6_gram213_run0 0 0 5 7 (-93726986262336) true = box30328_6_gram213_right := by decide +kernel

private def box30328_6_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram213_left.bind (run row30328Orientation.signs 15 0x82307130312072b571a5a15272a03270a076a2b572a0a6b7b2a6a6b5ba75))).map Grid.toRows)
private def box30328_6_gram214_run0 : Option (Grid 12) := box30328_6_gram214_run0Rows.map Grid.ofRows
private theorem box30328_6_gram214_run0_eq : (box30328_6_gram213_left.bind (run row30328Orientation.signs 15 0x82307130312072b571a5a15272a03270a076a2b572a0a6b7b2a6a6b5ba75)) = box30328_6_gram214_run0 := by decide +kernel

private theorem box30328_6_gram214_run : box30328_6_gram213_left.bind (run row30328Orientation.signs 15 0x82307130312072b571a5a15272a03270a076a2b572a0a6b7b2a6a6b5ba75) = box30328_6_gram214_run0 :=
  box30328_6_gram214_run0_eq

private def box30328_6_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram214_run0 0 0 0 5 (193315118584269) false).map Grid.toRows)
private def box30328_6_gram214_left : Option (Grid 12) := box30328_6_gram214_leftRows.map Grid.ofRows
private theorem box30328_6_gram214_left_eq : splitChild? row30328Orientation.signs box30328_6_gram214_run0 0 0 0 5 (193315118584269) false = box30328_6_gram214_left := by decide +kernel

private def box30328_6_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram214_run0 0 0 0 5 (193315118584269) true).map Grid.toRows)
private def box30328_6_gram214_right : Option (Grid 12) := box30328_6_gram214_rightRows.map Grid.ofRows
private theorem box30328_6_gram214_right_eq : splitChild? row30328Orientation.signs box30328_6_gram214_run0 0 0 0 5 (193315118584269) true = box30328_6_gram214_right := by decide +kernel

private def box30328_6_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram214_left.bind (run row30328Orientation.signs 5 0x52105021217072502150))).map Grid.toRows)
private def box30328_6_gram215_run0 : Option (Grid 12) := box30328_6_gram215_run0Rows.map Grid.ofRows
private theorem box30328_6_gram215_run0_eq : (box30328_6_gram214_left.bind (run row30328Orientation.signs 5 0x52105021217072502150)) = box30328_6_gram215_run0 := by decide +kernel

private theorem box30328_6_gram215_run : box30328_6_gram214_left.bind (run row30328Orientation.signs 5 0x52105021217072502150) = box30328_6_gram215_run0 :=
  box30328_6_gram215_run0_eq

def box30328_6_gram215 : Tree 12 := .close 5 0x52105021217072502150
private theorem box30328_6_gram215_checked : box30328_6_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram214_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram215_run (by decide +kernel)

private def box30328_6_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram214_right.bind (run row30328Orientation.signs 32 0x807380a2a072a832a05182703270876087307210a8b782b6a2b572b571a58675a175876580736572a37280526052b27182a03270652071207210a8b782b6a2b572b571a586758765a1526052b25121506520))).map Grid.toRows)
private def box30328_6_gram216_run0 : Option (Grid 12) := box30328_6_gram216_run0Rows.map Grid.ofRows
private theorem box30328_6_gram216_run0_eq : (box30328_6_gram214_right.bind (run row30328Orientation.signs 32 0x807380a2a072a832a05182703270876087307210a8b782b6a2b572b571a58675a175876580736572a37280526052b27182a03270652071207210a8b782b6a2b572b571a586758765a1526052b25121506520)) = box30328_6_gram216_run0 := by decide +kernel

private def box30328_6_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram216_run0.bind (run row30328Orientation.signs 9 0x807380a2a072a832a0518270327087608730))).map Grid.toRows)
private def box30328_6_gram216_run32 : Option (Grid 12) := box30328_6_gram216_run32Rows.map Grid.ofRows
private theorem box30328_6_gram216_run32_eq : (box30328_6_gram216_run0.bind (run row30328Orientation.signs 9 0x807380a2a072a832a0518270327087608730)) = box30328_6_gram216_run32 := by decide +kernel

private theorem box30328_6_gram216_run : box30328_6_gram214_right.bind (run row30328Orientation.signs 41 0x807380a2a072a832a05182703270876087307210a8b782b6a2b572b571a58675a175876580736572a37280526052b27182a03270652071207210a8b782b6a2b572b571a586758765a1526052b25121506520) = box30328_6_gram216_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x807380a2a072a832a05182703270876087307210a8b782b6a2b572b571a58675a175876580736572a37280526052b27182a03270652071207210a8b782b6a2b572b571a586758765a1526052b25121506520 box30328_6_gram216_run0_eq (box30328_6_gram216_run32_eq)

def box30328_6_gram216 : Tree 12 := .close 41 0x807380a2a072a832a05182703270876087307210a8b782b6a2b572b571a58675a175876580736572a37280526052b27182a03270652071207210a8b782b6a2b572b571a586758765a1526052b25121506520
private theorem box30328_6_gram216_checked : box30328_6_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram214_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram216_run (by decide +kernel)

def box30328_6_gram214 : Tree 12 := .split 15 0x82307130312072b571a5a15272a03270a076a2b572a0a6b7b2a6a6b5ba75 0 5 (193315118584269) box30328_6_gram215 box30328_6_gram216
private theorem box30328_6_gram214_checked : box30328_6_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram213_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram214_run box30328_6_gram214_left_eq box30328_6_gram214_right_eq box30328_6_gram215_checked box30328_6_gram216_checked

private def box30328_6_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram213_right.bind (run row30328Orientation.signs 14 0x652060b8b0a780b6a076a6b5ba758675b075b065b062506260526570))).map Grid.toRows)
private def box30328_6_gram217_run0 : Option (Grid 12) := box30328_6_gram217_run0Rows.map Grid.ofRows
private theorem box30328_6_gram217_run0_eq : (box30328_6_gram213_right.bind (run row30328Orientation.signs 14 0x652060b8b0a780b6a076a6b5ba758675b075b065b062506260526570)) = box30328_6_gram217_run0 := by decide +kernel

private theorem box30328_6_gram217_run : box30328_6_gram213_right.bind (run row30328Orientation.signs 14 0x652060b8b0a780b6a076a6b5ba758675b075b065b062506260526570) = box30328_6_gram217_run0 :=
  box30328_6_gram217_run0_eq

def box30328_6_gram217 : Tree 12 := .close 14 0x652060b8b0a780b6a076a6b5ba758675b075b065b062506260526570
private theorem box30328_6_gram217_checked : box30328_6_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram213_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram217_run (by decide +kernel)

def box30328_6_gram213 : Tree 12 := .split 1 0x8073 5 7 (-93726986262336) box30328_6_gram214 box30328_6_gram217
private theorem box30328_6_gram213_checked : box30328_6_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram212_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram213_run box30328_6_gram213_left_eq box30328_6_gram213_right_eq box30328_6_gram214_checked box30328_6_gram217_checked

private def box30328_6_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram212_right.bind (run row30328Orientation.signs 16 0x8073805282a0a86087608230a8b782b68073867087608675a073807360523270))).map Grid.toRows)
private def box30328_6_gram218_run0 : Option (Grid 12) := box30328_6_gram218_run0Rows.map Grid.ofRows
private theorem box30328_6_gram218_run0_eq : (box30328_6_gram212_right.bind (run row30328Orientation.signs 16 0x8073805282a0a86087608230a8b782b68073867087608675a073807360523270)) = box30328_6_gram218_run0 := by decide +kernel

private theorem box30328_6_gram218_run : box30328_6_gram212_right.bind (run row30328Orientation.signs 16 0x8073805282a0a86087608230a8b782b68073867087608675a073807360523270) = box30328_6_gram218_run0 :=
  box30328_6_gram218_run0_eq

def box30328_6_gram218 : Tree 12 := .close 16 0x8073805282a0a86087608230a8b782b68073867087608675a073807360523270
private theorem box30328_6_gram218_checked : box30328_6_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram212_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram218_run (by decide +kernel)

def box30328_6_gram212 : Tree 12 := .split 11 0x87656520605265206052652072b5a0526052b2512150 0 7 (87423006527693) box30328_6_gram213 box30328_6_gram218
private theorem box30328_6_gram212_checked : box30328_6_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram208_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram212_run box30328_6_gram212_left_eq box30328_6_gram212_right_eq box30328_6_gram213_checked box30328_6_gram218_checked

def box30328_6_gram208 : Tree 12 := .split 9 0xb2a672b5a6b765b7b3a7b2a687b5a6b5ba75 0 5 (181549328355761) box30328_6_gram209 box30328_6_gram212
private theorem box30328_6_gram208_checked : box30328_6_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram207_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram208_run box30328_6_gram208_left_eq box30328_6_gram208_right_eq box30328_6_gram209_checked box30328_6_gram212_checked

private def box30328_6_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram207_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_6_gram219_run0 : Option (Grid 12) := box30328_6_gram219_run0Rows.map Grid.ofRows
private theorem box30328_6_gram219_run0_eq : (box30328_6_gram207_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_6_gram219_run0 := by decide +kernel

private theorem box30328_6_gram219_run : box30328_6_gram207_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_6_gram219_run0 :=
  box30328_6_gram219_run0_eq

def box30328_6_gram219 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_6_gram219_checked : box30328_6_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram207_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram219_run (by decide +kernel)

def box30328_6_gram207 : Tree 12 := .split 1 0xa073 5 7 (-72981370729288) box30328_6_gram208 box30328_6_gram219
private theorem box30328_6_gram207_checked : box30328_6_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram205_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram207_run box30328_6_gram207_left_eq box30328_6_gram207_right_eq box30328_6_gram208_checked box30328_6_gram219_checked

def box30328_6_gram205 : Tree 12 := .split 4 0x61206052a0512150 0 7 (63891426070676) box30328_6_gram206 box30328_6_gram207
private theorem box30328_6_gram205_checked : box30328_6_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram203_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram205_run box30328_6_gram205_left_eq box30328_6_gram205_right_eq box30328_6_gram206_checked box30328_6_gram207_checked

def box30328_6_gram203 : Tree 12 := .split 6 0x605265b7a3b765a771b5ba75 0 5 (158017747898744) box30328_6_gram204 box30328_6_gram205
theorem box30328_6_gram203_checked : box30328_6_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram79_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram203_run box30328_6_gram203_left_eq box30328_6_gram203_right_eq box30328_6_gram204_checked box30328_6_gram205_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
