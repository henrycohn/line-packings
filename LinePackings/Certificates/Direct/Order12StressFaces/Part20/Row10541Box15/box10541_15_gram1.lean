module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box15.Bounds

/-! # Gram checks for row 10541 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box10541_15_gram1_run : box10541_15_gram0_left.bind (run row10541Orientation.signs 0 0x0) = box10541_15_gram0_left :=
  run_from_zero row10541Orientation.signs 0 box10541_15_gram0_left

private def box10541_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram0_left 0 0 4 6 (-119787614801521) false).map Grid.toRows)
private def box10541_15_gram1_left : Option (Grid 12) := box10541_15_gram1_leftRows.map Grid.ofRows
private theorem box10541_15_gram1_left_eq : splitChild? row10541Orientation.signs box10541_15_gram0_left 0 0 4 6 (-119787614801521) false = box10541_15_gram1_left := by decide +kernel

private def box10541_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram0_left 0 0 4 6 (-119787614801521) true).map Grid.toRows)
private def box10541_15_gram1_right : Option (Grid 12) := box10541_15_gram1_rightRows.map Grid.ofRows
private theorem box10541_15_gram1_right_eq : splitChild? row10541Orientation.signs box10541_15_gram0_left 0 0 4 6 (-119787614801521) true = box10541_15_gram1_right := by decide +kernel

private def box10541_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram1_left.bind (run row10541Orientation.signs 4 0x4310403143804031))).map Grid.toRows)
private def box10541_15_gram2_run0 : Option (Grid 12) := box10541_15_gram2_run0Rows.map Grid.ofRows
private theorem box10541_15_gram2_run0_eq : (box10541_15_gram1_left.bind (run row10541Orientation.signs 4 0x4310403143804031)) = box10541_15_gram2_run0 := by decide +kernel

private theorem box10541_15_gram2_run : box10541_15_gram1_left.bind (run row10541Orientation.signs 4 0x4310403143804031) = box10541_15_gram2_run0 :=
  box10541_15_gram2_run0_eq

private def box10541_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram2_run0 0 0 3 4 (101006883574646) false).map Grid.toRows)
private def box10541_15_gram2_left : Option (Grid 12) := box10541_15_gram2_leftRows.map Grid.ofRows
private theorem box10541_15_gram2_left_eq : splitChild? row10541Orientation.signs box10541_15_gram2_run0 0 0 3 4 (101006883574646) false = box10541_15_gram2_left := by decide +kernel

private def box10541_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram2_run0 0 0 3 4 (101006883574646) true).map Grid.toRows)
private def box10541_15_gram2_right : Option (Grid 12) := box10541_15_gram2_rightRows.map Grid.ofRows
private theorem box10541_15_gram2_right_eq : splitChild? row10541Orientation.signs box10541_15_gram2_run0 0 0 3 4 (101006883574646) true = box10541_15_gram2_right := by decide +kernel

private def box10541_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram2_left.bind (run row10541Orientation.signs 7 0x4380403143804031438093414031))).map Grid.toRows)
private def box10541_15_gram3_run0 : Option (Grid 12) := box10541_15_gram3_run0Rows.map Grid.ofRows
private theorem box10541_15_gram3_run0_eq : (box10541_15_gram2_left.bind (run row10541Orientation.signs 7 0x4380403143804031438093414031)) = box10541_15_gram3_run0 := by decide +kernel

private theorem box10541_15_gram3_run : box10541_15_gram2_left.bind (run row10541Orientation.signs 7 0x4380403143804031438093414031) = box10541_15_gram3_run0 :=
  box10541_15_gram3_run0_eq

private def box10541_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram3_run0 0 0 3 6 (74831993377561) false).map Grid.toRows)
private def box10541_15_gram3_left : Option (Grid 12) := box10541_15_gram3_leftRows.map Grid.ofRows
private theorem box10541_15_gram3_left_eq : splitChild? row10541Orientation.signs box10541_15_gram3_run0 0 0 3 6 (74831993377561) false = box10541_15_gram3_left := by decide +kernel

private def box10541_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram3_run0 0 0 3 6 (74831993377561) true).map Grid.toRows)
private def box10541_15_gram3_right : Option (Grid 12) := box10541_15_gram3_rightRows.map Grid.ofRows
private theorem box10541_15_gram3_right_eq : splitChild? row10541Orientation.signs box10541_15_gram3_run0 0 0 3 6 (74831993377561) true = box10541_15_gram3_right := by decide +kernel

private def box10541_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram3_left.bind (run row10541Orientation.signs 2 0x86736173))).map Grid.toRows)
private def box10541_15_gram4_run0 : Option (Grid 12) := box10541_15_gram4_run0Rows.map Grid.ofRows
private theorem box10541_15_gram4_run0_eq : (box10541_15_gram3_left.bind (run row10541Orientation.signs 2 0x86736173)) = box10541_15_gram4_run0 := by decide +kernel

private theorem box10541_15_gram4_run : box10541_15_gram3_left.bind (run row10541Orientation.signs 2 0x86736173) = box10541_15_gram4_run0 :=
  box10541_15_gram4_run0_eq

private def box10541_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram4_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box10541_15_gram4_left : Option (Grid 12) := box10541_15_gram4_leftRows.map Grid.ofRows
private theorem box10541_15_gram4_left_eq : splitChild? row10541Orientation.signs box10541_15_gram4_run0 0 0 4 6 (-164743236225480) false = box10541_15_gram4_left := by decide +kernel

private def box10541_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram4_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box10541_15_gram4_right : Option (Grid 12) := box10541_15_gram4_rightRows.map Grid.ofRows
private theorem box10541_15_gram4_right_eq : splitChild? row10541Orientation.signs box10541_15_gram4_run0 0 0 4 6 (-164743236225480) true = box10541_15_gram4_right := by decide +kernel

private def box10541_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram4_left.bind (run row10541Orientation.signs 1 0xa694))).map Grid.toRows)
private def box10541_15_gram5_run0 : Option (Grid 12) := box10541_15_gram5_run0Rows.map Grid.ofRows
private theorem box10541_15_gram5_run0_eq : (box10541_15_gram4_left.bind (run row10541Orientation.signs 1 0xa694)) = box10541_15_gram5_run0 := by decide +kernel

private theorem box10541_15_gram5_run : box10541_15_gram4_left.bind (run row10541Orientation.signs 1 0xa694) = box10541_15_gram5_run0 :=
  box10541_15_gram5_run0_eq

private def box10541_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram5_run0 0 0 3 4 (77154851588062) false).map Grid.toRows)
private def box10541_15_gram5_left : Option (Grid 12) := box10541_15_gram5_leftRows.map Grid.ofRows
private theorem box10541_15_gram5_left_eq : splitChild? row10541Orientation.signs box10541_15_gram5_run0 0 0 3 4 (77154851588062) false = box10541_15_gram5_left := by decide +kernel

private def box10541_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram5_run0 0 0 3 4 (77154851588062) true).map Grid.toRows)
private def box10541_15_gram5_right : Option (Grid 12) := box10541_15_gram5_rightRows.map Grid.ofRows
private theorem box10541_15_gram5_right_eq : splitChild? row10541Orientation.signs box10541_15_gram5_run0 0 0 3 4 (77154851588062) true = box10541_15_gram5_right := by decide +kernel

private def box10541_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram5_left.bind (run row10541Orientation.signs 13 0x6394936464939376976493644380743040837063604393414031))).map Grid.toRows)
private def box10541_15_gram6_run0 : Option (Grid 12) := box10541_15_gram6_run0Rows.map Grid.ofRows
private theorem box10541_15_gram6_run0_eq : (box10541_15_gram5_left.bind (run row10541Orientation.signs 13 0x6394936464939376976493644380743040837063604393414031)) = box10541_15_gram6_run0 := by decide +kernel

private theorem box10541_15_gram6_run : box10541_15_gram5_left.bind (run row10541Orientation.signs 13 0x6394936464939376976493644380743040837063604393414031) = box10541_15_gram6_run0 :=
  box10541_15_gram6_run0_eq

def box10541_15_gram6 : Tree 12 := .close 13 0x6394936464939376976493644380743040837063604393414031
private theorem box10541_15_gram6_checked : box10541_15_gram6.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram6_run (by decide +kernel)

private def box10541_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram5_right.bind (run row10541Orientation.signs 4 0x7430814390414031))).map Grid.toRows)
private def box10541_15_gram7_run0 : Option (Grid 12) := box10541_15_gram7_run0Rows.map Grid.ofRows
private theorem box10541_15_gram7_run0_eq : (box10541_15_gram5_right.bind (run row10541Orientation.signs 4 0x7430814390414031)) = box10541_15_gram7_run0 := by decide +kernel

private theorem box10541_15_gram7_run : box10541_15_gram5_right.bind (run row10541Orientation.signs 4 0x7430814390414031) = box10541_15_gram7_run0 :=
  box10541_15_gram7_run0_eq

private def box10541_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram7_run0 0 0 3 6 (52354182665581) false).map Grid.toRows)
private def box10541_15_gram7_left : Option (Grid 12) := box10541_15_gram7_leftRows.map Grid.ofRows
private theorem box10541_15_gram7_left_eq : splitChild? row10541Orientation.signs box10541_15_gram7_run0 0 0 3 6 (52354182665581) false = box10541_15_gram7_left := by decide +kernel

private def box10541_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram7_run0 0 0 3 6 (52354182665581) true).map Grid.toRows)
private def box10541_15_gram7_right : Option (Grid 12) := box10541_15_gram7_rightRows.map Grid.ofRows
private theorem box10541_15_gram7_right_eq : splitChild? row10541Orientation.signs box10541_15_gram7_run0 0 0 3 6 (52354182665581) true = box10541_15_gram7_right := by decide +kernel

private def box10541_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram7_left.bind (run row10541Orientation.signs 11 0x618360328694743098a4a964a6738673617370636043))).map Grid.toRows)
private def box10541_15_gram8_run0 : Option (Grid 12) := box10541_15_gram8_run0Rows.map Grid.ofRows
private theorem box10541_15_gram8_run0_eq : (box10541_15_gram7_left.bind (run row10541Orientation.signs 11 0x618360328694743098a4a964a6738673617370636043)) = box10541_15_gram8_run0 := by decide +kernel

private theorem box10541_15_gram8_run : box10541_15_gram7_left.bind (run row10541Orientation.signs 11 0x618360328694743098a4a964a6738673617370636043) = box10541_15_gram8_run0 :=
  box10541_15_gram8_run0_eq

private def box10541_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram8_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box10541_15_gram8_left : Option (Grid 12) := box10541_15_gram8_leftRows.map Grid.ofRows
private theorem box10541_15_gram8_left_eq : splitChild? row10541Orientation.signs box10541_15_gram8_run0 0 0 4 6 (-187221046937460) false = box10541_15_gram8_left := by decide +kernel

private def box10541_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram8_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box10541_15_gram8_right : Option (Grid 12) := box10541_15_gram8_rightRows.map Grid.ofRows
private theorem box10541_15_gram8_right_eq : splitChild? row10541Orientation.signs box10541_15_gram8_run0 0 0 4 6 (-187221046937460) true = box10541_15_gram8_right := by decide +kernel

private def box10541_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram8_left.bind (run row10541Orientation.signs 3 0x937697649364))).map Grid.toRows)
private def box10541_15_gram9_run0 : Option (Grid 12) := box10541_15_gram9_run0Rows.map Grid.ofRows
private theorem box10541_15_gram9_run0_eq : (box10541_15_gram8_left.bind (run row10541Orientation.signs 3 0x937697649364)) = box10541_15_gram9_run0 := by decide +kernel

private theorem box10541_15_gram9_run : box10541_15_gram8_left.bind (run row10541Orientation.signs 3 0x937697649364) = box10541_15_gram9_run0 :=
  box10541_15_gram9_run0_eq

def box10541_15_gram9 : Tree 12 := .close 3 0x937697649364
private theorem box10541_15_gram9_checked : box10541_15_gram9.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram9_run (by decide +kernel)

private def box10541_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram8_right.bind (run row10541Orientation.signs 4 0x8163864386416140))).map Grid.toRows)
private def box10541_15_gram10_run0 : Option (Grid 12) := box10541_15_gram10_run0Rows.map Grid.ofRows
private theorem box10541_15_gram10_run0_eq : (box10541_15_gram8_right.bind (run row10541Orientation.signs 4 0x8163864386416140)) = box10541_15_gram10_run0 := by decide +kernel

private theorem box10541_15_gram10_run : box10541_15_gram8_right.bind (run row10541Orientation.signs 4 0x8163864386416140) = box10541_15_gram10_run0 :=
  box10541_15_gram10_run0_eq

def box10541_15_gram10 : Tree 12 := .close 4 0x8163864386416140
private theorem box10541_15_gram10_checked : box10541_15_gram10.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram10_run (by decide +kernel)

def box10541_15_gram8 : Tree 12 := .split 11 0x618360328694743098a4a964a6738673617370636043 4 6 (-187221046937460) box10541_15_gram9 box10541_15_gram10
private theorem box10541_15_gram8_checked : box10541_15_gram8.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram8_run box10541_15_gram8_left_eq box10541_15_gram8_right_eq box10541_15_gram9_checked box10541_15_gram10_checked

private theorem box10541_15_gram11_run : box10541_15_gram7_right.bind (run row10541Orientation.signs 0 0x0) = box10541_15_gram7_right :=
  run_from_zero row10541Orientation.signs 0 box10541_15_gram7_right

private def box10541_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram7_right 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box10541_15_gram11_left : Option (Grid 12) := box10541_15_gram11_leftRows.map Grid.ofRows
private theorem box10541_15_gram11_left_eq : splitChild? row10541Orientation.signs box10541_15_gram7_right 0 0 4 6 (-187221046937460) false = box10541_15_gram11_left := by decide +kernel

private def box10541_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram7_right 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box10541_15_gram11_right : Option (Grid 12) := box10541_15_gram11_rightRows.map Grid.ofRows
private theorem box10541_15_gram11_right_eq : splitChild? row10541Orientation.signs box10541_15_gram7_right 0 0 4 6 (-187221046937460) true = box10541_15_gram11_right := by decide +kernel

private def box10541_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram11_left.bind (run row10541Orientation.signs 32 0x906292a092a6a0949084a693a963a263906292719761726198316031403121304396937661a4a394a1949764a6936183a9633260743043968694a3949384a69370636043983160a893768694a3949384a9649764a041749698a4a694a194a964a643))).map Grid.toRows)
private def box10541_15_gram12_run0 : Option (Grid 12) := box10541_15_gram12_run0Rows.map Grid.ofRows
private theorem box10541_15_gram12_run0_eq : (box10541_15_gram11_left.bind (run row10541Orientation.signs 32 0x906292a092a6a0949084a693a963a263906292719761726198316031403121304396937661a4a394a1949764a6936183a9633260743043968694a3949384a69370636043983160a893768694a3949384a9649764a041749698a4a694a194a964a643)) = box10541_15_gram12_run0 := by decide +kernel

private def box10541_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram12_run0.bind (run row10541Orientation.signs 17 0x906292a092a6a0949084a693a963a263906292719761726198316031403121304396))).map Grid.toRows)
private def box10541_15_gram12_run32 : Option (Grid 12) := box10541_15_gram12_run32Rows.map Grid.ofRows
private theorem box10541_15_gram12_run32_eq : (box10541_15_gram12_run0.bind (run row10541Orientation.signs 17 0x906292a092a6a0949084a693a963a263906292719761726198316031403121304396)) = box10541_15_gram12_run32 := by decide +kernel

private theorem box10541_15_gram12_run : box10541_15_gram11_left.bind (run row10541Orientation.signs 49 0x906292a092a6a0949084a693a963a263906292719761726198316031403121304396937661a4a394a1949764a6936183a9633260743043968694a3949384a69370636043983160a893768694a3949384a9649764a041749698a4a694a194a964a643) = box10541_15_gram12_run32 :=
  run_from_eq row10541Orientation.signs 32 17 0x906292a092a6a0949084a693a963a263906292719761726198316031403121304396937661a4a394a1949764a6936183a9633260743043968694a3949384a69370636043983160a893768694a3949384a9649764a041749698a4a694a194a964a643 box10541_15_gram12_run0_eq (box10541_15_gram12_run32_eq)

def box10541_15_gram12 : Tree 12 := .close 49 0x906292a092a6a0949084a693a963a263906292719761726198316031403121304396937661a4a394a1949764a6936183a9633260743043968694a3949384a69370636043983160a893768694a3949384a9649764a041749698a4a694a194a964a643
private theorem box10541_15_gram12_checked : box10541_15_gram12.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram12_run (by decide +kernel)

private def box10541_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram11_right.bind (run row10541Orientation.signs 13 0x81638643439693768694938497646140743098a4a96470636043))).map Grid.toRows)
private def box10541_15_gram13_run0 : Option (Grid 12) := box10541_15_gram13_run0Rows.map Grid.ofRows
private theorem box10541_15_gram13_run0_eq : (box10541_15_gram11_right.bind (run row10541Orientation.signs 13 0x81638643439693768694938497646140743098a4a96470636043)) = box10541_15_gram13_run0 := by decide +kernel

private theorem box10541_15_gram13_run : box10541_15_gram11_right.bind (run row10541Orientation.signs 13 0x81638643439693768694938497646140743098a4a96470636043) = box10541_15_gram13_run0 :=
  box10541_15_gram13_run0_eq

def box10541_15_gram13 : Tree 12 := .close 13 0x81638643439693768694938497646140743098a4a96470636043
private theorem box10541_15_gram13_checked : box10541_15_gram13.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram13_run (by decide +kernel)

def box10541_15_gram11 : Tree 12 := .split 0 0x0 4 6 (-187221046937460) box10541_15_gram12 box10541_15_gram13
private theorem box10541_15_gram11_checked : box10541_15_gram11.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram11_run box10541_15_gram11_left_eq box10541_15_gram11_right_eq box10541_15_gram12_checked box10541_15_gram13_checked

def box10541_15_gram7 : Tree 12 := .split 4 0x7430814390414031 3 6 (52354182665581) box10541_15_gram8 box10541_15_gram11
private theorem box10541_15_gram7_checked : box10541_15_gram7.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram7_run box10541_15_gram7_left_eq box10541_15_gram7_right_eq box10541_15_gram8_checked box10541_15_gram11_checked

def box10541_15_gram5 : Tree 12 := .split 1 0xa694 3 4 (77154851588062) box10541_15_gram6 box10541_15_gram7
private theorem box10541_15_gram5_checked : box10541_15_gram5.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram5_run box10541_15_gram5_left_eq box10541_15_gram5_right_eq box10541_15_gram6_checked box10541_15_gram7_checked

private def box10541_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram4_right.bind (run row10541Orientation.signs 6 0x603232606032869470636043))).map Grid.toRows)
private def box10541_15_gram14_run0 : Option (Grid 12) := box10541_15_gram14_run0Rows.map Grid.ofRows
private theorem box10541_15_gram14_run0_eq : (box10541_15_gram4_right.bind (run row10541Orientation.signs 6 0x603232606032869470636043)) = box10541_15_gram14_run0 := by decide +kernel

private theorem box10541_15_gram14_run : box10541_15_gram4_right.bind (run row10541Orientation.signs 6 0x603232606032869470636043) = box10541_15_gram14_run0 :=
  box10541_15_gram14_run0_eq

private def box10541_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram14_run0 0 0 3 4 (77154851588062) false).map Grid.toRows)
private def box10541_15_gram14_left : Option (Grid 12) := box10541_15_gram14_leftRows.map Grid.ofRows
private theorem box10541_15_gram14_left_eq : splitChild? row10541Orientation.signs box10541_15_gram14_run0 0 0 3 4 (77154851588062) false = box10541_15_gram14_left := by decide +kernel

private def box10541_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram14_run0 0 0 3 4 (77154851588062) true).map Grid.toRows)
private def box10541_15_gram14_right : Option (Grid 12) := box10541_15_gram14_rightRows.map Grid.ofRows
private theorem box10541_15_gram14_right_eq : splitChild? row10541Orientation.signs box10541_15_gram14_run0 0 0 3 4 (77154851588062) true = box10541_15_gram14_right := by decide +kernel

private def box10541_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram14_left.bind (run row10541Orientation.signs 17 0x86949864649398438631438061409376976493644083814380436043934140317430))).map Grid.toRows)
private def box10541_15_gram15_run0 : Option (Grid 12) := box10541_15_gram15_run0Rows.map Grid.ofRows
private theorem box10541_15_gram15_run0_eq : (box10541_15_gram14_left.bind (run row10541Orientation.signs 17 0x86949864649398438631438061409376976493644083814380436043934140317430)) = box10541_15_gram15_run0 := by decide +kernel

private theorem box10541_15_gram15_run : box10541_15_gram14_left.bind (run row10541Orientation.signs 17 0x86949864649398438631438061409376976493644083814380436043934140317430) = box10541_15_gram15_run0 :=
  box10541_15_gram15_run0_eq

def box10541_15_gram15 : Tree 12 := .close 17 0x86949864649398438631438061409376976493644083814380436043934140317430
private theorem box10541_15_gram15_checked : box10541_15_gram15.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram15_run (by decide +kernel)

private def box10541_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram14_right.bind (run row10541Orientation.signs 16 0x8163614343969376869493849871976161849764863161407430814360434031))).map Grid.toRows)
private def box10541_15_gram16_run0 : Option (Grid 12) := box10541_15_gram16_run0Rows.map Grid.ofRows
private theorem box10541_15_gram16_run0_eq : (box10541_15_gram14_right.bind (run row10541Orientation.signs 16 0x8163614343969376869493849871976161849764863161407430814360434031)) = box10541_15_gram16_run0 := by decide +kernel

private theorem box10541_15_gram16_run : box10541_15_gram14_right.bind (run row10541Orientation.signs 16 0x8163614343969376869493849871976161849764863161407430814360434031) = box10541_15_gram16_run0 :=
  box10541_15_gram16_run0_eq

def box10541_15_gram16 : Tree 12 := .close 16 0x8163614343969376869493849871976161849764863161407430814360434031
private theorem box10541_15_gram16_checked : box10541_15_gram16.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram16_run (by decide +kernel)

def box10541_15_gram14 : Tree 12 := .split 6 0x603232606032869470636043 3 4 (77154851588062) box10541_15_gram15 box10541_15_gram16
private theorem box10541_15_gram14_checked : box10541_15_gram14.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram14_run box10541_15_gram14_left_eq box10541_15_gram14_right_eq box10541_15_gram15_checked box10541_15_gram16_checked

def box10541_15_gram4 : Tree 12 := .split 2 0x86736173 4 6 (-164743236225480) box10541_15_gram5 box10541_15_gram14
private theorem box10541_15_gram4_checked : box10541_15_gram4.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram4_run box10541_15_gram4_left_eq box10541_15_gram4_right_eq box10541_15_gram5_checked box10541_15_gram14_checked

private theorem box10541_15_gram17_run : box10541_15_gram3_right.bind (run row10541Orientation.signs 0 0x0) = box10541_15_gram3_right :=
  run_from_zero row10541Orientation.signs 0 box10541_15_gram3_right

private def box10541_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram3_right 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box10541_15_gram17_left : Option (Grid 12) := box10541_15_gram17_leftRows.map Grid.ofRows
private theorem box10541_15_gram17_left_eq : splitChild? row10541Orientation.signs box10541_15_gram3_right 0 0 4 6 (-164743236225480) false = box10541_15_gram17_left := by decide +kernel

private def box10541_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram3_right 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box10541_15_gram17_right : Option (Grid 12) := box10541_15_gram17_rightRows.map Grid.ofRows
private theorem box10541_15_gram17_right_eq : splitChild? row10541Orientation.signs box10541_15_gram3_right 0 0 4 6 (-164743236225480) true = box10541_15_gram17_right := by decide +kernel

private def box10541_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram17_left.bind (run row10541Orientation.signs 1 0xa694))).map Grid.toRows)
private def box10541_15_gram18_run0 : Option (Grid 12) := box10541_15_gram18_run0Rows.map Grid.ofRows
private theorem box10541_15_gram18_run0_eq : (box10541_15_gram17_left.bind (run row10541Orientation.signs 1 0xa694)) = box10541_15_gram18_run0 := by decide +kernel

private theorem box10541_15_gram18_run : box10541_15_gram17_left.bind (run row10541Orientation.signs 1 0xa694) = box10541_15_gram18_run0 :=
  box10541_15_gram18_run0_eq

private def box10541_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram18_run0 0 0 3 4 (77154851588062) false).map Grid.toRows)
private def box10541_15_gram18_left : Option (Grid 12) := box10541_15_gram18_leftRows.map Grid.ofRows
private theorem box10541_15_gram18_left_eq : splitChild? row10541Orientation.signs box10541_15_gram18_run0 0 0 3 4 (77154851588062) false = box10541_15_gram18_left := by decide +kernel

private def box10541_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram18_run0 0 0 3 4 (77154851588062) true).map Grid.toRows)
private def box10541_15_gram18_right : Option (Grid 12) := box10541_15_gram18_rightRows.map Grid.ofRows
private theorem box10541_15_gram18_right_eq : splitChild? row10541Orientation.signs box10541_15_gram18_run0 0 0 3 4 (77154851588062) true = box10541_15_gram18_right := by decide +kernel

private def box10541_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram18_left.bind (run row10541Orientation.signs 5 0x80434380408380439341))).map Grid.toRows)
private def box10541_15_gram19_run0 : Option (Grid 12) := box10541_15_gram19_run0Rows.map Grid.ofRows
private theorem box10541_15_gram19_run0_eq : (box10541_15_gram18_left.bind (run row10541Orientation.signs 5 0x80434380408380439341)) = box10541_15_gram19_run0 := by decide +kernel

private theorem box10541_15_gram19_run : box10541_15_gram18_left.bind (run row10541Orientation.signs 5 0x80434380408380439341) = box10541_15_gram19_run0 :=
  box10541_15_gram19_run0_eq

private def box10541_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram19_run0 0 0 3 6 (97309804089540) false).map Grid.toRows)
private def box10541_15_gram19_left : Option (Grid 12) := box10541_15_gram19_leftRows.map Grid.ofRows
private theorem box10541_15_gram19_left_eq : splitChild? row10541Orientation.signs box10541_15_gram19_run0 0 0 3 6 (97309804089540) false = box10541_15_gram19_left := by decide +kernel

private def box10541_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram19_run0 0 0 3 6 (97309804089540) true).map Grid.toRows)
private def box10541_15_gram19_right : Option (Grid 12) := box10541_15_gram19_rightRows.map Grid.ofRows
private theorem box10541_15_gram19_right_eq : splitChild? row10541Orientation.signs box10541_15_gram19_run0 0 0 3 6 (97309804089540) true = box10541_15_gram19_right := by decide +kernel

private def box10541_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram19_left.bind (run row10541Orientation.signs 5 0x74304380803181434380))).map Grid.toRows)
private def box10541_15_gram20_run0 : Option (Grid 12) := box10541_15_gram20_run0Rows.map Grid.ofRows
private theorem box10541_15_gram20_run0_eq : (box10541_15_gram19_left.bind (run row10541Orientation.signs 5 0x74304380803181434380)) = box10541_15_gram20_run0 := by decide +kernel

private theorem box10541_15_gram20_run : box10541_15_gram19_left.bind (run row10541Orientation.signs 5 0x74304380803181434380) = box10541_15_gram20_run0 :=
  box10541_15_gram20_run0_eq

private def box10541_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram20_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box10541_15_gram20_left : Option (Grid 12) := box10541_15_gram20_leftRows.map Grid.ofRows
private theorem box10541_15_gram20_left_eq : splitChild? row10541Orientation.signs box10541_15_gram20_run0 0 0 4 6 (-187221046937460) false = box10541_15_gram20_left := by decide +kernel

private def box10541_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram20_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box10541_15_gram20_right : Option (Grid 12) := box10541_15_gram20_rightRows.map Grid.ofRows
private theorem box10541_15_gram20_right_eq : splitChild? row10541Orientation.signs box10541_15_gram20_run0 0 0 4 6 (-187221046937460) true = box10541_15_gram20_right := by decide +kernel

private def box10541_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram20_left.bind (run row10541Orientation.signs 5 0x964393a4a9649364a643))).map Grid.toRows)
private def box10541_15_gram21_run0 : Option (Grid 12) := box10541_15_gram21_run0Rows.map Grid.ofRows
private theorem box10541_15_gram21_run0_eq : (box10541_15_gram20_left.bind (run row10541Orientation.signs 5 0x964393a4a9649364a643)) = box10541_15_gram21_run0 := by decide +kernel

private theorem box10541_15_gram21_run : box10541_15_gram20_left.bind (run row10541Orientation.signs 5 0x964393a4a9649364a643) = box10541_15_gram21_run0 :=
  box10541_15_gram21_run0_eq

def box10541_15_gram21 : Tree 12 := .close 5 0x964393a4a9649364a643
private theorem box10541_15_gram21_checked : box10541_15_gram21.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram21_run (by decide +kernel)

private def box10541_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram20_right.bind (run row10541Orientation.signs 4 0x4396937697649364))).map Grid.toRows)
private def box10541_15_gram22_run0 : Option (Grid 12) := box10541_15_gram22_run0Rows.map Grid.ofRows
private theorem box10541_15_gram22_run0_eq : (box10541_15_gram20_right.bind (run row10541Orientation.signs 4 0x4396937697649364)) = box10541_15_gram22_run0 := by decide +kernel

private theorem box10541_15_gram22_run : box10541_15_gram20_right.bind (run row10541Orientation.signs 4 0x4396937697649364) = box10541_15_gram22_run0 :=
  box10541_15_gram22_run0_eq

def box10541_15_gram22 : Tree 12 := .close 4 0x4396937697649364
private theorem box10541_15_gram22_checked : box10541_15_gram22.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram22_run (by decide +kernel)

def box10541_15_gram20 : Tree 12 := .split 5 0x74304380803181434380 4 6 (-187221046937460) box10541_15_gram21 box10541_15_gram22
private theorem box10541_15_gram20_checked : box10541_15_gram20.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram20_run box10541_15_gram20_left_eq box10541_15_gram20_right_eq box10541_15_gram21_checked box10541_15_gram22_checked

private def box10541_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram19_right.bind (run row10541Orientation.signs 4 0x7430726370634380))).map Grid.toRows)
private def box10541_15_gram23_run0 : Option (Grid 12) := box10541_15_gram23_run0Rows.map Grid.ofRows
private theorem box10541_15_gram23_run0_eq : (box10541_15_gram19_right.bind (run row10541Orientation.signs 4 0x7430726370634380)) = box10541_15_gram23_run0 := by decide +kernel

private theorem box10541_15_gram23_run : box10541_15_gram19_right.bind (run row10541Orientation.signs 4 0x7430726370634380) = box10541_15_gram23_run0 :=
  box10541_15_gram23_run0_eq

private def box10541_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram23_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box10541_15_gram23_left : Option (Grid 12) := box10541_15_gram23_leftRows.map Grid.ofRows
private theorem box10541_15_gram23_left_eq : splitChild? row10541Orientation.signs box10541_15_gram23_run0 0 0 4 6 (-187221046937460) false = box10541_15_gram23_left := by decide +kernel

private def box10541_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram23_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box10541_15_gram23_right : Option (Grid 12) := box10541_15_gram23_rightRows.map Grid.ofRows
private theorem box10541_15_gram23_right_eq : splitChild? row10541Orientation.signs box10541_15_gram23_run0 0 0 4 6 (-187221046937460) true = box10541_15_gram23_right := by decide +kernel

private def box10541_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram23_left.bind (run row10541Orientation.signs 12 0x926393629271213072633240429692719764214074964276))).map Grid.toRows)
private def box10541_15_gram24_run0 : Option (Grid 12) := box10541_15_gram24_run0Rows.map Grid.ofRows
private theorem box10541_15_gram24_run0_eq : (box10541_15_gram23_left.bind (run row10541Orientation.signs 12 0x926393629271213072633240429692719764214074964276)) = box10541_15_gram24_run0 := by decide +kernel

private theorem box10541_15_gram24_run : box10541_15_gram23_left.bind (run row10541Orientation.signs 12 0x926393629271213072633240429692719764214074964276) = box10541_15_gram24_run0 :=
  box10541_15_gram24_run0_eq

def box10541_15_gram24 : Tree 12 := .close 12 0x926393629271213072633240429692719764214074964276
private theorem box10541_15_gram24_checked : box10541_15_gram24.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram24_run (by decide +kernel)

private def box10541_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram23_right.bind (run row10541Orientation.signs 5 0x63949364937697647463))).map Grid.toRows)
private def box10541_15_gram25_run0 : Option (Grid 12) := box10541_15_gram25_run0Rows.map Grid.ofRows
private theorem box10541_15_gram25_run0_eq : (box10541_15_gram23_right.bind (run row10541Orientation.signs 5 0x63949364937697647463)) = box10541_15_gram25_run0 := by decide +kernel

private theorem box10541_15_gram25_run : box10541_15_gram23_right.bind (run row10541Orientation.signs 5 0x63949364937697647463) = box10541_15_gram25_run0 :=
  box10541_15_gram25_run0_eq

def box10541_15_gram25 : Tree 12 := .close 5 0x63949364937697647463
private theorem box10541_15_gram25_checked : box10541_15_gram25.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram25_run (by decide +kernel)

def box10541_15_gram23 : Tree 12 := .split 4 0x7430726370634380 4 6 (-187221046937460) box10541_15_gram24 box10541_15_gram25
private theorem box10541_15_gram23_checked : box10541_15_gram23.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram23_run box10541_15_gram23_left_eq box10541_15_gram23_right_eq box10541_15_gram24_checked box10541_15_gram25_checked

def box10541_15_gram19 : Tree 12 := .split 5 0x80434380408380439341 3 6 (97309804089540) box10541_15_gram20 box10541_15_gram23
private theorem box10541_15_gram19_checked : box10541_15_gram19.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram19_run box10541_15_gram19_left_eq box10541_15_gram19_right_eq box10541_15_gram20_checked box10541_15_gram23_checked

private def box10541_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram18_right.bind (run row10541Orientation.signs 2 0x90414031))).map Grid.toRows)
private def box10541_15_gram26_run0 : Option (Grid 12) := box10541_15_gram26_run0Rows.map Grid.ofRows
private theorem box10541_15_gram26_run0_eq : (box10541_15_gram18_right.bind (run row10541Orientation.signs 2 0x90414031)) = box10541_15_gram26_run0 := by decide +kernel

private theorem box10541_15_gram26_run : box10541_15_gram18_right.bind (run row10541Orientation.signs 2 0x90414031) = box10541_15_gram26_run0 :=
  box10541_15_gram26_run0_eq

private def box10541_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram26_run0 0 0 3 6 (97309804089540) false).map Grid.toRows)
private def box10541_15_gram26_left : Option (Grid 12) := box10541_15_gram26_leftRows.map Grid.ofRows
private theorem box10541_15_gram26_left_eq : splitChild? row10541Orientation.signs box10541_15_gram26_run0 0 0 3 6 (97309804089540) false = box10541_15_gram26_left := by decide +kernel

private def box10541_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram26_run0 0 0 3 6 (97309804089540) true).map Grid.toRows)
private def box10541_15_gram26_right : Option (Grid 12) := box10541_15_gram26_rightRows.map Grid.ofRows
private theorem box10541_15_gram26_right_eq : splitChild? row10541Orientation.signs box10541_15_gram26_run0 0 0 3 6 (97309804089540) true = box10541_15_gram26_right := by decide +kernel

private def box10541_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram26_left.bind (run row10541Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box10541_15_gram27_run0 : Option (Grid 12) := box10541_15_gram27_run0Rows.map Grid.ofRows
private theorem box10541_15_gram27_run0_eq : (box10541_15_gram26_left.bind (run row10541Orientation.signs 2 0x86737263)) = box10541_15_gram27_run0 := by decide +kernel

private theorem box10541_15_gram27_run : box10541_15_gram26_left.bind (run row10541Orientation.signs 2 0x86737263) = box10541_15_gram27_run0 :=
  box10541_15_gram27_run0_eq

private def box10541_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram27_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box10541_15_gram27_left : Option (Grid 12) := box10541_15_gram27_leftRows.map Grid.ofRows
private theorem box10541_15_gram27_left_eq : splitChild? row10541Orientation.signs box10541_15_gram27_run0 0 0 4 6 (-187221046937460) false = box10541_15_gram27_left := by decide +kernel

private def box10541_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram27_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box10541_15_gram27_right : Option (Grid 12) := box10541_15_gram27_rightRows.map Grid.ofRows
private theorem box10541_15_gram27_right_eq : splitChild? row10541Orientation.signs box10541_15_gram27_run0 0 0 4 6 (-187221046937460) true = box10541_15_gram27_right := by decide +kernel

private def box10541_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram27_left.bind (run row10541Orientation.signs 10 0x42969271937697647430a0417496a194a964a643))).map Grid.toRows)
private def box10541_15_gram28_run0 : Option (Grid 12) := box10541_15_gram28_run0Rows.map Grid.ofRows
private theorem box10541_15_gram28_run0_eq : (box10541_15_gram27_left.bind (run row10541Orientation.signs 10 0x42969271937697647430a0417496a194a964a643)) = box10541_15_gram28_run0 := by decide +kernel

private theorem box10541_15_gram28_run : box10541_15_gram27_left.bind (run row10541Orientation.signs 10 0x42969271937697647430a0417496a194a964a643) = box10541_15_gram28_run0 :=
  box10541_15_gram28_run0_eq

private def box10541_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram28_run0 0 0 3 4 (89080867581354) false).map Grid.toRows)
private def box10541_15_gram28_left : Option (Grid 12) := box10541_15_gram28_leftRows.map Grid.ofRows
private theorem box10541_15_gram28_left_eq : splitChild? row10541Orientation.signs box10541_15_gram28_run0 0 0 3 4 (89080867581354) false = box10541_15_gram28_left := by decide +kernel

private def box10541_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram28_run0 0 0 3 4 (89080867581354) true).map Grid.toRows)
private def box10541_15_gram28_right : Option (Grid 12) := box10541_15_gram28_rightRows.map Grid.ofRows
private theorem box10541_15_gram28_right_eq : splitChild? row10541Orientation.signs box10541_15_gram28_run0 0 0 3 4 (89080867581354) true = box10541_15_gram28_right := by decide +kernel

private def box10541_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram28_left.bind (run row10541Orientation.signs 11 0x32969384927198313240213072634263814340313240))).map Grid.toRows)
private def box10541_15_gram29_run0 : Option (Grid 12) := box10541_15_gram29_run0Rows.map Grid.ofRows
private theorem box10541_15_gram29_run0_eq : (box10541_15_gram28_left.bind (run row10541Orientation.signs 11 0x32969384927198313240213072634263814340313240)) = box10541_15_gram29_run0 := by decide +kernel

private theorem box10541_15_gram29_run : box10541_15_gram28_left.bind (run row10541Orientation.signs 11 0x32969384927198313240213072634263814340313240) = box10541_15_gram29_run0 :=
  box10541_15_gram29_run0_eq

def box10541_15_gram29 : Tree 12 := .close 11 0x32969384927198313240213072634263814340313240
private theorem box10541_15_gram29_checked : box10541_15_gram29.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram29_run (by decide +kernel)

private def box10541_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram28_right.bind (run row10541Orientation.signs 17 0x92639362927132402130938472634263983142a03240937697648143a04340317430))).map Grid.toRows)
private def box10541_15_gram30_run0 : Option (Grid 12) := box10541_15_gram30_run0Rows.map Grid.ofRows
private theorem box10541_15_gram30_run0_eq : (box10541_15_gram28_right.bind (run row10541Orientation.signs 17 0x92639362927132402130938472634263983142a03240937697648143a04340317430)) = box10541_15_gram30_run0 := by decide +kernel

private theorem box10541_15_gram30_run : box10541_15_gram28_right.bind (run row10541Orientation.signs 17 0x92639362927132402130938472634263983142a03240937697648143a04340317430) = box10541_15_gram30_run0 :=
  box10541_15_gram30_run0_eq

def box10541_15_gram30 : Tree 12 := .close 17 0x92639362927132402130938472634263983142a03240937697648143a04340317430
private theorem box10541_15_gram30_checked : box10541_15_gram30.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram30_run (by decide +kernel)

def box10541_15_gram28 : Tree 12 := .split 10 0x42969271937697647430a0417496a194a964a643 3 4 (89080867581354) box10541_15_gram29 box10541_15_gram30
private theorem box10541_15_gram28_checked : box10541_15_gram28.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram28_run box10541_15_gram28_left_eq box10541_15_gram28_right_eq box10541_15_gram29_checked box10541_15_gram30_checked

private def box10541_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram27_right.bind (run row10541Orientation.signs 26 0x9043906292314031213043966394938493649362324042969271213097647263326074307063604360a88694a04198a4a194a964))).map Grid.toRows)
private def box10541_15_gram31_run0 : Option (Grid 12) := box10541_15_gram31_run0Rows.map Grid.ofRows
private theorem box10541_15_gram31_run0_eq : (box10541_15_gram27_right.bind (run row10541Orientation.signs 26 0x9043906292314031213043966394938493649362324042969271213097647263326074307063604360a88694a04198a4a194a964)) = box10541_15_gram31_run0 := by decide +kernel

private theorem box10541_15_gram31_run : box10541_15_gram27_right.bind (run row10541Orientation.signs 26 0x9043906292314031213043966394938493649362324042969271213097647263326074307063604360a88694a04198a4a194a964) = box10541_15_gram31_run0 :=
  box10541_15_gram31_run0_eq

def box10541_15_gram31 : Tree 12 := .close 26 0x9043906292314031213043966394938493649362324042969271213097647263326074307063604360a88694a04198a4a194a964
private theorem box10541_15_gram31_checked : box10541_15_gram31.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram31_run (by decide +kernel)

def box10541_15_gram27 : Tree 12 := .split 2 0x86737263 4 6 (-187221046937460) box10541_15_gram28 box10541_15_gram31
private theorem box10541_15_gram27_checked : box10541_15_gram27.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram27_run box10541_15_gram27_left_eq box10541_15_gram27_right_eq box10541_15_gram28_checked box10541_15_gram31_checked

private def box10541_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram26_right.bind (run row10541Orientation.signs 4 0x7430726342637063))).map Grid.toRows)
private def box10541_15_gram32_run0 : Option (Grid 12) := box10541_15_gram32_run0Rows.map Grid.ofRows
private theorem box10541_15_gram32_run0_eq : (box10541_15_gram26_right.bind (run row10541Orientation.signs 4 0x7430726342637063)) = box10541_15_gram32_run0 := by decide +kernel

private theorem box10541_15_gram32_run : box10541_15_gram26_right.bind (run row10541Orientation.signs 4 0x7430726342637063) = box10541_15_gram32_run0 :=
  box10541_15_gram32_run0_eq

private def box10541_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram32_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box10541_15_gram32_left : Option (Grid 12) := box10541_15_gram32_leftRows.map Grid.ofRows
private theorem box10541_15_gram32_left_eq : splitChild? row10541Orientation.signs box10541_15_gram32_run0 0 0 4 6 (-187221046937460) false = box10541_15_gram32_left := by decide +kernel

private def box10541_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram32_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box10541_15_gram32_right : Option (Grid 12) := box10541_15_gram32_rightRows.map Grid.ofRows
private theorem box10541_15_gram32_right_eq : splitChild? row10541Orientation.signs box10541_15_gram32_run0 0 0 4 6 (-187221046937460) true = box10541_15_gram32_right := by decide +kernel

private def box10541_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram32_left.bind (run row10541Orientation.signs 25 0x3296938492439362927198a032402130429692747263426390626032324042969271214042769764a0417496a194a964a643))).map Grid.toRows)
private def box10541_15_gram33_run0 : Option (Grid 12) := box10541_15_gram33_run0Rows.map Grid.ofRows
private theorem box10541_15_gram33_run0_eq : (box10541_15_gram32_left.bind (run row10541Orientation.signs 25 0x3296938492439362927198a032402130429692747263426390626032324042969271214042769764a0417496a194a964a643)) = box10541_15_gram33_run0 := by decide +kernel

private theorem box10541_15_gram33_run : box10541_15_gram32_left.bind (run row10541Orientation.signs 25 0x3296938492439362927198a032402130429692747263426390626032324042969271214042769764a0417496a194a964a643) = box10541_15_gram33_run0 :=
  box10541_15_gram33_run0_eq

def box10541_15_gram33 : Tree 12 := .close 25 0x3296938492439362927198a032402130429692747263426390626032324042969271214042769764a0417496a194a964a643
private theorem box10541_15_gram33_checked : box10541_15_gram33.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram33_run (by decide +kernel)

private def box10541_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram32_right.bind (run row10541Orientation.signs 24 0x90849062923198a0934021306094936290626032927132402130726342633240429690849271a04198a4a194a9649764))).map Grid.toRows)
private def box10541_15_gram34_run0 : Option (Grid 12) := box10541_15_gram34_run0Rows.map Grid.ofRows
private theorem box10541_15_gram34_run0_eq : (box10541_15_gram32_right.bind (run row10541Orientation.signs 24 0x90849062923198a0934021306094936290626032927132402130726342633240429690849271a04198a4a194a9649764)) = box10541_15_gram34_run0 := by decide +kernel

private theorem box10541_15_gram34_run : box10541_15_gram32_right.bind (run row10541Orientation.signs 24 0x90849062923198a0934021306094936290626032927132402130726342633240429690849271a04198a4a194a9649764) = box10541_15_gram34_run0 :=
  box10541_15_gram34_run0_eq

def box10541_15_gram34 : Tree 12 := .close 24 0x90849062923198a0934021306094936290626032927132402130726342633240429690849271a04198a4a194a9649764
private theorem box10541_15_gram34_checked : box10541_15_gram34.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram34_run (by decide +kernel)

def box10541_15_gram32 : Tree 12 := .split 4 0x7430726342637063 4 6 (-187221046937460) box10541_15_gram33 box10541_15_gram34
private theorem box10541_15_gram32_checked : box10541_15_gram32.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram32_run box10541_15_gram32_left_eq box10541_15_gram32_right_eq box10541_15_gram33_checked box10541_15_gram34_checked

def box10541_15_gram26 : Tree 12 := .split 2 0x90414031 3 6 (97309804089540) box10541_15_gram27 box10541_15_gram32
private theorem box10541_15_gram26_checked : box10541_15_gram26.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram26_run box10541_15_gram26_left_eq box10541_15_gram26_right_eq box10541_15_gram27_checked box10541_15_gram32_checked

def box10541_15_gram18 : Tree 12 := .split 1 0xa694 3 4 (77154851588062) box10541_15_gram19 box10541_15_gram26
private theorem box10541_15_gram18_checked : box10541_15_gram18.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram18_run box10541_15_gram18_left_eq box10541_15_gram18_right_eq box10541_15_gram19_checked box10541_15_gram26_checked

private theorem box10541_15_gram35_run : box10541_15_gram17_right.bind (run row10541Orientation.signs 0 0x0) = box10541_15_gram17_right :=
  run_from_zero row10541Orientation.signs 0 box10541_15_gram17_right

private def box10541_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram17_right 0 0 3 4 (77154851588062) false).map Grid.toRows)
private def box10541_15_gram35_left : Option (Grid 12) := box10541_15_gram35_leftRows.map Grid.ofRows
private theorem box10541_15_gram35_left_eq : splitChild? row10541Orientation.signs box10541_15_gram17_right 0 0 3 4 (77154851588062) false = box10541_15_gram35_left := by decide +kernel

private def box10541_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram17_right 0 0 3 4 (77154851588062) true).map Grid.toRows)
private def box10541_15_gram35_right : Option (Grid 12) := box10541_15_gram35_rightRows.map Grid.ofRows
private theorem box10541_15_gram35_right_eq : splitChild? row10541Orientation.signs box10541_15_gram17_right 0 0 3 4 (77154851588062) true = box10541_15_gram35_right := by decide +kernel

private def box10541_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram35_left.bind (run row10541Orientation.signs 27 0x926393629231934032404210429663949084936290629871927197616130213097647263326074307063814360434380408380439341))).map Grid.toRows)
private def box10541_15_gram36_run0 : Option (Grid 12) := box10541_15_gram36_run0Rows.map Grid.ofRows
private theorem box10541_15_gram36_run0_eq : (box10541_15_gram35_left.bind (run row10541Orientation.signs 27 0x926393629231934032404210429663949084936290629871927197616130213097647263326074307063814360434380408380439341)) = box10541_15_gram36_run0 := by decide +kernel

private theorem box10541_15_gram36_run : box10541_15_gram35_left.bind (run row10541Orientation.signs 27 0x926393629231934032404210429663949084936290629871927197616130213097647263326074307063814360434380408380439341) = box10541_15_gram36_run0 :=
  box10541_15_gram36_run0_eq

def box10541_15_gram36 : Tree 12 := .close 27 0x926393629231934032404210429663949084936290629871927197616130213097647263326074307063814360434380408380439341
private theorem box10541_15_gram36_checked : box10541_15_gram36.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram36_run (by decide +kernel)

private def box10541_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram35_right.bind (run row10541Orientation.signs 3 0x743081434031))).map Grid.toRows)
private def box10541_15_gram37_run0 : Option (Grid 12) := box10541_15_gram37_run0Rows.map Grid.ofRows
private theorem box10541_15_gram37_run0_eq : (box10541_15_gram35_right.bind (run row10541Orientation.signs 3 0x743081434031)) = box10541_15_gram37_run0 := by decide +kernel

private theorem box10541_15_gram37_run : box10541_15_gram35_right.bind (run row10541Orientation.signs 3 0x743081434031) = box10541_15_gram37_run0 :=
  box10541_15_gram37_run0_eq

private def box10541_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram37_run0 0 0 3 6 (97309804089540) false).map Grid.toRows)
private def box10541_15_gram37_left : Option (Grid 12) := box10541_15_gram37_leftRows.map Grid.ofRows
private theorem box10541_15_gram37_left_eq : splitChild? row10541Orientation.signs box10541_15_gram37_run0 0 0 3 6 (97309804089540) false = box10541_15_gram37_left := by decide +kernel

private def box10541_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram37_run0 0 0 3 6 (97309804089540) true).map Grid.toRows)
private def box10541_15_gram37_right : Option (Grid 12) := box10541_15_gram37_rightRows.map Grid.ofRows
private theorem box10541_15_gram37_right_eq : splitChild? row10541Orientation.signs box10541_15_gram37_run0 0 0 3 6 (97309804089540) true = box10541_15_gram37_right := by decide +kernel

private def box10541_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram37_left.bind (run row10541Orientation.signs 17 0x93849364649393629271983121309376938472639871976132606130976474636043))).map Grid.toRows)
private def box10541_15_gram38_run0 : Option (Grid 12) := box10541_15_gram38_run0Rows.map Grid.ofRows
private theorem box10541_15_gram38_run0_eq : (box10541_15_gram37_left.bind (run row10541Orientation.signs 17 0x93849364649393629271983121309376938472639871976132606130976474636043)) = box10541_15_gram38_run0 := by decide +kernel

private theorem box10541_15_gram38_run : box10541_15_gram37_left.bind (run row10541Orientation.signs 17 0x93849364649393629271983121309376938472639871976132606130976474636043) = box10541_15_gram38_run0 :=
  box10541_15_gram38_run0_eq

def box10541_15_gram38 : Tree 12 := .close 17 0x93849364649393629271983121309376938472639871976132606130976474636043
private theorem box10541_15_gram38_checked : box10541_15_gram38.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram38_run (by decide +kernel)

private def box10541_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram37_right.bind (run row10541Orientation.signs 17 0x84909840809490849062927198312130937672639761326061309764604360737463))).map Grid.toRows)
private def box10541_15_gram39_run0 : Option (Grid 12) := box10541_15_gram39_run0Rows.map Grid.ofRows
private theorem box10541_15_gram39_run0_eq : (box10541_15_gram37_right.bind (run row10541Orientation.signs 17 0x84909840809490849062927198312130937672639761326061309764604360737463)) = box10541_15_gram39_run0 := by decide +kernel

private theorem box10541_15_gram39_run : box10541_15_gram37_right.bind (run row10541Orientation.signs 17 0x84909840809490849062927198312130937672639761326061309764604360737463) = box10541_15_gram39_run0 :=
  box10541_15_gram39_run0_eq

def box10541_15_gram39 : Tree 12 := .close 17 0x84909840809490849062927198312130937672639761326061309764604360737463
private theorem box10541_15_gram39_checked : box10541_15_gram39.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram39_run (by decide +kernel)

def box10541_15_gram37 : Tree 12 := .split 3 0x743081434031 3 6 (97309804089540) box10541_15_gram38 box10541_15_gram39
private theorem box10541_15_gram37_checked : box10541_15_gram37.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram37_run box10541_15_gram37_left_eq box10541_15_gram37_right_eq box10541_15_gram38_checked box10541_15_gram39_checked

def box10541_15_gram35 : Tree 12 := .split 0 0x0 3 4 (77154851588062) box10541_15_gram36 box10541_15_gram37
private theorem box10541_15_gram35_checked : box10541_15_gram35.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram35_run box10541_15_gram35_left_eq box10541_15_gram35_right_eq box10541_15_gram36_checked box10541_15_gram37_checked

def box10541_15_gram17 : Tree 12 := .split 0 0x0 4 6 (-164743236225480) box10541_15_gram18 box10541_15_gram35
private theorem box10541_15_gram17_checked : box10541_15_gram17.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram17_run box10541_15_gram17_left_eq box10541_15_gram17_right_eq box10541_15_gram18_checked box10541_15_gram35_checked

def box10541_15_gram3 : Tree 12 := .split 7 0x4380403143804031438093414031 3 6 (74831993377561) box10541_15_gram4 box10541_15_gram17
private theorem box10541_15_gram3_checked : box10541_15_gram3.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram3_run box10541_15_gram3_left_eq box10541_15_gram3_right_eq box10541_15_gram4_checked box10541_15_gram17_checked

private def box10541_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram2_right.bind (run row10541Orientation.signs 32 0x72a89384214342a0a84082403240a042423142a02130a0438043a042423132402130431042a03240a0424231403142a032402130a042823142313240213043104231403132408230213043108143a043804342314031324043104210403143104031431042a34031))).map Grid.toRows)
private def box10541_15_gram40_run0 : Option (Grid 12) := box10541_15_gram40_run0Rows.map Grid.ofRows
private theorem box10541_15_gram40_run0_eq : (box10541_15_gram2_right.bind (run row10541Orientation.signs 32 0x72a89384214342a0a84082403240a042423142a02130a0438043a042423132402130431042a03240a0424231403142a032402130a042823142313240213043104231403132408230213043108143a043804342314031324043104210403143104031431042a34031)) = box10541_15_gram40_run0 := by decide +kernel

private def box10541_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram40_run0.bind (run row10541Orientation.signs 20 0x72a89384214342a0a84082403240a042423142a02130a0438043a042423132402130431042a03240))).map Grid.toRows)
private def box10541_15_gram40_run32 : Option (Grid 12) := box10541_15_gram40_run32Rows.map Grid.ofRows
private theorem box10541_15_gram40_run32_eq : (box10541_15_gram40_run0.bind (run row10541Orientation.signs 20 0x72a89384214342a0a84082403240a042423142a02130a0438043a042423132402130431042a03240)) = box10541_15_gram40_run32 := by decide +kernel

private theorem box10541_15_gram40_run : box10541_15_gram2_right.bind (run row10541Orientation.signs 52 0x72a89384214342a0a84082403240a042423142a02130a0438043a042423132402130431042a03240a0424231403142a032402130a042823142313240213043104231403132408230213043108143a043804342314031324043104210403143104031431042a34031) = box10541_15_gram40_run32 :=
  run_from_eq row10541Orientation.signs 32 20 0x72a89384214342a0a84082403240a042423142a02130a0438043a042423132402130431042a03240a0424231403142a032402130a042823142313240213043104231403132408230213043108143a043804342314031324043104210403143104031431042a34031 box10541_15_gram40_run0_eq (box10541_15_gram40_run32_eq)

private def box10541_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram40_run32 0 0 3 6 (74831993377561) false).map Grid.toRows)
private def box10541_15_gram40_left : Option (Grid 12) := box10541_15_gram40_leftRows.map Grid.ofRows
private theorem box10541_15_gram40_left_eq : splitChild? row10541Orientation.signs box10541_15_gram40_run32 0 0 3 6 (74831993377561) false = box10541_15_gram40_left := by decide +kernel

private def box10541_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram40_run32 0 0 3 6 (74831993377561) true).map Grid.toRows)
private def box10541_15_gram40_right : Option (Grid 12) := box10541_15_gram40_rightRows.map Grid.ofRows
private theorem box10541_15_gram40_right_eq : splitChild? row10541Orientation.signs box10541_15_gram40_run32 0 0 3 6 (74831993377561) true = box10541_15_gram40_right := by decide +kernel

private def box10541_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram40_left.bind (run row10541Orientation.signs 5 0x32969243936292712130))).map Grid.toRows)
private def box10541_15_gram41_run0 : Option (Grid 12) := box10541_15_gram41_run0Rows.map Grid.ofRows
private theorem box10541_15_gram41_run0_eq : (box10541_15_gram40_left.bind (run row10541Orientation.signs 5 0x32969243936292712130)) = box10541_15_gram41_run0 := by decide +kernel

private theorem box10541_15_gram41_run : box10541_15_gram40_left.bind (run row10541Orientation.signs 5 0x32969243936292712130) = box10541_15_gram41_run0 :=
  box10541_15_gram41_run0_eq

def box10541_15_gram41 : Tree 12 := .close 5 0x32969243936292712130
private theorem box10541_15_gram41_checked : box10541_15_gram41.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram41_run (by decide +kernel)

private def box10541_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram40_right.bind (run row10541Orientation.signs 19 0xa042423142a032402130431070837263a0424231403142a032402130a0429041423132402130))).map Grid.toRows)
private def box10541_15_gram42_run0 : Option (Grid 12) := box10541_15_gram42_run0Rows.map Grid.ofRows
private theorem box10541_15_gram42_run0_eq : (box10541_15_gram40_right.bind (run row10541Orientation.signs 19 0xa042423142a032402130431070837263a0424231403142a032402130a0429041423132402130)) = box10541_15_gram42_run0 := by decide +kernel

private theorem box10541_15_gram42_run : box10541_15_gram40_right.bind (run row10541Orientation.signs 19 0xa042423142a032402130431070837263a0424231403142a032402130a0429041423132402130) = box10541_15_gram42_run0 :=
  box10541_15_gram42_run0_eq

private def box10541_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram42_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box10541_15_gram42_left : Option (Grid 12) := box10541_15_gram42_leftRows.map Grid.ofRows
private theorem box10541_15_gram42_left_eq : splitChild? row10541Orientation.signs box10541_15_gram42_run0 0 0 4 6 (-164743236225480) false = box10541_15_gram42_left := by decide +kernel

private def box10541_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram42_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box10541_15_gram42_right : Option (Grid 12) := box10541_15_gram42_rightRows.map Grid.ofRows
private theorem box10541_15_gram42_right_eq : splitChild? row10541Orientation.signs box10541_15_gram42_run0 0 0 4 6 (-164743236225480) true = box10541_15_gram42_right := by decide +kernel

private def box10541_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram42_left.bind (run row10541Orientation.signs 25 0x32969384924393629271423198a042a0a84032402130a96497647263a64374a29062a04260329271423142a0324074302130))).map Grid.toRows)
private def box10541_15_gram43_run0 : Option (Grid 12) := box10541_15_gram43_run0Rows.map Grid.ofRows
private theorem box10541_15_gram43_run0_eq : (box10541_15_gram42_left.bind (run row10541Orientation.signs 25 0x32969384924393629271423198a042a0a84032402130a96497647263a64374a29062a04260329271423142a0324074302130)) = box10541_15_gram43_run0 := by decide +kernel

private theorem box10541_15_gram43_run : box10541_15_gram42_left.bind (run row10541Orientation.signs 25 0x32969384924393629271423198a042a0a84032402130a96497647263a64374a29062a04260329271423142a0324074302130) = box10541_15_gram43_run0 :=
  box10541_15_gram43_run0_eq

def box10541_15_gram43 : Tree 12 := .close 25 0x32969384924393629271423198a042a0a84032402130a96497647263a64374a29062a04260329271423142a0324074302130
private theorem box10541_15_gram43_checked : box10541_15_gram43.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram43_run (by decide +kernel)

private def box10541_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram42_right.bind (run row10541Orientation.signs 11 0x90849062987192719761614061309764604360327430))).map Grid.toRows)
private def box10541_15_gram44_run0 : Option (Grid 12) := box10541_15_gram44_run0Rows.map Grid.ofRows
private theorem box10541_15_gram44_run0_eq : (box10541_15_gram42_right.bind (run row10541Orientation.signs 11 0x90849062987192719761614061309764604360327430)) = box10541_15_gram44_run0 := by decide +kernel

private theorem box10541_15_gram44_run : box10541_15_gram42_right.bind (run row10541Orientation.signs 11 0x90849062987192719761614061309764604360327430) = box10541_15_gram44_run0 :=
  box10541_15_gram44_run0_eq

def box10541_15_gram44 : Tree 12 := .close 11 0x90849062987192719761614061309764604360327430
private theorem box10541_15_gram44_checked : box10541_15_gram44.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram44_run (by decide +kernel)

def box10541_15_gram42 : Tree 12 := .split 19 0xa042423142a032402130431070837263a0424231403142a032402130a0429041423132402130 4 6 (-164743236225480) box10541_15_gram43 box10541_15_gram44
private theorem box10541_15_gram42_checked : box10541_15_gram42.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram42_run box10541_15_gram42_left_eq box10541_15_gram42_right_eq box10541_15_gram43_checked box10541_15_gram44_checked

def box10541_15_gram40 : Tree 12 := .split 52 0x72a89384214342a0a84082403240a042423142a02130a0438043a042423132402130431042a03240a0424231403142a032402130a042823142313240213043104231403132408230213043108143a043804342314031324043104210403143104031431042a34031 3 6 (74831993377561) box10541_15_gram41 box10541_15_gram42
private theorem box10541_15_gram40_checked : box10541_15_gram40.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram40_run box10541_15_gram40_left_eq box10541_15_gram40_right_eq box10541_15_gram41_checked box10541_15_gram42_checked

def box10541_15_gram2 : Tree 12 := .split 4 0x4310403143804031 3 4 (101006883574646) box10541_15_gram3 box10541_15_gram40
private theorem box10541_15_gram2_checked : box10541_15_gram2.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram2_run box10541_15_gram2_left_eq box10541_15_gram2_right_eq box10541_15_gram3_checked box10541_15_gram40_checked

private def box10541_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram1_right.bind (run row10541Orientation.signs 5 0x43104031438061944031))).map Grid.toRows)
private def box10541_15_gram45_run0 : Option (Grid 12) := box10541_15_gram45_run0Rows.map Grid.ofRows
private theorem box10541_15_gram45_run0_eq : (box10541_15_gram1_right.bind (run row10541Orientation.signs 5 0x43104031438061944031)) = box10541_15_gram45_run0 := by decide +kernel

private theorem box10541_15_gram45_run : box10541_15_gram1_right.bind (run row10541Orientation.signs 5 0x43104031438061944031) = box10541_15_gram45_run0 :=
  box10541_15_gram45_run0_eq

private def box10541_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram45_run0 0 0 3 4 (101006883574646) false).map Grid.toRows)
private def box10541_15_gram45_left : Option (Grid 12) := box10541_15_gram45_leftRows.map Grid.ofRows
private theorem box10541_15_gram45_left_eq : splitChild? row10541Orientation.signs box10541_15_gram45_run0 0 0 3 4 (101006883574646) false = box10541_15_gram45_left := by decide +kernel

private def box10541_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram45_run0 0 0 3 4 (101006883574646) true).map Grid.toRows)
private def box10541_15_gram45_right : Option (Grid 12) := box10541_15_gram45_rightRows.map Grid.ofRows
private theorem box10541_15_gram45_right_eq : splitChild? row10541Orientation.signs box10541_15_gram45_run0 0 0 3 4 (101006883574646) true = box10541_15_gram45_right := by decide +kernel

private def box10541_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram45_left.bind (run row10541Orientation.signs 9 0x403143808143604340314380403143804031))).map Grid.toRows)
private def box10541_15_gram46_run0 : Option (Grid 12) := box10541_15_gram46_run0Rows.map Grid.ofRows
private theorem box10541_15_gram46_run0_eq : (box10541_15_gram45_left.bind (run row10541Orientation.signs 9 0x403143808143604340314380403143804031)) = box10541_15_gram46_run0 := by decide +kernel

private theorem box10541_15_gram46_run : box10541_15_gram45_left.bind (run row10541Orientation.signs 9 0x403143808143604340314380403143804031) = box10541_15_gram46_run0 :=
  box10541_15_gram46_run0_eq

private def box10541_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram46_run0 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box10541_15_gram46_left : Option (Grid 12) := box10541_15_gram46_leftRows.map Grid.ofRows
private theorem box10541_15_gram46_left_eq : splitChild? row10541Orientation.signs box10541_15_gram46_run0 0 0 4 6 (-74831993377562) false = box10541_15_gram46_left := by decide +kernel

private def box10541_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram46_run0 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box10541_15_gram46_right : Option (Grid 12) := box10541_15_gram46_rightRows.map Grid.ofRows
private theorem box10541_15_gram46_right_eq : splitChild? row10541Orientation.signs box10541_15_gram46_run0 0 0 4 6 (-74831993377562) true = box10541_15_gram46_right := by decide +kernel

private def box10541_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram46_left.bind (run row10541Orientation.signs 1 0x8694))).map Grid.toRows)
private def box10541_15_gram47_run0 : Option (Grid 12) := box10541_15_gram47_run0Rows.map Grid.ofRows
private theorem box10541_15_gram47_run0_eq : (box10541_15_gram46_left.bind (run row10541Orientation.signs 1 0x8694)) = box10541_15_gram47_run0 := by decide +kernel

private theorem box10541_15_gram47_run : box10541_15_gram46_left.bind (run row10541Orientation.signs 1 0x8694) = box10541_15_gram47_run0 :=
  box10541_15_gram47_run0_eq

private def box10541_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram47_run0 0 0 3 6 (74831993377561) false).map Grid.toRows)
private def box10541_15_gram47_left : Option (Grid 12) := box10541_15_gram47_leftRows.map Grid.ofRows
private theorem box10541_15_gram47_left_eq : splitChild? row10541Orientation.signs box10541_15_gram47_run0 0 0 3 6 (74831993377561) false = box10541_15_gram47_left := by decide +kernel

private def box10541_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram47_run0 0 0 3 6 (74831993377561) true).map Grid.toRows)
private def box10541_15_gram47_right : Option (Grid 12) := box10541_15_gram47_rightRows.map Grid.ofRows
private theorem box10541_15_gram47_right_eq : splitChild? row10541Orientation.signs box10541_15_gram47_run0 0 0 3 6 (74831993377561) true = box10541_15_gram47_right := by decide +kernel

private def box10541_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram47_left.bind (run row10541Orientation.signs 5 0x86418631618486736173))).map Grid.toRows)
private def box10541_15_gram48_run0 : Option (Grid 12) := box10541_15_gram48_run0Rows.map Grid.ofRows
private theorem box10541_15_gram48_run0_eq : (box10541_15_gram47_left.bind (run row10541Orientation.signs 5 0x86418631618486736173)) = box10541_15_gram48_run0 := by decide +kernel

private theorem box10541_15_gram48_run : box10541_15_gram47_left.bind (run row10541Orientation.signs 5 0x86418631618486736173) = box10541_15_gram48_run0 :=
  box10541_15_gram48_run0_eq

def box10541_15_gram48 : Tree 12 := .close 5 0x86418631618486736173
private theorem box10541_15_gram48_checked : box10541_15_gram48.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box10541_15_gram48_run (by decide +kernel)

private def box10541_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram47_right.bind (run row10541Orientation.signs 32 0x91639362916292619341923143216340213061203210426321639362927172619341603140314321213061203210618442632163863161302130421032106184216386316031213032106184216386316184863161848631213061843260613086736043))).map Grid.toRows)
private def box10541_15_gram49_run0 : Option (Grid 12) := box10541_15_gram49_run0Rows.map Grid.ofRows
private theorem box10541_15_gram49_run0_eq : (box10541_15_gram47_right.bind (run row10541Orientation.signs 32 0x91639362916292619341923143216340213061203210426321639362927172619341603140314321213061203210618442632163863161302130421032106184216386316031213032106184216386316184863161848631213061843260613086736043)) = box10541_15_gram49_run0 := by decide +kernel

private def box10541_15_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram49_run0.bind (run row10541Orientation.signs 18 0x916393629162926193419231432163402130612032104263216393629271726193416031))).map Grid.toRows)
private def box10541_15_gram49_run32 : Option (Grid 12) := box10541_15_gram49_run32Rows.map Grid.ofRows
private theorem box10541_15_gram49_run32_eq : (box10541_15_gram49_run0.bind (run row10541Orientation.signs 18 0x916393629162926193419231432163402130612032104263216393629271726193416031)) = box10541_15_gram49_run32 := by decide +kernel

private theorem box10541_15_gram49_run : box10541_15_gram47_right.bind (run row10541Orientation.signs 50 0x91639362916292619341923143216340213061203210426321639362927172619341603140314321213061203210618442632163863161302130421032106184216386316031213032106184216386316184863161848631213061843260613086736043) = box10541_15_gram49_run32 :=
  run_from_eq row10541Orientation.signs 32 18 0x91639362916292619341923143216340213061203210426321639362927172619341603140314321213061203210618442632163863161302130421032106184216386316031213032106184216386316184863161848631213061843260613086736043 box10541_15_gram49_run0_eq (box10541_15_gram49_run32_eq)

def box10541_15_gram49 : Tree 12 := .close 50 0x91639362916292619341923143216340213061203210426321639362927172619341603140314321213061203210618442632163863161302130421032106184216386316031213032106184216386316184863161848631213061843260613086736043
private theorem box10541_15_gram49_checked : box10541_15_gram49.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram49_run (by decide +kernel)

def box10541_15_gram47 : Tree 12 := .split 1 0x8694 3 6 (74831993377561) box10541_15_gram48 box10541_15_gram49
private theorem box10541_15_gram47_checked : box10541_15_gram47.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram47_run box10541_15_gram47_left_eq box10541_15_gram47_right_eq box10541_15_gram48_checked box10541_15_gram49_checked

private def box10541_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram46_right.bind (run row10541Orientation.signs 10 0x8164648343618641643186946194867361736340))).map Grid.toRows)
private def box10541_15_gram50_run0 : Option (Grid 12) := box10541_15_gram50_run0Rows.map Grid.ofRows
private theorem box10541_15_gram50_run0_eq : (box10541_15_gram46_right.bind (run row10541Orientation.signs 10 0x8164648343618641643186946194867361736340)) = box10541_15_gram50_run0 := by decide +kernel

private theorem box10541_15_gram50_run : box10541_15_gram46_right.bind (run row10541Orientation.signs 10 0x8164648343618641643186946194867361736340) = box10541_15_gram50_run0 :=
  box10541_15_gram50_run0_eq

def box10541_15_gram50 : Tree 12 := .close 10 0x8164648343618641643186946194867361736340
private theorem box10541_15_gram50_checked : box10541_15_gram50.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram50_run (by decide +kernel)

def box10541_15_gram46 : Tree 12 := .split 9 0x403143808143604340314380403143804031 4 6 (-74831993377562) box10541_15_gram47 box10541_15_gram50
private theorem box10541_15_gram46_checked : box10541_15_gram46.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram45_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram46_run box10541_15_gram46_left_eq box10541_15_gram46_right_eq box10541_15_gram47_checked box10541_15_gram50_checked

private def box10541_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_gram45_right.bind (run row10541Orientation.signs 23 0x43606340642063204310427672636043603242314031634032407430431042106043403143104031431042a34031))).map Grid.toRows)
private def box10541_15_gram51_run0 : Option (Grid 12) := box10541_15_gram51_run0Rows.map Grid.ofRows
private theorem box10541_15_gram51_run0_eq : (box10541_15_gram45_right.bind (run row10541Orientation.signs 23 0x43606340642063204310427672636043603242314031634032407430431042106043403143104031431042a34031)) = box10541_15_gram51_run0 := by decide +kernel

private theorem box10541_15_gram51_run : box10541_15_gram45_right.bind (run row10541Orientation.signs 23 0x43606340642063204310427672636043603242314031634032407430431042106043403143104031431042a34031) = box10541_15_gram51_run0 :=
  box10541_15_gram51_run0_eq

def box10541_15_gram51 : Tree 12 := .close 23 0x43606340642063204310427672636043603242314031634032407430431042106043403143104031431042a34031
private theorem box10541_15_gram51_checked : box10541_15_gram51.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box10541_15_gram51_run (by decide +kernel)

def box10541_15_gram45 : Tree 12 := .split 5 0x43104031438061944031 3 4 (101006883574646) box10541_15_gram46 box10541_15_gram51
private theorem box10541_15_gram45_checked : box10541_15_gram45.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box10541_15_gram45_run box10541_15_gram45_left_eq box10541_15_gram45_right_eq box10541_15_gram46_checked box10541_15_gram51_checked

def box10541_15_gram1 : Tree 12 := .split 0 0x0 4 6 (-119787614801521) box10541_15_gram2 box10541_15_gram45
theorem box10541_15_gram1_checked : box10541_15_gram1.checkToFrom row10541Orientation.signs (fun _ => false) box10541_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box10541_15_gram1_run box10541_15_gram1_left_eq box10541_15_gram1_right_eq box10541_15_gram2_checked box10541_15_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
