module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box14.Bounds

/-! # Gram checks for row 12864 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12864_14_gram5_run : box12864_14_gram4_left.bind (run row12864Orientation.signs 0 0x0) = box12864_14_gram4_left :=
  run_from_zero row12864Orientation.signs 0 box12864_14_gram4_left

private def box12864_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram4_left 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box12864_14_gram5_left : Option (Grid 12) := box12864_14_gram5_leftRows.map Grid.ofRows
private theorem box12864_14_gram5_left_eq : splitChild? row12864Orientation.signs box12864_14_gram4_left 0 0 4 6 (-73916127129659) false = box12864_14_gram5_left := by decide +kernel

private def box12864_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram4_left 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box12864_14_gram5_right : Option (Grid 12) := box12864_14_gram5_rightRows.map Grid.ofRows
private theorem box12864_14_gram5_right_eq : splitChild? row12864Orientation.signs box12864_14_gram4_left 0 0 4 6 (-73916127129659) true = box12864_14_gram5_right := by decide +kernel

private def box12864_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram5_left.bind (run row12864Orientation.signs 1 0x63b4))).map Grid.toRows)
private def box12864_14_gram6_run0 : Option (Grid 12) := box12864_14_gram6_run0Rows.map Grid.ofRows
private theorem box12864_14_gram6_run0_eq : (box12864_14_gram5_left.bind (run row12864Orientation.signs 1 0x63b4)) = box12864_14_gram6_run0 := by decide +kernel

private theorem box12864_14_gram6_run : box12864_14_gram5_left.bind (run row12864Orientation.signs 1 0x63b4) = box12864_14_gram6_run0 :=
  box12864_14_gram6_run0_eq

private def box12864_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram6_run0 0 0 5 6 (65389824460505) false).map Grid.toRows)
private def box12864_14_gram6_left : Option (Grid 12) := box12864_14_gram6_leftRows.map Grid.ofRows
private theorem box12864_14_gram6_left_eq : splitChild? row12864Orientation.signs box12864_14_gram6_run0 0 0 5 6 (65389824460505) false = box12864_14_gram6_left := by decide +kernel

private def box12864_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram6_run0 0 0 5 6 (65389824460505) true).map Grid.toRows)
private def box12864_14_gram6_right : Option (Grid 12) := box12864_14_gram6_rightRows.map Grid.ofRows
private theorem box12864_14_gram6_right_eq : splitChild? row12864Orientation.signs box12864_14_gram6_run0 0 0 5 6 (65389824460505) true = box12864_14_gram6_right := by decide +kernel

private def box12864_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram6_left.bind (run row12864Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12864_14_gram7_run0 : Option (Grid 12) := box12864_14_gram7_run0Rows.map Grid.ofRows
private theorem box12864_14_gram7_run0_eq : (box12864_14_gram6_left.bind (run row12864Orientation.signs 1 0xb652)) = box12864_14_gram7_run0 := by decide +kernel

private theorem box12864_14_gram7_run : box12864_14_gram6_left.bind (run row12864Orientation.signs 1 0xb652) = box12864_14_gram7_run0 :=
  box12864_14_gram7_run0_eq

def box12864_14_gram7 : Tree 12 := .close 1 0xb652
private theorem box12864_14_gram7_checked : box12864_14_gram7.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box12864_14_gram7_run (by decide +kernel)

private def box12864_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram6_right.bind (run row12864Orientation.signs 5 0x91a28695b265a964a654))).map Grid.toRows)
private def box12864_14_gram8_run0 : Option (Grid 12) := box12864_14_gram8_run0Rows.map Grid.ofRows
private theorem box12864_14_gram8_run0_eq : (box12864_14_gram6_right.bind (run row12864Orientation.signs 5 0x91a28695b265a964a654)) = box12864_14_gram8_run0 := by decide +kernel

private theorem box12864_14_gram8_run : box12864_14_gram6_right.bind (run row12864Orientation.signs 5 0x91a28695b265a964a654) = box12864_14_gram8_run0 :=
  box12864_14_gram8_run0_eq

private def box12864_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram8_run0 0 0 4 6 (-96485009565134) false).map Grid.toRows)
private def box12864_14_gram8_left : Option (Grid 12) := box12864_14_gram8_leftRows.map Grid.ofRows
private theorem box12864_14_gram8_left_eq : splitChild? row12864Orientation.signs box12864_14_gram8_run0 0 0 4 6 (-96485009565134) false = box12864_14_gram8_left := by decide +kernel

private def box12864_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram8_run0 0 0 4 6 (-96485009565134) true).map Grid.toRows)
private def box12864_14_gram8_right : Option (Grid 12) := box12864_14_gram8_rightRows.map Grid.ofRows
private theorem box12864_14_gram8_right_eq : splitChild? row12864Orientation.signs box12864_14_gram8_run0 0 0 4 6 (-96485009565134) true = box12864_14_gram8_right := by decide +kernel

private def box12864_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram8_left.bind (run row12864Orientation.signs 30 0x5162615251322130321021b632b561b4b1645164b1a253622130321021b661b46194b164b1a291a22130321021a963b491a46194a964b3645364a654))).map Grid.toRows)
private def box12864_14_gram9_run0 : Option (Grid 12) := box12864_14_gram9_run0Rows.map Grid.ofRows
private theorem box12864_14_gram9_run0_eq : (box12864_14_gram8_left.bind (run row12864Orientation.signs 30 0x5162615251322130321021b632b561b4b1645164b1a253622130321021b661b46194b164b1a291a22130321021a963b491a46194a964b3645364a654)) = box12864_14_gram9_run0 := by decide +kernel

private theorem box12864_14_gram9_run : box12864_14_gram8_left.bind (run row12864Orientation.signs 30 0x5162615251322130321021b632b561b4b1645164b1a253622130321021b661b46194b164b1a291a22130321021a963b491a46194a964b3645364a654) = box12864_14_gram9_run0 :=
  box12864_14_gram9_run0_eq

def box12864_14_gram9 : Tree 12 := .close 30 0x5162615251322130321021b632b561b4b1645164b1a253622130321021b661b46194b164b1a291a22130321021a963b491a46194a964b3645364a654
private theorem box12864_14_gram9_checked : box12864_14_gram9.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box12864_14_gram9_run (by decide +kernel)

private theorem box12864_14_gram10_run : box12864_14_gram8_right.bind (run row12864Orientation.signs 0 0x0) = box12864_14_gram8_right :=
  run_from_zero row12864Orientation.signs 0 box12864_14_gram8_right

private def box12864_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram8_right 0 0 5 6 (83695555561403) false).map Grid.toRows)
private def box12864_14_gram10_left : Option (Grid 12) := box12864_14_gram10_leftRows.map Grid.ofRows
private theorem box12864_14_gram10_left_eq : splitChild? row12864Orientation.signs box12864_14_gram8_right 0 0 5 6 (83695555561403) false = box12864_14_gram10_left := by decide +kernel

private def box12864_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram8_right 0 0 5 6 (83695555561403) true).map Grid.toRows)
private def box12864_14_gram10_right : Option (Grid 12) := box12864_14_gram10_rightRows.map Grid.ofRows
private theorem box12864_14_gram10_right_eq : splitChild? row12864Orientation.signs box12864_14_gram8_right 0 0 5 6 (83695555561403) true = box12864_14_gram10_right := by decide +kernel

private def box12864_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram10_left.bind (run row12864Orientation.signs 12 0x91a2a964a671619491a2b952b052b465b265a9649564a654))).map Grid.toRows)
private def box12864_14_gram11_run0 : Option (Grid 12) := box12864_14_gram11_run0Rows.map Grid.ofRows
private theorem box12864_14_gram11_run0_eq : (box12864_14_gram10_left.bind (run row12864Orientation.signs 12 0x91a2a964a671619491a2b952b052b465b265a9649564a654)) = box12864_14_gram11_run0 := by decide +kernel

private theorem box12864_14_gram11_run : box12864_14_gram10_left.bind (run row12864Orientation.signs 12 0x91a2a964a671619491a2b952b052b465b265a9649564a654) = box12864_14_gram11_run0 :=
  box12864_14_gram11_run0_eq

private def box12864_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram11_run0 0 0 4 6 (-85200568347397) false).map Grid.toRows)
private def box12864_14_gram11_left : Option (Grid 12) := box12864_14_gram11_leftRows.map Grid.ofRows
private theorem box12864_14_gram11_left_eq : splitChild? row12864Orientation.signs box12864_14_gram11_run0 0 0 4 6 (-85200568347397) false = box12864_14_gram11_left := by decide +kernel

private def box12864_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram11_run0 0 0 4 6 (-85200568347397) true).map Grid.toRows)
private def box12864_14_gram11_right : Option (Grid 12) := box12864_14_gram11_rightRows.map Grid.ofRows
private theorem box12864_14_gram11_right_eq : splitChild? row12864Orientation.signs box12864_14_gram11_run0 0 0 4 6 (-85200568347397) true = box12864_14_gram11_right := by decide +kernel

private def box12864_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram11_left.bind (run row12864Orientation.signs 32 0x21b55164b183814343b2b3625162635261525142432184b02130321021b6426563b461b46194b164b043b1a291a25362b042403143212130321021a992b642b6a295b965b46542656194b964a9649564b36453645164a654))).map Grid.toRows)
private def box12864_14_gram12_run0 : Option (Grid 12) := box12864_14_gram12_run0Rows.map Grid.ofRows
private theorem box12864_14_gram12_run0_eq : (box12864_14_gram11_left.bind (run row12864Orientation.signs 32 0x21b55164b183814343b2b3625162635261525142432184b02130321021b6426563b461b46194b164b043b1a291a25362b042403143212130321021a992b642b6a295b965b46542656194b964a9649564b36453645164a654)) = box12864_14_gram12_run0 := by decide +kernel

private def box12864_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram12_run0.bind (run row12864Orientation.signs 12 0x21b55164b183814343b2b3625162635261525142432184b0))).map Grid.toRows)
private def box12864_14_gram12_run32 : Option (Grid 12) := box12864_14_gram12_run32Rows.map Grid.ofRows
private theorem box12864_14_gram12_run32_eq : (box12864_14_gram12_run0.bind (run row12864Orientation.signs 12 0x21b55164b183814343b2b3625162635261525142432184b0)) = box12864_14_gram12_run32 := by decide +kernel

private theorem box12864_14_gram12_run : box12864_14_gram11_left.bind (run row12864Orientation.signs 44 0x21b55164b183814343b2b3625162635261525142432184b02130321021b6426563b461b46194b164b043b1a291a25362b042403143212130321021a992b642b6a295b965b46542656194b964a9649564b36453645164a654) = box12864_14_gram12_run32 :=
  run_from_eq row12864Orientation.signs 32 12 0x21b55164b183814343b2b3625162635261525142432184b02130321021b6426563b461b46194b164b043b1a291a25362b042403143212130321021a992b642b6a295b965b46542656194b964a9649564b36453645164a654 box12864_14_gram12_run0_eq (box12864_14_gram12_run32_eq)

def box12864_14_gram12 : Tree 12 := .close 44 0x21b55164b183814343b2b3625162635261525142432184b02130321021b6426563b461b46194b164b043b1a291a25362b042403143212130321021a992b642b6a295b965b46542656194b964a9649564b36453645164a654
private theorem box12864_14_gram12_checked : box12864_14_gram12.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box12864_14_gram12_run (by decide +kernel)

private def box12864_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram11_right.bind (run row12864Orientation.signs 32 0xb29882b787b3b783b362635272a1726182312130321082b681b621b6a29563b4b164a1645362b162b34243212130321086b943b761a721b6a1946194b964b164916491a22130321021a961a792b642b6b965b4656194b964a9649564b3645364a654))).map Grid.toRows)
private def box12864_14_gram13_run0 : Option (Grid 12) := box12864_14_gram13_run0Rows.map Grid.ofRows
private theorem box12864_14_gram13_run0_eq : (box12864_14_gram11_right.bind (run row12864Orientation.signs 32 0xb29882b787b3b783b362635272a1726182312130321082b681b621b6a29563b4b164a1645362b162b34243212130321086b943b761a721b6a1946194b964b164916491a22130321021a961a792b642b6b965b4656194b964a9649564b3645364a654)) = box12864_14_gram13_run0 := by decide +kernel

private def box12864_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram13_run0.bind (run row12864Orientation.signs 17 0xb29882b787b3b783b362635272a1726182312130321082b681b621b6a29563b4b164))).map Grid.toRows)
private def box12864_14_gram13_run32 : Option (Grid 12) := box12864_14_gram13_run32Rows.map Grid.ofRows
private theorem box12864_14_gram13_run32_eq : (box12864_14_gram13_run0.bind (run row12864Orientation.signs 17 0xb29882b787b3b783b362635272a1726182312130321082b681b621b6a29563b4b164)) = box12864_14_gram13_run32 := by decide +kernel

private theorem box12864_14_gram13_run : box12864_14_gram11_right.bind (run row12864Orientation.signs 49 0xb29882b787b3b783b362635272a1726182312130321082b681b621b6a29563b4b164a1645362b162b34243212130321086b943b761a721b6a1946194b964b164916491a22130321021a961a792b642b6b965b4656194b964a9649564b3645364a654) = box12864_14_gram13_run32 :=
  run_from_eq row12864Orientation.signs 32 17 0xb29882b787b3b783b362635272a1726182312130321082b681b621b6a29563b4b164a1645362b162b34243212130321086b943b761a721b6a1946194b964b164916491a22130321021a961a792b642b6b965b4656194b964a9649564b3645364a654 box12864_14_gram13_run0_eq (box12864_14_gram13_run32_eq)

def box12864_14_gram13 : Tree 12 := .close 49 0xb29882b787b3b783b362635272a1726182312130321082b681b621b6a29563b4b164a1645362b162b34243212130321086b943b761a721b6a1946194b964b164916491a22130321021a961a792b642b6b965b4656194b964a9649564b3645364a654
private theorem box12864_14_gram13_checked : box12864_14_gram13.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box12864_14_gram13_run (by decide +kernel)

def box12864_14_gram11 : Tree 12 := .split 12 0x91a2a964a671619491a2b952b052b465b265a9649564a654 4 6 (-85200568347397) box12864_14_gram12 box12864_14_gram13
private theorem box12864_14_gram11_checked : box12864_14_gram11.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box12864_14_gram11_run box12864_14_gram11_left_eq box12864_14_gram11_right_eq box12864_14_gram12_checked box12864_14_gram13_checked

private def box12864_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram10_right.bind (run row12864Orientation.signs 3 0xb9879765b265))).map Grid.toRows)
private def box12864_14_gram14_run0 : Option (Grid 12) := box12864_14_gram14_run0Rows.map Grid.ofRows
private theorem box12864_14_gram14_run0_eq : (box12864_14_gram10_right.bind (run row12864Orientation.signs 3 0xb9879765b265)) = box12864_14_gram14_run0 := by decide +kernel

private theorem box12864_14_gram14_run : box12864_14_gram10_right.bind (run row12864Orientation.signs 3 0xb9879765b265) = box12864_14_gram14_run0 :=
  box12864_14_gram14_run0_eq

private def box12864_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram14_run0 0 0 4 6 (-85200568347397) false).map Grid.toRows)
private def box12864_14_gram14_left : Option (Grid 12) := box12864_14_gram14_leftRows.map Grid.ofRows
private theorem box12864_14_gram14_left_eq : splitChild? row12864Orientation.signs box12864_14_gram14_run0 0 0 4 6 (-85200568347397) false = box12864_14_gram14_left := by decide +kernel

private def box12864_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram14_run0 0 0 4 6 (-85200568347397) true).map Grid.toRows)
private def box12864_14_gram14_right : Option (Grid 12) := box12864_14_gram14_rightRows.map Grid.ofRows
private theorem box12864_14_gram14_right_eq : splitChild? row12864Orientation.signs box12864_14_gram14_run0 0 0 4 6 (-85200568347397) true = box12864_14_gram14_right := by decide +kernel

private def box12864_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram14_left.bind (run row12864Orientation.signs 9 0x53626352321021a992b6b964a9645364a654))).map Grid.toRows)
private def box12864_14_gram15_run0 : Option (Grid 12) := box12864_14_gram15_run0Rows.map Grid.ofRows
private theorem box12864_14_gram15_run0_eq : (box12864_14_gram14_left.bind (run row12864Orientation.signs 9 0x53626352321021a992b6b964a9645364a654)) = box12864_14_gram15_run0 := by decide +kernel

private theorem box12864_14_gram15_run : box12864_14_gram14_left.bind (run row12864Orientation.signs 9 0x53626352321021a992b6b964a9645364a654) = box12864_14_gram15_run0 :=
  box12864_14_gram15_run0_eq

def box12864_14_gram15 : Tree 12 := .close 9 0x53626352321021a992b6b964a9645364a654
private theorem box12864_14_gram15_checked : box12864_14_gram15.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box12864_14_gram15_run (by decide +kernel)

private def box12864_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram14_right.bind (run row12864Orientation.signs 25 0x32412130432032104265326563545362403143212130321021a943b792b642b6a295b965b4659265b964a96495645364a654))).map Grid.toRows)
private def box12864_14_gram16_run0 : Option (Grid 12) := box12864_14_gram16_run0Rows.map Grid.ofRows
private theorem box12864_14_gram16_run0_eq : (box12864_14_gram14_right.bind (run row12864Orientation.signs 25 0x32412130432032104265326563545362403143212130321021a943b792b642b6a295b965b4659265b964a96495645364a654)) = box12864_14_gram16_run0 := by decide +kernel

private theorem box12864_14_gram16_run : box12864_14_gram14_right.bind (run row12864Orientation.signs 25 0x32412130432032104265326563545362403143212130321021a943b792b642b6a295b965b4659265b964a96495645364a654) = box12864_14_gram16_run0 :=
  box12864_14_gram16_run0_eq

def box12864_14_gram16 : Tree 12 := .close 25 0x32412130432032104265326563545362403143212130321021a943b792b642b6a295b965b4659265b964a96495645364a654
private theorem box12864_14_gram16_checked : box12864_14_gram16.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box12864_14_gram16_run (by decide +kernel)

def box12864_14_gram14 : Tree 12 := .split 3 0xb9879765b265 4 6 (-85200568347397) box12864_14_gram15 box12864_14_gram16
private theorem box12864_14_gram14_checked : box12864_14_gram14.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box12864_14_gram14_run box12864_14_gram14_left_eq box12864_14_gram14_right_eq box12864_14_gram15_checked box12864_14_gram16_checked

def box12864_14_gram10 : Tree 12 := .split 0 0x0 5 6 (83695555561403) box12864_14_gram11 box12864_14_gram14
private theorem box12864_14_gram10_checked : box12864_14_gram10.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box12864_14_gram10_run box12864_14_gram10_left_eq box12864_14_gram10_right_eq box12864_14_gram11_checked box12864_14_gram14_checked

def box12864_14_gram8 : Tree 12 := .split 5 0x91a28695b265a964a654 4 6 (-96485009565134) box12864_14_gram9 box12864_14_gram10
private theorem box12864_14_gram8_checked : box12864_14_gram8.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box12864_14_gram8_run box12864_14_gram8_left_eq box12864_14_gram8_right_eq box12864_14_gram9_checked box12864_14_gram10_checked

def box12864_14_gram6 : Tree 12 := .split 1 0x63b4 5 6 (65389824460505) box12864_14_gram7 box12864_14_gram8
private theorem box12864_14_gram6_checked : box12864_14_gram6.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box12864_14_gram6_run box12864_14_gram6_left_eq box12864_14_gram6_right_eq box12864_14_gram7_checked box12864_14_gram8_checked

private theorem box12864_14_gram17_run : box12864_14_gram5_right.bind (run row12864Orientation.signs 0 0x0) = box12864_14_gram5_right :=
  run_from_zero row12864Orientation.signs 0 box12864_14_gram5_right

private def box12864_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram5_right 0 0 5 6 (65389824460505) false).map Grid.toRows)
private def box12864_14_gram17_left : Option (Grid 12) := box12864_14_gram17_leftRows.map Grid.ofRows
private theorem box12864_14_gram17_left_eq : splitChild? row12864Orientation.signs box12864_14_gram5_right 0 0 5 6 (65389824460505) false = box12864_14_gram17_left := by decide +kernel

private def box12864_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram5_right 0 0 5 6 (65389824460505) true).map Grid.toRows)
private def box12864_14_gram17_right : Option (Grid 12) := box12864_14_gram17_rightRows.map Grid.ofRows
private theorem box12864_14_gram17_right_eq : splitChild? row12864Orientation.signs box12864_14_gram5_right 0 0 5 6 (65389824460505) true = box12864_14_gram17_right := by decide +kernel

private def box12864_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram17_left.bind (run row12864Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12864_14_gram18_run0 : Option (Grid 12) := box12864_14_gram18_run0Rows.map Grid.ofRows
private theorem box12864_14_gram18_run0_eq : (box12864_14_gram17_left.bind (run row12864Orientation.signs 1 0xb652)) = box12864_14_gram18_run0 := by decide +kernel

private theorem box12864_14_gram18_run : box12864_14_gram17_left.bind (run row12864Orientation.signs 1 0xb652) = box12864_14_gram18_run0 :=
  box12864_14_gram18_run0_eq

def box12864_14_gram18 : Tree 12 := .close 1 0xb652
private theorem box12864_14_gram18_checked : box12864_14_gram18.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box12864_14_gram18_run (by decide +kernel)

private def box12864_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram17_right.bind (run row12864Orientation.signs 2 0xb1a2b265))).map Grid.toRows)
private def box12864_14_gram19_run0 : Option (Grid 12) := box12864_14_gram19_run0Rows.map Grid.ofRows
private theorem box12864_14_gram19_run0_eq : (box12864_14_gram17_right.bind (run row12864Orientation.signs 2 0xb1a2b265)) = box12864_14_gram19_run0 := by decide +kernel

private theorem box12864_14_gram19_run : box12864_14_gram17_right.bind (run row12864Orientation.signs 2 0xb1a2b265) = box12864_14_gram19_run0 :=
  box12864_14_gram19_run0_eq

private def box12864_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram19_run0 0 0 4 6 (-51347244694185) false).map Grid.toRows)
private def box12864_14_gram19_left : Option (Grid 12) := box12864_14_gram19_leftRows.map Grid.ofRows
private theorem box12864_14_gram19_left_eq : splitChild? row12864Orientation.signs box12864_14_gram19_run0 0 0 4 6 (-51347244694185) false = box12864_14_gram19_left := by decide +kernel

private def box12864_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram19_run0 0 0 4 6 (-51347244694185) true).map Grid.toRows)
private def box12864_14_gram19_right : Option (Grid 12) := box12864_14_gram19_rightRows.map Grid.ofRows
private theorem box12864_14_gram19_right_eq : splitChild? row12864Orientation.signs box12864_14_gram19_run0 0 0 4 6 (-51347244694185) true = box12864_14_gram19_right := by decide +kernel

private def box12864_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram19_left.bind (run row12864Orientation.signs 1 0x61b4))).map Grid.toRows)
private def box12864_14_gram20_run0 : Option (Grid 12) := box12864_14_gram20_run0Rows.map Grid.ofRows
private theorem box12864_14_gram20_run0_eq : (box12864_14_gram19_left.bind (run row12864Orientation.signs 1 0x61b4)) = box12864_14_gram20_run0 := by decide +kernel

private theorem box12864_14_gram20_run : box12864_14_gram19_left.bind (run row12864Orientation.signs 1 0x61b4) = box12864_14_gram20_run0 :=
  box12864_14_gram20_run0_eq

private def box12864_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram20_run0 0 0 5 6 (83695555561403) false).map Grid.toRows)
private def box12864_14_gram20_left : Option (Grid 12) := box12864_14_gram20_leftRows.map Grid.ofRows
private theorem box12864_14_gram20_left_eq : splitChild? row12864Orientation.signs box12864_14_gram20_run0 0 0 5 6 (83695555561403) false = box12864_14_gram20_left := by decide +kernel

private def box12864_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram20_run0 0 0 5 6 (83695555561403) true).map Grid.toRows)
private def box12864_14_gram20_right : Option (Grid 12) := box12864_14_gram20_rightRows.map Grid.ofRows
private theorem box12864_14_gram20_right_eq : splitChild? row12864Orientation.signs box12864_14_gram20_run0 0 0 5 6 (83695555561403) true = box12864_14_gram20_right := by decide +kernel

private def box12864_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram20_left.bind (run row12864Orientation.signs 32 0x324140314021214021304320619491a2b06232414031402121304320604332414031213043203241403121304320324140312130432040314320605250423241403121304320a254324140314320426563b4403161a742b6b465b265a964a654))).map Grid.toRows)
private def box12864_14_gram21_run0 : Option (Grid 12) := box12864_14_gram21_run0Rows.map Grid.ofRows
private theorem box12864_14_gram21_run0_eq : (box12864_14_gram20_left.bind (run row12864Orientation.signs 32 0x324140314021214021304320619491a2b06232414031402121304320604332414031213043203241403121304320324140312130432040314320605250423241403121304320a254324140314320426563b4403161a742b6b465b265a964a654)) = box12864_14_gram21_run0 := by decide +kernel

private def box12864_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram21_run0.bind (run row12864Orientation.signs 16 0x324140314021214021304320619491a2b0623241403140212130432060433241))).map Grid.toRows)
private def box12864_14_gram21_run32 : Option (Grid 12) := box12864_14_gram21_run32Rows.map Grid.ofRows
private theorem box12864_14_gram21_run32_eq : (box12864_14_gram21_run0.bind (run row12864Orientation.signs 16 0x324140314021214021304320619491a2b0623241403140212130432060433241)) = box12864_14_gram21_run32 := by decide +kernel

private theorem box12864_14_gram21_run : box12864_14_gram20_left.bind (run row12864Orientation.signs 48 0x324140314021214021304320619491a2b06232414031402121304320604332414031213043203241403121304320324140312130432040314320605250423241403121304320a254324140314320426563b4403161a742b6b465b265a964a654) = box12864_14_gram21_run32 :=
  run_from_eq row12864Orientation.signs 32 16 0x324140314021214021304320619491a2b06232414031402121304320604332414031213043203241403121304320324140312130432040314320605250423241403121304320a254324140314320426563b4403161a742b6b465b265a964a654 box12864_14_gram21_run0_eq (box12864_14_gram21_run32_eq)

private def box12864_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram21_run32 0 0 4 6 (-62631685911922) false).map Grid.toRows)
private def box12864_14_gram21_left : Option (Grid 12) := box12864_14_gram21_leftRows.map Grid.ofRows
private theorem box12864_14_gram21_left_eq : splitChild? row12864Orientation.signs box12864_14_gram21_run32 0 0 4 6 (-62631685911922) false = box12864_14_gram21_left := by decide +kernel

private def box12864_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram21_run32 0 0 4 6 (-62631685911922) true).map Grid.toRows)
private def box12864_14_gram21_right : Option (Grid 12) := box12864_14_gram21_rightRows.map Grid.ofRows
private theorem box12864_14_gram21_right_eq : splitChild? row12864Orientation.signs box12864_14_gram21_run32 0 0 4 6 (-62631685911922) true = box12864_14_gram21_right := by decide +kernel

private def box12864_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram21_left.bind (run row12864Orientation.signs 32 0x9075976565a49764509275a1a671903190b874a671a6b96595a4a964a164b062a67174619051934161a792b6a1946194b964a96491645164604391a25042a67190414031402121402130432061a7b465426563b4b9a495a46194a964a164a65491a2324140314021b34021304320))).map Grid.toRows)
private def box12864_14_gram22_run0 : Option (Grid 12) := box12864_14_gram22_run0Rows.map Grid.ofRows
private theorem box12864_14_gram22_run0_eq : (box12864_14_gram21_left.bind (run row12864Orientation.signs 32 0x9075976565a49764509275a1a671903190b874a671a6b96595a4a964a164b062a67174619051934161a792b6a1946194b964a96491645164604391a25042a67190414031402121402130432061a7b465426563b4b9a495a46194a964a164a65491a2324140314021b34021304320)) = box12864_14_gram22_run0 := by decide +kernel

private def box12864_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram22_run0.bind (run row12864Orientation.signs 23 0x9075976565a49764509275a1a671903190b874a671a6b96595a4a964a164b062a67174619051934161a792b6a194))).map Grid.toRows)
private def box12864_14_gram22_run32 : Option (Grid 12) := box12864_14_gram22_run32Rows.map Grid.ofRows
private theorem box12864_14_gram22_run32_eq : (box12864_14_gram22_run0.bind (run row12864Orientation.signs 23 0x9075976565a49764509275a1a671903190b874a671a6b96595a4a964a164b062a67174619051934161a792b6a194)) = box12864_14_gram22_run32 := by decide +kernel

private theorem box12864_14_gram22_run : box12864_14_gram21_left.bind (run row12864Orientation.signs 55 0x9075976565a49764509275a1a671903190b874a671a6b96595a4a964a164b062a67174619051934161a792b6a1946194b964a96491645164604391a25042a67190414031402121402130432061a7b465426563b4b9a495a46194a964a164a65491a2324140314021b34021304320) = box12864_14_gram22_run32 :=
  run_from_eq row12864Orientation.signs 32 23 0x9075976565a49764509275a1a671903190b874a671a6b96595a4a964a164b062a67174619051934161a792b6a1946194b964a96491645164604391a25042a67190414031402121402130432061a7b465426563b4b9a495a46194a964a164a65491a2324140314021b34021304320 box12864_14_gram22_run0_eq (box12864_14_gram22_run32_eq)

def box12864_14_gram22 : Tree 12 := .close 55 0x9075976565a49764509275a1a671903190b874a671a6b96595a4a964a164b062a67174619051934161a792b6a1946194b964a96491645164604391a25042a67190414031402121402130432061a7b465426563b4b9a495a46194a964a164a65491a2324140314021b34021304320
private theorem box12864_14_gram22_checked : box12864_14_gram22.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box12864_14_gram22_run (by decide +kernel)

private def box12864_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram21_right.bind (run row12864Orientation.signs 32 0x9075976595a4a9649764509275a1a6717461905190b861a792b674a6b96595a4a194b964a964916451649154b062a67161a7b9a4a1946194516491546043904140314021432063a761a7ba65b465426595a4a9645164a65432414031a321214021304320))).map Grid.toRows)
private def box12864_14_gram23_run0 : Option (Grid 12) := box12864_14_gram23_run0Rows.map Grid.ofRows
private theorem box12864_14_gram23_run0_eq : (box12864_14_gram21_right.bind (run row12864Orientation.signs 32 0x9075976595a4a9649764509275a1a6717461905190b861a792b674a6b96595a4a194b964a964916451649154b062a67161a7b9a4a1946194516491546043904140314021432063a761a7ba65b465426595a4a9645164a65432414031a321214021304320)) = box12864_14_gram23_run0 := by decide +kernel

private def box12864_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram23_run0.bind (run row12864Orientation.signs 18 0x9075976595a4a9649764509275a1a6717461905190b861a792b674a6b96595a4a194b964))).map Grid.toRows)
private def box12864_14_gram23_run32 : Option (Grid 12) := box12864_14_gram23_run32Rows.map Grid.ofRows
private theorem box12864_14_gram23_run32_eq : (box12864_14_gram23_run0.bind (run row12864Orientation.signs 18 0x9075976595a4a9649764509275a1a6717461905190b861a792b674a6b96595a4a194b964)) = box12864_14_gram23_run32 := by decide +kernel

private theorem box12864_14_gram23_run : box12864_14_gram21_right.bind (run row12864Orientation.signs 50 0x9075976595a4a9649764509275a1a6717461905190b861a792b674a6b96595a4a194b964a964916451649154b062a67161a7b9a4a1946194516491546043904140314021432063a761a7ba65b465426595a4a9645164a65432414031a321214021304320) = box12864_14_gram23_run32 :=
  run_from_eq row12864Orientation.signs 32 18 0x9075976595a4a9649764509275a1a6717461905190b861a792b674a6b96595a4a194b964a964916451649154b062a67161a7b9a4a1946194516491546043904140314021432063a761a7ba65b465426595a4a9645164a65432414031a321214021304320 box12864_14_gram23_run0_eq (box12864_14_gram23_run32_eq)

def box12864_14_gram23 : Tree 12 := .close 50 0x9075976595a4a9649764509275a1a6717461905190b861a792b674a6b96595a4a194b964a964916451649154b062a67161a7b9a4a1946194516491546043904140314021432063a761a7ba65b465426595a4a9645164a65432414031a321214021304320
private theorem box12864_14_gram23_checked : box12864_14_gram23.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box12864_14_gram23_run (by decide +kernel)

def box12864_14_gram21 : Tree 12 := .split 48 0x324140314021214021304320619491a2b06232414031402121304320604332414031213043203241403121304320324140312130432040314320605250423241403121304320a254324140314320426563b4403161a742b6b465b265a964a654 4 6 (-62631685911922) box12864_14_gram22 box12864_14_gram23
private theorem box12864_14_gram21_checked : box12864_14_gram21.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box12864_14_gram21_run box12864_14_gram21_left_eq box12864_14_gram21_right_eq box12864_14_gram22_checked box12864_14_gram23_checked

private def box12864_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram20_right.bind (run row12864Orientation.signs 32 0x619450623241213043205164604391a232414031213043206395536232414031213043206395619491a253623241403121304320324140312130432032414031213043203241426563b4403143b7b98742b686959765b4657465b265a964a654))).map Grid.toRows)
private def box12864_14_gram24_run0 : Option (Grid 12) := box12864_14_gram24_run0Rows.map Grid.ofRows
private theorem box12864_14_gram24_run0_eq : (box12864_14_gram20_right.bind (run row12864Orientation.signs 32 0x619450623241213043205164604391a232414031213043206395536232414031213043206395619491a253623241403121304320324140312130432032414031213043203241426563b4403143b7b98742b686959765b4657465b265a964a654)) = box12864_14_gram24_run0 := by decide +kernel

private def box12864_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram24_run0.bind (run row12864Orientation.signs 16 0x619450623241213043205164604391a232414031213043206395536232414031))).map Grid.toRows)
private def box12864_14_gram24_run32 : Option (Grid 12) := box12864_14_gram24_run32Rows.map Grid.ofRows
private theorem box12864_14_gram24_run32_eq : (box12864_14_gram24_run0.bind (run row12864Orientation.signs 16 0x619450623241213043205164604391a232414031213043206395536232414031)) = box12864_14_gram24_run32 := by decide +kernel

private theorem box12864_14_gram24_run : box12864_14_gram20_right.bind (run row12864Orientation.signs 48 0x619450623241213043205164604391a232414031213043206395536232414031213043206395619491a253623241403121304320324140312130432032414031213043203241426563b4403143b7b98742b686959765b4657465b265a964a654) = box12864_14_gram24_run32 :=
  run_from_eq row12864Orientation.signs 32 16 0x619450623241213043205164604391a232414031213043206395536232414031213043206395619491a253623241403121304320324140312130432032414031213043203241426563b4403143b7b98742b686959765b4657465b265a964a654 box12864_14_gram24_run0_eq (box12864_14_gram24_run32_eq)

private def box12864_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram24_run32 0 0 4 6 (-62631685911922) false).map Grid.toRows)
private def box12864_14_gram24_left : Option (Grid 12) := box12864_14_gram24_leftRows.map Grid.ofRows
private theorem box12864_14_gram24_left_eq : splitChild? row12864Orientation.signs box12864_14_gram24_run32 0 0 4 6 (-62631685911922) false = box12864_14_gram24_left := by decide +kernel

private def box12864_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram24_run32 0 0 4 6 (-62631685911922) true).map Grid.toRows)
private def box12864_14_gram24_right : Option (Grid 12) := box12864_14_gram24_rightRows.map Grid.ofRows
private theorem box12864_14_gram24_right_eq : splitChild? row12864Orientation.signs box12864_14_gram24_run32 0 0 4 6 (-62631685911922) true = box12864_14_gram24_right := by decide +kernel

private def box12864_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram24_left.bind (run row12864Orientation.signs 28 0x645353626352321021655164615221303210219561949164516491a26152514221a992b642656194b964a964956453645164a65491a22130))).map Grid.toRows)
private def box12864_14_gram25_run0 : Option (Grid 12) := box12864_14_gram25_run0Rows.map Grid.ofRows
private theorem box12864_14_gram25_run0_eq : (box12864_14_gram24_left.bind (run row12864Orientation.signs 28 0x645353626352321021655164615221303210219561949164516491a26152514221a992b642656194b964a964956453645164a65491a22130)) = box12864_14_gram25_run0 := by decide +kernel

private theorem box12864_14_gram25_run : box12864_14_gram24_left.bind (run row12864Orientation.signs 28 0x645353626352321021655164615221303210219561949164516491a26152514221a992b642656194b964a964956453645164a65491a22130) = box12864_14_gram25_run0 :=
  box12864_14_gram25_run0_eq

def box12864_14_gram25 : Tree 12 := .close 28 0x645353626352321021655164615221303210219561949164516491a26152514221a992b642656194b964a964956453645164a65491a22130
private theorem box12864_14_gram25_checked : box12864_14_gram25.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box12864_14_gram25_run (by decide +kernel)

private def box12864_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram24_right.bind (run row12864Orientation.signs 32 0x80b5b065857350737063b0536053b0435092b362536263529052605275a19041402121304320321090b885b62165a16491645164507391a25362b062615275a1904140212130321086b992b66395216570b46194b964a1645164b043604391a25362b062615232414031402121402130432074a66395b965b4659265426561949564b36453645164a654604391a2536261523241403121305120))).map Grid.toRows)
private def box12864_14_gram26_run0 : Option (Grid 12) := box12864_14_gram26_run0Rows.map Grid.ofRows
private theorem box12864_14_gram26_run0_eq : (box12864_14_gram24_right.bind (run row12864Orientation.signs 32 0x80b5b065857350737063b0536053b0435092b362536263529052605275a19041402121304320321090b885b62165a16491645164507391a25362b062615275a1904140212130321086b992b66395216570b46194b964a1645164b043604391a25362b062615232414031402121402130432074a66395b965b4659265426561949564b36453645164a654604391a2536261523241403121305120)) = box12864_14_gram26_run0 := by decide +kernel

private def box12864_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram26_run0.bind (run row12864Orientation.signs 32 0x80b5b065857350737063b0536053b0435092b362536263529052605275a19041402121304320321090b885b62165a16491645164507391a25362b062615275a1904140212130321086b992b66395216570b46194b964a1645164))).map Grid.toRows)
private def box12864_14_gram26_run32 : Option (Grid 12) := box12864_14_gram26_run32Rows.map Grid.ofRows
private theorem box12864_14_gram26_run32_eq : (box12864_14_gram26_run0.bind (run row12864Orientation.signs 32 0x80b5b065857350737063b0536053b0435092b362536263529052605275a19041402121304320321090b885b62165a16491645164507391a25362b062615275a1904140212130321086b992b66395216570b46194b964a1645164)) = box12864_14_gram26_run32 := by decide +kernel

private def box12864_14_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram26_run32.bind (run row12864Orientation.signs 13 0x80b5b065857350737063b0536053b0435092b362536263529052))).map Grid.toRows)
private def box12864_14_gram26_run64 : Option (Grid 12) := box12864_14_gram26_run64Rows.map Grid.ofRows
private theorem box12864_14_gram26_run64_eq : (box12864_14_gram26_run32.bind (run row12864Orientation.signs 13 0x80b5b065857350737063b0536053b0435092b362536263529052)) = box12864_14_gram26_run64 := by decide +kernel

private theorem box12864_14_gram26_run : box12864_14_gram24_right.bind (run row12864Orientation.signs 77 0x80b5b065857350737063b0536053b0435092b362536263529052605275a19041402121304320321090b885b62165a16491645164507391a25362b062615275a1904140212130321086b992b66395216570b46194b964a1645164b043604391a25362b062615232414031402121402130432074a66395b965b4659265426561949564b36453645164a654604391a2536261523241403121305120) = box12864_14_gram26_run64 :=
  run_from_eq row12864Orientation.signs 32 45 0x80b5b065857350737063b0536053b0435092b362536263529052605275a19041402121304320321090b885b62165a16491645164507391a25362b062615275a1904140212130321086b992b66395216570b46194b964a1645164b043604391a25362b062615232414031402121402130432074a66395b965b4659265426561949564b36453645164a654604391a2536261523241403121305120 box12864_14_gram26_run0_eq (run_from_eq row12864Orientation.signs 32 13 0x80b5b065857350737063b0536053b0435092b362536263529052605275a19041402121304320321090b885b62165a16491645164507391a25362b062615275a1904140212130321086b992b66395216570b46194b964a1645164 box12864_14_gram26_run32_eq (box12864_14_gram26_run64_eq))

def box12864_14_gram26 : Tree 12 := .close 77 0x80b5b065857350737063b0536053b0435092b362536263529052605275a19041402121304320321090b885b62165a16491645164507391a25362b062615275a1904140212130321086b992b66395216570b46194b964a1645164b043604391a25362b062615232414031402121402130432074a66395b965b4659265426561949564b36453645164a654604391a2536261523241403121305120
private theorem box12864_14_gram26_checked : box12864_14_gram26.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box12864_14_gram26_run (by decide +kernel)

def box12864_14_gram24 : Tree 12 := .split 48 0x619450623241213043205164604391a232414031213043206395536232414031213043206395619491a253623241403121304320324140312130432032414031213043203241426563b4403143b7b98742b686959765b4657465b265a964a654 4 6 (-62631685911922) box12864_14_gram25 box12864_14_gram26
private theorem box12864_14_gram24_checked : box12864_14_gram24.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box12864_14_gram24_run box12864_14_gram24_left_eq box12864_14_gram24_right_eq box12864_14_gram25_checked box12864_14_gram26_checked

def box12864_14_gram20 : Tree 12 := .split 1 0x61b4 5 6 (83695555561403) box12864_14_gram21 box12864_14_gram24
private theorem box12864_14_gram20_checked : box12864_14_gram20.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box12864_14_gram20_run box12864_14_gram20_left_eq box12864_14_gram20_right_eq box12864_14_gram21_checked box12864_14_gram24_checked

private def box12864_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram19_right.bind (run row12864Orientation.signs 32 0x63953241403121304320324140312130432053623241403121304320324140312130432063953241403143204031213043203241403121304320324140312130432032414031213043203241403143204265403142b6b364))).map Grid.toRows)
private def box12864_14_gram27_run0 : Option (Grid 12) := box12864_14_gram27_run0Rows.map Grid.ofRows
private theorem box12864_14_gram27_run0_eq : (box12864_14_gram19_right.bind (run row12864Orientation.signs 32 0x63953241403121304320324140312130432053623241403121304320324140312130432063953241403143204031213043203241403121304320324140312130432032414031213043203241403143204265403142b6b364)) = box12864_14_gram27_run0 := by decide +kernel

private def box12864_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram27_run0.bind (run row12864Orientation.signs 12 0x639532414031213043203241403121304320536232414031))).map Grid.toRows)
private def box12864_14_gram27_run32 : Option (Grid 12) := box12864_14_gram27_run32Rows.map Grid.ofRows
private theorem box12864_14_gram27_run32_eq : (box12864_14_gram27_run0.bind (run row12864Orientation.signs 12 0x639532414031213043203241403121304320536232414031)) = box12864_14_gram27_run32 := by decide +kernel

private theorem box12864_14_gram27_run : box12864_14_gram19_right.bind (run row12864Orientation.signs 44 0x63953241403121304320324140312130432053623241403121304320324140312130432063953241403143204031213043203241403121304320324140312130432032414031213043203241403143204265403142b6b364) = box12864_14_gram27_run32 :=
  run_from_eq row12864Orientation.signs 32 12 0x63953241403121304320324140312130432053623241403121304320324140312130432063953241403143204031213043203241403121304320324140312130432032414031213043203241403143204265403142b6b364 box12864_14_gram27_run0_eq (box12864_14_gram27_run32_eq)

private def box12864_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram27_run32 0 0 5 6 (83695555561403) false).map Grid.toRows)
private def box12864_14_gram27_left : Option (Grid 12) := box12864_14_gram27_leftRows.map Grid.ofRows
private theorem box12864_14_gram27_left_eq : splitChild? row12864Orientation.signs box12864_14_gram27_run32 0 0 5 6 (83695555561403) false = box12864_14_gram27_left := by decide +kernel

private def box12864_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_14_gram27_run32 0 0 5 6 (83695555561403) true).map Grid.toRows)
private def box12864_14_gram27_right : Option (Grid 12) := box12864_14_gram27_rightRows.map Grid.ofRows
private theorem box12864_14_gram27_right_eq : splitChild? row12864Orientation.signs box12864_14_gram27_run32 0 0 5 6 (83695555561403) true = box12864_14_gram27_right := by decide +kernel

private def box12864_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram27_left.bind (run row12864Orientation.signs 32 0xb0a7b087ba76a05487b3b783a07370435062b342603232414031402187b0214021304320421063a7b783b0437043604332414031a3214021b34021402130432063a770b4b06232414031a32140212140213043203241403140212140213043206043324140312130432063a774a6b465b2654265a65432414031a32121304320))).map Grid.toRows)
private def box12864_14_gram28_run0 : Option (Grid 12) := box12864_14_gram28_run0Rows.map Grid.ofRows
private theorem box12864_14_gram28_run0_eq : (box12864_14_gram27_left.bind (run row12864Orientation.signs 32 0xb0a7b087ba76a05487b3b783a07370435062b342603232414031402187b0214021304320421063a7b783b0437043604332414031a3214021b34021402130432063a770b4b06232414031a32140212140213043203241403140212140213043206043324140312130432063a774a6b465b2654265a65432414031a32121304320)) = box12864_14_gram28_run0 := by decide +kernel

private def box12864_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram28_run0.bind (run row12864Orientation.signs 32 0xb0a7b087ba76a05487b3b783a07370435062b342603232414031402187b0214021304320421063a7b783b0437043604332414031a3214021b340214021304320))).map Grid.toRows)
private def box12864_14_gram28_run32 : Option (Grid 12) := box12864_14_gram28_run32Rows.map Grid.ofRows
private theorem box12864_14_gram28_run32_eq : (box12864_14_gram28_run0.bind (run row12864Orientation.signs 32 0xb0a7b087ba76a05487b3b783a07370435062b342603232414031402187b0214021304320421063a7b783b0437043604332414031a3214021b340214021304320)) = box12864_14_gram28_run32 := by decide +kernel

private theorem box12864_14_gram28_run : box12864_14_gram27_left.bind (run row12864Orientation.signs 64 0xb0a7b087ba76a05487b3b783a07370435062b342603232414031402187b0214021304320421063a7b783b0437043604332414031a3214021b34021402130432063a770b4b06232414031a32140212140213043203241403140212140213043206043324140312130432063a774a6b465b2654265a65432414031a32121304320) = box12864_14_gram28_run32 :=
  run_from_eq row12864Orientation.signs 32 32 0xb0a7b087ba76a05487b3b783a07370435062b342603232414031402187b0214021304320421063a7b783b0437043604332414031a3214021b34021402130432063a770b4b06232414031a32140212140213043203241403140212140213043206043324140312130432063a774a6b465b2654265a65432414031a32121304320 box12864_14_gram28_run0_eq (box12864_14_gram28_run32_eq)

def box12864_14_gram28 : Tree 12 := .close 64 0xb0a7b087ba76a05487b3b783a07370435062b342603232414031402187b0214021304320421063a7b783b0437043604332414031a3214021b34021402130432063a770b4b06232414031a32140212140213043203241403140212140213043206043324140312130432063a774a6b465b2654265a65432414031a32121304320
private theorem box12864_14_gram28_checked : box12864_14_gram28.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box12864_14_gram28_run (by decide +kernel)

private def box12864_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram27_right.bind (run row12864Orientation.signs 32 0x85735362635275a1324187b085b075802130432070b880b7b0875087516470838753b0435362506263526152613275a13241403185b021402130432085b663955164b04360435362b062506261526132324140314021213043206395604353625142324140312140432086956395b465b265426553645362))).map Grid.toRows)
private def box12864_14_gram29_run0 : Option (Grid 12) := box12864_14_gram29_run0Rows.map Grid.ofRows
private theorem box12864_14_gram29_run0_eq : (box12864_14_gram27_right.bind (run row12864Orientation.signs 32 0x85735362635275a1324187b085b075802130432070b880b7b0875087516470838753b0435362506263526152613275a13241403185b021402130432085b663955164b04360435362b062506261526132324140314021213043206395604353625142324140312140432086956395b465b265426553645362)) = box12864_14_gram29_run0 := by decide +kernel

private def box12864_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_14_gram29_run0.bind (run row12864Orientation.signs 28 0x85735362635275a1324187b085b075802130432070b880b7b0875087516470838753b0435362506263526152613275a13241403185b02140))).map Grid.toRows)
private def box12864_14_gram29_run32 : Option (Grid 12) := box12864_14_gram29_run32Rows.map Grid.ofRows
private theorem box12864_14_gram29_run32_eq : (box12864_14_gram29_run0.bind (run row12864Orientation.signs 28 0x85735362635275a1324187b085b075802130432070b880b7b0875087516470838753b0435362506263526152613275a13241403185b02140)) = box12864_14_gram29_run32 := by decide +kernel

private theorem box12864_14_gram29_run : box12864_14_gram27_right.bind (run row12864Orientation.signs 60 0x85735362635275a1324187b085b075802130432070b880b7b0875087516470838753b0435362506263526152613275a13241403185b021402130432085b663955164b04360435362b062506261526132324140314021213043206395604353625142324140312140432086956395b465b265426553645362) = box12864_14_gram29_run32 :=
  run_from_eq row12864Orientation.signs 32 28 0x85735362635275a1324187b085b075802130432070b880b7b0875087516470838753b0435362506263526152613275a13241403185b021402130432085b663955164b04360435362b062506261526132324140314021213043206395604353625142324140312140432086956395b465b265426553645362 box12864_14_gram29_run0_eq (box12864_14_gram29_run32_eq)

def box12864_14_gram29 : Tree 12 := .close 60 0x85735362635275a1324187b085b075802130432070b880b7b0875087516470838753b0435362506263526152613275a13241403185b021402130432085b663955164b04360435362b062506261526132324140314021213043206395604353625142324140312140432086956395b465b265426553645362
private theorem box12864_14_gram29_checked : box12864_14_gram29.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box12864_14_gram29_run (by decide +kernel)

def box12864_14_gram27 : Tree 12 := .split 44 0x63953241403121304320324140312130432053623241403121304320324140312130432063953241403143204031213043203241403121304320324140312130432032414031213043203241403143204265403142b6b364 5 6 (83695555561403) box12864_14_gram28 box12864_14_gram29
private theorem box12864_14_gram27_checked : box12864_14_gram27.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box12864_14_gram27_run box12864_14_gram27_left_eq box12864_14_gram27_right_eq box12864_14_gram28_checked box12864_14_gram29_checked

def box12864_14_gram19 : Tree 12 := .split 2 0xb1a2b265 4 6 (-51347244694185) box12864_14_gram20 box12864_14_gram27
private theorem box12864_14_gram19_checked : box12864_14_gram19.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box12864_14_gram19_run box12864_14_gram19_left_eq box12864_14_gram19_right_eq box12864_14_gram20_checked box12864_14_gram27_checked

def box12864_14_gram17 : Tree 12 := .split 0 0x0 5 6 (65389824460505) box12864_14_gram18 box12864_14_gram19
private theorem box12864_14_gram17_checked : box12864_14_gram17.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box12864_14_gram17_run box12864_14_gram17_left_eq box12864_14_gram17_right_eq box12864_14_gram18_checked box12864_14_gram19_checked

def box12864_14_gram5 : Tree 12 := .split 0 0x0 4 6 (-73916127129659) box12864_14_gram6 box12864_14_gram17
theorem box12864_14_gram5_checked : box12864_14_gram5.checkToFrom row12864Orientation.signs (fun _ => false) box12864_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box12864_14_gram5_run box12864_14_gram5_left_eq box12864_14_gram5_right_eq box12864_14_gram6_checked box12864_14_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
