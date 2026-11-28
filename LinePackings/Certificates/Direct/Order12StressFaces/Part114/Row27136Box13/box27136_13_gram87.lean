module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.Bounds

/-! # Gram checks for row 27136 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram75_right.bind (run row27136Orientation.signs 4 0x9043607293747043))).map Grid.toRows)
private def box27136_13_gram87_run0 : Option (Grid 12) := box27136_13_gram87_run0Rows.map Grid.ofRows
private theorem box27136_13_gram87_run0_eq : (box27136_13_gram75_right.bind (run row27136Orientation.signs 4 0x9043607293747043)) = box27136_13_gram87_run0 := by decide +kernel

private theorem box27136_13_gram87_run : box27136_13_gram75_right.bind (run row27136Orientation.signs 4 0x9043607293747043) = box27136_13_gram87_run0 :=
  box27136_13_gram87_run0_eq

private def box27136_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram87_run0 0 0 4 7 (-41393269240984) false).map Grid.toRows)
private def box27136_13_gram87_left : Option (Grid 12) := box27136_13_gram87_leftRows.map Grid.ofRows
private theorem box27136_13_gram87_left_eq : splitChild? row27136Orientation.signs box27136_13_gram87_run0 0 0 4 7 (-41393269240984) false = box27136_13_gram87_left := by decide +kernel

private def box27136_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram87_run0 0 0 4 7 (-41393269240984) true).map Grid.toRows)
private def box27136_13_gram87_right : Option (Grid 12) := box27136_13_gram87_rightRows.map Grid.ofRows
private theorem box27136_13_gram87_right_eq : splitChild? row27136Orientation.signs box27136_13_gram87_run0 0 0 4 7 (-41393269240984) true = box27136_13_gram87_right := by decide +kernel

private def box27136_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram87_left.bind (run row27136Orientation.signs 7 0x607271406497a194a974a6747043))).map Grid.toRows)
private def box27136_13_gram88_run0 : Option (Grid 12) := box27136_13_gram88_run0Rows.map Grid.ofRows
private theorem box27136_13_gram88_run0_eq : (box27136_13_gram87_left.bind (run row27136Orientation.signs 7 0x607271406497a194a974a6747043)) = box27136_13_gram88_run0 := by decide +kernel

private theorem box27136_13_gram88_run : box27136_13_gram87_left.bind (run row27136Orientation.signs 7 0x607271406497a194a974a6747043) = box27136_13_gram88_run0 :=
  box27136_13_gram88_run0_eq

private def box27136_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram88_run0 0 0 3 7 (153561165931352) false).map Grid.toRows)
private def box27136_13_gram88_left : Option (Grid 12) := box27136_13_gram88_leftRows.map Grid.ofRows
private theorem box27136_13_gram88_left_eq : splitChild? row27136Orientation.signs box27136_13_gram88_run0 0 0 3 7 (153561165931352) false = box27136_13_gram88_left := by decide +kernel

private def box27136_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram88_run0 0 0 3 7 (153561165931352) true).map Grid.toRows)
private def box27136_13_gram88_right : Option (Grid 12) := box27136_13_gram88_rightRows.map Grid.ofRows
private theorem box27136_13_gram88_right_eq : splitChild? row27136Orientation.signs box27136_13_gram88_run0 0 0 3 7 (153561165931352) true = box27136_13_gram88_right := by decide +kernel

private def box27136_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram88_left.bind (run row27136Orientation.signs 3 0x218082738073))).map Grid.toRows)
private def box27136_13_gram89_run0 : Option (Grid 12) := box27136_13_gram89_run0Rows.map Grid.ofRows
private theorem box27136_13_gram89_run0_eq : (box27136_13_gram88_left.bind (run row27136Orientation.signs 3 0x218082738073)) = box27136_13_gram89_run0 := by decide +kernel

private theorem box27136_13_gram89_run : box27136_13_gram88_left.bind (run row27136Orientation.signs 3 0x218082738073) = box27136_13_gram89_run0 :=
  box27136_13_gram89_run0_eq

private def box27136_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram89_run0 0 0 4 7 (-48248757810312) false).map Grid.toRows)
private def box27136_13_gram89_left : Option (Grid 12) := box27136_13_gram89_leftRows.map Grid.ofRows
private theorem box27136_13_gram89_left_eq : splitChild? row27136Orientation.signs box27136_13_gram89_run0 0 0 4 7 (-48248757810312) false = box27136_13_gram89_left := by decide +kernel

private def box27136_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram89_run0 0 0 4 7 (-48248757810312) true).map Grid.toRows)
private def box27136_13_gram89_right : Option (Grid 12) := box27136_13_gram89_rightRows.map Grid.ofRows
private theorem box27136_13_gram89_right_eq : splitChild? row27136Orientation.signs box27136_13_gram89_run0 0 0 4 7 (-48248757810312) true = box27136_13_gram89_right := by decide +kernel

private def box27136_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram89_left.bind (run row27136Orientation.signs 18 0x92766394a074ba538043769260729781927171406497a094a974a3749374847371437043))).map Grid.toRows)
private def box27136_13_gram90_run0 : Option (Grid 12) := box27136_13_gram90_run0Rows.map Grid.ofRows
private theorem box27136_13_gram90_run0_eq : (box27136_13_gram89_left.bind (run row27136Orientation.signs 18 0x92766394a074ba538043769260729781927171406497a094a974a3749374847371437043)) = box27136_13_gram90_run0 := by decide +kernel

private theorem box27136_13_gram90_run : box27136_13_gram89_left.bind (run row27136Orientation.signs 18 0x92766394a074ba538043769260729781927171406497a094a974a3749374847371437043) = box27136_13_gram90_run0 :=
  box27136_13_gram90_run0_eq

private def box27136_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram90_run0 0 0 3 7 (148021283940930) false).map Grid.toRows)
private def box27136_13_gram90_left : Option (Grid 12) := box27136_13_gram90_leftRows.map Grid.ofRows
private theorem box27136_13_gram90_left_eq : splitChild? row27136Orientation.signs box27136_13_gram90_run0 0 0 3 7 (148021283940930) false = box27136_13_gram90_left := by decide +kernel

private def box27136_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram90_run0 0 0 3 7 (148021283940930) true).map Grid.toRows)
private def box27136_13_gram90_right : Option (Grid 12) := box27136_13_gram90_rightRows.map Grid.ofRows
private theorem box27136_13_gram90_right_eq : splitChild? row27136Orientation.signs box27136_13_gram90_run0 0 0 3 7 (148021283940930) true = box27136_13_gram90_right := by decide +kernel

private def box27136_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram90_left.bind (run row27136Orientation.signs 32 0x60946072906264a0a6907620a69764979276609460729062762064a964979276609460729062a690762064a964979276609460729062a690762064a964979276609460729062a690762064a96497609476929062a69064a96497927660946072906264a0a6906094a6b376926072906263a064a963a960a9a69764979276a6b376929062927163a063a960a9a6979276a974a6b3769260729781927121806370813063a960a9a6979276a974804376929781927121809174a6b3847382738173807371433270))).map Grid.toRows)
private def box27136_13_gram91_run0 : Option (Grid 12) := box27136_13_gram91_run0Rows.map Grid.ofRows
private theorem box27136_13_gram91_run0_eq : (box27136_13_gram90_left.bind (run row27136Orientation.signs 32 0x60946072906264a0a6907620a69764979276609460729062762064a964979276609460729062a690762064a964979276609460729062a690762064a964979276609460729062a690762064a96497609476929062a69064a96497927660946072906264a0a6906094a6b376926072906263a064a963a960a9a69764979276a6b376929062927163a063a960a9a6979276a974a6b3769260729781927121806370813063a960a9a6979276a974804376929781927121809174a6b3847382738173807371433270)) = box27136_13_gram91_run0 := by decide +kernel

private def box27136_13_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram91_run0.bind (run row27136Orientation.signs 32 0x60946072906264a0a6907620a69764979276609460729062762064a964979276609460729062a690762064a964979276609460729062a690762064a964979276609460729062a690762064a96497609476929062a69064a96497927660946072906264a0a6906094a6b376926072906263a064a963a960a9a69764979276a6b3769290629271))).map Grid.toRows)
private def box27136_13_gram91_run32 : Option (Grid 12) := box27136_13_gram91_run32Rows.map Grid.ofRows
private theorem box27136_13_gram91_run32_eq : (box27136_13_gram91_run0.bind (run row27136Orientation.signs 32 0x60946072906264a0a6907620a69764979276609460729062762064a964979276609460729062a690762064a964979276609460729062a690762064a964979276609460729062a690762064a96497609476929062a69064a96497927660946072906264a0a6906094a6b376926072906263a064a963a960a9a69764979276a6b3769290629271)) = box27136_13_gram91_run32 := by decide +kernel

private def box27136_13_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram91_run32.bind (run row27136Orientation.signs 32 0x60946072906264a0a6907620a69764979276609460729062762064a964979276609460729062a690762064a964979276609460729062a690762064a964979276609460729062))).map Grid.toRows)
private def box27136_13_gram91_run64 : Option (Grid 12) := box27136_13_gram91_run64Rows.map Grid.ofRows
private theorem box27136_13_gram91_run64_eq : (box27136_13_gram91_run32.bind (run row27136Orientation.signs 32 0x60946072906264a0a6907620a69764979276609460729062762064a964979276609460729062a690762064a964979276609460729062a690762064a964979276609460729062)) = box27136_13_gram91_run64 := by decide +kernel

private def box27136_13_gram91_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram91_run64.bind (run row27136Orientation.signs 3 0x609460729062))).map Grid.toRows)
private def box27136_13_gram91_run96 : Option (Grid 12) := box27136_13_gram91_run96Rows.map Grid.ofRows
private theorem box27136_13_gram91_run96_eq : (box27136_13_gram91_run64.bind (run row27136Orientation.signs 3 0x609460729062)) = box27136_13_gram91_run96 := by decide +kernel

private theorem box27136_13_gram91_run : box27136_13_gram90_left.bind (run row27136Orientation.signs 99 0x60946072906264a0a6907620a69764979276609460729062762064a964979276609460729062a690762064a964979276609460729062a690762064a964979276609460729062a690762064a96497609476929062a69064a96497927660946072906264a0a6906094a6b376926072906263a064a963a960a9a69764979276a6b376929062927163a063a960a9a6979276a974a6b3769260729781927121806370813063a960a9a6979276a974804376929781927121809174a6b3847382738173807371433270) = box27136_13_gram91_run96 :=
  run_from_eq row27136Orientation.signs 32 67 0x60946072906264a0a6907620a69764979276609460729062762064a964979276609460729062a690762064a964979276609460729062a690762064a964979276609460729062a690762064a96497609476929062a69064a96497927660946072906264a0a6906094a6b376926072906263a064a963a960a9a69764979276a6b376929062927163a063a960a9a6979276a974a6b3769260729781927121806370813063a960a9a6979276a974804376929781927121809174a6b3847382738173807371433270 box27136_13_gram91_run0_eq (run_from_eq row27136Orientation.signs 32 35 0x60946072906264a0a6907620a69764979276609460729062762064a964979276609460729062a690762064a964979276609460729062a690762064a964979276609460729062a690762064a96497609476929062a69064a96497927660946072906264a0a6906094a6b376926072906263a064a963a960a9a69764979276a6b3769290629271 box27136_13_gram91_run32_eq (run_from_eq row27136Orientation.signs 32 3 0x60946072906264a0a6907620a69764979276609460729062762064a964979276609460729062a690762064a964979276609460729062a690762064a964979276609460729062 box27136_13_gram91_run64_eq (box27136_13_gram91_run96_eq)))

private def box27136_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram91_run96 0 0 4 7 (-51676502094976) false).map Grid.toRows)
private def box27136_13_gram91_left : Option (Grid 12) := box27136_13_gram91_leftRows.map Grid.ofRows
private theorem box27136_13_gram91_left_eq : splitChild? row27136Orientation.signs box27136_13_gram91_run96 0 0 4 7 (-51676502094976) false = box27136_13_gram91_left := by decide +kernel

private def box27136_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram91_run96 0 0 4 7 (-51676502094976) true).map Grid.toRows)
private def box27136_13_gram91_right : Option (Grid 12) := box27136_13_gram91_rightRows.map Grid.ofRows
private theorem box27136_13_gram91_right_eq : splitChild? row27136Orientation.signs box27136_13_gram91_run96 0 0 4 7 (-51676502094976) true = box27136_13_gram91_right := by decide +kernel

private def box27136_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram91_left.bind (run row27136Orientation.signs 7 0x706276a960a9a697a974a0747043))).map Grid.toRows)
private def box27136_13_gram92_run0 : Option (Grid 12) := box27136_13_gram92_run0Rows.map Grid.ofRows
private theorem box27136_13_gram92_run0_eq : (box27136_13_gram91_left.bind (run row27136Orientation.signs 7 0x706276a960a9a697a974a0747043)) = box27136_13_gram92_run0 := by decide +kernel

private theorem box27136_13_gram92_run : box27136_13_gram91_left.bind (run row27136Orientation.signs 7 0x706276a960a9a697a974a0747043) = box27136_13_gram92_run0 :=
  box27136_13_gram92_run0_eq

def box27136_13_gram92 : Tree 12 := .close 7 0x706276a960a9a697a974a0747043
private theorem box27136_13_gram92_checked : box27136_13_gram92.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram91_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram92_run (by decide +kernel)

private def box27136_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram91_right.bind (run row27136Orientation.signs 27 0x60949074906460727062978164a0a690a6407140762076a960a9a6976497a9749174a074817371436072906270629781a69071407620))).map Grid.toRows)
private def box27136_13_gram93_run0 : Option (Grid 12) := box27136_13_gram93_run0Rows.map Grid.ofRows
private theorem box27136_13_gram93_run0_eq : (box27136_13_gram91_right.bind (run row27136Orientation.signs 27 0x60949074906460727062978164a0a690a6407140762076a960a9a6976497a9749174a074817371436072906270629781a69071407620)) = box27136_13_gram93_run0 := by decide +kernel

private theorem box27136_13_gram93_run : box27136_13_gram91_right.bind (run row27136Orientation.signs 27 0x60949074906460727062978164a0a690a6407140762076a960a9a6976497a9749174a074817371436072906270629781a69071407620) = box27136_13_gram93_run0 :=
  box27136_13_gram93_run0_eq

def box27136_13_gram93 : Tree 12 := .close 27 0x60949074906460727062978164a0a690a6407140762076a960a9a6976497a9749174a074817371436072906270629781a69071407620
private theorem box27136_13_gram93_checked : box27136_13_gram93.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram91_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram93_run (by decide +kernel)

def box27136_13_gram91 : Tree 12 := .split 99 0x60946072906264a0a6907620a69764979276609460729062762064a964979276609460729062a690762064a964979276609460729062a690762064a964979276609460729062a690762064a96497609476929062a69064a96497927660946072906264a0a6906094a6b376926072906263a064a963a960a9a69764979276a6b376929062927163a063a960a9a6979276a974a6b3769260729781927121806370813063a960a9a6979276a974804376929781927121809174a6b3847382738173807371433270 4 7 (-51676502094976) box27136_13_gram92 box27136_13_gram93
private theorem box27136_13_gram91_checked : box27136_13_gram91.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram90_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram91_run box27136_13_gram91_left_eq box27136_13_gram91_right_eq box27136_13_gram92_checked box27136_13_gram93_checked

private def box27136_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram90_right.bind (run row27136Orientation.signs 19 0x312032baa2972197b2969276a974b9a3769297819281827121807140a3748173807371437043))).map Grid.toRows)
private def box27136_13_gram94_run0 : Option (Grid 12) := box27136_13_gram94_run0Rows.map Grid.ofRows
private theorem box27136_13_gram94_run0_eq : (box27136_13_gram90_right.bind (run row27136Orientation.signs 19 0x312032baa2972197b2969276a974b9a3769297819281827121807140a3748173807371437043)) = box27136_13_gram94_run0 := by decide +kernel

private theorem box27136_13_gram94_run : box27136_13_gram90_right.bind (run row27136Orientation.signs 19 0x312032baa2972197b2969276a974b9a3769297819281827121807140a3748173807371437043) = box27136_13_gram94_run0 :=
  box27136_13_gram94_run0_eq

def box27136_13_gram94 : Tree 12 := .close 19 0x312032baa2972197b2969276a974b9a3769297819281827121807140a3748173807371437043
private theorem box27136_13_gram94_checked : box27136_13_gram94.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram90_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram94_run (by decide +kernel)

def box27136_13_gram90 : Tree 12 := .split 18 0x92766394a074ba538043769260729781927171406497a094a974a3749374847371437043 3 7 (148021283940930) box27136_13_gram91 box27136_13_gram94
private theorem box27136_13_gram90_checked : box27136_13_gram90.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram89_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram90_run box27136_13_gram90_left_eq box27136_13_gram90_right_eq box27136_13_gram91_checked box27136_13_gram94_checked

private def box27136_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram89_right.bind (run row27136Orientation.signs 5 0x927676929271a3747143))).map Grid.toRows)
private def box27136_13_gram95_run0 : Option (Grid 12) := box27136_13_gram95_run0Rows.map Grid.ofRows
private theorem box27136_13_gram95_run0_eq : (box27136_13_gram89_right.bind (run row27136Orientation.signs 5 0x927676929271a3747143)) = box27136_13_gram95_run0 := by decide +kernel

private theorem box27136_13_gram95_run : box27136_13_gram89_right.bind (run row27136Orientation.signs 5 0x927676929271a3747143) = box27136_13_gram95_run0 :=
  box27136_13_gram95_run0_eq

private def box27136_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram95_run0 0 0 3 7 (148021283940930) false).map Grid.toRows)
private def box27136_13_gram95_left : Option (Grid 12) := box27136_13_gram95_leftRows.map Grid.ofRows
private theorem box27136_13_gram95_left_eq : splitChild? row27136Orientation.signs box27136_13_gram95_run0 0 0 3 7 (148021283940930) false = box27136_13_gram95_left := by decide +kernel

private def box27136_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram95_run0 0 0 3 7 (148021283940930) true).map Grid.toRows)
private def box27136_13_gram95_right : Option (Grid 12) := box27136_13_gram95_rightRows.map Grid.ofRows
private theorem box27136_13_gram95_right_eq : splitChild? row27136Orientation.signs box27136_13_gram95_run0 0 0 3 7 (148021283940930) true = box27136_13_gram95_right := by decide +kernel

private def box27136_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram95_left.bind (run row27136Orientation.signs 32 0xa064a6b3a6926472a07260727062764292818271649042802180634060a9a6976497a2974297a097a296927680947094a97491749074a6b3ba537692647290628291978192818271ba5142802180637063a9b198a69792766394a194a97491746074814380437692b9829781928182712180649792768473814380437692978192818471827121809174847382738173807371437043))).map Grid.toRows)
private def box27136_13_gram96_run0 : Option (Grid 12) := box27136_13_gram96_run0Rows.map Grid.ofRows
private theorem box27136_13_gram96_run0_eq : (box27136_13_gram95_left.bind (run row27136Orientation.signs 32 0xa064a6b3a6926472a07260727062764292818271649042802180634060a9a6976497a2974297a097a296927680947094a97491749074a6b3ba537692647290628291978192818271ba5142802180637063a9b198a69792766394a194a97491746074814380437692b9829781928182712180649792768473814380437692978192818471827121809174847382738173807371437043)) = box27136_13_gram96_run0 := by decide +kernel

private def box27136_13_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram96_run0.bind (run row27136Orientation.signs 32 0xa064a6b3a6926472a07260727062764292818271649042802180634060a9a6976497a2974297a097a296927680947094a97491749074a6b3ba537692647290628291978192818271ba5142802180637063a9b198a697))).map Grid.toRows)
private def box27136_13_gram96_run32 : Option (Grid 12) := box27136_13_gram96_run32Rows.map Grid.ofRows
private theorem box27136_13_gram96_run32_eq : (box27136_13_gram96_run0.bind (run row27136Orientation.signs 32 0xa064a6b3a6926472a07260727062764292818271649042802180634060a9a6976497a2974297a097a296927680947094a97491749074a6b3ba537692647290628291978192818271ba5142802180637063a9b198a697)) = box27136_13_gram96_run32 := by decide +kernel

private def box27136_13_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram96_run32.bind (run row27136Orientation.signs 11 0xa064a6b3a6926472a072607270627642928182716490))).map Grid.toRows)
private def box27136_13_gram96_run64 : Option (Grid 12) := box27136_13_gram96_run64Rows.map Grid.ofRows
private theorem box27136_13_gram96_run64_eq : (box27136_13_gram96_run32.bind (run row27136Orientation.signs 11 0xa064a6b3a6926472a072607270627642928182716490)) = box27136_13_gram96_run64 := by decide +kernel

private theorem box27136_13_gram96_run : box27136_13_gram95_left.bind (run row27136Orientation.signs 75 0xa064a6b3a6926472a07260727062764292818271649042802180634060a9a6976497a2974297a097a296927680947094a97491749074a6b3ba537692647290628291978192818271ba5142802180637063a9b198a69792766394a194a97491746074814380437692b9829781928182712180649792768473814380437692978192818471827121809174847382738173807371437043) = box27136_13_gram96_run64 :=
  run_from_eq row27136Orientation.signs 32 43 0xa064a6b3a6926472a07260727062764292818271649042802180634060a9a6976497a2974297a097a296927680947094a97491749074a6b3ba537692647290628291978192818271ba5142802180637063a9b198a69792766394a194a97491746074814380437692b9829781928182712180649792768473814380437692978192818471827121809174847382738173807371437043 box27136_13_gram96_run0_eq (run_from_eq row27136Orientation.signs 32 11 0xa064a6b3a6926472a07260727062764292818271649042802180634060a9a6976497a2974297a097a296927680947094a97491749074a6b3ba537692647290628291978192818271ba5142802180637063a9b198a697 box27136_13_gram96_run32_eq (box27136_13_gram96_run64_eq))

def box27136_13_gram96 : Tree 12 := .close 75 0xa064a6b3a6926472a07260727062764292818271649042802180634060a9a6976497a2974297a097a296927680947094a97491749074a6b3ba537692647290628291978192818271ba5142802180637063a9b198a69792766394a194a97491746074814380437692b9829781928182712180649792768473814380437692978192818471827121809174847382738173807371437043
private theorem box27136_13_gram96_checked : box27136_13_gram96.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram95_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram96_run (by decide +kernel)

private def box27136_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram95_right.bind (run row27136Orientation.signs 32 0x6074647260727062764264a076a942a7a69764974297a29692766094764264a0a690a697649742979276a6b3769260729062927163a0428060a9a6979276a974a074a6b376926072978192718271a041637063a960a9a69792766394a17481437692607297819271218084309276a194a094a974ba53814380437692978192818271218071408430a374937491749074847382738173807371437043))).map Grid.toRows)
private def box27136_13_gram97_run0 : Option (Grid 12) := box27136_13_gram97_run0Rows.map Grid.ofRows
private theorem box27136_13_gram97_run0_eq : (box27136_13_gram95_right.bind (run row27136Orientation.signs 32 0x6074647260727062764264a076a942a7a69764974297a29692766094764264a0a690a697649742979276a6b3769260729062927163a0428060a9a6979276a974a074a6b376926072978192718271a041637063a960a9a69792766394a17481437692607297819271218084309276a194a094a974ba53814380437692978192818271218071408430a374937491749074847382738173807371437043)) = box27136_13_gram97_run0 := by decide +kernel

private def box27136_13_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram97_run0.bind (run row27136Orientation.signs 32 0x6074647260727062764264a076a942a7a69764974297a29692766094764264a0a690a697649742979276a6b3769260729062927163a0428060a9a6979276a974a074a6b376926072978192718271a041637063a960a9a69792766394))).map Grid.toRows)
private def box27136_13_gram97_run32 : Option (Grid 12) := box27136_13_gram97_run32Rows.map Grid.ofRows
private theorem box27136_13_gram97_run32_eq : (box27136_13_gram97_run0.bind (run row27136Orientation.signs 32 0x6074647260727062764264a076a942a7a69764974297a29692766094764264a0a690a697649742979276a6b3769260729062927163a0428060a9a6979276a974a074a6b376926072978192718271a041637063a960a9a69792766394)) = box27136_13_gram97_run32 := by decide +kernel

private def box27136_13_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram97_run32.bind (run row27136Orientation.signs 14 0x6074647260727062764264a076a942a7a69764974297a29692766094))).map Grid.toRows)
private def box27136_13_gram97_run64 : Option (Grid 12) := box27136_13_gram97_run64Rows.map Grid.ofRows
private theorem box27136_13_gram97_run64_eq : (box27136_13_gram97_run32.bind (run row27136Orientation.signs 14 0x6074647260727062764264a076a942a7a69764974297a29692766094)) = box27136_13_gram97_run64 := by decide +kernel

private theorem box27136_13_gram97_run : box27136_13_gram95_right.bind (run row27136Orientation.signs 78 0x6074647260727062764264a076a942a7a69764974297a29692766094764264a0a690a697649742979276a6b3769260729062927163a0428060a9a6979276a974a074a6b376926072978192718271a041637063a960a9a69792766394a17481437692607297819271218084309276a194a094a974ba53814380437692978192818271218071408430a374937491749074847382738173807371437043) = box27136_13_gram97_run64 :=
  run_from_eq row27136Orientation.signs 32 46 0x6074647260727062764264a076a942a7a69764974297a29692766094764264a0a690a697649742979276a6b3769260729062927163a0428060a9a6979276a974a074a6b376926072978192718271a041637063a960a9a69792766394a17481437692607297819271218084309276a194a094a974ba53814380437692978192818271218071408430a374937491749074847382738173807371437043 box27136_13_gram97_run0_eq (run_from_eq row27136Orientation.signs 32 14 0x6074647260727062764264a076a942a7a69764974297a29692766094764264a0a690a697649742979276a6b3769260729062927163a0428060a9a6979276a974a074a6b376926072978192718271a041637063a960a9a69792766394 box27136_13_gram97_run32_eq (box27136_13_gram97_run64_eq))

def box27136_13_gram97 : Tree 12 := .close 78 0x6074647260727062764264a076a942a7a69764974297a29692766094764264a0a690a697649742979276a6b3769260729062927163a0428060a9a6979276a974a074a6b376926072978192718271a041637063a960a9a69792766394a17481437692607297819271218084309276a194a094a974ba53814380437692978192818271218071408430a374937491749074847382738173807371437043
private theorem box27136_13_gram97_checked : box27136_13_gram97.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram95_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram97_run (by decide +kernel)

def box27136_13_gram95 : Tree 12 := .split 5 0x927676929271a3747143 3 7 (148021283940930) box27136_13_gram96 box27136_13_gram97
private theorem box27136_13_gram95_checked : box27136_13_gram95.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram89_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram95_run box27136_13_gram95_left_eq box27136_13_gram95_right_eq box27136_13_gram96_checked box27136_13_gram97_checked

def box27136_13_gram89 : Tree 12 := .split 3 0x218082738073 4 7 (-48248757810312) box27136_13_gram90 box27136_13_gram95
private theorem box27136_13_gram89_checked : box27136_13_gram89.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram88_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram89_run box27136_13_gram89_left_eq box27136_13_gram89_right_eq box27136_13_gram90_checked box27136_13_gram95_checked

private def box27136_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram88_right.bind (run row27136Orientation.signs 32 0x207676a460a4a6b3647263726072764264904280a64063a960a9a697649742979276a974a074a6b3ba5390438043769263726072978192818271a04121803270814071406394a3749374a174917484738273807371437043))).map Grid.toRows)
private def box27136_13_gram98_run0 : Option (Grid 12) := box27136_13_gram98_run0Rows.map Grid.ofRows
private theorem box27136_13_gram98_run0_eq : (box27136_13_gram88_right.bind (run row27136Orientation.signs 32 0x207676a460a4a6b3647263726072764264904280a64063a960a9a697649742979276a974a074a6b3ba5390438043769263726072978192818271a04121803270814071406394a3749374a174917484738273807371437043)) = box27136_13_gram98_run0 := by decide +kernel

private def box27136_13_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram98_run0.bind (run row27136Orientation.signs 12 0x207676a460a4a6b3647263726072764264904280a64063a9))).map Grid.toRows)
private def box27136_13_gram98_run32 : Option (Grid 12) := box27136_13_gram98_run32Rows.map Grid.ofRows
private theorem box27136_13_gram98_run32_eq : (box27136_13_gram98_run0.bind (run row27136Orientation.signs 12 0x207676a460a4a6b3647263726072764264904280a64063a9)) = box27136_13_gram98_run32 := by decide +kernel

private theorem box27136_13_gram98_run : box27136_13_gram88_right.bind (run row27136Orientation.signs 44 0x207676a460a4a6b3647263726072764264904280a64063a960a9a697649742979276a974a074a6b3ba5390438043769263726072978192818271a04121803270814071406394a3749374a174917484738273807371437043) = box27136_13_gram98_run32 :=
  run_from_eq row27136Orientation.signs 32 12 0x207676a460a4a6b3647263726072764264904280a64063a960a9a697649742979276a974a074a6b3ba5390438043769263726072978192818271a04121803270814071406394a3749374a174917484738273807371437043 box27136_13_gram98_run0_eq (box27136_13_gram98_run32_eq)

def box27136_13_gram98 : Tree 12 := .close 44 0x207676a460a4a6b3647263726072764264904280a64063a960a9a697649742979276a974a074a6b3ba5390438043769263726072978192818271a04121803270814071406394a3749374a174917484738273807371437043
private theorem box27136_13_gram98_checked : box27136_13_gram98.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram88_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram98_run (by decide +kernel)

def box27136_13_gram88 : Tree 12 := .split 7 0x607271406497a194a974a6747043 3 7 (153561165931352) box27136_13_gram89 box27136_13_gram98
private theorem box27136_13_gram88_checked : box27136_13_gram88.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram87_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram88_run box27136_13_gram88_left_eq box27136_13_gram88_right_eq box27136_13_gram89_checked box27136_13_gram98_checked

private theorem box27136_13_gram99_run : box27136_13_gram87_right.bind (run row27136Orientation.signs 0 0x0) = box27136_13_gram87_right :=
  run_from_zero row27136Orientation.signs 0 box27136_13_gram87_right

private def box27136_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram87_right 0 0 3 7 (153561165931352) false).map Grid.toRows)
private def box27136_13_gram99_left : Option (Grid 12) := box27136_13_gram99_leftRows.map Grid.ofRows
private theorem box27136_13_gram99_left_eq : splitChild? row27136Orientation.signs box27136_13_gram87_right 0 0 3 7 (153561165931352) false = box27136_13_gram99_left := by decide +kernel

private def box27136_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram87_right 0 0 3 7 (153561165931352) true).map Grid.toRows)
private def box27136_13_gram99_right : Option (Grid 12) := box27136_13_gram99_rightRows.map Grid.ofRows
private theorem box27136_13_gram99_right_eq : splitChild? row27136Orientation.signs box27136_13_gram87_right 0 0 3 7 (153561165931352) true = box27136_13_gram99_right := by decide +kernel

private def box27136_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram99_left.bind (run row27136Orientation.signs 5 0x80737143704371407130))).map Grid.toRows)
private def box27136_13_gram100_run0 : Option (Grid 12) := box27136_13_gram100_run0Rows.map Grid.ofRows
private theorem box27136_13_gram100_run0_eq : (box27136_13_gram99_left.bind (run row27136Orientation.signs 5 0x80737143704371407130)) = box27136_13_gram100_run0 := by decide +kernel

private theorem box27136_13_gram100_run : box27136_13_gram99_left.bind (run row27136Orientation.signs 5 0x80737143704371407130) = box27136_13_gram100_run0 :=
  box27136_13_gram100_run0_eq

private def box27136_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram100_run0 0 0 4 7 (-34537780671656) false).map Grid.toRows)
private def box27136_13_gram100_left : Option (Grid 12) := box27136_13_gram100_leftRows.map Grid.ofRows
private theorem box27136_13_gram100_left_eq : splitChild? row27136Orientation.signs box27136_13_gram100_run0 0 0 4 7 (-34537780671656) false = box27136_13_gram100_left := by decide +kernel

private def box27136_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram100_run0 0 0 4 7 (-34537780671656) true).map Grid.toRows)
private def box27136_13_gram100_right : Option (Grid 12) := box27136_13_gram100_rightRows.map Grid.ofRows
private theorem box27136_13_gram100_right_eq : splitChild? row27136Orientation.signs box27136_13_gram100_run0 0 0 4 7 (-34537780671656) true = box27136_13_gram100_right := by decide +kernel

private def box27136_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram100_left.bind (run row27136Orientation.signs 20 0x8143a072847164979276a27481437692927142712180607284718271423121808473827371437043))).map Grid.toRows)
private def box27136_13_gram101_run0 : Option (Grid 12) := box27136_13_gram101_run0Rows.map Grid.ofRows
private theorem box27136_13_gram101_run0_eq : (box27136_13_gram100_left.bind (run row27136Orientation.signs 20 0x8143a072847164979276a27481437692927142712180607284718271423121808473827371437043)) = box27136_13_gram101_run0 := by decide +kernel

private theorem box27136_13_gram101_run : box27136_13_gram100_left.bind (run row27136Orientation.signs 20 0x8143a072847164979276a27481437692927142712180607284718271423121808473827371437043) = box27136_13_gram101_run0 :=
  box27136_13_gram101_run0_eq

private def box27136_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram101_run0 0 0 3 7 (148021283940930) false).map Grid.toRows)
private def box27136_13_gram101_left : Option (Grid 12) := box27136_13_gram101_leftRows.map Grid.ofRows
private theorem box27136_13_gram101_left_eq : splitChild? row27136Orientation.signs box27136_13_gram101_run0 0 0 3 7 (148021283940930) false = box27136_13_gram101_left := by decide +kernel

private def box27136_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram101_run0 0 0 3 7 (148021283940930) true).map Grid.toRows)
private def box27136_13_gram101_right : Option (Grid 12) := box27136_13_gram101_rightRows.map Grid.ofRows
private theorem box27136_13_gram101_right_eq : splitChild? row27136Orientation.signs box27136_13_gram101_run0 0 0 3 7 (148021283940930) true = box27136_13_gram101_right := by decide +kernel

private def box27136_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram101_left.bind (run row27136Orientation.signs 25 0x9062928190818271218060a9a6979276a9749174a0749074814380437692a072978192818271218091748473807371437043))).map Grid.toRows)
private def box27136_13_gram102_run0 : Option (Grid 12) := box27136_13_gram102_run0Rows.map Grid.ofRows
private theorem box27136_13_gram102_run0_eq : (box27136_13_gram101_left.bind (run row27136Orientation.signs 25 0x9062928190818271218060a9a6979276a9749174a0749074814380437692a072978192818271218091748473807371437043)) = box27136_13_gram102_run0 := by decide +kernel

private theorem box27136_13_gram102_run : box27136_13_gram101_left.bind (run row27136Orientation.signs 25 0x9062928190818271218060a9a6979276a9749174a0749074814380437692a072978192818271218091748473807371437043) = box27136_13_gram102_run0 :=
  box27136_13_gram102_run0_eq

def box27136_13_gram102 : Tree 12 := .close 25 0x9062928190818271218060a9a6979276a9749174a0749074814380437692a072978192818271218091748473807371437043
private theorem box27136_13_gram102_checked : box27136_13_gram102.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram101_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram102_run (by decide +kernel)

private def box27136_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram101_right.bind (run row27136Orientation.signs 32 0x64206497429792767692609290629781928190818271218060a9a6979276a97491749074a6b3ba538143804376926372607297819281827142712180327063949384a674a3749174a0748473807381437143704384718271))).map Grid.toRows)
private def box27136_13_gram103_run0 : Option (Grid 12) := box27136_13_gram103_run0Rows.map Grid.ofRows
private theorem box27136_13_gram103_run0_eq : (box27136_13_gram101_right.bind (run row27136Orientation.signs 32 0x64206497429792767692609290629781928190818271218060a9a6979276a97491749074a6b3ba538143804376926372607297819281827142712180327063949384a674a3749174a0748473807381437143704384718271)) = box27136_13_gram103_run0 := by decide +kernel

private def box27136_13_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram103_run0.bind (run row27136Orientation.signs 12 0x642064974297927676926092906297819281908182712180))).map Grid.toRows)
private def box27136_13_gram103_run32 : Option (Grid 12) := box27136_13_gram103_run32Rows.map Grid.ofRows
private theorem box27136_13_gram103_run32_eq : (box27136_13_gram103_run0.bind (run row27136Orientation.signs 12 0x642064974297927676926092906297819281908182712180)) = box27136_13_gram103_run32 := by decide +kernel

private theorem box27136_13_gram103_run : box27136_13_gram101_right.bind (run row27136Orientation.signs 44 0x64206497429792767692609290629781928190818271218060a9a6979276a97491749074a6b3ba538143804376926372607297819281827142712180327063949384a674a3749174a0748473807381437143704384718271) = box27136_13_gram103_run32 :=
  run_from_eq row27136Orientation.signs 32 12 0x64206497429792767692609290629781928190818271218060a9a6979276a97491749074a6b3ba538143804376926372607297819281827142712180327063949384a674a3749174a0748473807381437143704384718271 box27136_13_gram103_run0_eq (box27136_13_gram103_run32_eq)

def box27136_13_gram103 : Tree 12 := .close 44 0x64206497429792767692609290629781928190818271218060a9a6979276a97491749074a6b3ba538143804376926372607297819281827142712180327063949384a674a3749174a0748473807381437143704384718271
private theorem box27136_13_gram103_checked : box27136_13_gram103.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram101_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram103_run (by decide +kernel)

def box27136_13_gram101 : Tree 12 := .split 20 0x8143a072847164979276a27481437692927142712180607284718271423121808473827371437043 3 7 (148021283940930) box27136_13_gram102 box27136_13_gram103
private theorem box27136_13_gram101_checked : box27136_13_gram101.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram100_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram101_run box27136_13_gram101_left_eq box27136_13_gram101_right_eq box27136_13_gram102_checked box27136_13_gram103_checked

private def box27136_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram100_right.bind (run row27136Orientation.signs 32 0x90747082976290628291928182712180609792769174907460747692649282919781928182712180917481438043827142712180847382738073714370438471))).map Grid.toRows)
private def box27136_13_gram104_run0 : Option (Grid 12) := box27136_13_gram104_run0Rows.map Grid.ofRows
private theorem box27136_13_gram104_run0_eq : (box27136_13_gram100_right.bind (run row27136Orientation.signs 32 0x90747082976290628291928182712180609792769174907460747692649282919781928182712180917481438043827142712180847382738073714370438471)) = box27136_13_gram104_run0 := by decide +kernel

private theorem box27136_13_gram104_run : box27136_13_gram100_right.bind (run row27136Orientation.signs 32 0x90747082976290628291928182712180609792769174907460747692649282919781928182712180917481438043827142712180847382738073714370438471) = box27136_13_gram104_run0 :=
  box27136_13_gram104_run0_eq

def box27136_13_gram104 : Tree 12 := .close 32 0x90747082976290628291928182712180609792769174907460747692649282919781928182712180917481438043827142712180847382738073714370438471
private theorem box27136_13_gram104_checked : box27136_13_gram104.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram100_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram104_run (by decide +kernel)

def box27136_13_gram100 : Tree 12 := .split 5 0x80737143704371407130 4 7 (-34537780671656) box27136_13_gram101 box27136_13_gram104
private theorem box27136_13_gram100_checked : box27136_13_gram100.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram99_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram100_run box27136_13_gram100_left_eq box27136_13_gram100_right_eq box27136_13_gram101_checked box27136_13_gram104_checked

private def box27136_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram99_right.bind (run row27136Orientation.signs 5 0x60722180827380737043))).map Grid.toRows)
private def box27136_13_gram105_run0 : Option (Grid 12) := box27136_13_gram105_run0Rows.map Grid.ofRows
private theorem box27136_13_gram105_run0_eq : (box27136_13_gram99_right.bind (run row27136Orientation.signs 5 0x60722180827380737043)) = box27136_13_gram105_run0 := by decide +kernel

private theorem box27136_13_gram105_run : box27136_13_gram99_right.bind (run row27136Orientation.signs 5 0x60722180827380737043) = box27136_13_gram105_run0 :=
  box27136_13_gram105_run0_eq

private def box27136_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram105_run0 0 0 4 7 (-34537780671656) false).map Grid.toRows)
private def box27136_13_gram105_left : Option (Grid 12) := box27136_13_gram105_leftRows.map Grid.ofRows
private theorem box27136_13_gram105_left_eq : splitChild? row27136Orientation.signs box27136_13_gram105_run0 0 0 4 7 (-34537780671656) false = box27136_13_gram105_left := by decide +kernel

private def box27136_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram105_run0 0 0 4 7 (-34537780671656) true).map Grid.toRows)
private def box27136_13_gram105_right : Option (Grid 12) := box27136_13_gram105_rightRows.map Grid.ofRows
private theorem box27136_13_gram105_right_eq : splitChild? row27136Orientation.signs box27136_13_gram105_run0 0 0 4 7 (-34537780671656) true = box27136_13_gram105_right := by decide +kernel

private def box27136_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram105_left.bind (run row27136Orientation.signs 32 0x42979276427676a4a694a974a6b36472978164904280764063409140631063a9a694a97461746074a6b3814380436472607290629271827184906490428021807640843064979276607480436072906284907640a697649760746072906276406497927660748143607276406120649776926072978184719271927660748143769297818471927192766394814376929781927182712180843064979276ba538143804376926372978184719271827132707140a3749174847371437043))).map Grid.toRows)
private def box27136_13_gram106_run0 : Option (Grid 12) := box27136_13_gram106_run0Rows.map Grid.ofRows
private theorem box27136_13_gram106_run0_eq : (box27136_13_gram105_left.bind (run row27136Orientation.signs 32 0x42979276427676a4a694a974a6b36472978164904280764063409140631063a9a694a97461746074a6b3814380436472607290629271827184906490428021807640843064979276607480436072906284907640a697649760746072906276406497927660748143607276406120649776926072978184719271927660748143769297818471927192766394814376929781927182712180843064979276ba538143804376926372978184719271827132707140a3749174847371437043)) = box27136_13_gram106_run0 := by decide +kernel

private def box27136_13_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram106_run0.bind (run row27136Orientation.signs 32 0x42979276427676a4a694a974a6b36472978164904280764063409140631063a9a694a97461746074a6b3814380436472607290629271827184906490428021807640843064979276607480436072906284907640a69764976074607290627640649792766074814360727640612064977692607297818471927192766074))).map Grid.toRows)
private def box27136_13_gram106_run32 : Option (Grid 12) := box27136_13_gram106_run32Rows.map Grid.ofRows
private theorem box27136_13_gram106_run32_eq : (box27136_13_gram106_run0.bind (run row27136Orientation.signs 32 0x42979276427676a4a694a974a6b36472978164904280764063409140631063a9a694a97461746074a6b3814380436472607290629271827184906490428021807640843064979276607480436072906284907640a69764976074607290627640649792766074814360727640612064977692607297818471927192766074)) = box27136_13_gram106_run32 := by decide +kernel

private def box27136_13_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram106_run32.bind (run row27136Orientation.signs 31 0x42979276427676a4a694a974a6b36472978164904280764063409140631063a9a694a97461746074a6b38143804364726072906292718271849064904280))).map Grid.toRows)
private def box27136_13_gram106_run64 : Option (Grid 12) := box27136_13_gram106_run64Rows.map Grid.ofRows
private theorem box27136_13_gram106_run64_eq : (box27136_13_gram106_run32.bind (run row27136Orientation.signs 31 0x42979276427676a4a694a974a6b36472978164904280764063409140631063a9a694a97461746074a6b38143804364726072906292718271849064904280)) = box27136_13_gram106_run64 := by decide +kernel

private theorem box27136_13_gram106_run : box27136_13_gram105_left.bind (run row27136Orientation.signs 95 0x42979276427676a4a694a974a6b36472978164904280764063409140631063a9a694a97461746074a6b3814380436472607290629271827184906490428021807640843064979276607480436072906284907640a697649760746072906276406497927660748143607276406120649776926072978184719271927660748143769297818471927192766394814376929781927182712180843064979276ba538143804376926372978184719271827132707140a3749174847371437043) = box27136_13_gram106_run64 :=
  run_from_eq row27136Orientation.signs 32 63 0x42979276427676a4a694a974a6b36472978164904280764063409140631063a9a694a97461746074a6b3814380436472607290629271827184906490428021807640843064979276607480436072906284907640a697649760746072906276406497927660748143607276406120649776926072978184719271927660748143769297818471927192766394814376929781927182712180843064979276ba538143804376926372978184719271827132707140a3749174847371437043 box27136_13_gram106_run0_eq (run_from_eq row27136Orientation.signs 32 31 0x42979276427676a4a694a974a6b36472978164904280764063409140631063a9a694a97461746074a6b3814380436472607290629271827184906490428021807640843064979276607480436072906284907640a69764976074607290627640649792766074814360727640612064977692607297818471927192766074 box27136_13_gram106_run32_eq (box27136_13_gram106_run64_eq))

def box27136_13_gram106 : Tree 12 := .close 95 0x42979276427676a4a694a974a6b36472978164904280764063409140631063a9a694a97461746074a6b3814380436472607290629271827184906490428021807640843064979276607480436072906284907640a697649760746072906276406497927660748143607276406120649776926072978184719271927660748143769297818471927192766394814376929781927182712180843064979276ba538143804376926372978184719271827132707140a3749174847371437043
private theorem box27136_13_gram106_checked : box27136_13_gram106.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram105_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram106_run (by decide +kernel)

private def box27136_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram105_right.bind (run row27136Orientation.signs 10 0x927676929276769292719781827142a771437140))).map Grid.toRows)
private def box27136_13_gram107_run0 : Option (Grid 12) := box27136_13_gram107_run0Rows.map Grid.ofRows
private theorem box27136_13_gram107_run0_eq : (box27136_13_gram105_right.bind (run row27136Orientation.signs 10 0x927676929276769292719781827142a771437140)) = box27136_13_gram107_run0 := by decide +kernel

private theorem box27136_13_gram107_run : box27136_13_gram105_right.bind (run row27136Orientation.signs 10 0x927676929276769292719781827142a771437140) = box27136_13_gram107_run0 :=
  box27136_13_gram107_run0_eq

private def box27136_13_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram107_run0 0 0 3 7 (159101047921774) false).map Grid.toRows)
private def box27136_13_gram107_left : Option (Grid 12) := box27136_13_gram107_leftRows.map Grid.ofRows
private theorem box27136_13_gram107_left_eq : splitChild? row27136Orientation.signs box27136_13_gram107_run0 0 0 3 7 (159101047921774) false = box27136_13_gram107_left := by decide +kernel

private def box27136_13_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram107_run0 0 0 3 7 (159101047921774) true).map Grid.toRows)
private def box27136_13_gram107_right : Option (Grid 12) := box27136_13_gram107_rightRows.map Grid.ofRows
private theorem box27136_13_gram107_right_eq : splitChild? row27136Orientation.signs box27136_13_gram107_run0 0 0 3 7 (159101047921774) true = box27136_13_gram107_right := by decide +kernel

private def box27136_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram107_left.bind (run row27136Orientation.signs 32 0x20969276907476927092609290629781928190818271218092769174607481438043769264926472978192818471827142712180917484738173807371437043))).map Grid.toRows)
private def box27136_13_gram108_run0 : Option (Grid 12) := box27136_13_gram108_run0Rows.map Grid.ofRows
private theorem box27136_13_gram108_run0_eq : (box27136_13_gram107_left.bind (run row27136Orientation.signs 32 0x20969276907476927092609290629781928190818271218092769174607481438043769264926472978192818471827142712180917484738173807371437043)) = box27136_13_gram108_run0 := by decide +kernel

private theorem box27136_13_gram108_run : box27136_13_gram107_left.bind (run row27136Orientation.signs 32 0x20969276907476927092609290629781928190818271218092769174607481438043769264926472978192818471827142712180917484738173807371437043) = box27136_13_gram108_run0 :=
  box27136_13_gram108_run0_eq

def box27136_13_gram108 : Tree 12 := .close 32 0x20969276907476927092609290629781928190818271218092769174607481438043769264926472978192818471827142712180917484738173807371437043
private theorem box27136_13_gram108_checked : box27136_13_gram108.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram107_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram108_run (by decide +kernel)

private def box27136_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram107_right.bind (run row27136Orientation.signs 32 0x2096927676946094907490647092647260729062978192818271649042802180764064979276907460748143647260729062829197819281827121807640843064979276607481438043769264926472607297819281827142714280218071408430917484738173807371437043))).map Grid.toRows)
private def box27136_13_gram109_run0 : Option (Grid 12) := box27136_13_gram109_run0Rows.map Grid.ofRows
private theorem box27136_13_gram109_run0_eq : (box27136_13_gram107_right.bind (run row27136Orientation.signs 32 0x2096927676946094907490647092647260729062978192818271649042802180764064979276907460748143647260729062829197819281827121807640843064979276607481438043769264926472607297819281827142714280218071408430917484738173807371437043)) = box27136_13_gram109_run0 := by decide +kernel

private def box27136_13_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram109_run0.bind (run row27136Orientation.signs 23 0x20969276769460949074906470926472607290629781928182716490428021807640649792769074607481436472))).map Grid.toRows)
private def box27136_13_gram109_run32 : Option (Grid 12) := box27136_13_gram109_run32Rows.map Grid.ofRows
private theorem box27136_13_gram109_run32_eq : (box27136_13_gram109_run0.bind (run row27136Orientation.signs 23 0x20969276769460949074906470926472607290629781928182716490428021807640649792769074607481436472)) = box27136_13_gram109_run32 := by decide +kernel

private theorem box27136_13_gram109_run : box27136_13_gram107_right.bind (run row27136Orientation.signs 55 0x2096927676946094907490647092647260729062978192818271649042802180764064979276907460748143647260729062829197819281827121807640843064979276607481438043769264926472607297819281827142714280218071408430917484738173807371437043) = box27136_13_gram109_run32 :=
  run_from_eq row27136Orientation.signs 32 23 0x2096927676946094907490647092647260729062978192818271649042802180764064979276907460748143647260729062829197819281827121807640843064979276607481438043769264926472607297819281827142714280218071408430917484738173807371437043 box27136_13_gram109_run0_eq (box27136_13_gram109_run32_eq)

def box27136_13_gram109 : Tree 12 := .close 55 0x2096927676946094907490647092647260729062978192818271649042802180764064979276907460748143647260729062829197819281827121807640843064979276607481438043769264926472607297819281827142714280218071408430917484738173807371437043
private theorem box27136_13_gram109_checked : box27136_13_gram109.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram107_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram109_run (by decide +kernel)

def box27136_13_gram107 : Tree 12 := .split 10 0x927676929276769292719781827142a771437140 3 7 (159101047921774) box27136_13_gram108 box27136_13_gram109
private theorem box27136_13_gram107_checked : box27136_13_gram107.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram105_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram107_run box27136_13_gram107_left_eq box27136_13_gram107_right_eq box27136_13_gram108_checked box27136_13_gram109_checked

def box27136_13_gram105 : Tree 12 := .split 5 0x60722180827380737043 4 7 (-34537780671656) box27136_13_gram106 box27136_13_gram107
private theorem box27136_13_gram105_checked : box27136_13_gram105.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram99_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram105_run box27136_13_gram105_left_eq box27136_13_gram105_right_eq box27136_13_gram106_checked box27136_13_gram107_checked

def box27136_13_gram99 : Tree 12 := .split 0 0x0 3 7 (153561165931352) box27136_13_gram100 box27136_13_gram105
private theorem box27136_13_gram99_checked : box27136_13_gram99.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram87_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram99_run box27136_13_gram99_left_eq box27136_13_gram99_right_eq box27136_13_gram100_checked box27136_13_gram105_checked

def box27136_13_gram87 : Tree 12 := .split 4 0x9043607293747043 4 7 (-41393269240984) box27136_13_gram88 box27136_13_gram99
theorem box27136_13_gram87_checked : box27136_13_gram87.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram75_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram87_run box27136_13_gram87_left_eq box27136_13_gram87_right_eq box27136_13_gram88_checked box27136_13_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
