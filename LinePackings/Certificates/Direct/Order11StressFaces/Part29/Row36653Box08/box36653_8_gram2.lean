module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

/-! # Gram checks for row 36653 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_8_gram2_run : box36653_8_gram1_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram1_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram1_left

private def box36653_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram1_left 0 0 5 8 (-97103733158908) false).map Grid.toRows)
private def box36653_8_gram2_left : Option (Grid 11) := box36653_8_gram2_leftRows.map Grid.ofRows
private theorem box36653_8_gram2_left_eq : splitChild? row36653Orientation.signs box36653_8_gram1_left 0 0 5 8 (-97103733158908) false = box36653_8_gram2_left := by decide +kernel

private def box36653_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram1_left 0 0 5 8 (-97103733158908) true).map Grid.toRows)
private def box36653_8_gram2_right : Option (Grid 11) := box36653_8_gram2_rightRows.map Grid.ofRows
private theorem box36653_8_gram2_right_eq : splitChild? row36653Orientation.signs box36653_8_gram1_left 0 0 5 8 (-97103733158908) true = box36653_8_gram2_right := by decide +kernel

private theorem box36653_8_gram3_run : box36653_8_gram2_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram2_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram2_left

private def box36653_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram2_left 0 0 0 5 (46612339976207) false).map Grid.toRows)
private def box36653_8_gram3_left : Option (Grid 11) := box36653_8_gram3_leftRows.map Grid.ofRows
private theorem box36653_8_gram3_left_eq : splitChild? row36653Orientation.signs box36653_8_gram2_left 0 0 0 5 (46612339976207) false = box36653_8_gram3_left := by decide +kernel

private def box36653_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram2_left 0 0 0 5 (46612339976207) true).map Grid.toRows)
private def box36653_8_gram3_right : Option (Grid 11) := box36653_8_gram3_rightRows.map Grid.ofRows
private theorem box36653_8_gram3_right_eq : splitChild? row36653Orientation.signs box36653_8_gram2_left 0 0 0 5 (46612339976207) true = box36653_8_gram3_right := by decide +kernel

private def box36653_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram3_left.bind (run row36653Orientation.signs 7 0x5021215050212150a05150212150))).map Grid.toRows)
private def box36653_8_gram4_run0 : Option (Grid 11) := box36653_8_gram4_run0Rows.map Grid.ofRows
private theorem box36653_8_gram4_run0_eq : (box36653_8_gram3_left.bind (run row36653Orientation.signs 7 0x5021215050212150a05150212150)) = box36653_8_gram4_run0 := by decide +kernel

private theorem box36653_8_gram4_run : box36653_8_gram3_left.bind (run row36653Orientation.signs 7 0x5021215050212150a05150212150) = box36653_8_gram4_run0 :=
  box36653_8_gram4_run0_eq

private def box36653_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram4_run0 0 0 0 8 (46612339976207) false).map Grid.toRows)
private def box36653_8_gram4_left : Option (Grid 11) := box36653_8_gram4_leftRows.map Grid.ofRows
private theorem box36653_8_gram4_left_eq : splitChild? row36653Orientation.signs box36653_8_gram4_run0 0 0 0 8 (46612339976207) false = box36653_8_gram4_left := by decide +kernel

private def box36653_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram4_run0 0 0 0 8 (46612339976207) true).map Grid.toRows)
private def box36653_8_gram4_right : Option (Grid 11) := box36653_8_gram4_rightRows.map Grid.ofRows
private theorem box36653_8_gram4_right_eq : splitChild? row36653Orientation.signs box36653_8_gram4_run0 0 0 0 8 (46612339976207) true = box36653_8_gram4_right := by decide +kernel

private def box36653_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram4_left.bind (run row36653Orientation.signs 5 0x80a5a083851080a5a083))).map Grid.toRows)
private def box36653_8_gram5_run0 : Option (Grid 11) := box36653_8_gram5_run0Rows.map Grid.ofRows
private theorem box36653_8_gram5_run0_eq : (box36653_8_gram4_left.bind (run row36653Orientation.signs 5 0x80a5a083851080a5a083)) = box36653_8_gram5_run0 := by decide +kernel

private theorem box36653_8_gram5_run : box36653_8_gram4_left.bind (run row36653Orientation.signs 5 0x80a5a083851080a5a083) = box36653_8_gram5_run0 :=
  box36653_8_gram5_run0_eq

def box36653_8_gram5 : Tree 11 := .close 5 0x80a5a083851080a5a083
private theorem box36653_8_gram5_checked : box36653_8_gram5.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram5_run (by decide +kernel)

private def box36653_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram4_right.bind (run row36653Orientation.signs 2 0x82108150))).map Grid.toRows)
private def box36653_8_gram6_run0 : Option (Grid 11) := box36653_8_gram6_run0Rows.map Grid.ofRows
private theorem box36653_8_gram6_run0_eq : (box36653_8_gram4_right.bind (run row36653Orientation.signs 2 0x82108150)) = box36653_8_gram6_run0 := by decide +kernel

private theorem box36653_8_gram6_run : box36653_8_gram4_right.bind (run row36653Orientation.signs 2 0x82108150) = box36653_8_gram6_run0 :=
  box36653_8_gram6_run0_eq

private def box36653_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram6_run0 0 0 5 8 (-147595126341609) false).map Grid.toRows)
private def box36653_8_gram6_left : Option (Grid 11) := box36653_8_gram6_leftRows.map Grid.ofRows
private theorem box36653_8_gram6_left_eq : splitChild? row36653Orientation.signs box36653_8_gram6_run0 0 0 5 8 (-147595126341609) false = box36653_8_gram6_left := by decide +kernel

private def box36653_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram6_run0 0 0 5 8 (-147595126341609) true).map Grid.toRows)
private def box36653_8_gram6_right : Option (Grid 11) := box36653_8_gram6_rightRows.map Grid.ofRows
private theorem box36653_8_gram6_right_eq : splitChild? row36653Orientation.signs box36653_8_gram6_run0 0 0 5 8 (-147595126341609) true = box36653_8_gram6_right := by decide +kernel

private def box36653_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a083a052a285))).map Grid.toRows)
private def box36653_8_gram7_run0 : Option (Grid 11) := box36653_8_gram7_run0Rows.map Grid.ofRows
private theorem box36653_8_gram7_run0_eq : (box36653_8_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a083a052a285)) = box36653_8_gram7_run0 := by decide +kernel

private theorem box36653_8_gram7_run : box36653_8_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a083a052a285) = box36653_8_gram7_run0 :=
  box36653_8_gram7_run0_eq

def box36653_8_gram7 : Tree 11 := .close 4 0x80a5a083a052a285
private theorem box36653_8_gram7_checked : box36653_8_gram7.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram7_run (by decide +kernel)

private def box36653_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a083a052a285))).map Grid.toRows)
private def box36653_8_gram8_run0 : Option (Grid 11) := box36653_8_gram8_run0Rows.map Grid.ofRows
private theorem box36653_8_gram8_run0_eq : (box36653_8_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a083a052a285)) = box36653_8_gram8_run0 := by decide +kernel

private theorem box36653_8_gram8_run : box36653_8_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a083a052a285) = box36653_8_gram8_run0 :=
  box36653_8_gram8_run0_eq

def box36653_8_gram8 : Tree 11 := .close 4 0x80a5a083a052a285
private theorem box36653_8_gram8_checked : box36653_8_gram8.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram8_run (by decide +kernel)

def box36653_8_gram6 : Tree 11 := .split 2 0x82108150 5 8 (-147595126341609) box36653_8_gram7 box36653_8_gram8
private theorem box36653_8_gram6_checked : box36653_8_gram6.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram6_run box36653_8_gram6_left_eq box36653_8_gram6_right_eq box36653_8_gram7_checked box36653_8_gram8_checked

def box36653_8_gram4 : Tree 11 := .split 7 0x5021215050212150a05150212150 0 8 (46612339976207) box36653_8_gram5 box36653_8_gram6
private theorem box36653_8_gram4_checked : box36653_8_gram4.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram4_run box36653_8_gram4_left_eq box36653_8_gram4_right_eq box36653_8_gram5_checked box36653_8_gram6_checked

private def box36653_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram3_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram9_run0 : Option (Grid 11) := box36653_8_gram9_run0Rows.map Grid.ofRows
private theorem box36653_8_gram9_run0_eq : (box36653_8_gram3_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram9_run0 := by decide +kernel

private theorem box36653_8_gram9_run : box36653_8_gram3_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram9_run0 :=
  box36653_8_gram9_run0_eq

private def box36653_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram9_run0 0 0 0 8 (46612339976207) false).map Grid.toRows)
private def box36653_8_gram9_left : Option (Grid 11) := box36653_8_gram9_leftRows.map Grid.ofRows
private theorem box36653_8_gram9_left_eq : splitChild? row36653Orientation.signs box36653_8_gram9_run0 0 0 0 8 (46612339976207) false = box36653_8_gram9_left := by decide +kernel

private def box36653_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram9_run0 0 0 0 8 (46612339976207) true).map Grid.toRows)
private def box36653_8_gram9_right : Option (Grid 11) := box36653_8_gram9_rightRows.map Grid.ofRows
private theorem box36653_8_gram9_right_eq : splitChild? row36653Orientation.signs box36653_8_gram9_run0 0 0 0 8 (46612339976207) true = box36653_8_gram9_right := by decide +kernel

private def box36653_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram9_left.bind (run row36653Orientation.signs 4 0x82303210a0833180))).map Grid.toRows)
private def box36653_8_gram10_run0 : Option (Grid 11) := box36653_8_gram10_run0Rows.map Grid.ofRows
private theorem box36653_8_gram10_run0_eq : (box36653_8_gram9_left.bind (run row36653Orientation.signs 4 0x82303210a0833180)) = box36653_8_gram10_run0 := by decide +kernel

private theorem box36653_8_gram10_run : box36653_8_gram9_left.bind (run row36653Orientation.signs 4 0x82303210a0833180) = box36653_8_gram10_run0 :=
  box36653_8_gram10_run0_eq

private def box36653_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram10_run0 0 0 5 8 (-147595126341609) false).map Grid.toRows)
private def box36653_8_gram10_left : Option (Grid 11) := box36653_8_gram10_leftRows.map Grid.ofRows
private theorem box36653_8_gram10_left_eq : splitChild? row36653Orientation.signs box36653_8_gram10_run0 0 0 5 8 (-147595126341609) false = box36653_8_gram10_left := by decide +kernel

private def box36653_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram10_run0 0 0 5 8 (-147595126341609) true).map Grid.toRows)
private def box36653_8_gram10_right : Option (Grid 11) := box36653_8_gram10_rightRows.map Grid.ofRows
private theorem box36653_8_gram10_right_eq : splitChild? row36653Orientation.signs box36653_8_gram10_run0 0 0 5 8 (-147595126341609) true = box36653_8_gram10_right := by decide +kernel

private def box36653_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram10_left.bind (run row36653Orientation.signs 8 0xa065a063a36260526532a68065a853a850a8a685605285a0a380a085a05250a8a2855362a052821065a8a2858150))).map Grid.toRows)
private def box36653_8_gram11_run0 : Option (Grid 11) := box36653_8_gram11_run0Rows.map Grid.ofRows
private theorem box36653_8_gram11_run0_eq : (box36653_8_gram10_left.bind (run row36653Orientation.signs 8 0xa065a063a36260526532a68065a853a850a8a685605285a0a380a085a05250a8a2855362a052821065a8a2858150)) = box36653_8_gram11_run0 := by decide +kernel

private def box36653_8_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram11_run0.bind (run row36653Orientation.signs 8 0xa065a063a36260526532a68065a853a850a8a685605285a0a380a085a052))).map Grid.toRows)
private def box36653_8_gram11_run8 : Option (Grid 11) := box36653_8_gram11_run8Rows.map Grid.ofRows
private theorem box36653_8_gram11_run8_eq : (box36653_8_gram11_run0.bind (run row36653Orientation.signs 8 0xa065a063a36260526532a68065a853a850a8a685605285a0a380a085a052)) = box36653_8_gram11_run8 := by decide +kernel

private def box36653_8_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram11_run8.bind (run row36653Orientation.signs 7 0xa065a063a36260526532a68065a8))).map Grid.toRows)
private def box36653_8_gram11_run16 : Option (Grid 11) := box36653_8_gram11_run16Rows.map Grid.ofRows
private theorem box36653_8_gram11_run16_eq : (box36653_8_gram11_run8.bind (run row36653Orientation.signs 7 0xa065a063a36260526532a68065a8)) = box36653_8_gram11_run16 := by decide +kernel

private theorem box36653_8_gram11_run : box36653_8_gram10_left.bind (run row36653Orientation.signs 23 0xa065a063a36260526532a68065a853a850a8a685605285a0a380a085a05250a8a2855362a052821065a8a2858150) = box36653_8_gram11_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0xa065a063a36260526532a68065a853a850a8a685605285a0a380a085a05250a8a2855362a052821065a8a2858150 box36653_8_gram11_run0_eq (run_from_eq row36653Orientation.signs 8 7 0xa065a063a36260526532a68065a853a850a8a685605285a0a380a085a052 box36653_8_gram11_run8_eq (box36653_8_gram11_run16_eq))

def box36653_8_gram11 : Tree 11 := .close 23 0xa065a063a36260526532a68065a853a850a8a685605285a0a380a085a05250a8a2855362a052821065a8a2858150
private theorem box36653_8_gram11_checked : box36653_8_gram11.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram11_run (by decide +kernel)

private def box36653_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_8_gram12_run0 : Option (Grid 11) := box36653_8_gram12_run0Rows.map Grid.ofRows
private theorem box36653_8_gram12_run0_eq : (box36653_8_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_8_gram12_run0 := by decide +kernel

private theorem box36653_8_gram12_run : box36653_8_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_8_gram12_run0 :=
  box36653_8_gram12_run0_eq

private def box36653_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram12_run0 0 0 0 5 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram12_left : Option (Grid 11) := box36653_8_gram12_leftRows.map Grid.ofRows
private theorem box36653_8_gram12_left_eq : splitChild? row36653Orientation.signs box36653_8_gram12_run0 0 0 0 5 (71858036567557) false = box36653_8_gram12_left := by decide +kernel

private def box36653_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram12_run0 0 0 0 5 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram12_right : Option (Grid 11) := box36653_8_gram12_rightRows.map Grid.ofRows
private theorem box36653_8_gram12_right_eq : splitChild? row36653Orientation.signs box36653_8_gram12_run0 0 0 0 5 (71858036567557) true = box36653_8_gram12_right := by decide +kernel

private def box36653_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram12_left.bind (run row36653Orientation.signs 8 0x318031505320312053a850a8a38680a5a685a085658285a082502150))).map Grid.toRows)
private def box36653_8_gram13_run0 : Option (Grid 11) := box36653_8_gram13_run0Rows.map Grid.ofRows
private theorem box36653_8_gram13_run0_eq : (box36653_8_gram12_left.bind (run row36653Orientation.signs 8 0x318031505320312053a850a8a38680a5a685a085658285a082502150)) = box36653_8_gram13_run0 := by decide +kernel

private def box36653_8_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram13_run0.bind (run row36653Orientation.signs 6 0x318031505320312053a850a8))).map Grid.toRows)
private def box36653_8_gram13_run8 : Option (Grid 11) := box36653_8_gram13_run8Rows.map Grid.ofRows
private theorem box36653_8_gram13_run8_eq : (box36653_8_gram13_run0.bind (run row36653Orientation.signs 6 0x318031505320312053a850a8)) = box36653_8_gram13_run8 := by decide +kernel

private theorem box36653_8_gram13_run : box36653_8_gram12_left.bind (run row36653Orientation.signs 14 0x318031505320312053a850a8a38680a5a685a085658285a082502150) = box36653_8_gram13_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x318031505320312053a850a8a38680a5a685a085658285a082502150 box36653_8_gram13_run0_eq (box36653_8_gram13_run8_eq)

def box36653_8_gram13 : Tree 11 := .close 14 0x318031505320312053a850a8a38680a5a685a085658285a082502150
private theorem box36653_8_gram13_checked : box36653_8_gram13.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram13_run (by decide +kernel)

private def box36653_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram12_right.bind (run row36653Orientation.signs 4 0x3120658282502150))).map Grid.toRows)
private def box36653_8_gram14_run0 : Option (Grid 11) := box36653_8_gram14_run0Rows.map Grid.ofRows
private theorem box36653_8_gram14_run0_eq : (box36653_8_gram12_right.bind (run row36653Orientation.signs 4 0x3120658282502150)) = box36653_8_gram14_run0 := by decide +kernel

private theorem box36653_8_gram14_run : box36653_8_gram12_right.bind (run row36653Orientation.signs 4 0x3120658282502150) = box36653_8_gram14_run0 :=
  box36653_8_gram14_run0_eq

private def box36653_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram14_run0 0 0 0 8 (21366643384856) false).map Grid.toRows)
private def box36653_8_gram14_left : Option (Grid 11) := box36653_8_gram14_leftRows.map Grid.ofRows
private theorem box36653_8_gram14_left_eq : splitChild? row36653Orientation.signs box36653_8_gram14_run0 0 0 0 8 (21366643384856) false = box36653_8_gram14_left := by decide +kernel

private def box36653_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram14_run0 0 0 0 8 (21366643384856) true).map Grid.toRows)
private def box36653_8_gram14_right : Option (Grid 11) := box36653_8_gram14_rightRows.map Grid.ofRows
private theorem box36653_8_gram14_right_eq : splitChild? row36653Orientation.signs box36653_8_gram14_run0 0 0 0 8 (21366643384856) true = box36653_8_gram14_right := by decide +kernel

private def box36653_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram14_left.bind (run row36653Orientation.signs 8 0xa6536532a6805320321053a8a386a685a0856085a08385a065803180))).map Grid.toRows)
private def box36653_8_gram15_run0 : Option (Grid 11) := box36653_8_gram15_run0Rows.map Grid.ofRows
private theorem box36653_8_gram15_run0_eq : (box36653_8_gram14_left.bind (run row36653Orientation.signs 8 0xa6536532a6805320321053a8a386a685a0856085a08385a065803180)) = box36653_8_gram15_run0 := by decide +kernel

private def box36653_8_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram15_run0.bind (run row36653Orientation.signs 6 0xa6536532a6805320321053a8))).map Grid.toRows)
private def box36653_8_gram15_run8 : Option (Grid 11) := box36653_8_gram15_run8Rows.map Grid.ofRows
private theorem box36653_8_gram15_run8_eq : (box36653_8_gram15_run0.bind (run row36653Orientation.signs 6 0xa6536532a6805320321053a8)) = box36653_8_gram15_run8 := by decide +kernel

private theorem box36653_8_gram15_run : box36653_8_gram14_left.bind (run row36653Orientation.signs 14 0xa6536532a6805320321053a8a386a685a0856085a08385a065803180) = box36653_8_gram15_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa6536532a6805320321053a8a386a685a0856085a08385a065803180 box36653_8_gram15_run0_eq (box36653_8_gram15_run8_eq)

def box36653_8_gram15 : Tree 11 := .close 14 0xa6536532a6805320321053a8a386a685a0856085a08385a065803180
private theorem box36653_8_gram15_checked : box36653_8_gram15.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram15_run (by decide +kernel)

private def box36653_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram14_right.bind (run row36653Orientation.signs 4 0x80a5a08585a0a083))).map Grid.toRows)
private def box36653_8_gram16_run0 : Option (Grid 11) := box36653_8_gram16_run0Rows.map Grid.ofRows
private theorem box36653_8_gram16_run0_eq : (box36653_8_gram14_right.bind (run row36653Orientation.signs 4 0x80a5a08585a0a083)) = box36653_8_gram16_run0 := by decide +kernel

private theorem box36653_8_gram16_run : box36653_8_gram14_right.bind (run row36653Orientation.signs 4 0x80a5a08585a0a083) = box36653_8_gram16_run0 :=
  box36653_8_gram16_run0_eq

def box36653_8_gram16 : Tree 11 := .close 4 0x80a5a08585a0a083
private theorem box36653_8_gram16_checked : box36653_8_gram16.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram16_run (by decide +kernel)

def box36653_8_gram14 : Tree 11 := .split 4 0x3120658282502150 0 8 (21366643384856) box36653_8_gram15 box36653_8_gram16
private theorem box36653_8_gram14_checked : box36653_8_gram14.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram14_run box36653_8_gram14_left_eq box36653_8_gram14_right_eq box36653_8_gram15_checked box36653_8_gram16_checked

def box36653_8_gram12 : Tree 11 := .split 2 0xa052a285 0 5 (71858036567557) box36653_8_gram13 box36653_8_gram14
private theorem box36653_8_gram12_checked : box36653_8_gram12.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram12_run box36653_8_gram12_left_eq box36653_8_gram12_right_eq box36653_8_gram13_checked box36653_8_gram14_checked

def box36653_8_gram10 : Tree 11 := .split 4 0x82303210a0833180 5 8 (-147595126341609) box36653_8_gram11 box36653_8_gram12
private theorem box36653_8_gram10_checked : box36653_8_gram10.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram10_run box36653_8_gram10_left_eq box36653_8_gram10_right_eq box36653_8_gram11_checked box36653_8_gram12_checked

private def box36653_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram9_right.bind (run row36653Orientation.signs 2 0xa0838210))).map Grid.toRows)
private def box36653_8_gram17_run0 : Option (Grid 11) := box36653_8_gram17_run0Rows.map Grid.ofRows
private theorem box36653_8_gram17_run0_eq : (box36653_8_gram9_right.bind (run row36653Orientation.signs 2 0xa0838210)) = box36653_8_gram17_run0 := by decide +kernel

private theorem box36653_8_gram17_run : box36653_8_gram9_right.bind (run row36653Orientation.signs 2 0xa0838210) = box36653_8_gram17_run0 :=
  box36653_8_gram17_run0_eq

private def box36653_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram17_run0 0 0 5 8 (-147595126341609) false).map Grid.toRows)
private def box36653_8_gram17_left : Option (Grid 11) := box36653_8_gram17_leftRows.map Grid.ofRows
private theorem box36653_8_gram17_left_eq : splitChild? row36653Orientation.signs box36653_8_gram17_run0 0 0 5 8 (-147595126341609) false = box36653_8_gram17_left := by decide +kernel

private def box36653_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram17_run0 0 0 5 8 (-147595126341609) true).map Grid.toRows)
private def box36653_8_gram17_right : Option (Grid 11) := box36653_8_gram17_rightRows.map Grid.ofRows
private theorem box36653_8_gram17_right_eq : splitChild? row36653Orientation.signs box36653_8_gram17_run0 0 0 5 8 (-147595126341609) true = box36653_8_gram17_right := by decide +kernel

private def box36653_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram17_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150))).map Grid.toRows)
private def box36653_8_gram18_run0 : Option (Grid 11) := box36653_8_gram18_run0Rows.map Grid.ofRows
private theorem box36653_8_gram18_run0_eq : (box36653_8_gram17_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150)) = box36653_8_gram18_run0 := by decide +kernel

private theorem box36653_8_gram18_run : box36653_8_gram17_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150) = box36653_8_gram18_run0 :=
  box36653_8_gram18_run0_eq

private def box36653_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram18_run0 0 0 0 5 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram18_left : Option (Grid 11) := box36653_8_gram18_leftRows.map Grid.ofRows
private theorem box36653_8_gram18_left_eq : splitChild? row36653Orientation.signs box36653_8_gram18_run0 0 0 0 5 (71858036567557) false = box36653_8_gram18_left := by decide +kernel

private def box36653_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram18_run0 0 0 0 5 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram18_right : Option (Grid 11) := box36653_8_gram18_rightRows.map Grid.ofRows
private theorem box36653_8_gram18_right_eq : splitChild? row36653Orientation.signs box36653_8_gram18_run0 0 0 0 5 (71858036567557) true = box36653_8_gram18_right := by decide +kernel

private def box36653_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram18_left.bind (run row36653Orientation.signs 8 0x80a5a054a083541080a540a5a0524051))).map Grid.toRows)
private def box36653_8_gram19_run0 : Option (Grid 11) := box36653_8_gram19_run0Rows.map Grid.ofRows
private theorem box36653_8_gram19_run0_eq : (box36653_8_gram18_left.bind (run row36653Orientation.signs 8 0x80a5a054a083541080a540a5a0524051)) = box36653_8_gram19_run0 := by decide +kernel

private theorem box36653_8_gram19_run : box36653_8_gram18_left.bind (run row36653Orientation.signs 8 0x80a5a054a083541080a540a5a0524051) = box36653_8_gram19_run0 :=
  box36653_8_gram19_run0_eq

def box36653_8_gram19 : Tree 11 := .close 8 0x80a5a054a083541080a540a5a0524051
private theorem box36653_8_gram19_checked : box36653_8_gram19.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram19_run (by decide +kernel)

private def box36653_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram18_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150))).map Grid.toRows)
private def box36653_8_gram20_run0 : Option (Grid 11) := box36653_8_gram20_run0Rows.map Grid.ofRows
private theorem box36653_8_gram20_run0_eq : (box36653_8_gram18_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150)) = box36653_8_gram20_run0 := by decide +kernel

private theorem box36653_8_gram20_run : box36653_8_gram18_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150) = box36653_8_gram20_run0 :=
  box36653_8_gram20_run0_eq

private def box36653_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram20_run0 0 0 0 8 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram20_left : Option (Grid 11) := box36653_8_gram20_leftRows.map Grid.ofRows
private theorem box36653_8_gram20_left_eq : splitChild? row36653Orientation.signs box36653_8_gram20_run0 0 0 0 8 (71858036567557) false = box36653_8_gram20_left := by decide +kernel

private def box36653_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram20_run0 0 0 0 8 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram20_right : Option (Grid 11) := box36653_8_gram20_rightRows.map Grid.ofRows
private theorem box36653_8_gram20_right_eq : splitChild? row36653Orientation.signs box36653_8_gram20_run0 0 0 0 8 (71858036567557) true = box36653_8_gram20_right := by decide +kernel

private def box36653_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram20_left.bind (run row36653Orientation.signs 7 0xa630a386a085605285a065a0a680))).map Grid.toRows)
private def box36653_8_gram21_run0 : Option (Grid 11) := box36653_8_gram21_run0Rows.map Grid.ofRows
private theorem box36653_8_gram21_run0_eq : (box36653_8_gram20_left.bind (run row36653Orientation.signs 7 0xa630a386a085605285a065a0a680)) = box36653_8_gram21_run0 := by decide +kernel

private theorem box36653_8_gram21_run : box36653_8_gram20_left.bind (run row36653Orientation.signs 7 0xa630a386a085605285a065a0a680) = box36653_8_gram21_run0 :=
  box36653_8_gram21_run0_eq

def box36653_8_gram21 : Tree 11 := .close 7 0xa630a386a085605285a065a0a680
private theorem box36653_8_gram21_checked : box36653_8_gram21.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram21_run (by decide +kernel)

private def box36653_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram20_right.bind (run row36653Orientation.signs 8 0x80a3a083a380a360a386a680a6828210a285a08581508210))).map Grid.toRows)
private def box36653_8_gram22_run0 : Option (Grid 11) := box36653_8_gram22_run0Rows.map Grid.ofRows
private theorem box36653_8_gram22_run0_eq : (box36653_8_gram20_right.bind (run row36653Orientation.signs 8 0x80a3a083a380a360a386a680a6828210a285a08581508210)) = box36653_8_gram22_run0 := by decide +kernel

private def box36653_8_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram22_run0.bind (run row36653Orientation.signs 4 0x80a3a083a380a360))).map Grid.toRows)
private def box36653_8_gram22_run8 : Option (Grid 11) := box36653_8_gram22_run8Rows.map Grid.ofRows
private theorem box36653_8_gram22_run8_eq : (box36653_8_gram22_run0.bind (run row36653Orientation.signs 4 0x80a3a083a380a360)) = box36653_8_gram22_run8 := by decide +kernel

private theorem box36653_8_gram22_run : box36653_8_gram20_right.bind (run row36653Orientation.signs 12 0x80a3a083a380a360a386a680a6828210a285a08581508210) = box36653_8_gram22_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80a3a083a380a360a386a680a6828210a285a08581508210 box36653_8_gram22_run0_eq (box36653_8_gram22_run8_eq)

def box36653_8_gram22 : Tree 11 := .close 12 0x80a3a083a380a360a386a680a6828210a285a08581508210
private theorem box36653_8_gram22_checked : box36653_8_gram22.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram22_run (by decide +kernel)

def box36653_8_gram20 : Tree 11 := .split 6 0xa054a052a285821060522150 0 8 (71858036567557) box36653_8_gram21 box36653_8_gram22
private theorem box36653_8_gram20_checked : box36653_8_gram20.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram20_run box36653_8_gram20_left_eq box36653_8_gram20_right_eq box36653_8_gram21_checked box36653_8_gram22_checked

def box36653_8_gram18 : Tree 11 := .split 6 0xa685a285821065a854a88150 0 5 (71858036567557) box36653_8_gram19 box36653_8_gram20
private theorem box36653_8_gram18_checked : box36653_8_gram18.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram18_run box36653_8_gram18_left_eq box36653_8_gram18_right_eq box36653_8_gram19_checked box36653_8_gram20_checked

private def box36653_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram17_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_8_gram23_run0 : Option (Grid 11) := box36653_8_gram23_run0Rows.map Grid.ofRows
private theorem box36653_8_gram23_run0_eq : (box36653_8_gram17_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_8_gram23_run0 := by decide +kernel

private theorem box36653_8_gram23_run : box36653_8_gram17_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_8_gram23_run0 :=
  box36653_8_gram23_run0_eq

private def box36653_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram23_run0 0 0 0 5 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram23_left : Option (Grid 11) := box36653_8_gram23_leftRows.map Grid.ofRows
private theorem box36653_8_gram23_left_eq : splitChild? row36653Orientation.signs box36653_8_gram23_run0 0 0 0 5 (71858036567557) false = box36653_8_gram23_left := by decide +kernel

private def box36653_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram23_run0 0 0 0 5 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram23_right : Option (Grid 11) := box36653_8_gram23_rightRows.map Grid.ofRows
private theorem box36653_8_gram23_right_eq : splitChild? row36653Orientation.signs box36653_8_gram23_run0 0 0 0 5 (71858036567557) true = box36653_8_gram23_right := by decide +kernel

private def box36653_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram23_left.bind (run row36653Orientation.signs 8 0xa08585a0a083a05280a5a285a083a052821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a052821080a5a285a0838150821080a5a083a052a285821080a5a0522150))).map Grid.toRows)
private def box36653_8_gram24_run0 : Option (Grid 11) := box36653_8_gram24_run0Rows.map Grid.ofRows
private theorem box36653_8_gram24_run0_eq : (box36653_8_gram23_left.bind (run row36653Orientation.signs 8 0xa08585a0a083a05280a5a285a083a052821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a052821080a5a285a0838150821080a5a083a052a285821080a5a0522150)) = box36653_8_gram24_run0 := by decide +kernel

private def box36653_8_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram24_run0.bind (run row36653Orientation.signs 8 0xa08585a0a083a05280a5a285a083a052821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a052821080a5a285a08381508210))).map Grid.toRows)
private def box36653_8_gram24_run8 : Option (Grid 11) := box36653_8_gram24_run8Rows.map Grid.ofRows
private theorem box36653_8_gram24_run8_eq : (box36653_8_gram24_run0.bind (run row36653Orientation.signs 8 0xa08585a0a083a05280a5a285a083a052821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a052821080a5a285a08381508210)) = box36653_8_gram24_run8 := by decide +kernel

private def box36653_8_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram24_run8.bind (run row36653Orientation.signs 8 0xa08585a0a083a05280a5a285a083a052821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285))).map Grid.toRows)
private def box36653_8_gram24_run16 : Option (Grid 11) := box36653_8_gram24_run16Rows.map Grid.ofRows
private theorem box36653_8_gram24_run16_eq : (box36653_8_gram24_run8.bind (run row36653Orientation.signs 8 0xa08585a0a083a05280a5a285a083a052821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285)) = box36653_8_gram24_run16 := by decide +kernel

private def box36653_8_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram24_run16.bind (run row36653Orientation.signs 8 0xa08585a0a083a05280a5a285a083a052821080a5a285a083a0528150821080a5a285a083a05281508210))).map Grid.toRows)
private def box36653_8_gram24_run24 : Option (Grid 11) := box36653_8_gram24_run24Rows.map Grid.ofRows
private theorem box36653_8_gram24_run24_eq : (box36653_8_gram24_run16.bind (run row36653Orientation.signs 8 0xa08585a0a083a05280a5a285a083a052821080a5a285a083a0528150821080a5a285a083a05281508210)) = box36653_8_gram24_run24 := by decide +kernel

private def box36653_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram24_run24.bind (run row36653Orientation.signs 8 0xa08585a0a083a05280a5a285a083a052821080a5a285a083a052))).map Grid.toRows)
private def box36653_8_gram24_run32 : Option (Grid 11) := box36653_8_gram24_run32Rows.map Grid.ofRows
private theorem box36653_8_gram24_run32_eq : (box36653_8_gram24_run24.bind (run row36653Orientation.signs 8 0xa08585a0a083a05280a5a285a083a052821080a5a285a083a052)) = box36653_8_gram24_run32 := by decide +kernel

private def box36653_8_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram24_run32.bind (run row36653Orientation.signs 5 0xa08585a0a083a05280a5))).map Grid.toRows)
private def box36653_8_gram24_run40 : Option (Grid 11) := box36653_8_gram24_run40Rows.map Grid.ofRows
private theorem box36653_8_gram24_run40_eq : (box36653_8_gram24_run32.bind (run row36653Orientation.signs 5 0xa08585a0a083a05280a5)) = box36653_8_gram24_run40 := by decide +kernel

private theorem box36653_8_gram24_run : box36653_8_gram23_left.bind (run row36653Orientation.signs 45 0xa08585a0a083a05280a5a285a083a052821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a052821080a5a285a0838150821080a5a083a052a285821080a5a0522150) = box36653_8_gram24_run40 :=
  run_from_eq row36653Orientation.signs 8 37 0xa08585a0a083a05280a5a285a083a052821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a052821080a5a285a0838150821080a5a083a052a285821080a5a0522150 box36653_8_gram24_run0_eq (run_from_eq row36653Orientation.signs 8 29 0xa08585a0a083a05280a5a285a083a052821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a052821080a5a285a08381508210 box36653_8_gram24_run8_eq (run_from_eq row36653Orientation.signs 8 21 0xa08585a0a083a05280a5a285a083a052821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285 box36653_8_gram24_run16_eq (run_from_eq row36653Orientation.signs 8 13 0xa08585a0a083a05280a5a285a083a052821080a5a285a083a0528150821080a5a285a083a05281508210 box36653_8_gram24_run24_eq (run_from_eq row36653Orientation.signs 8 5 0xa08585a0a083a05280a5a285a083a052821080a5a285a083a052 box36653_8_gram24_run32_eq (box36653_8_gram24_run40_eq)))))

def box36653_8_gram24 : Tree 11 := .close 45 0xa08585a0a083a05280a5a285a083a052821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a0528150821080a5a285a083a052821080a5a285a0838150821080a5a083a052a285821080a5a0522150
private theorem box36653_8_gram24_checked : box36653_8_gram24.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram24_run (by decide +kernel)

private def box36653_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram23_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram25_run0 : Option (Grid 11) := box36653_8_gram25_run0Rows.map Grid.ofRows
private theorem box36653_8_gram25_run0_eq : (box36653_8_gram23_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram25_run0 := by decide +kernel

private theorem box36653_8_gram25_run : box36653_8_gram23_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram25_run0 :=
  box36653_8_gram25_run0_eq

private def box36653_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram25_run0 0 0 0 8 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram25_left : Option (Grid 11) := box36653_8_gram25_leftRows.map Grid.ofRows
private theorem box36653_8_gram25_left_eq : splitChild? row36653Orientation.signs box36653_8_gram25_run0 0 0 0 8 (71858036567557) false = box36653_8_gram25_left := by decide +kernel

private def box36653_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram25_run0 0 0 0 8 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram25_right : Option (Grid 11) := box36653_8_gram25_rightRows.map Grid.ofRows
private theorem box36653_8_gram25_right_eq : splitChild? row36653Orientation.signs box36653_8_gram25_run0 0 0 0 8 (71858036567557) true = box36653_8_gram25_right := by decide +kernel

private def box36653_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram25_left.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150))).map Grid.toRows)
private def box36653_8_gram26_run0 : Option (Grid 11) := box36653_8_gram26_run0Rows.map Grid.ofRows
private theorem box36653_8_gram26_run0_eq : (box36653_8_gram25_left.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150)) = box36653_8_gram26_run0 := by decide +kernel

private theorem box36653_8_gram26_run : box36653_8_gram25_left.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150) = box36653_8_gram26_run0 :=
  box36653_8_gram26_run0_eq

def box36653_8_gram26 : Tree 11 := .close 6 0x80a5a085a052a28582108150
private theorem box36653_8_gram26_checked : box36653_8_gram26.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram26_run (by decide +kernel)

private def box36653_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram25_right.bind (run row36653Orientation.signs 3 0xa052a2858210))).map Grid.toRows)
private def box36653_8_gram27_run0 : Option (Grid 11) := box36653_8_gram27_run0Rows.map Grid.ofRows
private theorem box36653_8_gram27_run0_eq : (box36653_8_gram25_right.bind (run row36653Orientation.signs 3 0xa052a2858210)) = box36653_8_gram27_run0 := by decide +kernel

private theorem box36653_8_gram27_run : box36653_8_gram25_right.bind (run row36653Orientation.signs 3 0xa052a2858210) = box36653_8_gram27_run0 :=
  box36653_8_gram27_run0_eq

private def box36653_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram27_run0 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram27_left : Option (Grid 11) := box36653_8_gram27_leftRows.map Grid.ofRows
private theorem box36653_8_gram27_left_eq : splitChild? row36653Orientation.signs box36653_8_gram27_run0 0 0 5 8 (-122349429750259) false = box36653_8_gram27_left := by decide +kernel

private def box36653_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram27_run0 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram27_right : Option (Grid 11) := box36653_8_gram27_rightRows.map Grid.ofRows
private theorem box36653_8_gram27_right_eq : splitChild? row36653Orientation.signs box36653_8_gram27_run0 0 0 5 8 (-122349429750259) true = box36653_8_gram27_right := by decide +kernel

private def box36653_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram27_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_8_gram28_run0 : Option (Grid 11) := box36653_8_gram28_run0Rows.map Grid.ofRows
private theorem box36653_8_gram28_run0_eq : (box36653_8_gram27_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_8_gram28_run0 := by decide +kernel

private theorem box36653_8_gram28_run : box36653_8_gram27_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_8_gram28_run0 :=
  box36653_8_gram28_run0_eq

def box36653_8_gram28 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_8_gram28_checked : box36653_8_gram28.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram28_run (by decide +kernel)

private def box36653_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram27_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_8_gram29_run0 : Option (Grid 11) := box36653_8_gram29_run0Rows.map Grid.ofRows
private theorem box36653_8_gram29_run0_eq : (box36653_8_gram27_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_8_gram29_run0 := by decide +kernel

private theorem box36653_8_gram29_run : box36653_8_gram27_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_8_gram29_run0 :=
  box36653_8_gram29_run0_eq

def box36653_8_gram29 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_8_gram29_checked : box36653_8_gram29.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram29_run (by decide +kernel)

def box36653_8_gram27 : Tree 11 := .split 3 0xa052a2858210 5 8 (-122349429750259) box36653_8_gram28 box36653_8_gram29
private theorem box36653_8_gram27_checked : box36653_8_gram27.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram27_run box36653_8_gram27_left_eq box36653_8_gram27_right_eq box36653_8_gram28_checked box36653_8_gram29_checked

def box36653_8_gram25 : Tree 11 := .split 1 0x2150 0 8 (71858036567557) box36653_8_gram26 box36653_8_gram27
private theorem box36653_8_gram25_checked : box36653_8_gram25.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram25_run box36653_8_gram25_left_eq box36653_8_gram25_right_eq box36653_8_gram26_checked box36653_8_gram27_checked

def box36653_8_gram23 : Tree 11 := .split 1 0xa285 0 5 (71858036567557) box36653_8_gram24 box36653_8_gram25
private theorem box36653_8_gram23_checked : box36653_8_gram23.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram23_run box36653_8_gram23_left_eq box36653_8_gram23_right_eq box36653_8_gram24_checked box36653_8_gram25_checked

def box36653_8_gram17 : Tree 11 := .split 2 0xa0838210 5 8 (-147595126341609) box36653_8_gram18 box36653_8_gram23
private theorem box36653_8_gram17_checked : box36653_8_gram17.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram17_run box36653_8_gram17_left_eq box36653_8_gram17_right_eq box36653_8_gram18_checked box36653_8_gram23_checked

def box36653_8_gram9 : Tree 11 := .split 1 0x2150 0 8 (46612339976207) box36653_8_gram10 box36653_8_gram17
private theorem box36653_8_gram9_checked : box36653_8_gram9.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram9_run box36653_8_gram9_left_eq box36653_8_gram9_right_eq box36653_8_gram10_checked box36653_8_gram17_checked

def box36653_8_gram3 : Tree 11 := .split 0 0x0 0 5 (46612339976207) box36653_8_gram4 box36653_8_gram9
private theorem box36653_8_gram3_checked : box36653_8_gram3.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram3_run box36653_8_gram3_left_eq box36653_8_gram3_right_eq box36653_8_gram4_checked box36653_8_gram9_checked

private def box36653_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram2_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_8_gram30_run0 : Option (Grid 11) := box36653_8_gram30_run0Rows.map Grid.ofRows
private theorem box36653_8_gram30_run0_eq : (box36653_8_gram2_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_8_gram30_run0 := by decide +kernel

private theorem box36653_8_gram30_run : box36653_8_gram2_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_8_gram30_run0 :=
  box36653_8_gram30_run0_eq

private def box36653_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram30_run0 0 0 0 5 (46612339976207) false).map Grid.toRows)
private def box36653_8_gram30_left : Option (Grid 11) := box36653_8_gram30_leftRows.map Grid.ofRows
private theorem box36653_8_gram30_left_eq : splitChild? row36653Orientation.signs box36653_8_gram30_run0 0 0 0 5 (46612339976207) false = box36653_8_gram30_left := by decide +kernel

private def box36653_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram30_run0 0 0 0 5 (46612339976207) true).map Grid.toRows)
private def box36653_8_gram30_right : Option (Grid 11) := box36653_8_gram30_rightRows.map Grid.ofRows
private theorem box36653_8_gram30_right_eq : splitChild? row36653Orientation.signs box36653_8_gram30_run0 0 0 0 5 (46612339976207) true = box36653_8_gram30_right := by decide +kernel

private def box36653_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram30_left.bind (run row36653Orientation.signs 5 0x50212150312050212150))).map Grid.toRows)
private def box36653_8_gram31_run0 : Option (Grid 11) := box36653_8_gram31_run0Rows.map Grid.ofRows
private theorem box36653_8_gram31_run0_eq : (box36653_8_gram30_left.bind (run row36653Orientation.signs 5 0x50212150312050212150)) = box36653_8_gram31_run0 := by decide +kernel

private theorem box36653_8_gram31_run : box36653_8_gram30_left.bind (run row36653Orientation.signs 5 0x50212150312050212150) = box36653_8_gram31_run0 :=
  box36653_8_gram31_run0_eq

private def box36653_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram31_run0 0 0 0 8 (46612339976207) false).map Grid.toRows)
private def box36653_8_gram31_left : Option (Grid 11) := box36653_8_gram31_leftRows.map Grid.ofRows
private theorem box36653_8_gram31_left_eq : splitChild? row36653Orientation.signs box36653_8_gram31_run0 0 0 0 8 (46612339976207) false = box36653_8_gram31_left := by decide +kernel

private def box36653_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram31_run0 0 0 0 8 (46612339976207) true).map Grid.toRows)
private def box36653_8_gram31_right : Option (Grid 11) := box36653_8_gram31_rightRows.map Grid.ofRows
private theorem box36653_8_gram31_right_eq : splitChild? row36653Orientation.signs box36653_8_gram31_run0 0 0 0 8 (46612339976207) true = box36653_8_gram31_right := by decide +kernel

private def box36653_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram31_left.bind (run row36653Orientation.signs 8 0x21a5a285a183a3424381425185a054808230813031203210a0524081813031203210a285a083318082508150))).map Grid.toRows)
private def box36653_8_gram32_run0 : Option (Grid 11) := box36653_8_gram32_run0Rows.map Grid.ofRows
private theorem box36653_8_gram32_run0_eq : (box36653_8_gram31_left.bind (run row36653Orientation.signs 8 0x21a5a285a183a3424381425185a054808230813031203210a0524081813031203210a285a083318082508150)) = box36653_8_gram32_run0 := by decide +kernel

private def box36653_8_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram32_run0.bind (run row36653Orientation.signs 8 0x21a5a285a183a3424381425185a054808230813031203210a0524081))).map Grid.toRows)
private def box36653_8_gram32_run8 : Option (Grid 11) := box36653_8_gram32_run8Rows.map Grid.ofRows
private theorem box36653_8_gram32_run8_eq : (box36653_8_gram32_run0.bind (run row36653Orientation.signs 8 0x21a5a285a183a3424381425185a054808230813031203210a0524081)) = box36653_8_gram32_run8 := by decide +kernel

private def box36653_8_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram32_run8.bind (run row36653Orientation.signs 6 0x21a5a285a183a34243814251))).map Grid.toRows)
private def box36653_8_gram32_run16 : Option (Grid 11) := box36653_8_gram32_run16Rows.map Grid.ofRows
private theorem box36653_8_gram32_run16_eq : (box36653_8_gram32_run8.bind (run row36653Orientation.signs 6 0x21a5a285a183a34243814251)) = box36653_8_gram32_run16 := by decide +kernel

private theorem box36653_8_gram32_run : box36653_8_gram31_left.bind (run row36653Orientation.signs 22 0x21a5a285a183a3424381425185a054808230813031203210a0524081813031203210a285a083318082508150) = box36653_8_gram32_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x21a5a285a183a3424381425185a054808230813031203210a0524081813031203210a285a083318082508150 box36653_8_gram32_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x21a5a285a183a3424381425185a054808230813031203210a0524081 box36653_8_gram32_run8_eq (box36653_8_gram32_run16_eq))

def box36653_8_gram32 : Tree 11 := .close 22 0x21a5a285a183a3424381425185a054808230813031203210a0524081813031203210a285a083318082508150
private theorem box36653_8_gram32_checked : box36653_8_gram32.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram32_run (by decide +kernel)

private def box36653_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram31_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_8_gram33_run0 : Option (Grid 11) := box36653_8_gram33_run0Rows.map Grid.ofRows
private theorem box36653_8_gram33_run0_eq : (box36653_8_gram31_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_8_gram33_run0 := by decide +kernel

private theorem box36653_8_gram33_run : box36653_8_gram31_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_8_gram33_run0 :=
  box36653_8_gram33_run0_eq

private def box36653_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram33_run0 0 0 5 8 (-46612339976207) false).map Grid.toRows)
private def box36653_8_gram33_left : Option (Grid 11) := box36653_8_gram33_leftRows.map Grid.ofRows
private theorem box36653_8_gram33_left_eq : splitChild? row36653Orientation.signs box36653_8_gram33_run0 0 0 5 8 (-46612339976207) false = box36653_8_gram33_left := by decide +kernel

private def box36653_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram33_run0 0 0 5 8 (-46612339976207) true).map Grid.toRows)
private def box36653_8_gram33_right : Option (Grid 11) := box36653_8_gram33_rightRows.map Grid.ofRows
private theorem box36653_8_gram33_right_eq : splitChild? row36653Orientation.signs box36653_8_gram33_run0 0 0 5 8 (-46612339976207) true = box36653_8_gram33_right := by decide +kernel

private def box36653_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram33_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_8_gram34_run0 : Option (Grid 11) := box36653_8_gram34_run0Rows.map Grid.ofRows
private theorem box36653_8_gram34_run0_eq : (box36653_8_gram33_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_8_gram34_run0 := by decide +kernel

private theorem box36653_8_gram34_run : box36653_8_gram33_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_8_gram34_run0 :=
  box36653_8_gram34_run0_eq

def box36653_8_gram34 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_8_gram34_checked : box36653_8_gram34.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram34_run (by decide +kernel)

private def box36653_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram33_right.bind (run row36653Orientation.signs 8 0xa054a083a342a0424251a051405154803210a285408131808150))).map Grid.toRows)
private def box36653_8_gram35_run0 : Option (Grid 11) := box36653_8_gram35_run0Rows.map Grid.ofRows
private theorem box36653_8_gram35_run0_eq : (box36653_8_gram33_right.bind (run row36653Orientation.signs 8 0xa054a083a342a0424251a051405154803210a285408131808150)) = box36653_8_gram35_run0 := by decide +kernel

private def box36653_8_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram35_run0.bind (run row36653Orientation.signs 5 0xa054a083a342a0424251))).map Grid.toRows)
private def box36653_8_gram35_run8 : Option (Grid 11) := box36653_8_gram35_run8Rows.map Grid.ofRows
private theorem box36653_8_gram35_run8_eq : (box36653_8_gram35_run0.bind (run row36653Orientation.signs 5 0xa054a083a342a0424251)) = box36653_8_gram35_run8 := by decide +kernel

private theorem box36653_8_gram35_run : box36653_8_gram33_right.bind (run row36653Orientation.signs 13 0xa054a083a342a0424251a051405154803210a285408131808150) = box36653_8_gram35_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa054a083a342a0424251a051405154803210a285408131808150 box36653_8_gram35_run0_eq (box36653_8_gram35_run8_eq)

def box36653_8_gram35 : Tree 11 := .close 13 0xa054a083a342a0424251a051405154803210a285408131808150
private theorem box36653_8_gram35_checked : box36653_8_gram35.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram35_run (by decide +kernel)

def box36653_8_gram33 : Tree 11 := .split 3 0x531031808150 5 8 (-46612339976207) box36653_8_gram34 box36653_8_gram35
private theorem box36653_8_gram33_checked : box36653_8_gram33.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram33_run box36653_8_gram33_left_eq box36653_8_gram33_right_eq box36653_8_gram34_checked box36653_8_gram35_checked

def box36653_8_gram31 : Tree 11 := .split 5 0x50212150312050212150 0 8 (46612339976207) box36653_8_gram32 box36653_8_gram33
private theorem box36653_8_gram31_checked : box36653_8_gram31.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram31_run box36653_8_gram31_left_eq box36653_8_gram31_right_eq box36653_8_gram32_checked box36653_8_gram33_checked

private def box36653_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram30_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_8_gram36_run0 : Option (Grid 11) := box36653_8_gram36_run0Rows.map Grid.ofRows
private theorem box36653_8_gram36_run0_eq : (box36653_8_gram30_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_8_gram36_run0 := by decide +kernel

private theorem box36653_8_gram36_run : box36653_8_gram30_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_8_gram36_run0 :=
  box36653_8_gram36_run0_eq

private def box36653_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram36_run0 0 0 0 8 (46612339976207) false).map Grid.toRows)
private def box36653_8_gram36_left : Option (Grid 11) := box36653_8_gram36_leftRows.map Grid.ofRows
private theorem box36653_8_gram36_left_eq : splitChild? row36653Orientation.signs box36653_8_gram36_run0 0 0 0 8 (46612339976207) false = box36653_8_gram36_left := by decide +kernel

private def box36653_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram36_run0 0 0 0 8 (46612339976207) true).map Grid.toRows)
private def box36653_8_gram36_right : Option (Grid 11) := box36653_8_gram36_rightRows.map Grid.ofRows
private theorem box36653_8_gram36_right_eq : splitChild? row36653Orientation.signs box36653_8_gram36_run0 0 0 0 8 (46612339976207) true = box36653_8_gram36_right := by decide +kernel

private def box36653_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram36_left.bind (run row36653Orientation.signs 5 0x60325310321031808150))).map Grid.toRows)
private def box36653_8_gram37_run0 : Option (Grid 11) := box36653_8_gram37_run0Rows.map Grid.ofRows
private theorem box36653_8_gram37_run0_eq : (box36653_8_gram36_left.bind (run row36653Orientation.signs 5 0x60325310321031808150)) = box36653_8_gram37_run0 := by decide +kernel

private theorem box36653_8_gram37_run : box36653_8_gram36_left.bind (run row36653Orientation.signs 5 0x60325310321031808150) = box36653_8_gram37_run0 :=
  box36653_8_gram37_run0_eq

private def box36653_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram37_run0 0 0 5 8 (-46612339976207) false).map Grid.toRows)
private def box36653_8_gram37_left : Option (Grid 11) := box36653_8_gram37_leftRows.map Grid.ofRows
private theorem box36653_8_gram37_left_eq : splitChild? row36653Orientation.signs box36653_8_gram37_run0 0 0 5 8 (-46612339976207) false = box36653_8_gram37_left := by decide +kernel

private def box36653_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram37_run0 0 0 5 8 (-46612339976207) true).map Grid.toRows)
private def box36653_8_gram37_right : Option (Grid 11) := box36653_8_gram37_rightRows.map Grid.ofRows
private theorem box36653_8_gram37_right_eq : splitChild? row36653Orientation.signs box36653_8_gram37_run0 0 0 5 8 (-46612339976207) true = box36653_8_gram37_right := by decide +kernel

private def box36653_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram37_left.bind (run row36653Orientation.signs 8 0xa6536532a6806350532032106385a085a3653165a0835063805360536532603263505320321053a8a3653165a065612053a8a386a6856085658065206085a052653253a865828250))).map Grid.toRows)
private def box36653_8_gram38_run0 : Option (Grid 11) := box36653_8_gram38_run0Rows.map Grid.ofRows
private theorem box36653_8_gram38_run0_eq : (box36653_8_gram37_left.bind (run row36653Orientation.signs 8 0xa6536532a6806350532032106385a085a3653165a0835063805360536532603263505320321053a8a3653165a065612053a8a386a6856085658065206085a052653253a865828250)) = box36653_8_gram38_run0 := by decide +kernel

private def box36653_8_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram38_run0.bind (run row36653Orientation.signs 8 0xa6536532a6806350532032106385a085a3653165a0835063805360536532603263505320321053a8a3653165a065612053a8a386a6856085))).map Grid.toRows)
private def box36653_8_gram38_run8 : Option (Grid 11) := box36653_8_gram38_run8Rows.map Grid.ofRows
private theorem box36653_8_gram38_run8_eq : (box36653_8_gram38_run0.bind (run row36653Orientation.signs 8 0xa6536532a6806350532032106385a085a3653165a0835063805360536532603263505320321053a8a3653165a065612053a8a386a6856085)) = box36653_8_gram38_run8 := by decide +kernel

private def box36653_8_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram38_run8.bind (run row36653Orientation.signs 8 0xa6536532a6806350532032106385a085a3653165a0835063805360536532603263505320321053a8))).map Grid.toRows)
private def box36653_8_gram38_run16 : Option (Grid 11) := box36653_8_gram38_run16Rows.map Grid.ofRows
private theorem box36653_8_gram38_run16_eq : (box36653_8_gram38_run8.bind (run row36653Orientation.signs 8 0xa6536532a6806350532032106385a085a3653165a0835063805360536532603263505320321053a8)) = box36653_8_gram38_run16 := by decide +kernel

private def box36653_8_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram38_run16.bind (run row36653Orientation.signs 8 0xa6536532a6806350532032106385a085a3653165a0835063))).map Grid.toRows)
private def box36653_8_gram38_run24 : Option (Grid 11) := box36653_8_gram38_run24Rows.map Grid.ofRows
private theorem box36653_8_gram38_run24_eq : (box36653_8_gram38_run16.bind (run row36653Orientation.signs 8 0xa6536532a6806350532032106385a085a3653165a0835063)) = box36653_8_gram38_run24 := by decide +kernel

private def box36653_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram38_run24.bind (run row36653Orientation.signs 4 0xa6536532a6806350))).map Grid.toRows)
private def box36653_8_gram38_run32 : Option (Grid 11) := box36653_8_gram38_run32Rows.map Grid.ofRows
private theorem box36653_8_gram38_run32_eq : (box36653_8_gram38_run24.bind (run row36653Orientation.signs 4 0xa6536532a6806350)) = box36653_8_gram38_run32 := by decide +kernel

private theorem box36653_8_gram38_run : box36653_8_gram37_left.bind (run row36653Orientation.signs 36 0xa6536532a6806350532032106385a085a3653165a0835063805360536532603263505320321053a8a3653165a065612053a8a386a6856085658065206085a052653253a865828250) = box36653_8_gram38_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0xa6536532a6806350532032106385a085a3653165a0835063805360536532603263505320321053a8a3653165a065612053a8a386a6856085658065206085a052653253a865828250 box36653_8_gram38_run0_eq (run_from_eq row36653Orientation.signs 8 20 0xa6536532a6806350532032106385a085a3653165a0835063805360536532603263505320321053a8a3653165a065612053a8a386a6856085 box36653_8_gram38_run8_eq (run_from_eq row36653Orientation.signs 8 12 0xa6536532a6806350532032106385a085a3653165a0835063805360536532603263505320321053a8 box36653_8_gram38_run16_eq (run_from_eq row36653Orientation.signs 8 4 0xa6536532a6806350532032106385a085a3653165a0835063 box36653_8_gram38_run24_eq (box36653_8_gram38_run32_eq))))

def box36653_8_gram38 : Tree 11 := .close 36 0xa6536532a6806350532032106385a085a3653165a0835063805360536532603263505320321053a8a3653165a065612053a8a386a6856085658065206085a052653253a865828250
private theorem box36653_8_gram38_checked : box36653_8_gram38.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram38_run (by decide +kernel)

private def box36653_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram37_right.bind (run row36653Orientation.signs 8 0x408660854085806554a164516580548085606520612050866085a154653260324051548032104081538031808150))).map Grid.toRows)
private def box36653_8_gram39_run0 : Option (Grid 11) := box36653_8_gram39_run0Rows.map Grid.ofRows
private theorem box36653_8_gram39_run0_eq : (box36653_8_gram37_right.bind (run row36653Orientation.signs 8 0x408660854085806554a164516580548085606520612050866085a154653260324051548032104081538031808150)) = box36653_8_gram39_run0 := by decide +kernel

private def box36653_8_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram39_run0.bind (run row36653Orientation.signs 8 0x408660854085806554a164516580548085606520612050866085a1546532))).map Grid.toRows)
private def box36653_8_gram39_run8 : Option (Grid 11) := box36653_8_gram39_run8Rows.map Grid.ofRows
private theorem box36653_8_gram39_run8_eq : (box36653_8_gram39_run0.bind (run row36653Orientation.signs 8 0x408660854085806554a164516580548085606520612050866085a1546532)) = box36653_8_gram39_run8 := by decide +kernel

private def box36653_8_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram39_run8.bind (run row36653Orientation.signs 7 0x408660854085806554a164516580))).map Grid.toRows)
private def box36653_8_gram39_run16 : Option (Grid 11) := box36653_8_gram39_run16Rows.map Grid.ofRows
private theorem box36653_8_gram39_run16_eq : (box36653_8_gram39_run8.bind (run row36653Orientation.signs 7 0x408660854085806554a164516580)) = box36653_8_gram39_run16 := by decide +kernel

private theorem box36653_8_gram39_run : box36653_8_gram37_right.bind (run row36653Orientation.signs 23 0x408660854085806554a164516580548085606520612050866085a154653260324051548032104081538031808150) = box36653_8_gram39_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x408660854085806554a164516580548085606520612050866085a154653260324051548032104081538031808150 box36653_8_gram39_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x408660854085806554a164516580548085606520612050866085a1546532 box36653_8_gram39_run8_eq (box36653_8_gram39_run16_eq))

def box36653_8_gram39 : Tree 11 := .close 23 0x408660854085806554a164516580548085606520612050866085a154653260324051548032104081538031808150
private theorem box36653_8_gram39_checked : box36653_8_gram39.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram39_run (by decide +kernel)

def box36653_8_gram37 : Tree 11 := .split 5 0x60325310321031808150 5 8 (-46612339976207) box36653_8_gram38 box36653_8_gram39
private theorem box36653_8_gram37_checked : box36653_8_gram37.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram37_run box36653_8_gram37_left_eq box36653_8_gram37_right_eq box36653_8_gram38_checked box36653_8_gram39_checked

private theorem box36653_8_gram40_run : box36653_8_gram36_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram36_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram36_right

private def box36653_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram36_right 0 0 5 8 (-46612339976207) false).map Grid.toRows)
private def box36653_8_gram40_left : Option (Grid 11) := box36653_8_gram40_leftRows.map Grid.ofRows
private theorem box36653_8_gram40_left_eq : splitChild? row36653Orientation.signs box36653_8_gram36_right 0 0 5 8 (-46612339976207) false = box36653_8_gram40_left := by decide +kernel

private def box36653_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram36_right 0 0 5 8 (-46612339976207) true).map Grid.toRows)
private def box36653_8_gram40_right : Option (Grid 11) := box36653_8_gram40_rightRows.map Grid.ofRows
private theorem box36653_8_gram40_right_eq : splitChild? row36653Orientation.signs box36653_8_gram36_right 0 0 5 8 (-46612339976207) true = box36653_8_gram40_right := by decide +kernel

private def box36653_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram40_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_8_gram41_run0 : Option (Grid 11) := box36653_8_gram41_run0Rows.map Grid.ofRows
private theorem box36653_8_gram41_run0_eq : (box36653_8_gram40_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_8_gram41_run0 := by decide +kernel

private theorem box36653_8_gram41_run : box36653_8_gram40_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_8_gram41_run0 :=
  box36653_8_gram41_run0_eq

private def box36653_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram41_run0 0 0 0 5 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram41_left : Option (Grid 11) := box36653_8_gram41_leftRows.map Grid.ofRows
private theorem box36653_8_gram41_left_eq : splitChild? row36653Orientation.signs box36653_8_gram41_run0 0 0 0 5 (71858036567557) false = box36653_8_gram41_left := by decide +kernel

private def box36653_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram41_run0 0 0 0 5 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram41_right : Option (Grid 11) := box36653_8_gram41_rightRows.map Grid.ofRows
private theorem box36653_8_gram41_right_eq : splitChild? row36653Orientation.signs box36653_8_gram41_run0 0 0 0 5 (71858036567557) true = box36653_8_gram41_right := by decide +kernel

private def box36653_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram41_left.bind (run row36653Orientation.signs 8 0x80a5a085a0838053a052853053a8a385a2855380825085308053538053203210318081502150))).map Grid.toRows)
private def box36653_8_gram42_run0 : Option (Grid 11) := box36653_8_gram42_run0Rows.map Grid.ofRows
private theorem box36653_8_gram42_run0_eq : (box36653_8_gram41_left.bind (run row36653Orientation.signs 8 0x80a5a085a0838053a052853053a8a385a2855380825085308053538053203210318081502150)) = box36653_8_gram42_run0 := by decide +kernel

private def box36653_8_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram42_run0.bind (run row36653Orientation.signs 8 0x80a5a085a0838053a052853053a8a385a28553808250))).map Grid.toRows)
private def box36653_8_gram42_run8 : Option (Grid 11) := box36653_8_gram42_run8Rows.map Grid.ofRows
private theorem box36653_8_gram42_run8_eq : (box36653_8_gram42_run0.bind (run row36653Orientation.signs 8 0x80a5a085a0838053a052853053a8a385a28553808250)) = box36653_8_gram42_run8 := by decide +kernel

private def box36653_8_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram42_run8.bind (run row36653Orientation.signs 3 0x80a5a085a083))).map Grid.toRows)
private def box36653_8_gram42_run16 : Option (Grid 11) := box36653_8_gram42_run16Rows.map Grid.ofRows
private theorem box36653_8_gram42_run16_eq : (box36653_8_gram42_run8.bind (run row36653Orientation.signs 3 0x80a5a085a083)) = box36653_8_gram42_run16 := by decide +kernel

private theorem box36653_8_gram42_run : box36653_8_gram41_left.bind (run row36653Orientation.signs 19 0x80a5a085a0838053a052853053a8a385a2855380825085308053538053203210318081502150) = box36653_8_gram42_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x80a5a085a0838053a052853053a8a385a2855380825085308053538053203210318081502150 box36653_8_gram42_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x80a5a085a0838053a052853053a8a385a28553808250 box36653_8_gram42_run8_eq (box36653_8_gram42_run16_eq))

def box36653_8_gram42 : Tree 11 := .close 19 0x80a5a085a0838053a052853053a8a385a2855380825085308053538053203210318081502150
private theorem box36653_8_gram42_checked : box36653_8_gram42.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram42_run (by decide +kernel)

private def box36653_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram41_right.bind (run row36653Orientation.signs 4 0x5310318081502150))).map Grid.toRows)
private def box36653_8_gram43_run0 : Option (Grid 11) := box36653_8_gram43_run0Rows.map Grid.ofRows
private theorem box36653_8_gram43_run0_eq : (box36653_8_gram41_right.bind (run row36653Orientation.signs 4 0x5310318081502150)) = box36653_8_gram43_run0 := by decide +kernel

private theorem box36653_8_gram43_run : box36653_8_gram41_right.bind (run row36653Orientation.signs 4 0x5310318081502150) = box36653_8_gram43_run0 :=
  box36653_8_gram43_run0_eq

private def box36653_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram43_run0 0 0 0 8 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram43_left : Option (Grid 11) := box36653_8_gram43_leftRows.map Grid.ofRows
private theorem box36653_8_gram43_left_eq : splitChild? row36653Orientation.signs box36653_8_gram43_run0 0 0 0 8 (71858036567557) false = box36653_8_gram43_left := by decide +kernel

private def box36653_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram43_run0 0 0 0 8 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram43_right : Option (Grid 11) := box36653_8_gram43_rightRows.map Grid.ofRows
private theorem box36653_8_gram43_right_eq : splitChild? row36653Orientation.signs box36653_8_gram43_run0 0 0 0 8 (71858036567557) true = box36653_8_gram43_right := by decide +kernel

private def box36653_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram43_left.bind (run row36653Orientation.signs 8 0xa083a340a085a052405154804380a285a083408182508150))).map Grid.toRows)
private def box36653_8_gram44_run0 : Option (Grid 11) := box36653_8_gram44_run0Rows.map Grid.ofRows
private theorem box36653_8_gram44_run0_eq : (box36653_8_gram43_left.bind (run row36653Orientation.signs 8 0xa083a340a085a052405154804380a285a083408182508150)) = box36653_8_gram44_run0 := by decide +kernel

private def box36653_8_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram44_run0.bind (run row36653Orientation.signs 4 0xa083a340a085a052))).map Grid.toRows)
private def box36653_8_gram44_run8 : Option (Grid 11) := box36653_8_gram44_run8Rows.map Grid.ofRows
private theorem box36653_8_gram44_run8_eq : (box36653_8_gram44_run0.bind (run row36653Orientation.signs 4 0xa083a340a085a052)) = box36653_8_gram44_run8 := by decide +kernel

private theorem box36653_8_gram44_run : box36653_8_gram43_left.bind (run row36653Orientation.signs 12 0xa083a340a085a052405154804380a285a083408182508150) = box36653_8_gram44_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa083a340a085a052405154804380a285a083408182508150 box36653_8_gram44_run0_eq (box36653_8_gram44_run8_eq)

def box36653_8_gram44 : Tree 11 := .close 12 0xa083a340a085a052405154804380a285a083408182508150
private theorem box36653_8_gram44_checked : box36653_8_gram44.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram44_run (by decide +kernel)

private def box36653_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram43_right.bind (run row36653Orientation.signs 8 0xa085a054a083a052a3424251405154804380a2854051548032508210321053a8a38540815380318082508150))).map Grid.toRows)
private def box36653_8_gram45_run0 : Option (Grid 11) := box36653_8_gram45_run0Rows.map Grid.ofRows
private theorem box36653_8_gram45_run0_eq : (box36653_8_gram43_right.bind (run row36653Orientation.signs 8 0xa085a054a083a052a3424251405154804380a2854051548032508210321053a8a38540815380318082508150)) = box36653_8_gram45_run0 := by decide +kernel

private def box36653_8_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram45_run0.bind (run row36653Orientation.signs 8 0xa085a054a083a052a3424251405154804380a2854051548032508210))).map Grid.toRows)
private def box36653_8_gram45_run8 : Option (Grid 11) := box36653_8_gram45_run8Rows.map Grid.ofRows
private theorem box36653_8_gram45_run8_eq : (box36653_8_gram45_run0.bind (run row36653Orientation.signs 8 0xa085a054a083a052a3424251405154804380a2854051548032508210)) = box36653_8_gram45_run8 := by decide +kernel

private def box36653_8_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram45_run8.bind (run row36653Orientation.signs 6 0xa085a054a083a052a3424251))).map Grid.toRows)
private def box36653_8_gram45_run16 : Option (Grid 11) := box36653_8_gram45_run16Rows.map Grid.ofRows
private theorem box36653_8_gram45_run16_eq : (box36653_8_gram45_run8.bind (run row36653Orientation.signs 6 0xa085a054a083a052a3424251)) = box36653_8_gram45_run16 := by decide +kernel

private theorem box36653_8_gram45_run : box36653_8_gram43_right.bind (run row36653Orientation.signs 22 0xa085a054a083a052a3424251405154804380a2854051548032508210321053a8a38540815380318082508150) = box36653_8_gram45_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0xa085a054a083a052a3424251405154804380a2854051548032508210321053a8a38540815380318082508150 box36653_8_gram45_run0_eq (run_from_eq row36653Orientation.signs 8 6 0xa085a054a083a052a3424251405154804380a2854051548032508210 box36653_8_gram45_run8_eq (box36653_8_gram45_run16_eq))

def box36653_8_gram45 : Tree 11 := .close 22 0xa085a054a083a052a3424251405154804380a2854051548032508210321053a8a38540815380318082508150
private theorem box36653_8_gram45_checked : box36653_8_gram45.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram45_run (by decide +kernel)

def box36653_8_gram43 : Tree 11 := .split 4 0x5310318081502150 0 8 (71858036567557) box36653_8_gram44 box36653_8_gram45
private theorem box36653_8_gram43_checked : box36653_8_gram43.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram43_run box36653_8_gram43_left_eq box36653_8_gram43_right_eq box36653_8_gram44_checked box36653_8_gram45_checked

def box36653_8_gram41 : Tree 11 := .split 1 0x53a8 0 5 (71858036567557) box36653_8_gram42 box36653_8_gram43
private theorem box36653_8_gram41_checked : box36653_8_gram41.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram41_run box36653_8_gram41_left_eq box36653_8_gram41_right_eq box36653_8_gram42_checked box36653_8_gram43_checked

private def box36653_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram40_right.bind (run row36653Orientation.signs 8 0xa05454a1a451405154a0a45040a5a083a340a054a08354a1405154804380a154a05240515480a28540515480))).map Grid.toRows)
private def box36653_8_gram46_run0 : Option (Grid 11) := box36653_8_gram46_run0Rows.map Grid.ofRows
private theorem box36653_8_gram46_run0_eq : (box36653_8_gram40_right.bind (run row36653Orientation.signs 8 0xa05454a1a451405154a0a45040a5a083a340a054a08354a1405154804380a154a05240515480a28540515480)) = box36653_8_gram46_run0 := by decide +kernel

private def box36653_8_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram46_run0.bind (run row36653Orientation.signs 8 0xa05454a1a451405154a0a45040a5a083a340a054a08354a140515480))).map Grid.toRows)
private def box36653_8_gram46_run8 : Option (Grid 11) := box36653_8_gram46_run8Rows.map Grid.ofRows
private theorem box36653_8_gram46_run8_eq : (box36653_8_gram46_run0.bind (run row36653Orientation.signs 8 0xa05454a1a451405154a0a45040a5a083a340a054a08354a140515480)) = box36653_8_gram46_run8 := by decide +kernel

private def box36653_8_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram46_run8.bind (run row36653Orientation.signs 6 0xa05454a1a451405154a0a450))).map Grid.toRows)
private def box36653_8_gram46_run16 : Option (Grid 11) := box36653_8_gram46_run16Rows.map Grid.ofRows
private theorem box36653_8_gram46_run16_eq : (box36653_8_gram46_run8.bind (run row36653Orientation.signs 6 0xa05454a1a451405154a0a450)) = box36653_8_gram46_run16 := by decide +kernel

private theorem box36653_8_gram46_run : box36653_8_gram40_right.bind (run row36653Orientation.signs 22 0xa05454a1a451405154a0a45040a5a083a340a054a08354a1405154804380a154a05240515480a28540515480) = box36653_8_gram46_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0xa05454a1a451405154a0a45040a5a083a340a054a08354a1405154804380a154a05240515480a28540515480 box36653_8_gram46_run0_eq (run_from_eq row36653Orientation.signs 8 6 0xa05454a1a451405154a0a45040a5a083a340a054a08354a140515480 box36653_8_gram46_run8_eq (box36653_8_gram46_run16_eq))

def box36653_8_gram46 : Tree 11 := .close 22 0xa05454a1a451405154a0a45040a5a083a340a054a08354a1405154804380a154a05240515480a28540515480
private theorem box36653_8_gram46_checked : box36653_8_gram46.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram46_run (by decide +kernel)

def box36653_8_gram40 : Tree 11 := .split 0 0x0 5 8 (-46612339976207) box36653_8_gram41 box36653_8_gram46
private theorem box36653_8_gram40_checked : box36653_8_gram40.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram40_run box36653_8_gram40_left_eq box36653_8_gram40_right_eq box36653_8_gram41_checked box36653_8_gram46_checked

def box36653_8_gram36 : Tree 11 := .split 2 0x31202150 0 8 (46612339976207) box36653_8_gram37 box36653_8_gram40
private theorem box36653_8_gram36_checked : box36653_8_gram36.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram36_run box36653_8_gram36_left_eq box36653_8_gram36_right_eq box36653_8_gram37_checked box36653_8_gram40_checked

def box36653_8_gram30 : Tree 11 := .split 1 0x53a8 0 5 (46612339976207) box36653_8_gram31 box36653_8_gram36
private theorem box36653_8_gram30_checked : box36653_8_gram30.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram30_run box36653_8_gram30_left_eq box36653_8_gram30_right_eq box36653_8_gram31_checked box36653_8_gram36_checked

def box36653_8_gram2 : Tree 11 := .split 0 0x0 5 8 (-97103733158908) box36653_8_gram3 box36653_8_gram30
theorem box36653_8_gram2_checked : box36653_8_gram2.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram2_run box36653_8_gram2_left_eq box36653_8_gram2_right_eq box36653_8_gram3_checked box36653_8_gram30_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
