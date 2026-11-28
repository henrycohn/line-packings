module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box11.Bounds

/-! # Gram checks for row 27141 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram0_left.bind (run row27141Orientation.signs 1 0xa165))).map Grid.toRows)
private def box27141_11_gram1_run0 : Option (Grid 12) := box27141_11_gram1_run0Rows.map Grid.ofRows
private theorem box27141_11_gram1_run0_eq : (box27141_11_gram0_left.bind (run row27141Orientation.signs 1 0xa165)) = box27141_11_gram1_run0 := by decide +kernel

private theorem box27141_11_gram1_run : box27141_11_gram0_left.bind (run row27141Orientation.signs 1 0xa165) = box27141_11_gram1_run0 :=
  box27141_11_gram1_run0_eq

private def box27141_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram1_run0 0 0 4 6 (-80700610294686) false).map Grid.toRows)
private def box27141_11_gram1_left : Option (Grid 12) := box27141_11_gram1_leftRows.map Grid.ofRows
private theorem box27141_11_gram1_left_eq : splitChild? row27141Orientation.signs box27141_11_gram1_run0 0 0 4 6 (-80700610294686) false = box27141_11_gram1_left := by decide +kernel

private def box27141_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram1_run0 0 0 4 6 (-80700610294686) true).map Grid.toRows)
private def box27141_11_gram1_right : Option (Grid 12) := box27141_11_gram1_rightRows.map Grid.ofRows
private theorem box27141_11_gram1_right_eq : splitChild? row27141Orientation.signs box27141_11_gram1_run0 0 0 4 6 (-80700610294686) true = box27141_11_gram1_right := by decide +kernel

private def box27141_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram1_left.bind (run row27141Orientation.signs 5 0x64a993a463a4a694a964))).map Grid.toRows)
private def box27141_11_gram2_run0 : Option (Grid 12) := box27141_11_gram2_run0Rows.map Grid.ofRows
private theorem box27141_11_gram2_run0_eq : (box27141_11_gram1_left.bind (run row27141Orientation.signs 5 0x64a993a463a4a694a964)) = box27141_11_gram2_run0 := by decide +kernel

private theorem box27141_11_gram2_run : box27141_11_gram1_left.bind (run row27141Orientation.signs 5 0x64a993a463a4a694a964) = box27141_11_gram2_run0 :=
  box27141_11_gram2_run0_eq

private def box27141_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram2_run0 0 0 1 6 (74273345197498) false).map Grid.toRows)
private def box27141_11_gram2_left : Option (Grid 12) := box27141_11_gram2_leftRows.map Grid.ofRows
private theorem box27141_11_gram2_left_eq : splitChild? row27141Orientation.signs box27141_11_gram2_run0 0 0 1 6 (74273345197498) false = box27141_11_gram2_left := by decide +kernel

private def box27141_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram2_run0 0 0 1 6 (74273345197498) true).map Grid.toRows)
private def box27141_11_gram2_right : Option (Grid 12) := box27141_11_gram2_rightRows.map Grid.ofRows
private theorem box27141_11_gram2_right_eq : splitChild? row27141Orientation.signs box27141_11_gram2_run0 0 0 1 6 (74273345197498) true = box27141_11_gram2_right := by decide +kernel

private def box27141_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961))).map Grid.toRows)
private def box27141_11_gram3_run0 : Option (Grid 12) := box27141_11_gram3_run0Rows.map Grid.ofRows
private theorem box27141_11_gram3_run0_eq : (box27141_11_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961)) = box27141_11_gram3_run0 := by decide +kernel

private theorem box27141_11_gram3_run : box27141_11_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961) = box27141_11_gram3_run0 :=
  box27141_11_gram3_run0_eq

def box27141_11_gram3 : Tree 12 := .close 2 0xa694a961
private theorem box27141_11_gram3_checked : box27141_11_gram3.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram3_run (by decide +kernel)

private def box27141_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram2_right.bind (run row27141Orientation.signs 3 0x60a4a041a164))).map Grid.toRows)
private def box27141_11_gram4_run0 : Option (Grid 12) := box27141_11_gram4_run0Rows.map Grid.ofRows
private theorem box27141_11_gram4_run0_eq : (box27141_11_gram2_right.bind (run row27141Orientation.signs 3 0x60a4a041a164)) = box27141_11_gram4_run0 := by decide +kernel

private theorem box27141_11_gram4_run : box27141_11_gram2_right.bind (run row27141Orientation.signs 3 0x60a4a041a164) = box27141_11_gram4_run0 :=
  box27141_11_gram4_run0_eq

private def box27141_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram4_run0 0 0 4 6 (-106178005317445) false).map Grid.toRows)
private def box27141_11_gram4_left : Option (Grid 12) := box27141_11_gram4_leftRows.map Grid.ofRows
private theorem box27141_11_gram4_left_eq : splitChild? row27141Orientation.signs box27141_11_gram4_run0 0 0 4 6 (-106178005317445) false = box27141_11_gram4_left := by decide +kernel

private def box27141_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram4_run0 0 0 4 6 (-106178005317445) true).map Grid.toRows)
private def box27141_11_gram4_right : Option (Grid 12) := box27141_11_gram4_rightRows.map Grid.ofRows
private theorem box27141_11_gram4_right_eq : splitChild? row27141Orientation.signs box27141_11_gram4_run0 0 0 4 6 (-106178005317445) true = box27141_11_gram4_right := by decide +kernel

private def box27141_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram4_left.bind (run row27141Orientation.signs 1 0xa694))).map Grid.toRows)
private def box27141_11_gram5_run0 : Option (Grid 12) := box27141_11_gram5_run0Rows.map Grid.ofRows
private theorem box27141_11_gram5_run0_eq : (box27141_11_gram4_left.bind (run row27141Orientation.signs 1 0xa694)) = box27141_11_gram5_run0 := by decide +kernel

private theorem box27141_11_gram5_run : box27141_11_gram4_left.bind (run row27141Orientation.signs 1 0xa694) = box27141_11_gram5_run0 :=
  box27141_11_gram5_run0_eq

def box27141_11_gram5 : Tree 12 := .close 1 0xa694
private theorem box27141_11_gram5_checked : box27141_11_gram5.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram5_run (by decide +kernel)

private def box27141_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram4_right.bind (run row27141Orientation.signs 14 0xb06550416094b65454a384935463984390436394936493a46394a964))).map Grid.toRows)
private def box27141_11_gram6_run0 : Option (Grid 12) := box27141_11_gram6_run0Rows.map Grid.ofRows
private theorem box27141_11_gram6_run0_eq : (box27141_11_gram4_right.bind (run row27141Orientation.signs 14 0xb06550416094b65454a384935463984390436394936493a46394a964)) = box27141_11_gram6_run0 := by decide +kernel

private theorem box27141_11_gram6_run : box27141_11_gram4_right.bind (run row27141Orientation.signs 14 0xb06550416094b65454a384935463984390436394936493a46394a964) = box27141_11_gram6_run0 :=
  box27141_11_gram6_run0_eq

private def box27141_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram6_run0 0 0 1 6 (96597973334866) false).map Grid.toRows)
private def box27141_11_gram6_left : Option (Grid 12) := box27141_11_gram6_leftRows.map Grid.ofRows
private theorem box27141_11_gram6_left_eq : splitChild? row27141Orientation.signs box27141_11_gram6_run0 0 0 1 6 (96597973334866) false = box27141_11_gram6_left := by decide +kernel

private def box27141_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram6_run0 0 0 1 6 (96597973334866) true).map Grid.toRows)
private def box27141_11_gram6_right : Option (Grid 12) := box27141_11_gram6_rightRows.map Grid.ofRows
private theorem box27141_11_gram6_right_eq : splitChild? row27141Orientation.signs box27141_11_gram6_run0 0 0 1 6 (96597973334866) true = box27141_11_gram6_right := by decide +kernel

private def box27141_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram6_left.bind (run row27141Orientation.signs 2 0xa694a961))).map Grid.toRows)
private def box27141_11_gram7_run0 : Option (Grid 12) := box27141_11_gram7_run0Rows.map Grid.ofRows
private theorem box27141_11_gram7_run0_eq : (box27141_11_gram6_left.bind (run row27141Orientation.signs 2 0xa694a961)) = box27141_11_gram7_run0 := by decide +kernel

private theorem box27141_11_gram7_run : box27141_11_gram6_left.bind (run row27141Orientation.signs 2 0xa694a961) = box27141_11_gram7_run0 :=
  box27141_11_gram7_run0_eq

def box27141_11_gram7 : Tree 12 := .close 2 0xa694a961
private theorem box27141_11_gram7_checked : box27141_11_gram7.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram7_run (by decide +kernel)

private def box27141_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram6_right.bind (run row27141Orientation.signs 10 0x8694846386948463869484638694b091b0618631))).map Grid.toRows)
private def box27141_11_gram8_run0 : Option (Grid 12) := box27141_11_gram8_run0Rows.map Grid.ofRows
private theorem box27141_11_gram8_run0_eq : (box27141_11_gram6_right.bind (run row27141Orientation.signs 10 0x8694846386948463869484638694b091b0618631)) = box27141_11_gram8_run0 := by decide +kernel

private theorem box27141_11_gram8_run : box27141_11_gram6_right.bind (run row27141Orientation.signs 10 0x8694846386948463869484638694b091b0618631) = box27141_11_gram8_run0 :=
  box27141_11_gram8_run0_eq

private def box27141_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram8_run0 0 0 4 6 (-93439307806066) false).map Grid.toRows)
private def box27141_11_gram8_left : Option (Grid 12) := box27141_11_gram8_leftRows.map Grid.ofRows
private theorem box27141_11_gram8_left_eq : splitChild? row27141Orientation.signs box27141_11_gram8_run0 0 0 4 6 (-93439307806066) false = box27141_11_gram8_left := by decide +kernel

private def box27141_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram8_run0 0 0 4 6 (-93439307806066) true).map Grid.toRows)
private def box27141_11_gram8_right : Option (Grid 12) := box27141_11_gram8_rightRows.map Grid.ofRows
private theorem box27141_11_gram8_right_eq : splitChild? row27141Orientation.signs box27141_11_gram8_run0 0 0 4 6 (-93439307806066) true = box27141_11_gram8_right := by decide +kernel

private def box27141_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram8_left.bind (run row27141Orientation.signs 13 0xa062a28760949064a86382618631216063a460a4a69486946394))).map Grid.toRows)
private def box27141_11_gram9_run0 : Option (Grid 12) := box27141_11_gram9_run0Rows.map Grid.ofRows
private theorem box27141_11_gram9_run0_eq : (box27141_11_gram8_left.bind (run row27141Orientation.signs 13 0xa062a28760949064a86382618631216063a460a4a69486946394)) = box27141_11_gram9_run0 := by decide +kernel

private theorem box27141_11_gram9_run : box27141_11_gram8_left.bind (run row27141Orientation.signs 13 0xa062a28760949064a86382618631216063a460a4a69486946394) = box27141_11_gram9_run0 :=
  box27141_11_gram9_run0_eq

def box27141_11_gram9 : Tree 12 := .close 13 0xa062a28760949064a86382618631216063a460a4a69486946394
private theorem box27141_11_gram9_checked : box27141_11_gram9.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram9_run (by decide +kernel)

private def box27141_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram8_right.bind (run row27141Orientation.signs 32 0x32a882a7a287a8768694a8638463a263763298b18261862132a082a7a2877386b1a586948463a263763298b1a8618261862132a0ba9082a7a28773a6b1a58694b0848463a263763298b1a861826132a0ba90b4908640a28773a6b1a58694b0848463a263a861826132a0ba90b49032508640a140a2878694b084a364a0648463a86182615261b490216086408694639480946094a96490648463))).map Grid.toRows)
private def box27141_11_gram10_run0 : Option (Grid 12) := box27141_11_gram10_run0Rows.map Grid.ofRows
private theorem box27141_11_gram10_run0_eq : (box27141_11_gram8_right.bind (run row27141Orientation.signs 32 0x32a882a7a287a8768694a8638463a263763298b18261862132a082a7a2877386b1a586948463a263763298b1a8618261862132a0ba9082a7a28773a6b1a58694b0848463a263763298b1a861826132a0ba90b4908640a28773a6b1a58694b0848463a263a861826132a0ba90b49032508640a140a2878694b084a364a0648463a86182615261b490216086408694639480946094a96490648463)) = box27141_11_gram10_run0 := by decide +kernel

private def box27141_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram10_run0.bind (run row27141Orientation.signs 32 0x32a882a7a287a8768694a8638463a263763298b18261862132a082a7a2877386b1a586948463a263763298b1a8618261862132a0ba9082a7a28773a6b1a58694b0848463a263763298b1a861826132a0ba90b4908640a28773a6))).map Grid.toRows)
private def box27141_11_gram10_run32 : Option (Grid 12) := box27141_11_gram10_run32Rows.map Grid.ofRows
private theorem box27141_11_gram10_run32_eq : (box27141_11_gram10_run0.bind (run row27141Orientation.signs 32 0x32a882a7a287a8768694a8638463a263763298b18261862132a082a7a2877386b1a586948463a263763298b1a8618261862132a0ba9082a7a28773a6b1a58694b0848463a263763298b1a861826132a0ba90b4908640a28773a6)) = box27141_11_gram10_run32 := by decide +kernel

private def box27141_11_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram10_run32.bind (run row27141Orientation.signs 13 0x32a882a7a287a8768694a8638463a263763298b18261862132a0))).map Grid.toRows)
private def box27141_11_gram10_run64 : Option (Grid 12) := box27141_11_gram10_run64Rows.map Grid.ofRows
private theorem box27141_11_gram10_run64_eq : (box27141_11_gram10_run32.bind (run row27141Orientation.signs 13 0x32a882a7a287a8768694a8638463a263763298b18261862132a0)) = box27141_11_gram10_run64 := by decide +kernel

private theorem box27141_11_gram10_run : box27141_11_gram8_right.bind (run row27141Orientation.signs 77 0x32a882a7a287a8768694a8638463a263763298b18261862132a082a7a2877386b1a586948463a263763298b1a8618261862132a0ba9082a7a28773a6b1a58694b0848463a263763298b1a861826132a0ba90b4908640a28773a6b1a58694b0848463a263a861826132a0ba90b49032508640a140a2878694b084a364a0648463a86182615261b490216086408694639480946094a96490648463) = box27141_11_gram10_run64 :=
  run_from_eq row27141Orientation.signs 32 45 0x32a882a7a287a8768694a8638463a263763298b18261862132a082a7a2877386b1a586948463a263763298b1a8618261862132a0ba9082a7a28773a6b1a58694b0848463a263763298b1a861826132a0ba90b4908640a28773a6b1a58694b0848463a263a861826132a0ba90b49032508640a140a2878694b084a364a0648463a86182615261b490216086408694639480946094a96490648463 box27141_11_gram10_run0_eq (run_from_eq row27141Orientation.signs 32 13 0x32a882a7a287a8768694a8638463a263763298b18261862132a082a7a2877386b1a586948463a263763298b1a8618261862132a0ba9082a7a28773a6b1a58694b0848463a263763298b1a861826132a0ba90b4908640a28773a6 box27141_11_gram10_run32_eq (box27141_11_gram10_run64_eq))

def box27141_11_gram10 : Tree 12 := .close 77 0x32a882a7a287a8768694a8638463a263763298b18261862132a082a7a2877386b1a586948463a263763298b1a8618261862132a0ba9082a7a28773a6b1a58694b0848463a263763298b1a861826132a0ba90b4908640a28773a6b1a58694b0848463a263a861826132a0ba90b49032508640a140a2878694b084a364a0648463a86182615261b490216086408694639480946094a96490648463
private theorem box27141_11_gram10_checked : box27141_11_gram10.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box27141_11_gram10_run (by decide +kernel)

def box27141_11_gram8 : Tree 12 := .split 10 0x8694846386948463869484638694b091b0618631 4 6 (-93439307806066) box27141_11_gram9 box27141_11_gram10
private theorem box27141_11_gram8_checked : box27141_11_gram8.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box27141_11_gram8_run box27141_11_gram8_left_eq box27141_11_gram8_right_eq box27141_11_gram9_checked box27141_11_gram10_checked

def box27141_11_gram6 : Tree 12 := .split 14 0xb06550416094b65454a384935463984390436394936493a46394a964 1 6 (96597973334866) box27141_11_gram7 box27141_11_gram8
private theorem box27141_11_gram6_checked : box27141_11_gram6.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box27141_11_gram6_run box27141_11_gram6_left_eq box27141_11_gram6_right_eq box27141_11_gram7_checked box27141_11_gram8_checked

def box27141_11_gram4 : Tree 12 := .split 3 0x60a4a041a164 4 6 (-106178005317445) box27141_11_gram5 box27141_11_gram6
private theorem box27141_11_gram4_checked : box27141_11_gram4.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27141_11_gram4_run box27141_11_gram4_left_eq box27141_11_gram4_right_eq box27141_11_gram5_checked box27141_11_gram6_checked

def box27141_11_gram2 : Tree 12 := .split 5 0x64a993a463a4a694a964 1 6 (74273345197498) box27141_11_gram3 box27141_11_gram4
private theorem box27141_11_gram2_checked : box27141_11_gram2.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27141_11_gram2_run box27141_11_gram2_left_eq box27141_11_gram2_right_eq box27141_11_gram3_checked box27141_11_gram4_checked

private theorem box27141_11_gram11_run : box27141_11_gram1_right.bind (run row27141Orientation.signs 0 0x0) = box27141_11_gram1_right :=
  run_from_zero row27141Orientation.signs 0 box27141_11_gram1_right

private def box27141_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram1_right 0 0 1 6 (74273345197498) false).map Grid.toRows)
private def box27141_11_gram11_left : Option (Grid 12) := box27141_11_gram11_leftRows.map Grid.ofRows
private theorem box27141_11_gram11_left_eq : splitChild? row27141Orientation.signs box27141_11_gram1_right 0 0 1 6 (74273345197498) false = box27141_11_gram11_left := by decide +kernel

private def box27141_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram1_right 0 0 1 6 (74273345197498) true).map Grid.toRows)
private def box27141_11_gram11_right : Option (Grid 12) := box27141_11_gram11_rightRows.map Grid.ofRows
private theorem box27141_11_gram11_right_eq : splitChild? row27141Orientation.signs box27141_11_gram1_right 0 0 1 6 (74273345197498) true = box27141_11_gram11_right := by decide +kernel

private def box27141_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram11_left.bind (run row27141Orientation.signs 5 0xb1a6ba96b165a164b691))).map Grid.toRows)
private def box27141_11_gram12_run0 : Option (Grid 12) := box27141_11_gram12_run0Rows.map Grid.ofRows
private theorem box27141_11_gram12_run0_eq : (box27141_11_gram11_left.bind (run row27141Orientation.signs 5 0xb1a6ba96b165a164b691)) = box27141_11_gram12_run0 := by decide +kernel

private theorem box27141_11_gram12_run : box27141_11_gram11_left.bind (run row27141Orientation.signs 5 0xb1a6ba96b165a164b691) = box27141_11_gram12_run0 :=
  box27141_11_gram12_run0_eq

def box27141_11_gram12 : Tree 12 := .close 5 0xb1a6ba96b165a164b691
private theorem box27141_11_gram12_checked : box27141_11_gram12.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram12_run (by decide +kernel)

private theorem box27141_11_gram13_run : box27141_11_gram11_right.bind (run row27141Orientation.signs 0 0x0) = box27141_11_gram11_right :=
  run_from_zero row27141Orientation.signs 0 box27141_11_gram11_right

private def box27141_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram11_right 0 0 4 6 (-53098290349892) false).map Grid.toRows)
private def box27141_11_gram13_left : Option (Grid 12) := box27141_11_gram13_leftRows.map Grid.ofRows
private theorem box27141_11_gram13_left_eq : splitChild? row27141Orientation.signs box27141_11_gram11_right 0 0 4 6 (-53098290349892) false = box27141_11_gram13_left := by decide +kernel

private def box27141_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram11_right 0 0 4 6 (-53098290349892) true).map Grid.toRows)
private def box27141_11_gram13_right : Option (Grid 12) := box27141_11_gram13_rightRows.map Grid.ofRows
private theorem box27141_11_gram13_right_eq : splitChild? row27141Orientation.signs box27141_11_gram11_right 0 0 4 6 (-53098290349892) true = box27141_11_gram13_right := by decide +kernel

private def box27141_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram13_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964))).map Grid.toRows)
private def box27141_11_gram14_run0 : Option (Grid 12) := box27141_11_gram14_run0Rows.map Grid.ofRows
private theorem box27141_11_gram14_run0_eq : (box27141_11_gram13_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964)) = box27141_11_gram14_run0 := by decide +kernel

private theorem box27141_11_gram14_run : box27141_11_gram13_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964) = box27141_11_gram14_run0 :=
  box27141_11_gram14_run0_eq

private def box27141_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram14_run0 0 0 1 6 (96597973334866) false).map Grid.toRows)
private def box27141_11_gram14_left : Option (Grid 12) := box27141_11_gram14_leftRows.map Grid.ofRows
private theorem box27141_11_gram14_left_eq : splitChild? row27141Orientation.signs box27141_11_gram14_run0 0 0 1 6 (96597973334866) false = box27141_11_gram14_left := by decide +kernel

private def box27141_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram14_run0 0 0 1 6 (96597973334866) true).map Grid.toRows)
private def box27141_11_gram14_right : Option (Grid 12) := box27141_11_gram14_rightRows.map Grid.ofRows
private theorem box27141_11_gram14_right_eq : splitChild? row27141Orientation.signs box27141_11_gram14_run0 0 0 1 6 (96597973334866) true = box27141_11_gram14_right := by decide +kernel

private def box27141_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram14_left.bind (run row27141Orientation.signs 4 0x3061634160416031))).map Grid.toRows)
private def box27141_11_gram15_run0 : Option (Grid 12) := box27141_11_gram15_run0Rows.map Grid.ofRows
private theorem box27141_11_gram15_run0_eq : (box27141_11_gram14_left.bind (run row27141Orientation.signs 4 0x3061634160416031)) = box27141_11_gram15_run0 := by decide +kernel

private theorem box27141_11_gram15_run : box27141_11_gram14_left.bind (run row27141Orientation.signs 4 0x3061634160416031) = box27141_11_gram15_run0 :=
  box27141_11_gram15_run0_eq

def box27141_11_gram15 : Tree 12 := .close 4 0x3061634160416031
private theorem box27141_11_gram15_checked : box27141_11_gram15.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram15_run (by decide +kernel)

private def box27141_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram14_right.bind (run row27141Orientation.signs 2 0x86b9b691))).map Grid.toRows)
private def box27141_11_gram16_run0 : Option (Grid 12) := box27141_11_gram16_run0Rows.map Grid.ofRows
private theorem box27141_11_gram16_run0_eq : (box27141_11_gram14_right.bind (run row27141Orientation.signs 2 0x86b9b691)) = box27141_11_gram16_run0 := by decide +kernel

private theorem box27141_11_gram16_run : box27141_11_gram14_right.bind (run row27141Orientation.signs 2 0x86b9b691) = box27141_11_gram16_run0 :=
  box27141_11_gram16_run0_eq

private def box27141_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram16_run0 0 0 4 6 (-66899450322289) false).map Grid.toRows)
private def box27141_11_gram16_left : Option (Grid 12) := box27141_11_gram16_leftRows.map Grid.ofRows
private theorem box27141_11_gram16_left_eq : splitChild? row27141Orientation.signs box27141_11_gram16_run0 0 0 4 6 (-66899450322289) false = box27141_11_gram16_left := by decide +kernel

private def box27141_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram16_run0 0 0 4 6 (-66899450322289) true).map Grid.toRows)
private def box27141_11_gram16_right : Option (Grid 12) := box27141_11_gram16_rightRows.map Grid.ofRows
private theorem box27141_11_gram16_right_eq : splitChild? row27141Orientation.signs box27141_11_gram16_run0 0 0 4 6 (-66899450322289) true = box27141_11_gram16_right := by decide +kernel

private def box27141_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram16_left.bind (run row27141Orientation.signs 7 0x869484939043a364936463a46394))).map Grid.toRows)
private def box27141_11_gram17_run0 : Option (Grid 12) := box27141_11_gram17_run0Rows.map Grid.ofRows
private theorem box27141_11_gram17_run0_eq : (box27141_11_gram16_left.bind (run row27141Orientation.signs 7 0x869484939043a364936463a46394)) = box27141_11_gram17_run0 := by decide +kernel

private theorem box27141_11_gram17_run : box27141_11_gram16_left.bind (run row27141Orientation.signs 7 0x869484939043a364936463a46394) = box27141_11_gram17_run0 :=
  box27141_11_gram17_run0_eq

private def box27141_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram17_run0 0 0 1 6 (107760287403550) false).map Grid.toRows)
private def box27141_11_gram17_left : Option (Grid 12) := box27141_11_gram17_leftRows.map Grid.ofRows
private theorem box27141_11_gram17_left_eq : splitChild? row27141Orientation.signs box27141_11_gram17_run0 0 0 1 6 (107760287403550) false = box27141_11_gram17_left := by decide +kernel

private def box27141_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram17_run0 0 0 1 6 (107760287403550) true).map Grid.toRows)
private def box27141_11_gram17_right : Option (Grid 12) := box27141_11_gram17_rightRows.map Grid.ofRows
private theorem box27141_11_gram17_right_eq : splitChild? row27141Orientation.signs box27141_11_gram17_run0 0 0 1 6 (107760287403550) true = box27141_11_gram17_right := by decide +kernel

private def box27141_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram17_left.bind (run row27141Orientation.signs 1 0x4361))).map Grid.toRows)
private def box27141_11_gram18_run0 : Option (Grid 12) := box27141_11_gram18_run0Rows.map Grid.ofRows
private theorem box27141_11_gram18_run0_eq : (box27141_11_gram17_left.bind (run row27141Orientation.signs 1 0x4361)) = box27141_11_gram18_run0 := by decide +kernel

private theorem box27141_11_gram18_run : box27141_11_gram17_left.bind (run row27141Orientation.signs 1 0x4361) = box27141_11_gram18_run0 :=
  box27141_11_gram18_run0_eq

def box27141_11_gram18 : Tree 12 := .close 1 0x4361
private theorem box27141_11_gram18_checked : box27141_11_gram18.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box27141_11_gram18_run (by decide +kernel)

private def box27141_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram17_right.bind (run row27141Orientation.signs 32 0x328773a682a6a29692863286a876a6b586949264a86382634263763298b186b184b1b691862192a0ba90b490325082a7a2877386b165b06586b4b684b084a064a8638463a2637632b691869182615061b490216042503250984086409140b165b065869480946094b684b084906484635261506160418631b4902160b4a973a6b06586948094a9649064b654846354635263a653865360435361506163416031))).map Grid.toRows)
private def box27141_11_gram19_run0 : Option (Grid 12) := box27141_11_gram19_run0Rows.map Grid.ofRows
private theorem box27141_11_gram19_run0_eq : (box27141_11_gram17_right.bind (run row27141Orientation.signs 32 0x328773a682a6a29692863286a876a6b586949264a86382634263763298b186b184b1b691862192a0ba90b490325082a7a2877386b165b06586b4b684b084a064a8638463a2637632b691869182615061b490216042503250984086409140b165b065869480946094b684b084906484635261506160418631b4902160b4a973a6b06586948094a9649064b654846354635263a653865360435361506163416031)) = box27141_11_gram19_run0 := by decide +kernel

private def box27141_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram19_run0.bind (run row27141Orientation.signs 32 0x328773a682a6a29692863286a876a6b586949264a86382634263763298b186b184b1b691862192a0ba90b490325082a7a2877386b165b06586b4b684b084a064a8638463a2637632b691869182615061b490216042503250984086409140b165))).map Grid.toRows)
private def box27141_11_gram19_run32 : Option (Grid 12) := box27141_11_gram19_run32Rows.map Grid.ofRows
private theorem box27141_11_gram19_run32_eq : (box27141_11_gram19_run0.bind (run row27141Orientation.signs 32 0x328773a682a6a29692863286a876a6b586949264a86382634263763298b186b184b1b691862192a0ba90b490325082a7a2877386b165b06586b4b684b084a064a8638463a2637632b691869182615061b490216042503250984086409140b165)) = box27141_11_gram19_run32 := by decide +kernel

private def box27141_11_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram19_run32.bind (run row27141Orientation.signs 16 0x328773a682a6a29692863286a876a6b586949264a86382634263763298b186b1))).map Grid.toRows)
private def box27141_11_gram19_run64 : Option (Grid 12) := box27141_11_gram19_run64Rows.map Grid.ofRows
private theorem box27141_11_gram19_run64_eq : (box27141_11_gram19_run32.bind (run row27141Orientation.signs 16 0x328773a682a6a29692863286a876a6b586949264a86382634263763298b186b1)) = box27141_11_gram19_run64 := by decide +kernel

private theorem box27141_11_gram19_run : box27141_11_gram17_right.bind (run row27141Orientation.signs 80 0x328773a682a6a29692863286a876a6b586949264a86382634263763298b186b184b1b691862192a0ba90b490325082a7a2877386b165b06586b4b684b084a064a8638463a2637632b691869182615061b490216042503250984086409140b165b065869480946094b684b084906484635261506160418631b4902160b4a973a6b06586948094a9649064b654846354635263a653865360435361506163416031) = box27141_11_gram19_run64 :=
  run_from_eq row27141Orientation.signs 32 48 0x328773a682a6a29692863286a876a6b586949264a86382634263763298b186b184b1b691862192a0ba90b490325082a7a2877386b165b06586b4b684b084a064a8638463a2637632b691869182615061b490216042503250984086409140b165b065869480946094b684b084906484635261506160418631b4902160b4a973a6b06586948094a9649064b654846354635263a653865360435361506163416031 box27141_11_gram19_run0_eq (run_from_eq row27141Orientation.signs 32 16 0x328773a682a6a29692863286a876a6b586949264a86382634263763298b186b184b1b691862192a0ba90b490325082a7a2877386b165b06586b4b684b084a064a8638463a2637632b691869182615061b490216042503250984086409140b165 box27141_11_gram19_run32_eq (box27141_11_gram19_run64_eq))

def box27141_11_gram19 : Tree 12 := .close 80 0x328773a682a6a29692863286a876a6b586949264a86382634263763298b186b184b1b691862192a0ba90b490325082a7a2877386b165b06586b4b684b084a064a8638463a2637632b691869182615061b490216042503250984086409140b165b065869480946094b684b084906484635261506160418631b4902160b4a973a6b06586948094a9649064b654846354635263a653865360435361506163416031
private theorem box27141_11_gram19_checked : box27141_11_gram19.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box27141_11_gram19_run (by decide +kernel)

def box27141_11_gram17 : Tree 12 := .split 7 0x869484939043a364936463a46394 1 6 (107760287403550) box27141_11_gram18 box27141_11_gram19
private theorem box27141_11_gram17_checked : box27141_11_gram17.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box27141_11_gram17_run box27141_11_gram17_left_eq box27141_11_gram17_right_eq box27141_11_gram18_checked box27141_11_gram19_checked

private def box27141_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram16_right.bind (run row27141Orientation.signs 23 0x649064b8b49860949864906484639043604386b1b681864163416041864093a68694639484638653614360436341))).map Grid.toRows)
private def box27141_11_gram20_run0 : Option (Grid 12) := box27141_11_gram20_run0Rows.map Grid.ofRows
private theorem box27141_11_gram20_run0_eq : (box27141_11_gram16_right.bind (run row27141Orientation.signs 23 0x649064b8b49860949864906484639043604386b1b681864163416041864093a68694639484638653614360436341)) = box27141_11_gram20_run0 := by decide +kernel

private theorem box27141_11_gram20_run : box27141_11_gram16_right.bind (run row27141Orientation.signs 23 0x649064b8b49860949864906484639043604386b1b681864163416041864093a68694639484638653614360436341) = box27141_11_gram20_run0 :=
  box27141_11_gram20_run0_eq

def box27141_11_gram20 : Tree 12 := .close 23 0x649064b8b49860949864906484639043604386b1b681864163416041864093a68694639484638653614360436341
private theorem box27141_11_gram20_checked : box27141_11_gram20.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box27141_11_gram20_run (by decide +kernel)

def box27141_11_gram16 : Tree 12 := .split 2 0x86b9b691 4 6 (-66899450322289) box27141_11_gram17 box27141_11_gram20
private theorem box27141_11_gram16_checked : box27141_11_gram16.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box27141_11_gram16_run box27141_11_gram16_left_eq box27141_11_gram16_right_eq box27141_11_gram17_checked box27141_11_gram20_checked

def box27141_11_gram14 : Tree 12 := .split 4 0x639493a463a4a964 1 6 (96597973334866) box27141_11_gram15 box27141_11_gram16
private theorem box27141_11_gram14_checked : box27141_11_gram14.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box27141_11_gram14_run box27141_11_gram14_left_eq box27141_11_gram14_right_eq box27141_11_gram15_checked box27141_11_gram16_checked

private def box27141_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram13_right.bind (run row27141Orientation.signs 32 0x86b1b6408640b41061b8b1656184b064806484618641b64086408430b41086b9b06580648463506160418631b640b06584a36043a8616341504186b9b4a550a38653b6a154a163a1ba61ba41a0416394a164))).map Grid.toRows)
private def box27141_11_gram21_run0 : Option (Grid 12) := box27141_11_gram21_run0Rows.map Grid.ofRows
private theorem box27141_11_gram21_run0_eq : (box27141_11_gram13_right.bind (run row27141Orientation.signs 32 0x86b1b6408640b41061b8b1656184b064806484618641b64086408430b41086b9b06580648463506160418631b640b06584a36043a8616341504186b9b4a550a38653b6a154a163a1ba61ba41a0416394a164)) = box27141_11_gram21_run0 := by decide +kernel

private def box27141_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram21_run0.bind (run row27141Orientation.signs 9 0x86b1b6408640b41061b8b1656184b0648064))).map Grid.toRows)
private def box27141_11_gram21_run32 : Option (Grid 12) := box27141_11_gram21_run32Rows.map Grid.ofRows
private theorem box27141_11_gram21_run32_eq : (box27141_11_gram21_run0.bind (run row27141Orientation.signs 9 0x86b1b6408640b41061b8b1656184b0648064)) = box27141_11_gram21_run32 := by decide +kernel

private theorem box27141_11_gram21_run : box27141_11_gram13_right.bind (run row27141Orientation.signs 41 0x86b1b6408640b41061b8b1656184b064806484618641b64086408430b41086b9b06580648463506160418631b640b06584a36043a8616341504186b9b4a550a38653b6a154a163a1ba61ba41a0416394a164) = box27141_11_gram21_run32 :=
  run_from_eq row27141Orientation.signs 32 9 0x86b1b6408640b41061b8b1656184b064806484618641b64086408430b41086b9b06580648463506160418631b640b06584a36043a8616341504186b9b4a550a38653b6a154a163a1ba61ba41a0416394a164 box27141_11_gram21_run0_eq (box27141_11_gram21_run32_eq)

def box27141_11_gram21 : Tree 12 := .close 41 0x86b1b6408640b41061b8b1656184b064806484618641b64086408430b41086b9b06580648463506160418631b640b06584a36043a8616341504186b9b4a550a38653b6a154a163a1ba61ba41a0416394a164
private theorem box27141_11_gram21_checked : box27141_11_gram21.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box27141_11_gram21_run (by decide +kernel)

def box27141_11_gram13 : Tree 12 := .split 0 0x0 4 6 (-53098290349892) box27141_11_gram14 box27141_11_gram21
private theorem box27141_11_gram13_checked : box27141_11_gram13.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box27141_11_gram13_run box27141_11_gram13_left_eq box27141_11_gram13_right_eq box27141_11_gram14_checked box27141_11_gram21_checked

def box27141_11_gram11 : Tree 12 := .split 0 0x0 1 6 (74273345197498) box27141_11_gram12 box27141_11_gram13
private theorem box27141_11_gram11_checked : box27141_11_gram11.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27141_11_gram11_run box27141_11_gram11_left_eq box27141_11_gram11_right_eq box27141_11_gram12_checked box27141_11_gram13_checked

def box27141_11_gram1 : Tree 12 := .split 1 0xa165 4 6 (-80700610294686) box27141_11_gram2 box27141_11_gram11
theorem box27141_11_gram1_checked : box27141_11_gram1.checkToFrom row27141Orientation.signs (fun _ => false) box27141_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27141_11_gram1_run box27141_11_gram1_left_eq box27141_11_gram1_right_eq box27141_11_gram2_checked box27141_11_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
