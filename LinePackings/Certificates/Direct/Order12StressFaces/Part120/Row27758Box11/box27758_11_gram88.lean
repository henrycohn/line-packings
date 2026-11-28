module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box11.Bounds

/-! # Gram checks for row 27758 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_11_gram88_run : box27758_11_gram34_right.bind (run row27758Orientation.signs 0 0x0) = box27758_11_gram34_right :=
  run_from_zero row27758Orientation.signs 0 box27758_11_gram34_right

private def box27758_11_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram34_right 0 0 4 6 (-74273345197499) false).map Grid.toRows)
private def box27758_11_gram88_left : Option (Grid 12) := box27758_11_gram88_leftRows.map Grid.ofRows
private theorem box27758_11_gram88_left_eq : splitChild? row27758Orientation.signs box27758_11_gram34_right 0 0 4 6 (-74273345197499) false = box27758_11_gram88_left := by decide +kernel

private def box27758_11_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram34_right 0 0 4 6 (-74273345197499) true).map Grid.toRows)
private def box27758_11_gram88_right : Option (Grid 12) := box27758_11_gram88_rightRows.map Grid.ofRows
private theorem box27758_11_gram88_right_eq : splitChild? row27758Orientation.signs box27758_11_gram34_right 0 0 4 6 (-74273345197499) true = box27758_11_gram88_right := by decide +kernel

private theorem box27758_11_gram89_run : box27758_11_gram88_left.bind (run row27758Orientation.signs 0 0x0) = box27758_11_gram88_left :=
  run_from_zero row27758Orientation.signs 0 box27758_11_gram88_left

private def box27758_11_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram88_left 0 0 1 9 (169750631066612) false).map Grid.toRows)
private def box27758_11_gram89_left : Option (Grid 12) := box27758_11_gram89_leftRows.map Grid.ofRows
private theorem box27758_11_gram89_left_eq : splitChild? row27758Orientation.signs box27758_11_gram88_left 0 0 1 9 (169750631066612) false = box27758_11_gram89_left := by decide +kernel

private def box27758_11_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram88_left 0 0 1 9 (169750631066612) true).map Grid.toRows)
private def box27758_11_gram89_right : Option (Grid 12) := box27758_11_gram89_rightRows.map Grid.ofRows
private theorem box27758_11_gram89_right_eq : splitChild? row27758Orientation.signs box27758_11_gram88_left 0 0 1 9 (169750631066612) true = box27758_11_gram89_right := by decide +kernel

private def box27758_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram89_left.bind (run row27758Orientation.signs 4 0x4031438181934391))).map Grid.toRows)
private def box27758_11_gram90_run0 : Option (Grid 12) := box27758_11_gram90_run0Rows.map Grid.ofRows
private theorem box27758_11_gram90_run0_eq : (box27758_11_gram89_left.bind (run row27758Orientation.signs 4 0x4031438181934391)) = box27758_11_gram90_run0 := by decide +kernel

private theorem box27758_11_gram90_run : box27758_11_gram89_left.bind (run row27758Orientation.signs 4 0x4031438181934391) = box27758_11_gram90_run0 :=
  box27758_11_gram90_run0_eq

private def box27758_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram90_run0 0 0 4 6 (-96597973334867) false).map Grid.toRows)
private def box27758_11_gram90_left : Option (Grid 12) := box27758_11_gram90_leftRows.map Grid.ofRows
private theorem box27758_11_gram90_left_eq : splitChild? row27758Orientation.signs box27758_11_gram90_run0 0 0 4 6 (-96597973334867) false = box27758_11_gram90_left := by decide +kernel

private def box27758_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram90_run0 0 0 4 6 (-96597973334867) true).map Grid.toRows)
private def box27758_11_gram90_right : Option (Grid 12) := box27758_11_gram90_rightRows.map Grid.ofRows
private theorem box27758_11_gram90_right_eq : splitChild? row27758Orientation.signs box27758_11_gram90_run0 0 0 4 6 (-96597973334867) true = box27758_11_gram90_right := by decide +kernel

private theorem box27758_11_gram91_run : box27758_11_gram90_left.bind (run row27758Orientation.signs 0 0x0) = box27758_11_gram90_left :=
  run_from_zero row27758Orientation.signs 0 box27758_11_gram90_left

private def box27758_11_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram90_left 0 0 1 9 (150515389589064) false).map Grid.toRows)
private def box27758_11_gram91_left : Option (Grid 12) := box27758_11_gram91_leftRows.map Grid.ofRows
private theorem box27758_11_gram91_left_eq : splitChild? row27758Orientation.signs box27758_11_gram90_left 0 0 1 9 (150515389589064) false = box27758_11_gram91_left := by decide +kernel

private def box27758_11_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram90_left 0 0 1 9 (150515389589064) true).map Grid.toRows)
private def box27758_11_gram91_right : Option (Grid 12) := box27758_11_gram91_rightRows.map Grid.ofRows
private theorem box27758_11_gram91_right_eq : splitChild? row27758Orientation.signs box27758_11_gram90_left 0 0 1 9 (150515389589064) true = box27758_11_gram91_right := by decide +kernel

private def box27758_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram91_left.bind (run row27758Orientation.signs 13 0x7081874185415341403170948493819380434391509195419031))).map Grid.toRows)
private def box27758_11_gram92_run0 : Option (Grid 12) := box27758_11_gram92_run0Rows.map Grid.ofRows
private theorem box27758_11_gram92_run0_eq : (box27758_11_gram91_left.bind (run row27758Orientation.signs 13 0x7081874185415341403170948493819380434391509195419031)) = box27758_11_gram92_run0 := by decide +kernel

private theorem box27758_11_gram92_run : box27758_11_gram91_left.bind (run row27758Orientation.signs 13 0x7081874185415341403170948493819380434391509195419031) = box27758_11_gram92_run0 :=
  box27758_11_gram92_run0_eq

private def box27758_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram92_run0 0 0 4 6 (-107760287403551) false).map Grid.toRows)
private def box27758_11_gram92_left : Option (Grid 12) := box27758_11_gram92_leftRows.map Grid.ofRows
private theorem box27758_11_gram92_left_eq : splitChild? row27758Orientation.signs box27758_11_gram92_run0 0 0 4 6 (-107760287403551) false = box27758_11_gram92_left := by decide +kernel

private def box27758_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram92_run0 0 0 4 6 (-107760287403551) true).map Grid.toRows)
private def box27758_11_gram92_right : Option (Grid 12) := box27758_11_gram92_rightRows.map Grid.ofRows
private theorem box27758_11_gram92_right_eq : splitChild? row27758Orientation.signs box27758_11_gram92_run0 0 0 4 6 (-107760287403551) true = box27758_11_gram92_right := by decide +kernel

private def box27758_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram92_left.bind (run row27758Orientation.signs 22 0x8261829692707194976492647054428176207594976482537062869152617641426021607620659461946094))).map Grid.toRows)
private def box27758_11_gram93_run0 : Option (Grid 12) := box27758_11_gram93_run0Rows.map Grid.ofRows
private theorem box27758_11_gram93_run0_eq : (box27758_11_gram92_left.bind (run row27758Orientation.signs 22 0x8261829692707194976492647054428176207594976482537062869152617641426021607620659461946094)) = box27758_11_gram93_run0 := by decide +kernel

private theorem box27758_11_gram93_run : box27758_11_gram92_left.bind (run row27758Orientation.signs 22 0x8261829692707194976492647054428176207594976482537062869152617641426021607620659461946094) = box27758_11_gram93_run0 :=
  box27758_11_gram93_run0_eq

private def box27758_11_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram93_run0 0 0 1 9 (140897768850290) false).map Grid.toRows)
private def box27758_11_gram93_left : Option (Grid 12) := box27758_11_gram93_leftRows.map Grid.ofRows
private theorem box27758_11_gram93_left_eq : splitChild? row27758Orientation.signs box27758_11_gram93_run0 0 0 1 9 (140897768850290) false = box27758_11_gram93_left := by decide +kernel

private def box27758_11_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram93_run0 0 0 1 9 (140897768850290) true).map Grid.toRows)
private def box27758_11_gram93_right : Option (Grid 12) := box27758_11_gram93_rightRows.map Grid.ofRows
private theorem box27758_11_gram93_right_eq : splitChild? row27758Orientation.signs box27758_11_gram93_run0 0 0 1 9 (140897768850290) true = box27758_11_gram93_right := by decide +kernel

private def box27758_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram93_left.bind (run row27758Orientation.signs 7 0x4096607276416194705450919031))).map Grid.toRows)
private def box27758_11_gram94_run0 : Option (Grid 12) := box27758_11_gram94_run0Rows.map Grid.ofRows
private theorem box27758_11_gram94_run0_eq : (box27758_11_gram93_left.bind (run row27758Orientation.signs 7 0x4096607276416194705450919031)) = box27758_11_gram94_run0 := by decide +kernel

private theorem box27758_11_gram94_run : box27758_11_gram93_left.bind (run row27758Orientation.signs 7 0x4096607276416194705450919031) = box27758_11_gram94_run0 :=
  box27758_11_gram94_run0_eq

def box27758_11_gram94 : Tree 12 := .close 7 0x4096607276416194705450919031
private theorem box27758_11_gram94_checked : box27758_11_gram94.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram93_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram94_run (by decide +kernel)

private def box27758_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram93_right.bind (run row27758Orientation.signs 30 0x41a5a18282a1a2818271a861a2618261a841874184902180a1656574a461826176418031762175902180659461948193809386438043439195419031))).map Grid.toRows)
private def box27758_11_gram95_run0 : Option (Grid 12) := box27758_11_gram95_run0Rows.map Grid.ofRows
private theorem box27758_11_gram95_run0_eq : (box27758_11_gram93_right.bind (run row27758Orientation.signs 30 0x41a5a18282a1a2818271a861a2618261a841874184902180a1656574a461826176418031762175902180659461948193809386438043439195419031)) = box27758_11_gram95_run0 := by decide +kernel

private theorem box27758_11_gram95_run : box27758_11_gram93_right.bind (run row27758Orientation.signs 30 0x41a5a18282a1a2818271a861a2618261a841874184902180a1656574a461826176418031762175902180659461948193809386438043439195419031) = box27758_11_gram95_run0 :=
  box27758_11_gram95_run0_eq

def box27758_11_gram95 : Tree 12 := .close 30 0x41a5a18282a1a2818271a861a2618261a841874184902180a1656574a461826176418031762175902180659461948193809386438043439195419031
private theorem box27758_11_gram95_checked : box27758_11_gram95.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram93_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram95_run (by decide +kernel)

def box27758_11_gram93 : Tree 12 := .split 22 0x8261829692707194976492647054428176207594976482537062869152617641426021607620659461946094 1 9 (140897768850290) box27758_11_gram94 box27758_11_gram95
private theorem box27758_11_gram93_checked : box27758_11_gram93.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram92_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram93_run box27758_11_gram93_left_eq box27758_11_gram93_right_eq box27758_11_gram94_checked box27758_11_gram95_checked

private theorem box27758_11_gram96_run : box27758_11_gram92_right.bind (run row27758Orientation.signs 0 0x0) = box27758_11_gram92_right :=
  run_from_zero row27758Orientation.signs 0 box27758_11_gram92_right

private def box27758_11_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram92_right 0 0 1 9 (140897768850290) false).map Grid.toRows)
private def box27758_11_gram96_left : Option (Grid 12) := box27758_11_gram96_leftRows.map Grid.ofRows
private theorem box27758_11_gram96_left_eq : splitChild? row27758Orientation.signs box27758_11_gram92_right 0 0 1 9 (140897768850290) false = box27758_11_gram96_left := by decide +kernel

private def box27758_11_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram92_right 0 0 1 9 (140897768850290) true).map Grid.toRows)
private def box27758_11_gram96_right : Option (Grid 12) := box27758_11_gram96_rightRows.map Grid.ofRows
private theorem box27758_11_gram96_right_eq : splitChild? row27758Orientation.signs box27758_11_gram92_right 0 0 1 9 (140897768850290) true = box27758_11_gram96_right := by decide +kernel

private def box27758_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram96_left.bind (run row27758Orientation.signs 30 0x85baa861a8418695a1656574a4617620a1657594b5849764a16470548593706275617641654153414031762121607620619460944391509195419031))).map Grid.toRows)
private def box27758_11_gram97_run0 : Option (Grid 12) := box27758_11_gram97_run0Rows.map Grid.ofRows
private theorem box27758_11_gram97_run0_eq : (box27758_11_gram96_left.bind (run row27758Orientation.signs 30 0x85baa861a8418695a1656574a4617620a1657594b5849764a16470548593706275617641654153414031762121607620619460944391509195419031)) = box27758_11_gram97_run0 := by decide +kernel

private theorem box27758_11_gram97_run : box27758_11_gram96_left.bind (run row27758Orientation.signs 30 0x85baa861a8418695a1656574a4617620a1657594b5849764a16470548593706275617641654153414031762121607620619460944391509195419031) = box27758_11_gram97_run0 :=
  box27758_11_gram97_run0_eq

def box27758_11_gram97 : Tree 12 := .close 30 0x85baa861a8418695a1656574a4617620a1657594b5849764a16470548593706275617641654153414031762121607620619460944391509195419031
private theorem box27758_11_gram97_checked : box27758_11_gram97.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram96_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram97_run (by decide +kernel)

private def box27758_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram96_right.bind (run row27758Orientation.signs 24 0x85bab584a8618541a82184902180a165a261826186416541803121608230a16565946194609481936543439195419031))).map Grid.toRows)
private def box27758_11_gram98_run0 : Option (Grid 12) := box27758_11_gram98_run0Rows.map Grid.ofRows
private theorem box27758_11_gram98_run0_eq : (box27758_11_gram96_right.bind (run row27758Orientation.signs 24 0x85bab584a8618541a82184902180a165a261826186416541803121608230a16565946194609481936543439195419031)) = box27758_11_gram98_run0 := by decide +kernel

private theorem box27758_11_gram98_run : box27758_11_gram96_right.bind (run row27758Orientation.signs 24 0x85bab584a8618541a82184902180a165a261826186416541803121608230a16565946194609481936543439195419031) = box27758_11_gram98_run0 :=
  box27758_11_gram98_run0_eq

def box27758_11_gram98 : Tree 12 := .close 24 0x85bab584a8618541a82184902180a165a261826186416541803121608230a16565946194609481936543439195419031
private theorem box27758_11_gram98_checked : box27758_11_gram98.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram96_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram98_run (by decide +kernel)

def box27758_11_gram96 : Tree 12 := .split 0 0x0 1 9 (140897768850290) box27758_11_gram97 box27758_11_gram98
private theorem box27758_11_gram96_checked : box27758_11_gram96.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram92_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram96_run box27758_11_gram96_left_eq box27758_11_gram96_right_eq box27758_11_gram97_checked box27758_11_gram98_checked

def box27758_11_gram92 : Tree 12 := .split 13 0x7081874185415341403170948493819380434391509195419031 4 6 (-107760287403551) box27758_11_gram93 box27758_11_gram96
private theorem box27758_11_gram92_checked : box27758_11_gram92.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram91_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram92_run box27758_11_gram92_left_eq box27758_11_gram92_right_eq box27758_11_gram93_checked box27758_11_gram96_checked

private def box27758_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram91_right.bind (run row27758Orientation.signs 31 0xb984b184b4802160b398b984b083408185418490b480b3986094b9844081534184908230b072438170814081874180318490619481934391809195419031))).map Grid.toRows)
private def box27758_11_gram99_run0 : Option (Grid 12) := box27758_11_gram99_run0Rows.map Grid.ofRows
private theorem box27758_11_gram99_run0_eq : (box27758_11_gram91_right.bind (run row27758Orientation.signs 31 0xb984b184b4802160b398b984b083408185418490b480b3986094b9844081534184908230b072438170814081874180318490619481934391809195419031)) = box27758_11_gram99_run0 := by decide +kernel

private theorem box27758_11_gram99_run : box27758_11_gram91_right.bind (run row27758Orientation.signs 31 0xb984b184b4802160b398b984b083408185418490b480b3986094b9844081534184908230b072438170814081874180318490619481934391809195419031) = box27758_11_gram99_run0 :=
  box27758_11_gram99_run0_eq

private def box27758_11_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram99_run0 0 0 4 6 (-107760287403551) false).map Grid.toRows)
private def box27758_11_gram99_left : Option (Grid 12) := box27758_11_gram99_leftRows.map Grid.ofRows
private theorem box27758_11_gram99_left_eq : splitChild? row27758Orientation.signs box27758_11_gram99_run0 0 0 4 6 (-107760287403551) false = box27758_11_gram99_left := by decide +kernel

private def box27758_11_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram99_run0 0 0 4 6 (-107760287403551) true).map Grid.toRows)
private def box27758_11_gram99_right : Option (Grid 12) := box27758_11_gram99_rightRows.map Grid.ofRows
private theorem box27758_11_gram99_right_eq : splitChild? row27758Orientation.signs box27758_11_gram99_run0 0 0 4 6 (-107760287403551) true = box27758_11_gram99_right := by decide +kernel

private def box27758_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram99_left.bind (run row27758Orientation.signs 32 0xb5a8a8b5b593b983b352b27152613261a8212180321085bab398b287527487647164b154b593b19342818271a2618261a8217621b980b4802180b398a16575949764b0838271a26182616541b980216086407620b398a165659461946094b0836543b980))).map Grid.toRows)
private def box27758_11_gram100_run0 : Option (Grid 12) := box27758_11_gram100_run0Rows.map Grid.ofRows
private theorem box27758_11_gram100_run0_eq : (box27758_11_gram99_left.bind (run row27758Orientation.signs 32 0xb5a8a8b5b593b983b352b27152613261a8212180321085bab398b287527487647164b154b593b19342818271a2618261a8217621b980b4802180b398a16575949764b0838271a26182616541b980216086407620b398a165659461946094b0836543b980)) = box27758_11_gram100_run0 := by decide +kernel

private def box27758_11_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram100_run0.bind (run row27758Orientation.signs 18 0xb5a8a8b5b593b983b352b27152613261a8212180321085bab398b287527487647164b154))).map Grid.toRows)
private def box27758_11_gram100_run32 : Option (Grid 12) := box27758_11_gram100_run32Rows.map Grid.ofRows
private theorem box27758_11_gram100_run32_eq : (box27758_11_gram100_run0.bind (run row27758Orientation.signs 18 0xb5a8a8b5b593b983b352b27152613261a8212180321085bab398b287527487647164b154)) = box27758_11_gram100_run32 := by decide +kernel

private theorem box27758_11_gram100_run : box27758_11_gram99_left.bind (run row27758Orientation.signs 50 0xb5a8a8b5b593b983b352b27152613261a8212180321085bab398b287527487647164b154b593b19342818271a2618261a8217621b980b4802180b398a16575949764b0838271a26182616541b980216086407620b398a165659461946094b0836543b980) = box27758_11_gram100_run32 :=
  run_from_eq row27758Orientation.signs 32 18 0xb5a8a8b5b593b983b352b27152613261a8212180321085bab398b287527487647164b154b593b19342818271a2618261a8217621b980b4802180b398a16575949764b0838271a26182616541b980216086407620b398a165659461946094b0836543b980 box27758_11_gram100_run0_eq (box27758_11_gram100_run32_eq)

def box27758_11_gram100 : Tree 12 := .close 50 0xb5a8a8b5b593b983b352b27152613261a8212180321085bab398b287527487647164b154b593b19342818271a2618261a8217621b980b4802180b398a16575949764b0838271a26182616541b980216086407620b398a165659461946094b0836543b980
private theorem box27758_11_gram100_checked : box27758_11_gram100.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram99_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram100_run (by decide +kernel)

private def box27758_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram99_right.bind (run row27758Orientation.signs 28 0x71b8b1a5a165657487647164b593b193a1828271a2618261874176212180b398a165759497647164826165417621b9802180619482618641))).map Grid.toRows)
private def box27758_11_gram101_run0 : Option (Grid 12) := box27758_11_gram101_run0Rows.map Grid.ofRows
private theorem box27758_11_gram101_run0_eq : (box27758_11_gram99_right.bind (run row27758Orientation.signs 28 0x71b8b1a5a165657487647164b593b193a1828271a2618261874176212180b398a165759497647164826165417621b9802180619482618641)) = box27758_11_gram101_run0 := by decide +kernel

private theorem box27758_11_gram101_run : box27758_11_gram99_right.bind (run row27758Orientation.signs 28 0x71b8b1a5a165657487647164b593b193a1828271a2618261874176212180b398a165759497647164826165417621b9802180619482618641) = box27758_11_gram101_run0 :=
  box27758_11_gram101_run0_eq

def box27758_11_gram101 : Tree 12 := .close 28 0x71b8b1a5a165657487647164b593b193a1828271a2618261874176212180b398a165759497647164826165417621b9802180619482618641
private theorem box27758_11_gram101_checked : box27758_11_gram101.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram99_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram101_run (by decide +kernel)

def box27758_11_gram99 : Tree 12 := .split 31 0xb984b184b4802160b398b984b083408185418490b480b3986094b9844081534184908230b072438170814081874180318490619481934391809195419031 4 6 (-107760287403551) box27758_11_gram100 box27758_11_gram101
private theorem box27758_11_gram99_checked : box27758_11_gram99.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram91_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram99_run box27758_11_gram99_left_eq box27758_11_gram99_right_eq box27758_11_gram100_checked box27758_11_gram101_checked

def box27758_11_gram91 : Tree 12 := .split 0 0x0 1 9 (150515389589064) box27758_11_gram92 box27758_11_gram99
private theorem box27758_11_gram91_checked : box27758_11_gram91.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram90_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram91_run box27758_11_gram91_left_eq box27758_11_gram91_right_eq box27758_11_gram92_checked box27758_11_gram99_checked

private theorem box27758_11_gram102_run : box27758_11_gram90_right.bind (run row27758Orientation.signs 0 0x0) = box27758_11_gram90_right :=
  run_from_zero row27758Orientation.signs 0 box27758_11_gram90_right

private def box27758_11_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram90_right 0 0 1 9 (150515389589064) false).map Grid.toRows)
private def box27758_11_gram102_left : Option (Grid 12) := box27758_11_gram102_leftRows.map Grid.ofRows
private theorem box27758_11_gram102_left_eq : splitChild? row27758Orientation.signs box27758_11_gram90_right 0 0 1 9 (150515389589064) false = box27758_11_gram102_left := by decide +kernel

private def box27758_11_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram90_right 0 0 1 9 (150515389589064) true).map Grid.toRows)
private def box27758_11_gram102_right : Option (Grid 12) := box27758_11_gram102_rightRows.map Grid.ofRows
private theorem box27758_11_gram102_right_eq : splitChild? row27758Orientation.signs box27758_11_gram90_right 0 0 1 9 (150515389589064) true = box27758_11_gram102_right := by decide +kernel

private def box27758_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram102_left.bind (run row27758Orientation.signs 8 0x70818741534140318230819380434391))).map Grid.toRows)
private def box27758_11_gram103_run0 : Option (Grid 12) := box27758_11_gram103_run0Rows.map Grid.ofRows
private theorem box27758_11_gram103_run0_eq : (box27758_11_gram102_left.bind (run row27758Orientation.signs 8 0x70818741534140318230819380434391)) = box27758_11_gram103_run0 := by decide +kernel

private theorem box27758_11_gram103_run : box27758_11_gram102_left.bind (run row27758Orientation.signs 8 0x70818741534140318230819380434391) = box27758_11_gram103_run0 :=
  box27758_11_gram103_run0_eq

private def box27758_11_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram103_run0 0 0 4 6 (-85435659266183) false).map Grid.toRows)
private def box27758_11_gram103_left : Option (Grid 12) := box27758_11_gram103_leftRows.map Grid.ofRows
private theorem box27758_11_gram103_left_eq : splitChild? row27758Orientation.signs box27758_11_gram103_run0 0 0 4 6 (-85435659266183) false = box27758_11_gram103_left := by decide +kernel

private def box27758_11_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram103_run0 0 0 4 6 (-85435659266183) true).map Grid.toRows)
private def box27758_11_gram103_right : Option (Grid 12) := box27758_11_gram103_rightRows.map Grid.ofRows
private theorem box27758_11_gram103_right_eq : splitChild? row27758Orientation.signs box27758_11_gram103_run0 0 0 4 6 (-85435659266183) true = box27758_11_gram103_right := by decide +kernel

private theorem box27758_11_gram104_run : box27758_11_gram103_left.bind (run row27758Orientation.signs 0 0x0) = box27758_11_gram103_left :=
  run_from_zero row27758Orientation.signs 0 box27758_11_gram103_left

private def box27758_11_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram103_left 0 0 1 9 (140897768850290) false).map Grid.toRows)
private def box27758_11_gram104_left : Option (Grid 12) := box27758_11_gram104_leftRows.map Grid.ofRows
private theorem box27758_11_gram104_left_eq : splitChild? row27758Orientation.signs box27758_11_gram103_left 0 0 1 9 (140897768850290) false = box27758_11_gram104_left := by decide +kernel

private def box27758_11_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram103_left 0 0 1 9 (140897768850290) true).map Grid.toRows)
private def box27758_11_gram104_right : Option (Grid 12) := box27758_11_gram104_rightRows.map Grid.ofRows
private theorem box27758_11_gram104_right_eq : splitChild? row27758Orientation.signs box27758_11_gram103_left 0 0 1 9 (140897768850290) true = box27758_11_gram104_right := by decide +kernel

private def box27758_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram104_left.bind (run row27758Orientation.signs 32 0x85baa861a841a450a495a1656574a062a06176212160a165759471946094b584976485938643654153414031762121607620659463946194709460944391509195419031))).map Grid.toRows)
private def box27758_11_gram105_run0 : Option (Grid 12) := box27758_11_gram105_run0Rows.map Grid.ofRows
private theorem box27758_11_gram105_run0_eq : (box27758_11_gram104_left.bind (run row27758Orientation.signs 32 0x85baa861a841a450a495a1656574a062a06176212160a165759471946094b584976485938643654153414031762121607620659463946194709460944391509195419031)) = box27758_11_gram105_run0 := by decide +kernel

private def box27758_11_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram105_run0.bind (run row27758Orientation.signs 2 0x85baa861))).map Grid.toRows)
private def box27758_11_gram105_run32 : Option (Grid 12) := box27758_11_gram105_run32Rows.map Grid.ofRows
private theorem box27758_11_gram105_run32_eq : (box27758_11_gram105_run0.bind (run row27758Orientation.signs 2 0x85baa861)) = box27758_11_gram105_run32 := by decide +kernel

private theorem box27758_11_gram105_run : box27758_11_gram104_left.bind (run row27758Orientation.signs 34 0x85baa861a841a450a495a1656574a062a06176212160a165759471946094b584976485938643654153414031762121607620659463946194709460944391509195419031) = box27758_11_gram105_run32 :=
  run_from_eq row27758Orientation.signs 32 2 0x85baa861a841a450a495a1656574a062a06176212160a165759471946094b584976485938643654153414031762121607620659463946194709460944391509195419031 box27758_11_gram105_run0_eq (box27758_11_gram105_run32_eq)

def box27758_11_gram105 : Tree 12 := .close 34 0x85baa861a841a450a495a1656574a062a06176212160a165759471946094b584976485938643654153414031762121607620659463946194709460944391509195419031
private theorem box27758_11_gram105_checked : box27758_11_gram105.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram104_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram105_run (by decide +kernel)

private def box27758_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram104_right.bind (run row27758Orientation.signs 23 0x41a5a18282a1a2818271a26182612180a895a1658261874186418541654180312160659461946094819395419031))).map Grid.toRows)
private def box27758_11_gram106_run0 : Option (Grid 12) := box27758_11_gram106_run0Rows.map Grid.ofRows
private theorem box27758_11_gram106_run0_eq : (box27758_11_gram104_right.bind (run row27758Orientation.signs 23 0x41a5a18282a1a2818271a26182612180a895a1658261874186418541654180312160659461946094819395419031)) = box27758_11_gram106_run0 := by decide +kernel

private theorem box27758_11_gram106_run : box27758_11_gram104_right.bind (run row27758Orientation.signs 23 0x41a5a18282a1a2818271a26182612180a895a1658261874186418541654180312160659461946094819395419031) = box27758_11_gram106_run0 :=
  box27758_11_gram106_run0_eq

def box27758_11_gram106 : Tree 12 := .close 23 0x41a5a18282a1a2818271a26182612180a895a1658261874186418541654180312160659461946094819395419031
private theorem box27758_11_gram106_checked : box27758_11_gram106.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram104_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram106_run (by decide +kernel)

def box27758_11_gram104 : Tree 12 := .split 0 0x0 1 9 (140897768850290) box27758_11_gram105 box27758_11_gram106
private theorem box27758_11_gram104_checked : box27758_11_gram104.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram103_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram104_run box27758_11_gram104_left_eq box27758_11_gram104_right_eq box27758_11_gram105_checked box27758_11_gram106_checked

private theorem box27758_11_gram107_run : box27758_11_gram103_right.bind (run row27758Orientation.signs 0 0x0) = box27758_11_gram103_right :=
  run_from_zero row27758Orientation.signs 0 box27758_11_gram103_right

private def box27758_11_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram103_right 0 0 1 9 (140897768850290) false).map Grid.toRows)
private def box27758_11_gram107_left : Option (Grid 12) := box27758_11_gram107_leftRows.map Grid.ofRows
private theorem box27758_11_gram107_left_eq : splitChild? row27758Orientation.signs box27758_11_gram103_right 0 0 1 9 (140897768850290) false = box27758_11_gram107_left := by decide +kernel

private def box27758_11_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram103_right 0 0 1 9 (140897768850290) true).map Grid.toRows)
private def box27758_11_gram107_right : Option (Grid 12) := box27758_11_gram107_rightRows.map Grid.ofRows
private theorem box27758_11_gram107_right_eq : splitChild? row27758Orientation.signs box27758_11_gram103_right 0 0 1 9 (140897768850290) true = box27758_11_gram107_right := by decide +kernel

private def box27758_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram107_left.bind (run row27758Orientation.signs 23 0x85baa861a841a450a165b5848593a062a06165415341a495a1658694659461946094654384914391509195419031))).map Grid.toRows)
private def box27758_11_gram108_run0 : Option (Grid 12) := box27758_11_gram108_run0Rows.map Grid.ofRows
private theorem box27758_11_gram108_run0_eq : (box27758_11_gram107_left.bind (run row27758Orientation.signs 23 0x85baa861a841a450a165b5848593a062a06165415341a495a1658694659461946094654384914391509195419031)) = box27758_11_gram108_run0 := by decide +kernel

private theorem box27758_11_gram108_run : box27758_11_gram107_left.bind (run row27758Orientation.signs 23 0x85baa861a841a450a165b5848593a062a06165415341a495a1658694659461946094654384914391509195419031) = box27758_11_gram108_run0 :=
  box27758_11_gram108_run0_eq

def box27758_11_gram108 : Tree 12 := .close 23 0x85baa861a841a450a165b5848593a062a06165415341a495a1658694659461946094654384914391509195419031
private theorem box27758_11_gram108_checked : box27758_11_gram108.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram107_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram108_run (by decide +kernel)

private def box27758_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram107_right.bind (run row27758Orientation.signs 23 0x50315398509885a685936593a8418641654153418031a495a1656594639461948493819365434391509195419031))).map Grid.toRows)
private def box27758_11_gram109_run0 : Option (Grid 12) := box27758_11_gram109_run0Rows.map Grid.ofRows
private theorem box27758_11_gram109_run0_eq : (box27758_11_gram107_right.bind (run row27758Orientation.signs 23 0x50315398509885a685936593a8418641654153418031a495a1656594639461948493819365434391509195419031)) = box27758_11_gram109_run0 := by decide +kernel

private theorem box27758_11_gram109_run : box27758_11_gram107_right.bind (run row27758Orientation.signs 23 0x50315398509885a685936593a8418641654153418031a495a1656594639461948493819365434391509195419031) = box27758_11_gram109_run0 :=
  box27758_11_gram109_run0_eq

def box27758_11_gram109 : Tree 12 := .close 23 0x50315398509885a685936593a8418641654153418031a495a1656594639461948493819365434391509195419031
private theorem box27758_11_gram109_checked : box27758_11_gram109.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram107_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram109_run (by decide +kernel)

def box27758_11_gram107 : Tree 12 := .split 0 0x0 1 9 (140897768850290) box27758_11_gram108 box27758_11_gram109
private theorem box27758_11_gram107_checked : box27758_11_gram107.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram103_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram107_run box27758_11_gram107_left_eq box27758_11_gram107_right_eq box27758_11_gram108_checked box27758_11_gram109_checked

def box27758_11_gram103 : Tree 12 := .split 8 0x70818741534140318230819380434391 4 6 (-85435659266183) box27758_11_gram104 box27758_11_gram107
private theorem box27758_11_gram103_checked : box27758_11_gram103.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram102_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram103_run box27758_11_gram103_left_eq box27758_11_gram103_right_eq box27758_11_gram104_checked box27758_11_gram107_checked

private def box27758_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram102_right.bind (run row27758Orientation.signs 32 0x91848451849085bab5848541a821b4802180a1656574b08340818271a2618261762184902180b398a165b984758461846593654340818261854153418490b4802160864082307620609461846084b0724381708140818741864180318490619481938043439195419031))).map Grid.toRows)
private def box27758_11_gram110_run0 : Option (Grid 12) := box27758_11_gram110_run0Rows.map Grid.ofRows
private theorem box27758_11_gram110_run0_eq : (box27758_11_gram102_right.bind (run row27758Orientation.signs 32 0x91848451849085bab5848541a821b4802180a1656574b08340818271a2618261762184902180b398a165b984758461846593654340818261854153418490b4802160864082307620609461846084b0724381708140818741864180318490619481938043439195419031)) = box27758_11_gram110_run0 := by decide +kernel

private def box27758_11_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram110_run0.bind (run row27758Orientation.signs 21 0x91848451849085bab5848541a821b4802180a1656574b08340818271a2618261762184902180b398a165))).map Grid.toRows)
private def box27758_11_gram110_run32 : Option (Grid 12) := box27758_11_gram110_run32Rows.map Grid.ofRows
private theorem box27758_11_gram110_run32_eq : (box27758_11_gram110_run0.bind (run row27758Orientation.signs 21 0x91848451849085bab5848541a821b4802180a1656574b08340818271a2618261762184902180b398a165)) = box27758_11_gram110_run32 := by decide +kernel

private theorem box27758_11_gram110_run : box27758_11_gram102_right.bind (run row27758Orientation.signs 53 0x91848451849085bab5848541a821b4802180a1656574b08340818271a2618261762184902180b398a165b984758461846593654340818261854153418490b4802160864082307620609461846084b0724381708140818741864180318490619481938043439195419031) = box27758_11_gram110_run32 :=
  run_from_eq row27758Orientation.signs 32 21 0x91848451849085bab5848541a821b4802180a1656574b08340818271a2618261762184902180b398a165b984758461846593654340818261854153418490b4802160864082307620609461846084b0724381708140818741864180318490619481938043439195419031 box27758_11_gram110_run0_eq (box27758_11_gram110_run32_eq)

def box27758_11_gram110 : Tree 12 := .close 53 0x91848451849085bab5848541a821b4802180a1656574b08340818271a2618261762184902180b398a165b984758461846593654340818261854153418490b4802160864082307620609461846084b0724381708140818741864180318490619481938043439195419031
private theorem box27758_11_gram110_checked : box27758_11_gram110.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram102_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram110_run (by decide +kernel)

def box27758_11_gram102 : Tree 12 := .split 0 0x0 1 9 (150515389589064) box27758_11_gram103 box27758_11_gram110
private theorem box27758_11_gram102_checked : box27758_11_gram102.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram90_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram102_run box27758_11_gram102_left_eq box27758_11_gram102_right_eq box27758_11_gram103_checked box27758_11_gram110_checked

def box27758_11_gram90 : Tree 12 := .split 4 0x4031438181934391 4 6 (-96597973334867) box27758_11_gram91 box27758_11_gram102
private theorem box27758_11_gram90_checked : box27758_11_gram90.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram89_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram90_run box27758_11_gram90_left_eq box27758_11_gram90_right_eq box27758_11_gram91_checked box27758_11_gram102_checked

private def box27758_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram89_right.bind (run row27758Orientation.signs 11 0x43818490408184904081827180318193439180919031))).map Grid.toRows)
private def box27758_11_gram111_run0 : Option (Grid 12) := box27758_11_gram111_run0Rows.map Grid.ofRows
private theorem box27758_11_gram111_run0_eq : (box27758_11_gram89_right.bind (run row27758Orientation.signs 11 0x43818490408184904081827180318193439180919031)) = box27758_11_gram111_run0 := by decide +kernel

private theorem box27758_11_gram111_run : box27758_11_gram89_right.bind (run row27758Orientation.signs 11 0x43818490408184904081827180318193439180919031) = box27758_11_gram111_run0 :=
  box27758_11_gram111_run0_eq

private def box27758_11_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram111_run0 0 0 4 6 (-96597973334867) false).map Grid.toRows)
private def box27758_11_gram111_left : Option (Grid 12) := box27758_11_gram111_leftRows.map Grid.ofRows
private theorem box27758_11_gram111_left_eq : splitChild? row27758Orientation.signs box27758_11_gram111_run0 0 0 4 6 (-96597973334867) false = box27758_11_gram111_left := by decide +kernel

private def box27758_11_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram111_run0 0 0 4 6 (-96597973334867) true).map Grid.toRows)
private def box27758_11_gram111_right : Option (Grid 12) := box27758_11_gram111_rightRows.map Grid.ofRows
private theorem box27758_11_gram111_right_eq : splitChild? row27758Orientation.signs box27758_11_gram111_run0 0 0 4 6 (-96597973334867) true = box27758_11_gram111_right := by decide +kernel

private def box27758_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram111_left.bind (run row27758Orientation.signs 1 0x6194))).map Grid.toRows)
private def box27758_11_gram112_run0 : Option (Grid 12) := box27758_11_gram112_run0Rows.map Grid.ofRows
private theorem box27758_11_gram112_run0_eq : (box27758_11_gram111_left.bind (run row27758Orientation.signs 1 0x6194)) = box27758_11_gram112_run0 := by decide +kernel

private theorem box27758_11_gram112_run : box27758_11_gram111_left.bind (run row27758Orientation.signs 1 0x6194) = box27758_11_gram112_run0 :=
  box27758_11_gram112_run0_eq

private def box27758_11_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram112_run0 0 0 1 9 (188985872544159) false).map Grid.toRows)
private def box27758_11_gram112_left : Option (Grid 12) := box27758_11_gram112_leftRows.map Grid.ofRows
private theorem box27758_11_gram112_left_eq : splitChild? row27758Orientation.signs box27758_11_gram112_run0 0 0 1 9 (188985872544159) false = box27758_11_gram112_left := by decide +kernel

private def box27758_11_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram112_run0 0 0 1 9 (188985872544159) true).map Grid.toRows)
private def box27758_11_gram112_right : Option (Grid 12) := box27758_11_gram112_rightRows.map Grid.ofRows
private theorem box27758_11_gram112_right_eq : splitChild? row27758Orientation.signs box27758_11_gram112_run0 0 0 1 9 (188985872544159) true = box27758_11_gram112_right := by decide +kernel

private def box27758_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram112_left.bind (run row27758Orientation.signs 32 0x8261218075848764b0838261534176212180b398a165b9846184826443814281826185418490b4804260216086406094b08340818490b07270818741803165946184819395419031))).map Grid.toRows)
private def box27758_11_gram113_run0 : Option (Grid 12) := box27758_11_gram113_run0Rows.map Grid.ofRows
private theorem box27758_11_gram113_run0_eq : (box27758_11_gram112_left.bind (run row27758Orientation.signs 32 0x8261218075848764b0838261534176212180b398a165b9846184826443814281826185418490b4804260216086406094b08340818490b07270818741803165946184819395419031)) = box27758_11_gram113_run0 := by decide +kernel

private def box27758_11_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram113_run0.bind (run row27758Orientation.signs 4 0x8261218075848764))).map Grid.toRows)
private def box27758_11_gram113_run32 : Option (Grid 12) := box27758_11_gram113_run32Rows.map Grid.ofRows
private theorem box27758_11_gram113_run32_eq : (box27758_11_gram113_run0.bind (run row27758Orientation.signs 4 0x8261218075848764)) = box27758_11_gram113_run32 := by decide +kernel

private theorem box27758_11_gram113_run : box27758_11_gram112_left.bind (run row27758Orientation.signs 36 0x8261218075848764b0838261534176212180b398a165b9846184826443814281826185418490b4804260216086406094b08340818490b07270818741803165946184819395419031) = box27758_11_gram113_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0x8261218075848764b0838261534176212180b398a165b9846184826443814281826185418490b4804260216086406094b08340818490b07270818741803165946184819395419031 box27758_11_gram113_run0_eq (box27758_11_gram113_run32_eq)

private def box27758_11_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram113_run32 0 0 4 6 (-107760287403551) false).map Grid.toRows)
private def box27758_11_gram113_left : Option (Grid 12) := box27758_11_gram113_leftRows.map Grid.ofRows
private theorem box27758_11_gram113_left_eq : splitChild? row27758Orientation.signs box27758_11_gram113_run32 0 0 4 6 (-107760287403551) false = box27758_11_gram113_left := by decide +kernel

private def box27758_11_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram113_run32 0 0 4 6 (-107760287403551) true).map Grid.toRows)
private def box27758_11_gram113_right : Option (Grid 12) := box27758_11_gram113_rightRows.map Grid.ofRows
private theorem box27758_11_gram113_right_eq : splitChild? row27758Orientation.signs box27758_11_gram113_run32 0 0 4 6 (-107760287403551) true = box27758_11_gram113_right := by decide +kernel

private def box27758_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram113_left.bind (run row27758Orientation.signs 23 0x85bab532528182612180321085bab2875284527487644281a86182618641a8217621a16565946194b584a261b480))).map Grid.toRows)
private def box27758_11_gram114_run0 : Option (Grid 12) := box27758_11_gram114_run0Rows.map Grid.ofRows
private theorem box27758_11_gram114_run0_eq : (box27758_11_gram113_left.bind (run row27758Orientation.signs 23 0x85bab532528182612180321085bab2875284527487644281a86182618641a8217621a16565946194b584a261b480)) = box27758_11_gram114_run0 := by decide +kernel

private theorem box27758_11_gram114_run : box27758_11_gram113_left.bind (run row27758Orientation.signs 23 0x85bab532528182612180321085bab2875284527487644281a86182618641a8217621a16565946194b584a261b480) = box27758_11_gram114_run0 :=
  box27758_11_gram114_run0_eq

def box27758_11_gram114 : Tree 12 := .close 23 0x85bab532528182612180321085bab2875284527487644281a86182618641a8217621a16565946194b584a261b480
private theorem box27758_11_gram114_checked : box27758_11_gram114.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram113_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram114_run (by decide +kernel)

private def box27758_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram113_right.bind (run row27758Orientation.signs 25 0x85bab532a86132618641a8213210b398b287a16565946194b984528461846574527487644281a261826186417621b4802180))).map Grid.toRows)
private def box27758_11_gram115_run0 : Option (Grid 12) := box27758_11_gram115_run0Rows.map Grid.ofRows
private theorem box27758_11_gram115_run0_eq : (box27758_11_gram113_right.bind (run row27758Orientation.signs 25 0x85bab532a86132618641a8213210b398b287a16565946194b984528461846574527487644281a261826186417621b4802180)) = box27758_11_gram115_run0 := by decide +kernel

private theorem box27758_11_gram115_run : box27758_11_gram113_right.bind (run row27758Orientation.signs 25 0x85bab532a86132618641a8213210b398b287a16565946194b984528461846574527487644281a261826186417621b4802180) = box27758_11_gram115_run0 :=
  box27758_11_gram115_run0_eq

def box27758_11_gram115 : Tree 12 := .close 25 0x85bab532a86132618641a8213210b398b287a16565946194b984528461846574527487644281a261826186417621b4802180
private theorem box27758_11_gram115_checked : box27758_11_gram115.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram113_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram115_run (by decide +kernel)

def box27758_11_gram113 : Tree 12 := .split 36 0x8261218075848764b0838261534176212180b398a165b9846184826443814281826185418490b4804260216086406094b08340818490b07270818741803165946184819395419031 4 6 (-107760287403551) box27758_11_gram114 box27758_11_gram115
private theorem box27758_11_gram113_checked : box27758_11_gram113.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram112_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram113_run box27758_11_gram113_left_eq box27758_11_gram113_right_eq box27758_11_gram114_checked box27758_11_gram115_checked

private def box27758_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram112_right.bind (run row27758Orientation.signs 32 0x85bab593b980b398b984b083b082a86182618231b480218086403210b398b287a165b98461846593b083b08282615341a82121808761a26182618741854176218490b48021808640b39863946094b9846184b0824381408182618641803184902160a1656594619460946184608481938093b0838643439195419031))).map Grid.toRows)
private def box27758_11_gram116_run0 : Option (Grid 12) := box27758_11_gram116_run0Rows.map Grid.ofRows
private theorem box27758_11_gram116_run0_eq : (box27758_11_gram112_right.bind (run row27758Orientation.signs 32 0x85bab593b980b398b984b083b082a86182618231b480218086403210b398b287a165b98461846593b083b08282615341a82121808761a26182618741854176218490b48021808640b39863946094b9846184b0824381408182618641803184902160a1656594619460946184608481938093b0838643439195419031)) = box27758_11_gram116_run0 := by decide +kernel

private def box27758_11_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram116_run0.bind (run row27758Orientation.signs 30 0x85bab593b980b398b984b083b082a86182618231b480218086403210b398b287a165b98461846593b083b08282615341a82121808761a26182618741))).map Grid.toRows)
private def box27758_11_gram116_run32 : Option (Grid 12) := box27758_11_gram116_run32Rows.map Grid.ofRows
private theorem box27758_11_gram116_run32_eq : (box27758_11_gram116_run0.bind (run row27758Orientation.signs 30 0x85bab593b980b398b984b083b082a86182618231b480218086403210b398b287a165b98461846593b083b08282615341a82121808761a26182618741)) = box27758_11_gram116_run32 := by decide +kernel

private theorem box27758_11_gram116_run : box27758_11_gram112_right.bind (run row27758Orientation.signs 62 0x85bab593b980b398b984b083b082a86182618231b480218086403210b398b287a165b98461846593b083b08282615341a82121808761a26182618741854176218490b48021808640b39863946094b9846184b0824381408182618641803184902160a1656594619460946184608481938093b0838643439195419031) = box27758_11_gram116_run32 :=
  run_from_eq row27758Orientation.signs 32 30 0x85bab593b980b398b984b083b082a86182618231b480218086403210b398b287a165b98461846593b083b08282615341a82121808761a26182618741854176218490b48021808640b39863946094b9846184b0824381408182618641803184902160a1656594619460946184608481938093b0838643439195419031 box27758_11_gram116_run0_eq (box27758_11_gram116_run32_eq)

def box27758_11_gram116 : Tree 12 := .close 62 0x85bab593b980b398b984b083b082a86182618231b480218086403210b398b287a165b98461846593b083b08282615341a82121808761a26182618741854176218490b48021808640b39863946094b9846184b0824381408182618641803184902160a1656594619460946184608481938093b0838643439195419031
private theorem box27758_11_gram116_checked : box27758_11_gram116.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram112_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram116_run (by decide +kernel)

def box27758_11_gram112 : Tree 12 := .split 1 0x6194 1 9 (188985872544159) box27758_11_gram113 box27758_11_gram116
private theorem box27758_11_gram112_checked : box27758_11_gram112.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram111_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram112_run box27758_11_gram112_left_eq box27758_11_gram112_right_eq box27758_11_gram113_checked box27758_11_gram116_checked

private def box27758_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram111_right.bind (run row27758Orientation.signs 26 0xa1656394826442816541534142602160829661846084926492534281436182615261864153414260216043966194609460846543))).map Grid.toRows)
private def box27758_11_gram117_run0 : Option (Grid 12) := box27758_11_gram117_run0Rows.map Grid.ofRows
private theorem box27758_11_gram117_run0_eq : (box27758_11_gram111_right.bind (run row27758Orientation.signs 26 0xa1656394826442816541534142602160829661846084926492534281436182615261864153414260216043966194609460846543)) = box27758_11_gram117_run0 := by decide +kernel

private theorem box27758_11_gram117_run : box27758_11_gram111_right.bind (run row27758Orientation.signs 26 0xa1656394826442816541534142602160829661846084926492534281436182615261864153414260216043966194609460846543) = box27758_11_gram117_run0 :=
  box27758_11_gram117_run0_eq

private def box27758_11_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram117_run0 0 0 1 9 (188985872544159) false).map Grid.toRows)
private def box27758_11_gram117_left : Option (Grid 12) := box27758_11_gram117_leftRows.map Grid.ofRows
private theorem box27758_11_gram117_left_eq : splitChild? row27758Orientation.signs box27758_11_gram117_run0 0 0 1 9 (188985872544159) false = box27758_11_gram117_left := by decide +kernel

private def box27758_11_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram117_run0 0 0 1 9 (188985872544159) true).map Grid.toRows)
private def box27758_11_gram117_right : Option (Grid 12) := box27758_11_gram117_rightRows.map Grid.ofRows
private theorem box27758_11_gram117_right_eq : splitChild? row27758Orientation.signs box27758_11_gram117_run0 0 0 1 9 (188985872544159) true = box27758_11_gram117_right := by decide +kernel

private def box27758_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram117_left.bind (run row27758Orientation.signs 23 0x85a686a56593a8618641854165415341a821849021804396a165639461846593819380934391a261826195419031))).map Grid.toRows)
private def box27758_11_gram118_run0 : Option (Grid 12) := box27758_11_gram118_run0Rows.map Grid.ofRows
private theorem box27758_11_gram118_run0_eq : (box27758_11_gram117_left.bind (run row27758Orientation.signs 23 0x85a686a56593a8618641854165415341a821849021804396a165639461846593819380934391a261826195419031)) = box27758_11_gram118_run0 := by decide +kernel

private theorem box27758_11_gram118_run : box27758_11_gram117_left.bind (run row27758Orientation.signs 23 0x85a686a56593a8618641854165415341a821849021804396a165639461846593819380934391a261826195419031) = box27758_11_gram118_run0 :=
  box27758_11_gram118_run0_eq

def box27758_11_gram118 : Tree 12 := .close 23 0x85a686a56593a8618641854165415341a821849021804396a165639461846593819380934391a261826195419031
private theorem box27758_11_gram118_checked : box27758_11_gram118.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram117_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram118_run (by decide +kernel)

private def box27758_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram117_right.bind (run row27758Orientation.signs 22 0xa281a26182618641218082608640a16561946094618460846593819380936543869143918261954190312180))).map Grid.toRows)
private def box27758_11_gram119_run0 : Option (Grid 12) := box27758_11_gram119_run0Rows.map Grid.ofRows
private theorem box27758_11_gram119_run0_eq : (box27758_11_gram117_right.bind (run row27758Orientation.signs 22 0xa281a26182618641218082608640a16561946094618460846593819380936543869143918261954190312180)) = box27758_11_gram119_run0 := by decide +kernel

private theorem box27758_11_gram119_run : box27758_11_gram117_right.bind (run row27758Orientation.signs 22 0xa281a26182618641218082608640a16561946094618460846593819380936543869143918261954190312180) = box27758_11_gram119_run0 :=
  box27758_11_gram119_run0_eq

def box27758_11_gram119 : Tree 12 := .close 22 0xa281a26182618641218082608640a16561946094618460846593819380936543869143918261954190312180
private theorem box27758_11_gram119_checked : box27758_11_gram119.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram117_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram119_run (by decide +kernel)

def box27758_11_gram117 : Tree 12 := .split 26 0xa1656394826442816541534142602160829661846084926492534281436182615261864153414260216043966194609460846543 1 9 (188985872544159) box27758_11_gram118 box27758_11_gram119
private theorem box27758_11_gram117_checked : box27758_11_gram117.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram111_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram117_run box27758_11_gram117_left_eq box27758_11_gram117_right_eq box27758_11_gram118_checked box27758_11_gram119_checked

def box27758_11_gram111 : Tree 12 := .split 11 0x43818490408184904081827180318193439180919031 4 6 (-96597973334867) box27758_11_gram112 box27758_11_gram117
private theorem box27758_11_gram111_checked : box27758_11_gram111.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram89_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram111_run box27758_11_gram111_left_eq box27758_11_gram111_right_eq box27758_11_gram112_checked box27758_11_gram117_checked

def box27758_11_gram89 : Tree 12 := .split 0 0x0 1 9 (169750631066612) box27758_11_gram90 box27758_11_gram111
private theorem box27758_11_gram89_checked : box27758_11_gram89.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram88_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram89_run box27758_11_gram89_left_eq box27758_11_gram89_right_eq box27758_11_gram90_checked box27758_11_gram111_checked

private def box27758_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram88_right.bind (run row27758Orientation.signs 1 0x4396))).map Grid.toRows)
private def box27758_11_gram120_run0 : Option (Grid 12) := box27758_11_gram120_run0Rows.map Grid.ofRows
private theorem box27758_11_gram120_run0_eq : (box27758_11_gram88_right.bind (run row27758Orientation.signs 1 0x4396)) = box27758_11_gram120_run0 := by decide +kernel

private theorem box27758_11_gram120_run : box27758_11_gram88_right.bind (run row27758Orientation.signs 1 0x4396) = box27758_11_gram120_run0 :=
  box27758_11_gram120_run0_eq

private def box27758_11_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram120_run0 0 0 1 9 (169750631066612) false).map Grid.toRows)
private def box27758_11_gram120_left : Option (Grid 12) := box27758_11_gram120_leftRows.map Grid.ofRows
private theorem box27758_11_gram120_left_eq : splitChild? row27758Orientation.signs box27758_11_gram120_run0 0 0 1 9 (169750631066612) false = box27758_11_gram120_left := by decide +kernel

private def box27758_11_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram120_run0 0 0 1 9 (169750631066612) true).map Grid.toRows)
private def box27758_11_gram120_right : Option (Grid 12) := box27758_11_gram120_rightRows.map Grid.ofRows
private theorem box27758_11_gram120_right_eq : splitChild? row27758Orientation.signs box27758_11_gram120_run0 0 0 1 9 (169750631066612) true = box27758_11_gram120_right := by decide +kernel

private def box27758_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram120_left.bind (run row27758Orientation.signs 1 0x4391))).map Grid.toRows)
private def box27758_11_gram121_run0 : Option (Grid 12) := box27758_11_gram121_run0Rows.map Grid.ofRows
private theorem box27758_11_gram121_run0_eq : (box27758_11_gram120_left.bind (run row27758Orientation.signs 1 0x4391)) = box27758_11_gram121_run0 := by decide +kernel

private theorem box27758_11_gram121_run : box27758_11_gram120_left.bind (run row27758Orientation.signs 1 0x4391) = box27758_11_gram121_run0 :=
  box27758_11_gram121_run0_eq

private def box27758_11_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram121_run0 0 0 4 6 (-51948717060131) false).map Grid.toRows)
private def box27758_11_gram121_left : Option (Grid 12) := box27758_11_gram121_leftRows.map Grid.ofRows
private theorem box27758_11_gram121_left_eq : splitChild? row27758Orientation.signs box27758_11_gram121_run0 0 0 4 6 (-51948717060131) false = box27758_11_gram121_left := by decide +kernel

private def box27758_11_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram121_run0 0 0 4 6 (-51948717060131) true).map Grid.toRows)
private def box27758_11_gram121_right : Option (Grid 12) := box27758_11_gram121_rightRows.map Grid.ofRows
private theorem box27758_11_gram121_right_eq : splitChild? row27758Orientation.signs box27758_11_gram121_run0 0 0 4 6 (-51948717060131) true = box27758_11_gram121_right := by decide +kernel

private def box27758_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram121_left.bind (run row27758Orientation.signs 3 0x534143966194))).map Grid.toRows)
private def box27758_11_gram122_run0 : Option (Grid 12) := box27758_11_gram122_run0Rows.map Grid.ofRows
private theorem box27758_11_gram122_run0_eq : (box27758_11_gram121_left.bind (run row27758Orientation.signs 3 0x534143966194)) = box27758_11_gram122_run0 := by decide +kernel

private theorem box27758_11_gram122_run : box27758_11_gram121_left.bind (run row27758Orientation.signs 3 0x534143966194) = box27758_11_gram122_run0 :=
  box27758_11_gram122_run0_eq

private def box27758_11_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram122_run0 0 0 1 9 (150515389589064) false).map Grid.toRows)
private def box27758_11_gram122_left : Option (Grid 12) := box27758_11_gram122_leftRows.map Grid.ofRows
private theorem box27758_11_gram122_left_eq : splitChild? row27758Orientation.signs box27758_11_gram122_run0 0 0 1 9 (150515389589064) false = box27758_11_gram122_left := by decide +kernel

private def box27758_11_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram122_run0 0 0 1 9 (150515389589064) true).map Grid.toRows)
private def box27758_11_gram122_right : Option (Grid 12) := box27758_11_gram122_rightRows.map Grid.ofRows
private theorem box27758_11_gram122_right_eq : splitChild? row27758Orientation.signs box27758_11_gram122_run0 0 0 1 9 (150515389589064) true = box27758_11_gram122_right := by decide +kernel

private def box27758_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram122_left.bind (run row27758Orientation.signs 12 0x61846593849353414396a495869463948493819343919541))).map Grid.toRows)
private def box27758_11_gram123_run0 : Option (Grid 12) := box27758_11_gram123_run0Rows.map Grid.ofRows
private theorem box27758_11_gram123_run0_eq : (box27758_11_gram122_left.bind (run row27758Orientation.signs 12 0x61846593849353414396a495869463948493819343919541)) = box27758_11_gram123_run0 := by decide +kernel

private theorem box27758_11_gram123_run : box27758_11_gram122_left.bind (run row27758Orientation.signs 12 0x61846593849353414396a495869463948493819343919541) = box27758_11_gram123_run0 :=
  box27758_11_gram123_run0_eq

private def box27758_11_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram123_run0 0 0 4 6 (-63111031128815) false).map Grid.toRows)
private def box27758_11_gram123_left : Option (Grid 12) := box27758_11_gram123_leftRows.map Grid.ofRows
private theorem box27758_11_gram123_left_eq : splitChild? row27758Orientation.signs box27758_11_gram123_run0 0 0 4 6 (-63111031128815) false = box27758_11_gram123_left := by decide +kernel

private def box27758_11_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram123_run0 0 0 4 6 (-63111031128815) true).map Grid.toRows)
private def box27758_11_gram123_right : Option (Grid 12) := box27758_11_gram123_rightRows.map Grid.ofRows
private theorem box27758_11_gram123_right_eq : splitChild? row27758Orientation.signs box27758_11_gram123_run0 0 0 4 6 (-63111031128815) true = box27758_11_gram123_right := by decide +kernel

private def box27758_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram123_left.bind (run row27758Orientation.signs 19 0x85a686a585936593a861a84085a6a061a841a165639460948043a06286416541603140316194))).map Grid.toRows)
private def box27758_11_gram124_run0 : Option (Grid 12) := box27758_11_gram124_run0Rows.map Grid.ofRows
private theorem box27758_11_gram124_run0_eq : (box27758_11_gram123_left.bind (run row27758Orientation.signs 19 0x85a686a585936593a861a84085a6a061a841a165639460948043a06286416541603140316194)) = box27758_11_gram124_run0 := by decide +kernel

private theorem box27758_11_gram124_run : box27758_11_gram123_left.bind (run row27758Orientation.signs 19 0x85a686a585936593a861a84085a6a061a841a165639460948043a06286416541603140316194) = box27758_11_gram124_run0 :=
  box27758_11_gram124_run0_eq

def box27758_11_gram124 : Tree 12 := .close 19 0x85a686a585936593a861a84085a6a061a841a165639460948043a06286416541603140316194
private theorem box27758_11_gram124_checked : box27758_11_gram124.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram123_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram124_run (by decide +kernel)

private def box27758_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram123_right.bind (run row27758Orientation.signs 10 0x86a58593a861a84186416541a165619461846541))).map Grid.toRows)
private def box27758_11_gram125_run0 : Option (Grid 12) := box27758_11_gram125_run0Rows.map Grid.ofRows
private theorem box27758_11_gram125_run0_eq : (box27758_11_gram123_right.bind (run row27758Orientation.signs 10 0x86a58593a861a84186416541a165619461846541)) = box27758_11_gram125_run0 := by decide +kernel

private theorem box27758_11_gram125_run : box27758_11_gram123_right.bind (run row27758Orientation.signs 10 0x86a58593a861a84186416541a165619461846541) = box27758_11_gram125_run0 :=
  box27758_11_gram125_run0_eq

def box27758_11_gram125 : Tree 12 := .close 10 0x86a58593a861a84186416541a165619461846541
private theorem box27758_11_gram125_checked : box27758_11_gram125.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram123_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram125_run (by decide +kernel)

def box27758_11_gram123 : Tree 12 := .split 12 0x61846593849353414396a495869463948493819343919541 4 6 (-63111031128815) box27758_11_gram124 box27758_11_gram125
private theorem box27758_11_gram123_checked : box27758_11_gram123.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram122_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram123_run box27758_11_gram123_left_eq box27758_11_gram123_right_eq box27758_11_gram124_checked box27758_11_gram125_checked

private def box27758_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram122_right.bind (run row27758Orientation.signs 19 0x86a5a8656593a861a8418641854165415341a495a16561946184659384938193654343919541))).map Grid.toRows)
private def box27758_11_gram126_run0 : Option (Grid 12) := box27758_11_gram126_run0Rows.map Grid.ofRows
private theorem box27758_11_gram126_run0_eq : (box27758_11_gram122_right.bind (run row27758Orientation.signs 19 0x86a5a8656593a861a8418641854165415341a495a16561946184659384938193654343919541)) = box27758_11_gram126_run0 := by decide +kernel

private theorem box27758_11_gram126_run : box27758_11_gram122_right.bind (run row27758Orientation.signs 19 0x86a5a8656593a861a8418641854165415341a495a16561946184659384938193654343919541) = box27758_11_gram126_run0 :=
  box27758_11_gram126_run0_eq

def box27758_11_gram126 : Tree 12 := .close 19 0x86a5a8656593a861a8418641854165415341a495a16561946184659384938193654343919541
private theorem box27758_11_gram126_checked : box27758_11_gram126.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram122_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram126_run (by decide +kernel)

def box27758_11_gram122 : Tree 12 := .split 3 0x534143966194 1 9 (150515389589064) box27758_11_gram123 box27758_11_gram126
private theorem box27758_11_gram122_checked : box27758_11_gram122.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram121_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram122_run box27758_11_gram122_left_eq box27758_11_gram122_right_eq box27758_11_gram123_checked box27758_11_gram126_checked

private def box27758_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram121_right.bind (run row27758Orientation.signs 2 0x94314396))).map Grid.toRows)
private def box27758_11_gram127_run0 : Option (Grid 12) := box27758_11_gram127_run0Rows.map Grid.ofRows
private theorem box27758_11_gram127_run0_eq : (box27758_11_gram121_right.bind (run row27758Orientation.signs 2 0x94314396)) = box27758_11_gram127_run0 := by decide +kernel

private theorem box27758_11_gram127_run : box27758_11_gram121_right.bind (run row27758Orientation.signs 2 0x94314396) = box27758_11_gram127_run0 :=
  box27758_11_gram127_run0_eq

def box27758_11_gram127 : Tree 12 := .close 2 0x94314396
private theorem box27758_11_gram127_checked : box27758_11_gram127.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram121_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram127_run (by decide +kernel)

def box27758_11_gram121 : Tree 12 := .split 1 0x4391 4 6 (-51948717060131) box27758_11_gram122 box27758_11_gram127
private theorem box27758_11_gram121_checked : box27758_11_gram121.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram120_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram121_run box27758_11_gram121_left_eq box27758_11_gram121_right_eq box27758_11_gram122_checked box27758_11_gram127_checked

private def box27758_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram120_right.bind (run row27758Orientation.signs 3 0x419391434391))).map Grid.toRows)
private def box27758_11_gram128_run0 : Option (Grid 12) := box27758_11_gram128_run0Rows.map Grid.ofRows
private theorem box27758_11_gram128_run0_eq : (box27758_11_gram120_right.bind (run row27758Orientation.signs 3 0x419391434391)) = box27758_11_gram128_run0 := by decide +kernel

private theorem box27758_11_gram128_run : box27758_11_gram120_right.bind (run row27758Orientation.signs 3 0x419391434391) = box27758_11_gram128_run0 :=
  box27758_11_gram128_run0_eq

def box27758_11_gram128 : Tree 12 := .close 3 0x419391434391
private theorem box27758_11_gram128_checked : box27758_11_gram128.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram120_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram128_run (by decide +kernel)

def box27758_11_gram120 : Tree 12 := .split 1 0x4396 1 9 (169750631066612) box27758_11_gram121 box27758_11_gram128
private theorem box27758_11_gram120_checked : box27758_11_gram120.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram88_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram120_run box27758_11_gram120_left_eq box27758_11_gram120_right_eq box27758_11_gram121_checked box27758_11_gram128_checked

def box27758_11_gram88 : Tree 12 := .split 0 0x0 4 6 (-74273345197499) box27758_11_gram89 box27758_11_gram120
theorem box27758_11_gram88_checked : box27758_11_gram88.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram88_run box27758_11_gram88_left_eq box27758_11_gram88_right_eq box27758_11_gram89_checked box27758_11_gram120_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
