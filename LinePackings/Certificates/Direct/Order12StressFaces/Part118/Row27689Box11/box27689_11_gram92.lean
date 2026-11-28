module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.Bounds

/-! # Gram checks for row 27689 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram2_right.bind (run row27689Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27689_11_gram92_run0 : Option (Grid 12) := box27689_11_gram92_run0Rows.map Grid.ofRows
private theorem box27689_11_gram92_run0_eq : (box27689_11_gram2_right.bind (run row27689Orientation.signs 1 0x2130)) = box27689_11_gram92_run0 := by decide +kernel

private theorem box27689_11_gram92_run : box27689_11_gram2_right.bind (run row27689Orientation.signs 1 0x2130) = box27689_11_gram92_run0 :=
  box27689_11_gram92_run0_eq

private def box27689_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram92_run0 0 0 1 7 (-70274246969372) false).map Grid.toRows)
private def box27689_11_gram92_left : Option (Grid 12) := box27689_11_gram92_leftRows.map Grid.ofRows
private theorem box27689_11_gram92_left_eq : splitChild? row27689Orientation.signs box27689_11_gram92_run0 0 0 1 7 (-70274246969372) false = box27689_11_gram92_left := by decide +kernel

private def box27689_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram92_run0 0 0 1 7 (-70274246969372) true).map Grid.toRows)
private def box27689_11_gram92_right : Option (Grid 12) := box27689_11_gram92_rightRows.map Grid.ofRows
private theorem box27689_11_gram92_right_eq : splitChild? row27689Orientation.signs box27689_11_gram92_run0 0 0 1 7 (-70274246969372) true = box27689_11_gram92_right := by decide +kernel

private def box27689_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram92_left.bind (run row27689Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27689_11_gram93_run0 : Option (Grid 12) := box27689_11_gram93_run0Rows.map Grid.ofRows
private theorem box27689_11_gram93_run0_eq : (box27689_11_gram92_left.bind (run row27689Orientation.signs 2 0x31203271)) = box27689_11_gram93_run0 := by decide +kernel

private theorem box27689_11_gram93_run : box27689_11_gram92_left.bind (run row27689Orientation.signs 2 0x31203271) = box27689_11_gram93_run0 :=
  box27689_11_gram93_run0_eq

def box27689_11_gram93 : Tree 12 := .close 2 0x31203271
private theorem box27689_11_gram93_checked : box27689_11_gram93.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram92_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram93_run (by decide +kernel)

private theorem box27689_11_gram94_run : box27689_11_gram92_right.bind (run row27689Orientation.signs 0 0x0) = box27689_11_gram92_right :=
  run_from_zero row27689Orientation.signs 0 box27689_11_gram92_right

private def box27689_11_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram92_right 0 0 3 7 (163571857746970) false).map Grid.toRows)
private def box27689_11_gram94_left : Option (Grid 12) := box27689_11_gram94_leftRows.map Grid.ofRows
private theorem box27689_11_gram94_left_eq : splitChild? row27689Orientation.signs box27689_11_gram92_right 0 0 3 7 (163571857746970) false = box27689_11_gram94_left := by decide +kernel

private def box27689_11_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram92_right 0 0 3 7 (163571857746970) true).map Grid.toRows)
private def box27689_11_gram94_right : Option (Grid 12) := box27689_11_gram94_rightRows.map Grid.ofRows
private theorem box27689_11_gram94_right_eq : splitChild? row27689Orientation.signs box27689_11_gram92_right 0 0 3 7 (163571857746970) true = box27689_11_gram94_right := by decide +kernel

private def box27689_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram94_left.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_11_gram95_run0 : Option (Grid 12) := box27689_11_gram95_run0Rows.map Grid.ofRows
private theorem box27689_11_gram95_run0_eq : (box27689_11_gram94_left.bind (run row27689Orientation.signs 1 0xa387)) = box27689_11_gram95_run0 := by decide +kernel

private theorem box27689_11_gram95_run : box27689_11_gram94_left.bind (run row27689Orientation.signs 1 0xa387) = box27689_11_gram95_run0 :=
  box27689_11_gram95_run0_eq

private def box27689_11_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram95_run0 0 0 1 7 (-47885108687235) false).map Grid.toRows)
private def box27689_11_gram95_left : Option (Grid 12) := box27689_11_gram95_leftRows.map Grid.ofRows
private theorem box27689_11_gram95_left_eq : splitChild? row27689Orientation.signs box27689_11_gram95_run0 0 0 1 7 (-47885108687235) false = box27689_11_gram95_left := by decide +kernel

private def box27689_11_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram95_run0 0 0 1 7 (-47885108687235) true).map Grid.toRows)
private def box27689_11_gram95_right : Option (Grid 12) := box27689_11_gram95_rightRows.map Grid.ofRows
private theorem box27689_11_gram95_right_eq : splitChild? row27689Orientation.signs box27689_11_gram95_run0 0 0 1 7 (-47885108687235) true = box27689_11_gram95_right := by decide +kernel

private def box27689_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram95_left.bind (run row27689Orientation.signs 19 0x8051803185a781a7a17575a38073752173212130321052a35021213032102130327175317031))).map Grid.toRows)
private def box27689_11_gram96_run0 : Option (Grid 12) := box27689_11_gram96_run0Rows.map Grid.ofRows
private theorem box27689_11_gram96_run0_eq : (box27689_11_gram95_left.bind (run row27689Orientation.signs 19 0x8051803185a781a7a17575a38073752173212130321052a35021213032102130327175317031)) = box27689_11_gram96_run0 := by decide +kernel

private theorem box27689_11_gram96_run : box27689_11_gram95_left.bind (run row27689Orientation.signs 19 0x8051803185a781a7a17575a38073752173212130321052a35021213032102130327175317031) = box27689_11_gram96_run0 :=
  box27689_11_gram96_run0_eq

def box27689_11_gram96 : Tree 12 := .close 19 0x8051803185a781a7a17575a38073752173212130321052a35021213032102130327175317031
private theorem box27689_11_gram96_checked : box27689_11_gram96.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram95_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram96_run (by decide +kernel)

private def box27689_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram95_right.bind (run row27689Orientation.signs 3 0x4390a1874371))).map Grid.toRows)
private def box27689_11_gram97_run0 : Option (Grid 12) := box27689_11_gram97_run0Rows.map Grid.ofRows
private theorem box27689_11_gram97_run0_eq : (box27689_11_gram95_right.bind (run row27689Orientation.signs 3 0x4390a1874371)) = box27689_11_gram97_run0 := by decide +kernel

private theorem box27689_11_gram97_run : box27689_11_gram95_right.bind (run row27689Orientation.signs 3 0x4390a1874371) = box27689_11_gram97_run0 :=
  box27689_11_gram97_run0_eq

private def box27689_11_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram97_run0 0 0 3 7 (141247229609602) false).map Grid.toRows)
private def box27689_11_gram97_left : Option (Grid 12) := box27689_11_gram97_leftRows.map Grid.ofRows
private theorem box27689_11_gram97_left_eq : splitChild? row27689Orientation.signs box27689_11_gram97_run0 0 0 3 7 (141247229609602) false = box27689_11_gram97_left := by decide +kernel

private def box27689_11_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram97_run0 0 0 3 7 (141247229609602) true).map Grid.toRows)
private def box27689_11_gram97_right : Option (Grid 12) := box27689_11_gram97_rightRows.map Grid.ofRows
private theorem box27689_11_gram97_right_eq : splitChild? row27689Orientation.signs box27689_11_gram97_run0 0 0 3 7 (141247229609602) true = box27689_11_gram97_right := by decide +kernel

private def box27689_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram97_left.bind (run row27689Orientation.signs 24 0x9840827391438043435140515031321054a3a4715371548775a38573807354715371705175a35073a38775a375a17031))).map Grid.toRows)
private def box27689_11_gram98_run0 : Option (Grid 12) := box27689_11_gram98_run0Rows.map Grid.ofRows
private theorem box27689_11_gram98_run0_eq : (box27689_11_gram97_left.bind (run row27689Orientation.signs 24 0x9840827391438043435140515031321054a3a4715371548775a38573807354715371705175a35073a38775a375a17031)) = box27689_11_gram98_run0 := by decide +kernel

private theorem box27689_11_gram98_run : box27689_11_gram97_left.bind (run row27689Orientation.signs 24 0x9840827391438043435140515031321054a3a4715371548775a38573807354715371705175a35073a38775a375a17031) = box27689_11_gram98_run0 :=
  box27689_11_gram98_run0_eq

private def box27689_11_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram98_run0 0 0 1 7 (-36690539546167) false).map Grid.toRows)
private def box27689_11_gram98_left : Option (Grid 12) := box27689_11_gram98_leftRows.map Grid.ofRows
private theorem box27689_11_gram98_left_eq : splitChild? row27689Orientation.signs box27689_11_gram98_run0 0 0 1 7 (-36690539546167) false = box27689_11_gram98_left := by decide +kernel

private def box27689_11_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram98_run0 0 0 1 7 (-36690539546167) true).map Grid.toRows)
private def box27689_11_gram98_right : Option (Grid 12) := box27689_11_gram98_rightRows.map Grid.ofRows
private theorem box27689_11_gram98_right_eq : splitChild? row27689Orientation.signs box27689_11_gram98_run0 0 0 1 7 (-36690539546167) true = box27689_11_gram98_right := by decide +kernel

private def box27689_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram98_left.bind (run row27689Orientation.signs 32 0x81b991b8b197b17661758193985376212180617580549571827140317621218085a784a7b19761a5805475a38193857398539753a453a153984391438043957182714351405195415341543150312130321085a784a775a354a3a45391435471537143713271973175312180))).map Grid.toRows)
private def box27689_11_gram99_run0 : Option (Grid 12) := box27689_11_gram99_run0Rows.map Grid.ofRows
private theorem box27689_11_gram99_run0_eq : (box27689_11_gram98_left.bind (run row27689Orientation.signs 32 0x81b991b8b197b17661758193985376212180617580549571827140317621218085a784a7b19761a5805475a38193857398539753a453a153984391438043957182714351405195415341543150312130321085a784a775a354a3a45391435471537143713271973175312180)) = box27689_11_gram99_run0 := by decide +kernel

private def box27689_11_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram99_run0.bind (run row27689Orientation.signs 22 0x81b991b8b197b17661758193985376212180617580549571827140317621218085a784a7b19761a5805475a3))).map Grid.toRows)
private def box27689_11_gram99_run32 : Option (Grid 12) := box27689_11_gram99_run32Rows.map Grid.ofRows
private theorem box27689_11_gram99_run32_eq : (box27689_11_gram99_run0.bind (run row27689Orientation.signs 22 0x81b991b8b197b17661758193985376212180617580549571827140317621218085a784a7b19761a5805475a3)) = box27689_11_gram99_run32 := by decide +kernel

private theorem box27689_11_gram99_run : box27689_11_gram98_left.bind (run row27689Orientation.signs 54 0x81b991b8b197b17661758193985376212180617580549571827140317621218085a784a7b19761a5805475a38193857398539753a453a153984391438043957182714351405195415341543150312130321085a784a775a354a3a45391435471537143713271973175312180) = box27689_11_gram99_run32 :=
  run_from_eq row27689Orientation.signs 32 22 0x81b991b8b197b17661758193985376212180617580549571827140317621218085a784a7b19761a5805475a38193857398539753a453a153984391438043957182714351405195415341543150312130321085a784a775a354a3a45391435471537143713271973175312180 box27689_11_gram99_run0_eq (box27689_11_gram99_run32_eq)

def box27689_11_gram99 : Tree 12 := .close 54 0x81b991b8b197b17661758193985376212180617580549571827140317621218085a784a7b19761a5805475a38193857398539753a453a153984391438043957182714351405195415341543150312130321085a784a775a354a3a45391435471537143713271973175312180
private theorem box27689_11_gram99_checked : box27689_11_gram99.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram98_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram99_run (by decide +kernel)

private def box27689_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram98_right.bind (run row27689Orientation.signs 11 0x80318174807481939873984384714371705197417541))).map Grid.toRows)
private def box27689_11_gram100_run0 : Option (Grid 12) := box27689_11_gram100_run0Rows.map Grid.ofRows
private theorem box27689_11_gram100_run0_eq : (box27689_11_gram98_right.bind (run row27689Orientation.signs 11 0x80318174807481939873984384714371705197417541)) = box27689_11_gram100_run0 := by decide +kernel

private theorem box27689_11_gram100_run : box27689_11_gram98_right.bind (run row27689Orientation.signs 11 0x80318174807481939873984384714371705197417541) = box27689_11_gram100_run0 :=
  box27689_11_gram100_run0_eq

def box27689_11_gram100 : Tree 12 := .close 11 0x80318174807481939873984384714371705197417541
private theorem box27689_11_gram100_checked : box27689_11_gram100.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram98_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram100_run (by decide +kernel)

def box27689_11_gram98 : Tree 12 := .split 24 0x9840827391438043435140515031321054a3a4715371548775a38573807354715371705175a35073a38775a375a17031 1 7 (-36690539546167) box27689_11_gram99 box27689_11_gram100
private theorem box27689_11_gram98_checked : box27689_11_gram98.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram97_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram98_run box27689_11_gram98_left_eq box27689_11_gram98_right_eq box27689_11_gram99_checked box27689_11_gram100_checked

private def box27689_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram97_right.bind (run row27689Orientation.signs 20 0x87a575a385939843954154314390984075a885a7a3874093917385439043804375a1547143717531))).map Grid.toRows)
private def box27689_11_gram101_run0 : Option (Grid 12) := box27689_11_gram101_run0Rows.map Grid.ofRows
private theorem box27689_11_gram101_run0_eq : (box27689_11_gram97_right.bind (run row27689Orientation.signs 20 0x87a575a385939843954154314390984075a885a7a3874093917385439043804375a1547143717531)) = box27689_11_gram101_run0 := by decide +kernel

private theorem box27689_11_gram101_run : box27689_11_gram97_right.bind (run row27689Orientation.signs 20 0x87a575a385939843954154314390984075a885a7a3874093917385439043804375a1547143717531) = box27689_11_gram101_run0 :=
  box27689_11_gram101_run0_eq

def box27689_11_gram101 : Tree 12 := .close 20 0x87a575a385939843954154314390984075a885a7a3874093917385439043804375a1547143717531
private theorem box27689_11_gram101_checked : box27689_11_gram101.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram97_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram101_run (by decide +kernel)

def box27689_11_gram97 : Tree 12 := .split 3 0x4390a1874371 3 7 (141247229609602) box27689_11_gram98 box27689_11_gram101
private theorem box27689_11_gram97_checked : box27689_11_gram97.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram95_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram97_run box27689_11_gram97_left_eq box27689_11_gram97_right_eq box27689_11_gram98_checked box27689_11_gram101_checked

def box27689_11_gram95 : Tree 12 := .split 1 0xa387 1 7 (-47885108687235) box27689_11_gram96 box27689_11_gram97
private theorem box27689_11_gram95_checked : box27689_11_gram95.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram94_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram95_run box27689_11_gram95_left_eq box27689_11_gram95_right_eq box27689_11_gram96_checked box27689_11_gram97_checked

private def box27689_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram94_right.bind (run row27689Orientation.signs 1 0x9731))).map Grid.toRows)
private def box27689_11_gram102_run0 : Option (Grid 12) := box27689_11_gram102_run0Rows.map Grid.ofRows
private theorem box27689_11_gram102_run0_eq : (box27689_11_gram94_right.bind (run row27689Orientation.signs 1 0x9731)) = box27689_11_gram102_run0 := by decide +kernel

private theorem box27689_11_gram102_run : box27689_11_gram94_right.bind (run row27689Orientation.signs 1 0x9731) = box27689_11_gram102_run0 :=
  box27689_11_gram102_run0_eq

def box27689_11_gram102 : Tree 12 := .close 1 0x9731
private theorem box27689_11_gram102_checked : box27689_11_gram102.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram94_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram102_run (by decide +kernel)

def box27689_11_gram94 : Tree 12 := .split 0 0x0 3 7 (163571857746970) box27689_11_gram95 box27689_11_gram102
private theorem box27689_11_gram94_checked : box27689_11_gram94.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram92_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram94_run box27689_11_gram94_left_eq box27689_11_gram94_right_eq box27689_11_gram95_checked box27689_11_gram102_checked

def box27689_11_gram92 : Tree 12 := .split 1 0x2130 1 7 (-70274246969372) box27689_11_gram93 box27689_11_gram94
theorem box27689_11_gram92_checked : box27689_11_gram92.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram92_run box27689_11_gram92_left_eq box27689_11_gram92_right_eq box27689_11_gram93_checked box27689_11_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
