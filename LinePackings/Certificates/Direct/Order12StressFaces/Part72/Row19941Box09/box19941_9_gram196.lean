module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.Bounds

/-! # Gram checks for row 19941 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_9_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram0_right.bind (run row19941Orientation.signs 23 0x63206120605275326032502182302130321072536153215321303210215321303210215332102153b35121303210))).map Grid.toRows)
private def box19941_9_gram196_run0 : Option (Grid 12) := box19941_9_gram196_run0Rows.map Grid.ofRows
private theorem box19941_9_gram196_run0_eq : (box19941_9_gram0_right.bind (run row19941Orientation.signs 23 0x63206120605275326032502182302130321072536153215321303210215321303210215332102153b35121303210)) = box19941_9_gram196_run0 := by decide +kernel

private theorem box19941_9_gram196_run : box19941_9_gram0_right.bind (run row19941Orientation.signs 23 0x63206120605275326032502182302130321072536153215321303210215321303210215332102153b35121303210) = box19941_9_gram196_run0 :=
  box19941_9_gram196_run0_eq

private def box19941_9_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram196_run0 0 0 4 11 (112039533656830) false).map Grid.toRows)
private def box19941_9_gram196_left : Option (Grid 12) := box19941_9_gram196_leftRows.map Grid.ofRows
private theorem box19941_9_gram196_left_eq : splitChild? row19941Orientation.signs box19941_9_gram196_run0 0 0 4 11 (112039533656830) false = box19941_9_gram196_left := by decide +kernel

private def box19941_9_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram196_run0 0 0 4 11 (112039533656830) true).map Grid.toRows)
private def box19941_9_gram196_right : Option (Grid 12) := box19941_9_gram196_rightRows.map Grid.ofRows
private theorem box19941_9_gram196_right_eq : splitChild? row19941Orientation.signs box19941_9_gram196_run0 0 0 4 11 (112039533656830) true = box19941_9_gram196_right := by decide +kernel

private theorem box19941_9_gram197_run : box19941_9_gram196_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram196_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram196_left

private def box19941_9_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram196_left 0 0 3 11 (-81135136137950) false).map Grid.toRows)
private def box19941_9_gram197_left : Option (Grid 12) := box19941_9_gram197_leftRows.map Grid.ofRows
private theorem box19941_9_gram197_left_eq : splitChild? row19941Orientation.signs box19941_9_gram196_left 0 0 3 11 (-81135136137950) false = box19941_9_gram197_left := by decide +kernel

private def box19941_9_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram196_left 0 0 3 11 (-81135136137950) true).map Grid.toRows)
private def box19941_9_gram197_right : Option (Grid 12) := box19941_9_gram197_rightRows.map Grid.ofRows
private theorem box19941_9_gram197_right_eq : splitChild? row19941Orientation.signs box19941_9_gram196_left 0 0 3 11 (-81135136137950) true = box19941_9_gram197_right := by decide +kernel

private theorem box19941_9_gram198_run : box19941_9_gram197_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram197_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram197_left

private def box19941_9_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram197_left 0 0 4 11 (65241769148657) false).map Grid.toRows)
private def box19941_9_gram198_left : Option (Grid 12) := box19941_9_gram198_leftRows.map Grid.ofRows
private theorem box19941_9_gram198_left_eq : splitChild? row19941Orientation.signs box19941_9_gram197_left 0 0 4 11 (65241769148657) false = box19941_9_gram198_left := by decide +kernel

private def box19941_9_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram197_left 0 0 4 11 (65241769148657) true).map Grid.toRows)
private def box19941_9_gram198_right : Option (Grid 12) := box19941_9_gram198_rightRows.map Grid.ofRows
private theorem box19941_9_gram198_right_eq : splitChild? row19941Orientation.signs box19941_9_gram197_left 0 0 4 11 (65241769148657) true = box19941_9_gram198_right := by decide +kernel

private def box19941_9_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram198_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_9_gram199_run0 : Option (Grid 12) := box19941_9_gram199_run0Rows.map Grid.ofRows
private theorem box19941_9_gram199_run0_eq : (box19941_9_gram198_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_9_gram199_run0 := by decide +kernel

private theorem box19941_9_gram199_run : box19941_9_gram198_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_9_gram199_run0 :=
  box19941_9_gram199_run0_eq

private def box19941_9_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram199_run0 0 0 1 11 (147228903707279) false).map Grid.toRows)
private def box19941_9_gram199_left : Option (Grid 12) := box19941_9_gram199_leftRows.map Grid.ofRows
private theorem box19941_9_gram199_left_eq : splitChild? row19941Orientation.signs box19941_9_gram199_run0 0 0 1 11 (147228903707279) false = box19941_9_gram199_left := by decide +kernel

private def box19941_9_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram199_run0 0 0 1 11 (147228903707279) true).map Grid.toRows)
private def box19941_9_gram199_right : Option (Grid 12) := box19941_9_gram199_rightRows.map Grid.ofRows
private theorem box19941_9_gram199_right_eq : splitChild? row19941Orientation.signs box19941_9_gram199_run0 0 0 1 11 (147228903707279) true = box19941_9_gram199_right := by decide +kernel

private def box19941_9_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram199_left.bind (run row19941Orientation.signs 9 0xa34174304351a2b5a5b154b1b251b051b731))).map Grid.toRows)
private def box19941_9_gram200_run0 : Option (Grid 12) := box19941_9_gram200_run0Rows.map Grid.ofRows
private theorem box19941_9_gram200_run0_eq : (box19941_9_gram199_left.bind (run row19941Orientation.signs 9 0xa34174304351a2b5a5b154b1b251b051b731)) = box19941_9_gram200_run0 := by decide +kernel

private theorem box19941_9_gram200_run : box19941_9_gram199_left.bind (run row19941Orientation.signs 9 0xa34174304351a2b5a5b154b1b251b051b731) = box19941_9_gram200_run0 :=
  box19941_9_gram200_run0_eq

private def box19941_9_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram200_run0 0 0 3 11 (-106623971173547) false).map Grid.toRows)
private def box19941_9_gram200_left : Option (Grid 12) := box19941_9_gram200_leftRows.map Grid.ofRows
private theorem box19941_9_gram200_left_eq : splitChild? row19941Orientation.signs box19941_9_gram200_run0 0 0 3 11 (-106623971173547) false = box19941_9_gram200_left := by decide +kernel

private def box19941_9_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram200_run0 0 0 3 11 (-106623971173547) true).map Grid.toRows)
private def box19941_9_gram200_right : Option (Grid 12) := box19941_9_gram200_rightRows.map Grid.ofRows
private theorem box19941_9_gram200_right_eq : splitChild? row19941Orientation.signs box19941_9_gram200_run0 0 0 3 11 (-106623971173547) true = box19941_9_gram200_right := by decide +kernel

private def box19941_9_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram200_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_9_gram201_run0 : Option (Grid 12) := box19941_9_gram201_run0Rows.map Grid.ofRows
private theorem box19941_9_gram201_run0_eq : (box19941_9_gram200_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_9_gram201_run0 := by decide +kernel

private theorem box19941_9_gram201_run : box19941_9_gram200_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_9_gram201_run0 :=
  box19941_9_gram201_run0_eq

def box19941_9_gram201 : Tree 12 := .close 1 0xb031
private theorem box19941_9_gram201_checked : box19941_9_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram200_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram201_run (by decide +kernel)

private def box19941_9_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram200_right.bind (run row19941Orientation.signs 4 0xa5b3a532a2b3b253))).map Grid.toRows)
private def box19941_9_gram202_run0 : Option (Grid 12) := box19941_9_gram202_run0Rows.map Grid.ofRows
private theorem box19941_9_gram202_run0_eq : (box19941_9_gram200_right.bind (run row19941Orientation.signs 4 0xa5b3a532a2b3b253)) = box19941_9_gram202_run0 := by decide +kernel

private theorem box19941_9_gram202_run : box19941_9_gram200_right.bind (run row19941Orientation.signs 4 0xa5b3a532a2b3b253) = box19941_9_gram202_run0 :=
  box19941_9_gram202_run0_eq

private def box19941_9_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram202_run0 0 0 4 11 (41842886894570) false).map Grid.toRows)
private def box19941_9_gram202_left : Option (Grid 12) := box19941_9_gram202_leftRows.map Grid.ofRows
private theorem box19941_9_gram202_left_eq : splitChild? row19941Orientation.signs box19941_9_gram202_run0 0 0 4 11 (41842886894570) false = box19941_9_gram202_left := by decide +kernel

private def box19941_9_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram202_run0 0 0 4 11 (41842886894570) true).map Grid.toRows)
private def box19941_9_gram202_right : Option (Grid 12) := box19941_9_gram202_rightRows.map Grid.ofRows
private theorem box19941_9_gram202_right_eq : splitChild? row19941Orientation.signs box19941_9_gram202_run0 0 0 4 11 (41842886894570) true = box19941_9_gram202_right := by decide +kernel

private def box19941_9_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram202_left.bind (run row19941Orientation.signs 2 0xa531a1b4))).map Grid.toRows)
private def box19941_9_gram203_run0 : Option (Grid 12) := box19941_9_gram203_run0Rows.map Grid.ofRows
private theorem box19941_9_gram203_run0_eq : (box19941_9_gram202_left.bind (run row19941Orientation.signs 2 0xa531a1b4)) = box19941_9_gram203_run0 := by decide +kernel

private theorem box19941_9_gram203_run : box19941_9_gram202_left.bind (run row19941Orientation.signs 2 0xa531a1b4) = box19941_9_gram203_run0 :=
  box19941_9_gram203_run0_eq

def box19941_9_gram203 : Tree 12 := .close 2 0xa531a1b4
private theorem box19941_9_gram203_checked : box19941_9_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram202_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram203_run (by decide +kernel)

private def box19941_9_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram202_right.bind (run row19941Orientation.signs 27 0x60526532632050b4b073605275b470b450b4b754b07374a575b470b4b754b07374a575b4657174a575b470b4403143ba74a5a5b454b1))).map Grid.toRows)
private def box19941_9_gram204_run0 : Option (Grid 12) := box19941_9_gram204_run0Rows.map Grid.ofRows
private theorem box19941_9_gram204_run0_eq : (box19941_9_gram202_right.bind (run row19941Orientation.signs 27 0x60526532632050b4b073605275b470b450b4b754b07374a575b470b4b754b07374a575b4657174a575b470b4403143ba74a5a5b454b1)) = box19941_9_gram204_run0 := by decide +kernel

private theorem box19941_9_gram204_run : box19941_9_gram202_right.bind (run row19941Orientation.signs 27 0x60526532632050b4b073605275b470b450b4b754b07374a575b470b4b754b07374a575b4657174a575b470b4403143ba74a5a5b454b1) = box19941_9_gram204_run0 :=
  box19941_9_gram204_run0_eq

private def box19941_9_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram204_run0 0 0 1 11 (129634218682054) false).map Grid.toRows)
private def box19941_9_gram204_left : Option (Grid 12) := box19941_9_gram204_leftRows.map Grid.ofRows
private theorem box19941_9_gram204_left_eq : splitChild? row19941Orientation.signs box19941_9_gram204_run0 0 0 1 11 (129634218682054) false = box19941_9_gram204_left := by decide +kernel

private def box19941_9_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram204_run0 0 0 1 11 (129634218682054) true).map Grid.toRows)
private def box19941_9_gram204_right : Option (Grid 12) := box19941_9_gram204_rightRows.map Grid.ofRows
private theorem box19941_9_gram204_right_eq : splitChild? row19941Orientation.signs box19941_9_gram204_run0 0 0 1 11 (129634218682054) true = box19941_9_gram204_right := by decide +kernel

private def box19941_9_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram204_left.bind (run row19941Orientation.signs 32 0x32a663b5a6756375a5b365b3b653a2535362b6326532b6a765a7a675637575b4b754a6536532a34174ba637575b4b7546532435174ba6375a5b475b4a1b4b754653254b16320))).map Grid.toRows)
private def box19941_9_gram205_run0 : Option (Grid 12) := box19941_9_gram205_run0Rows.map Grid.ofRows
private theorem box19941_9_gram205_run0_eq : (box19941_9_gram204_left.bind (run row19941Orientation.signs 32 0x32a663b5a6756375a5b365b3b653a2535362b6326532b6a765a7a675637575b4b754a6536532a34174ba637575b4b7546532435174ba6375a5b475b4a1b4b754653254b16320)) = box19941_9_gram205_run0 := by decide +kernel

private def box19941_9_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram205_run0.bind (run row19941Orientation.signs 3 0x32a663b5a675))).map Grid.toRows)
private def box19941_9_gram205_run32 : Option (Grid 12) := box19941_9_gram205_run32Rows.map Grid.ofRows
private theorem box19941_9_gram205_run32_eq : (box19941_9_gram205_run0.bind (run row19941Orientation.signs 3 0x32a663b5a675)) = box19941_9_gram205_run32 := by decide +kernel

private theorem box19941_9_gram205_run : box19941_9_gram204_left.bind (run row19941Orientation.signs 35 0x32a663b5a6756375a5b365b3b653a2535362b6326532b6a765a7a675637575b4b754a6536532a34174ba637575b4b7546532435174ba6375a5b475b4a1b4b754653254b16320) = box19941_9_gram205_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x32a663b5a6756375a5b365b3b653a2535362b6326532b6a765a7a675637575b4b754a6536532a34174ba637575b4b7546532435174ba6375a5b475b4a1b4b754653254b16320 box19941_9_gram205_run0_eq (box19941_9_gram205_run32_eq)

def box19941_9_gram205 : Tree 12 := .close 35 0x32a663b5a6756375a5b365b3b653a2535362b6326532b6a765a7a675637575b4b754a6536532a34174ba637575b4b7546532435174ba6375a5b475b4a1b4b754653254b16320
private theorem box19941_9_gram205_checked : box19941_9_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram204_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram205_run (by decide +kernel)

private def box19941_9_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram204_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_9_gram206_run0 : Option (Grid 12) := box19941_9_gram206_run0Rows.map Grid.ofRows
private theorem box19941_9_gram206_run0_eq : (box19941_9_gram204_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_9_gram206_run0 := by decide +kernel

private theorem box19941_9_gram206_run : box19941_9_gram204_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_9_gram206_run0 :=
  box19941_9_gram206_run0_eq

def box19941_9_gram206 : Tree 12 := .close 1 0xb031
private theorem box19941_9_gram206_checked : box19941_9_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram204_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram206_run (by decide +kernel)

def box19941_9_gram204 : Tree 12 := .split 27 0x60526532632050b4b073605275b470b450b4b754b07374a575b470b4b754b07374a575b4657174a575b470b4403143ba74a5a5b454b1 1 11 (129634218682054) box19941_9_gram205 box19941_9_gram206
private theorem box19941_9_gram204_checked : box19941_9_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram202_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram204_run box19941_9_gram204_left_eq box19941_9_gram204_right_eq box19941_9_gram205_checked box19941_9_gram206_checked

def box19941_9_gram202 : Tree 12 := .split 4 0xa5b3a532a2b3b253 4 11 (41842886894570) box19941_9_gram203 box19941_9_gram204
private theorem box19941_9_gram202_checked : box19941_9_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram200_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram202_run box19941_9_gram202_left_eq box19941_9_gram202_right_eq box19941_9_gram203_checked box19941_9_gram204_checked

def box19941_9_gram200 : Tree 12 := .split 9 0xa34174304351a2b5a5b154b1b251b051b731 3 11 (-106623971173547) box19941_9_gram201 box19941_9_gram202
private theorem box19941_9_gram200_checked : box19941_9_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram199_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram200_run box19941_9_gram200_left_eq box19941_9_gram200_right_eq box19941_9_gram201_checked box19941_9_gram202_checked

private def box19941_9_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram199_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_9_gram207_run0 : Option (Grid 12) := box19941_9_gram207_run0Rows.map Grid.ofRows
private theorem box19941_9_gram207_run0_eq : (box19941_9_gram199_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_9_gram207_run0 := by decide +kernel

private theorem box19941_9_gram207_run : box19941_9_gram199_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_9_gram207_run0 :=
  box19941_9_gram207_run0_eq

def box19941_9_gram207 : Tree 12 := .close 1 0xb031
private theorem box19941_9_gram207_checked : box19941_9_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram199_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram207_run (by decide +kernel)

def box19941_9_gram199 : Tree 12 := .split 1 0xa1b4 1 11 (147228903707279) box19941_9_gram200 box19941_9_gram207
private theorem box19941_9_gram199_checked : box19941_9_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram198_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram199_run box19941_9_gram199_left_eq box19941_9_gram199_right_eq box19941_9_gram200_checked box19941_9_gram207_checked

private def box19941_9_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram198_right.bind (run row19941Orientation.signs 3 0x74bab251b731))).map Grid.toRows)
private def box19941_9_gram208_run0 : Option (Grid 12) := box19941_9_gram208_run0Rows.map Grid.ofRows
private theorem box19941_9_gram208_run0_eq : (box19941_9_gram198_right.bind (run row19941Orientation.signs 3 0x74bab251b731)) = box19941_9_gram208_run0 := by decide +kernel

private theorem box19941_9_gram208_run : box19941_9_gram198_right.bind (run row19941Orientation.signs 3 0x74bab251b731) = box19941_9_gram208_run0 :=
  box19941_9_gram208_run0_eq

private def box19941_9_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram208_run0 0 0 1 11 (145531016060805) false).map Grid.toRows)
private def box19941_9_gram208_left : Option (Grid 12) := box19941_9_gram208_leftRows.map Grid.ofRows
private theorem box19941_9_gram208_left_eq : splitChild? row19941Orientation.signs box19941_9_gram208_run0 0 0 1 11 (145531016060805) false = box19941_9_gram208_left := by decide +kernel

private def box19941_9_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram208_run0 0 0 1 11 (145531016060805) true).map Grid.toRows)
private def box19941_9_gram208_right : Option (Grid 12) := box19941_9_gram208_rightRows.map Grid.ofRows
private theorem box19941_9_gram208_right_eq : splitChild? row19941Orientation.signs box19941_9_gram208_run0 0 0 1 11 (145531016060805) true = box19941_9_gram208_right := by decide +kernel

private def box19941_9_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram208_left.bind (run row19941Orientation.signs 11 0xb073b34170b4b073435174ba70b454b1b051b341b731))).map Grid.toRows)
private def box19941_9_gram209_run0 : Option (Grid 12) := box19941_9_gram209_run0Rows.map Grid.ofRows
private theorem box19941_9_gram209_run0_eq : (box19941_9_gram208_left.bind (run row19941Orientation.signs 11 0xb073b34170b4b073435174ba70b454b1b051b341b731)) = box19941_9_gram209_run0 := by decide +kernel

private theorem box19941_9_gram209_run : box19941_9_gram208_left.bind (run row19941Orientation.signs 11 0xb073b34170b4b073435174ba70b454b1b051b341b731) = box19941_9_gram209_run0 :=
  box19941_9_gram209_run0_eq

private def box19941_9_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram209_run0 0 0 4 11 (88640651402743) false).map Grid.toRows)
private def box19941_9_gram209_left : Option (Grid 12) := box19941_9_gram209_leftRows.map Grid.ofRows
private theorem box19941_9_gram209_left_eq : splitChild? row19941Orientation.signs box19941_9_gram209_run0 0 0 4 11 (88640651402743) false = box19941_9_gram209_left := by decide +kernel

private def box19941_9_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram209_run0 0 0 4 11 (88640651402743) true).map Grid.toRows)
private def box19941_9_gram209_right : Option (Grid 12) := box19941_9_gram209_rightRows.map Grid.ofRows
private theorem box19941_9_gram209_right_eq : splitChild? row19941Orientation.signs box19941_9_gram209_run0 0 0 4 11 (88640651402743) true = box19941_9_gram209_right := by decide +kernel

private def box19941_9_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram209_left.bind (run row19941Orientation.signs 7 0x74bab75474bab75475b4a35454b1))).map Grid.toRows)
private def box19941_9_gram210_run0 : Option (Grid 12) := box19941_9_gram210_run0Rows.map Grid.ofRows
private theorem box19941_9_gram210_run0_eq : (box19941_9_gram209_left.bind (run row19941Orientation.signs 7 0x74bab75474bab75475b4a35454b1)) = box19941_9_gram210_run0 := by decide +kernel

private theorem box19941_9_gram210_run : box19941_9_gram209_left.bind (run row19941Orientation.signs 7 0x74bab75474bab75475b4a35454b1) = box19941_9_gram210_run0 :=
  box19941_9_gram210_run0_eq

private def box19941_9_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram210_run0 0 0 1 11 (128785274858817) false).map Grid.toRows)
private def box19941_9_gram210_left : Option (Grid 12) := box19941_9_gram210_leftRows.map Grid.ofRows
private theorem box19941_9_gram210_left_eq : splitChild? row19941Orientation.signs box19941_9_gram210_run0 0 0 1 11 (128785274858817) false = box19941_9_gram210_left := by decide +kernel

private def box19941_9_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram210_run0 0 0 1 11 (128785274858817) true).map Grid.toRows)
private def box19941_9_gram210_right : Option (Grid 12) := box19941_9_gram210_rightRows.map Grid.ofRows
private theorem box19941_9_gram210_right_eq : splitChild? row19941Orientation.signs box19941_9_gram210_run0 0 0 1 11 (128785274858817) true = box19941_9_gram210_right := by decide +kernel

private def box19941_9_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram210_left.bind (run row19941Orientation.signs 17 0x5362635265a7637575b4a65365326571632074baa375a5b475b4b754605254b150b1))).map Grid.toRows)
private def box19941_9_gram211_run0 : Option (Grid 12) := box19941_9_gram211_run0Rows.map Grid.ofRows
private theorem box19941_9_gram211_run0_eq : (box19941_9_gram210_left.bind (run row19941Orientation.signs 17 0x5362635265a7637575b4a65365326571632074baa375a5b475b4b754605254b150b1)) = box19941_9_gram211_run0 := by decide +kernel

private theorem box19941_9_gram211_run : box19941_9_gram210_left.bind (run row19941Orientation.signs 17 0x5362635265a7637575b4a65365326571632074baa375a5b475b4b754605254b150b1) = box19941_9_gram211_run0 :=
  box19941_9_gram211_run0_eq

def box19941_9_gram211 : Tree 12 := .close 17 0x5362635265a7637575b4a65365326571632074baa375a5b475b4b754605254b150b1
private theorem box19941_9_gram211_checked : box19941_9_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram210_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram211_run (by decide +kernel)

private def box19941_9_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram210_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_9_gram212_run0 : Option (Grid 12) := box19941_9_gram212_run0Rows.map Grid.ofRows
private theorem box19941_9_gram212_run0_eq : (box19941_9_gram210_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_9_gram212_run0 := by decide +kernel

private theorem box19941_9_gram212_run : box19941_9_gram210_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_9_gram212_run0 :=
  box19941_9_gram212_run0_eq

def box19941_9_gram212 : Tree 12 := .close 1 0xb031
private theorem box19941_9_gram212_checked : box19941_9_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram210_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram212_run (by decide +kernel)

def box19941_9_gram210 : Tree 12 := .split 7 0x74bab75474bab75475b4a35454b1 1 11 (128785274858817) box19941_9_gram211 box19941_9_gram212
private theorem box19941_9_gram210_checked : box19941_9_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram209_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram210_run box19941_9_gram210_left_eq box19941_9_gram210_right_eq box19941_9_gram211_checked box19941_9_gram212_checked

private def box19941_9_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram209_right.bind (run row19941Orientation.signs 32 0x653263b063203210b6a765a7a5b32153536260526532a3b765a775b4b674a67465b2b671b74164b074bab6a7a674b671b74174bab253b741b34174bab74174baa5b454b1))).map Grid.toRows)
private def box19941_9_gram213_run0 : Option (Grid 12) := box19941_9_gram213_run0Rows.map Grid.ofRows
private theorem box19941_9_gram213_run0_eq : (box19941_9_gram209_right.bind (run row19941Orientation.signs 32 0x653263b063203210b6a765a7a5b32153536260526532a3b765a775b4b674a67465b2b671b74164b074bab6a7a674b671b74174bab253b741b34174bab74174baa5b454b1)) = box19941_9_gram213_run0 := by decide +kernel

private def box19941_9_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram213_run0.bind (run row19941Orientation.signs 2 0x653263b0))).map Grid.toRows)
private def box19941_9_gram213_run32 : Option (Grid 12) := box19941_9_gram213_run32Rows.map Grid.ofRows
private theorem box19941_9_gram213_run32_eq : (box19941_9_gram213_run0.bind (run row19941Orientation.signs 2 0x653263b0)) = box19941_9_gram213_run32 := by decide +kernel

private theorem box19941_9_gram213_run : box19941_9_gram209_right.bind (run row19941Orientation.signs 34 0x653263b063203210b6a765a7a5b32153536260526532a3b765a775b4b674a67465b2b671b74164b074bab6a7a674b671b74174bab253b741b34174bab74174baa5b454b1) = box19941_9_gram213_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x653263b063203210b6a765a7a5b32153536260526532a3b765a775b4b674a67465b2b671b74164b074bab6a7a674b671b74174bab253b741b34174bab74174baa5b454b1 box19941_9_gram213_run0_eq (box19941_9_gram213_run32_eq)

def box19941_9_gram213 : Tree 12 := .close 34 0x653263b063203210b6a765a7a5b32153536260526532a3b765a775b4b674a67465b2b671b74164b074bab6a7a674b671b74174bab253b741b34174bab74174baa5b454b1
private theorem box19941_9_gram213_checked : box19941_9_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram209_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram213_run (by decide +kernel)

def box19941_9_gram209 : Tree 12 := .split 11 0xb073b34170b4b073435174ba70b454b1b051b341b731 4 11 (88640651402743) box19941_9_gram210 box19941_9_gram213
private theorem box19941_9_gram209_checked : box19941_9_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram208_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram209_run box19941_9_gram209_left_eq box19941_9_gram209_right_eq box19941_9_gram210_checked box19941_9_gram213_checked

private def box19941_9_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram208_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_9_gram214_run0 : Option (Grid 12) := box19941_9_gram214_run0Rows.map Grid.ofRows
private theorem box19941_9_gram214_run0_eq : (box19941_9_gram208_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_9_gram214_run0 := by decide +kernel

private theorem box19941_9_gram214_run : box19941_9_gram208_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_9_gram214_run0 :=
  box19941_9_gram214_run0_eq

def box19941_9_gram214 : Tree 12 := .close 1 0xb031
private theorem box19941_9_gram214_checked : box19941_9_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram208_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram214_run (by decide +kernel)

def box19941_9_gram208 : Tree 12 := .split 3 0x74bab251b731 1 11 (145531016060805) box19941_9_gram209 box19941_9_gram214
private theorem box19941_9_gram208_checked : box19941_9_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram198_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram208_run box19941_9_gram208_left_eq box19941_9_gram208_right_eq box19941_9_gram209_checked box19941_9_gram214_checked

def box19941_9_gram198 : Tree 12 := .split 0 0x0 4 11 (65241769148657) box19941_9_gram199 box19941_9_gram208
private theorem box19941_9_gram198_checked : box19941_9_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram197_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram198_run box19941_9_gram198_left_eq box19941_9_gram198_right_eq box19941_9_gram199_checked box19941_9_gram208_checked

private def box19941_9_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram197_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253))).map Grid.toRows)
private def box19941_9_gram215_run0 : Option (Grid 12) := box19941_9_gram215_run0Rows.map Grid.ofRows
private theorem box19941_9_gram215_run0_eq : (box19941_9_gram197_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253)) = box19941_9_gram215_run0 := by decide +kernel

private theorem box19941_9_gram215_run : box19941_9_gram197_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253) = box19941_9_gram215_run0 :=
  box19941_9_gram215_run0_eq

private def box19941_9_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram215_run0 0 0 1 11 (158837298165003) false).map Grid.toRows)
private def box19941_9_gram215_left : Option (Grid 12) := box19941_9_gram215_leftRows.map Grid.ofRows
private theorem box19941_9_gram215_left_eq : splitChild? row19941Orientation.signs box19941_9_gram215_run0 0 0 1 11 (158837298165003) false = box19941_9_gram215_left := by decide +kernel

private def box19941_9_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram215_run0 0 0 1 11 (158837298165003) true).map Grid.toRows)
private def box19941_9_gram215_right : Option (Grid 12) := box19941_9_gram215_rightRows.map Grid.ofRows
private theorem box19941_9_gram215_right_eq : splitChild? row19941Orientation.signs box19941_9_gram215_run0 0 0 1 11 (158837298165003) true = box19941_9_gram215_right := by decide +kernel

private def box19941_9_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram215_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_9_gram216_run0 : Option (Grid 12) := box19941_9_gram216_run0Rows.map Grid.ofRows
private theorem box19941_9_gram216_run0_eq : (box19941_9_gram215_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_9_gram216_run0 := by decide +kernel

private theorem box19941_9_gram216_run : box19941_9_gram215_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_9_gram216_run0 :=
  box19941_9_gram216_run0_eq

private def box19941_9_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram216_run0 0 0 4 11 (65241769148657) false).map Grid.toRows)
private def box19941_9_gram216_left : Option (Grid 12) := box19941_9_gram216_leftRows.map Grid.ofRows
private theorem box19941_9_gram216_left_eq : splitChild? row19941Orientation.signs box19941_9_gram216_run0 0 0 4 11 (65241769148657) false = box19941_9_gram216_left := by decide +kernel

private def box19941_9_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram216_run0 0 0 4 11 (65241769148657) true).map Grid.toRows)
private def box19941_9_gram216_right : Option (Grid 12) := box19941_9_gram216_rightRows.map Grid.ofRows
private theorem box19941_9_gram216_right_eq : splitChild? row19941Orientation.signs box19941_9_gram216_run0 0 0 4 11 (65241769148657) true = box19941_9_gram216_right := by decide +kernel

private def box19941_9_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram216_left.bind (run row19941Orientation.signs 32 0x32a6a675637575b4b754a5b3b7a3a653a2536532a3516520632054bab4a574a5a5b475b4a1b4b754b354a5b3b7a36052a351504154ba43bab4a574a5a5b4a5b354b37541a341743143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_9_gram217_run0 : Option (Grid 12) := box19941_9_gram217_run0Rows.map Grid.ofRows
private theorem box19941_9_gram217_run0_eq : (box19941_9_gram216_left.bind (run row19941Orientation.signs 32 0x32a6a675637575b4b754a5b3b7a3a653a2536532a3516520632054bab4a574a5a5b475b4a1b4b754b354a5b3b7a36052a351504154ba43bab4a574a5a5b4a5b354b37541a341743143ba43b5a1b454b1)) = box19941_9_gram217_run0 := by decide +kernel

private def box19941_9_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram217_run0.bind (run row19941Orientation.signs 8 0x32a6a675637575b4b754a5b3b7a3a653))).map Grid.toRows)
private def box19941_9_gram217_run32 : Option (Grid 12) := box19941_9_gram217_run32Rows.map Grid.ofRows
private theorem box19941_9_gram217_run32_eq : (box19941_9_gram217_run0.bind (run row19941Orientation.signs 8 0x32a6a675637575b4b754a5b3b7a3a653)) = box19941_9_gram217_run32 := by decide +kernel

private theorem box19941_9_gram217_run : box19941_9_gram216_left.bind (run row19941Orientation.signs 40 0x32a6a675637575b4b754a5b3b7a3a653a2536532a3516520632054bab4a574a5a5b475b4a1b4b754b354a5b3b7a36052a351504154ba43bab4a574a5a5b4a5b354b37541a341743143ba43b5a1b454b1) = box19941_9_gram217_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x32a6a675637575b4b754a5b3b7a3a653a2536532a3516520632054bab4a574a5a5b475b4a1b4b754b354a5b3b7a36052a351504154ba43bab4a574a5a5b4a5b354b37541a341743143ba43b5a1b454b1 box19941_9_gram217_run0_eq (box19941_9_gram217_run32_eq)

def box19941_9_gram217 : Tree 12 := .close 40 0x32a6a675637575b4b754a5b3b7a3a653a2536532a3516520632054bab4a574a5a5b475b4a1b4b754b354a5b3b7a36052a351504154ba43bab4a574a5a5b4a5b354b37541a341743143ba43b5a1b454b1
private theorem box19941_9_gram217_checked : box19941_9_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram216_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram217_run (by decide +kernel)

private theorem box19941_9_gram218_run : box19941_9_gram216_right.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram216_right :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram216_right

private def box19941_9_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram216_right 0 0 3 11 (-49789570389217) false).map Grid.toRows)
private def box19941_9_gram218_left : Option (Grid 12) := box19941_9_gram218_leftRows.map Grid.ofRows
private theorem box19941_9_gram218_left_eq : splitChild? row19941Orientation.signs box19941_9_gram216_right 0 0 3 11 (-49789570389217) false = box19941_9_gram218_left := by decide +kernel

private def box19941_9_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram216_right 0 0 3 11 (-49789570389217) true).map Grid.toRows)
private def box19941_9_gram218_right : Option (Grid 12) := box19941_9_gram218_rightRows.map Grid.ofRows
private theorem box19941_9_gram218_right_eq : splitChild? row19941Orientation.signs box19941_9_gram216_right 0 0 3 11 (-49789570389217) true = box19941_9_gram218_right := by decide +kernel

private theorem box19941_9_gram219_run : box19941_9_gram218_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram218_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram218_left

private def box19941_9_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram218_left 0 0 1 11 (135438415910916) false).map Grid.toRows)
private def box19941_9_gram219_left : Option (Grid 12) := box19941_9_gram219_leftRows.map Grid.ofRows
private theorem box19941_9_gram219_left_eq : splitChild? row19941Orientation.signs box19941_9_gram218_left 0 0 1 11 (135438415910916) false = box19941_9_gram219_left := by decide +kernel

private def box19941_9_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram218_left 0 0 1 11 (135438415910916) true).map Grid.toRows)
private def box19941_9_gram219_right : Option (Grid 12) := box19941_9_gram219_rightRows.map Grid.ofRows
private theorem box19941_9_gram219_right_eq : splitChild? row19941Orientation.signs box19941_9_gram218_left 0 0 1 11 (135438415910916) true = box19941_9_gram219_right := by decide +kernel

private def box19941_9_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram219_left.bind (run row19941Orientation.signs 32 0x5362635265a775b4a5b3a65365326320321074ba21b5a354a5b3b25360525021b7302130321021b5a354a5b3b2537081657143517541a341b72143b081b02130321021b5a5b4a1b454b1b051))).map Grid.toRows)
private def box19941_9_gram220_run0 : Option (Grid 12) := box19941_9_gram220_run0Rows.map Grid.ofRows
private theorem box19941_9_gram220_run0_eq : (box19941_9_gram219_left.bind (run row19941Orientation.signs 32 0x5362635265a775b4a5b3a65365326320321074ba21b5a354a5b3b25360525021b7302130321021b5a354a5b3b2537081657143517541a341b72143b081b02130321021b5a5b4a1b454b1b051)) = box19941_9_gram220_run0 := by decide +kernel

private def box19941_9_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram220_run0.bind (run row19941Orientation.signs 6 0x5362635265a775b4a5b3a653))).map Grid.toRows)
private def box19941_9_gram220_run32 : Option (Grid 12) := box19941_9_gram220_run32Rows.map Grid.ofRows
private theorem box19941_9_gram220_run32_eq : (box19941_9_gram220_run0.bind (run row19941Orientation.signs 6 0x5362635265a775b4a5b3a653)) = box19941_9_gram220_run32 := by decide +kernel

private theorem box19941_9_gram220_run : box19941_9_gram219_left.bind (run row19941Orientation.signs 38 0x5362635265a775b4a5b3a65365326320321074ba21b5a354a5b3b25360525021b7302130321021b5a354a5b3b2537081657143517541a341b72143b081b02130321021b5a5b4a1b454b1b051) = box19941_9_gram220_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x5362635265a775b4a5b3a65365326320321074ba21b5a354a5b3b25360525021b7302130321021b5a354a5b3b2537081657143517541a341b72143b081b02130321021b5a5b4a1b454b1b051 box19941_9_gram220_run0_eq (box19941_9_gram220_run32_eq)

def box19941_9_gram220 : Tree 12 := .close 38 0x5362635265a775b4a5b3a65365326320321074ba21b5a354a5b3b25360525021b7302130321021b5a354a5b3b2537081657143517541a341b72143b081b02130321021b5a5b4a1b454b1b051
private theorem box19941_9_gram220_checked : box19941_9_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram219_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram220_run (by decide +kernel)

private def box19941_9_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram219_right.bind (run row19941Orientation.signs 24 0x81b0b73074a570b4a5b3b08174a5a37575b4a5b37541a34143b081b0b73074baa5b4a1b454b1b0817081b051b73181b0))).map Grid.toRows)
private def box19941_9_gram221_run0 : Option (Grid 12) := box19941_9_gram221_run0Rows.map Grid.ofRows
private theorem box19941_9_gram221_run0_eq : (box19941_9_gram219_right.bind (run row19941Orientation.signs 24 0x81b0b73074a570b4a5b3b08174a5a37575b4a5b37541a34143b081b0b73074baa5b4a1b454b1b0817081b051b73181b0)) = box19941_9_gram221_run0 := by decide +kernel

private theorem box19941_9_gram221_run : box19941_9_gram219_right.bind (run row19941Orientation.signs 24 0x81b0b73074a570b4a5b3b08174a5a37575b4a5b37541a34143b081b0b73074baa5b4a1b454b1b0817081b051b73181b0) = box19941_9_gram221_run0 :=
  box19941_9_gram221_run0_eq

private def box19941_9_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram221_run0 0 0 4 11 (88640651402743) false).map Grid.toRows)
private def box19941_9_gram221_left : Option (Grid 12) := box19941_9_gram221_leftRows.map Grid.ofRows
private theorem box19941_9_gram221_left_eq : splitChild? row19941Orientation.signs box19941_9_gram221_run0 0 0 4 11 (88640651402743) false = box19941_9_gram221_left := by decide +kernel

private def box19941_9_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram221_run0 0 0 4 11 (88640651402743) true).map Grid.toRows)
private def box19941_9_gram221_right : Option (Grid 12) := box19941_9_gram221_rightRows.map Grid.ofRows
private theorem box19941_9_gram221_right_eq : splitChild? row19941Orientation.signs box19941_9_gram221_run0 0 0 4 11 (88640651402743) true = box19941_9_gram221_right := by decide +kernel

private def box19941_9_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram221_left.bind (run row19941Orientation.signs 12 0x30626352605265a775b4a6536532652074a550b454b1b041))).map Grid.toRows)
private def box19941_9_gram222_run0 : Option (Grid 12) := box19941_9_gram222_run0Rows.map Grid.ofRows
private theorem box19941_9_gram222_run0_eq : (box19941_9_gram221_left.bind (run row19941Orientation.signs 12 0x30626352605265a775b4a6536532652074a550b454b1b041)) = box19941_9_gram222_run0 := by decide +kernel

private theorem box19941_9_gram222_run : box19941_9_gram221_left.bind (run row19941Orientation.signs 12 0x30626352605265a775b4a6536532652074a550b454b1b041) = box19941_9_gram222_run0 :=
  box19941_9_gram222_run0_eq

def box19941_9_gram222 : Tree 12 := .close 12 0x30626352605265a775b4a6536532652074a550b454b1b041
private theorem box19941_9_gram222_checked : box19941_9_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram221_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram222_run (by decide +kernel)

private def box19941_9_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram221_right.bind (run row19941Orientation.signs 32 0x653263b0b630b6206320b6a765a76094a6749074b75490626052978192b0648065a775b4b974a6749174907487b3a5b390626052869197819081b34190415041403184b064b0612074ba43bab6a7a37575b4a6749174b754a5b392b3615360529781b6718671b741b3415041403164b074ba43ba93b8b6a7a375937575b495a491a4b974a974a674b75487b3a5b3b67195714351b741b341403174ba43baa37575b4a1b454b1))).map Grid.toRows)
private def box19941_9_gram223_run0 : Option (Grid 12) := box19941_9_gram223_run0Rows.map Grid.ofRows
private theorem box19941_9_gram223_run0_eq : (box19941_9_gram221_right.bind (run row19941Orientation.signs 32 0x653263b0b630b6206320b6a765a76094a6749074b75490626052978192b0648065a775b4b974a6749174907487b3a5b390626052869197819081b34190415041403184b064b0612074ba43bab6a7a37575b4a6749174b754a5b392b3615360529781b6718671b741b3415041403164b074ba43ba93b8b6a7a375937575b495a491a4b974a974a674b75487b3a5b3b67195714351b741b341403174ba43baa37575b4a1b454b1)) = box19941_9_gram223_run0 := by decide +kernel

private def box19941_9_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram223_run0.bind (run row19941Orientation.signs 32 0x653263b0b630b6206320b6a765a76094a6749074b75490626052978192b0648065a775b4b974a6749174907487b3a5b390626052869197819081b34190415041403184b064b0612074ba43bab6a7a37575b4a6749174b754a5b392b3615360529781b6718671))).map Grid.toRows)
private def box19941_9_gram223_run32 : Option (Grid 12) := box19941_9_gram223_run32Rows.map Grid.ofRows
private theorem box19941_9_gram223_run32_eq : (box19941_9_gram223_run0.bind (run row19941Orientation.signs 32 0x653263b0b630b6206320b6a765a76094a6749074b75490626052978192b0648065a775b4b974a6749174907487b3a5b390626052869197819081b34190415041403184b064b0612074ba43bab6a7a37575b4a6749174b754a5b392b3615360529781b6718671)) = box19941_9_gram223_run32 := by decide +kernel

private def box19941_9_gram223_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram223_run32.bind (run row19941Orientation.signs 19 0x653263b0b630b6206320b6a765a76094a6749074b75490626052978192b0648065a775b4b974))).map Grid.toRows)
private def box19941_9_gram223_run64 : Option (Grid 12) := box19941_9_gram223_run64Rows.map Grid.ofRows
private theorem box19941_9_gram223_run64_eq : (box19941_9_gram223_run32.bind (run row19941Orientation.signs 19 0x653263b0b630b6206320b6a765a76094a6749074b75490626052978192b0648065a775b4b974)) = box19941_9_gram223_run64 := by decide +kernel

private theorem box19941_9_gram223_run : box19941_9_gram221_right.bind (run row19941Orientation.signs 83 0x653263b0b630b6206320b6a765a76094a6749074b75490626052978192b0648065a775b4b974a6749174907487b3a5b390626052869197819081b34190415041403184b064b0612074ba43bab6a7a37575b4a6749174b754a5b392b3615360529781b6718671b741b3415041403164b074ba43ba93b8b6a7a375937575b495a491a4b974a974a674b75487b3a5b3b67195714351b741b341403174ba43baa37575b4a1b454b1) = box19941_9_gram223_run64 :=
  run_from_eq row19941Orientation.signs 32 51 0x653263b0b630b6206320b6a765a76094a6749074b75490626052978192b0648065a775b4b974a6749174907487b3a5b390626052869197819081b34190415041403184b064b0612074ba43bab6a7a37575b4a6749174b754a5b392b3615360529781b6718671b741b3415041403164b074ba43ba93b8b6a7a375937575b495a491a4b974a974a674b75487b3a5b3b67195714351b741b341403174ba43baa37575b4a1b454b1 box19941_9_gram223_run0_eq (run_from_eq row19941Orientation.signs 32 19 0x653263b0b630b6206320b6a765a76094a6749074b75490626052978192b0648065a775b4b974a6749174907487b3a5b390626052869197819081b34190415041403184b064b0612074ba43bab6a7a37575b4a6749174b754a5b392b3615360529781b6718671 box19941_9_gram223_run32_eq (box19941_9_gram223_run64_eq))

def box19941_9_gram223 : Tree 12 := .close 83 0x653263b0b630b6206320b6a765a76094a6749074b75490626052978192b0648065a775b4b974a6749174907487b3a5b390626052869197819081b34190415041403184b064b0612074ba43bab6a7a37575b4a6749174b754a5b392b3615360529781b6718671b741b3415041403164b074ba43ba93b8b6a7a375937575b495a491a4b974a974a674b75487b3a5b3b67195714351b741b341403174ba43baa37575b4a1b454b1
private theorem box19941_9_gram223_checked : box19941_9_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram221_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram223_run (by decide +kernel)

def box19941_9_gram221 : Tree 12 := .split 24 0x81b0b73074a570b4a5b3b08174a5a37575b4a5b37541a34143b081b0b73074baa5b4a1b454b1b0817081b051b73181b0 4 11 (88640651402743) box19941_9_gram222 box19941_9_gram223
private theorem box19941_9_gram221_checked : box19941_9_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram219_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram221_run box19941_9_gram221_left_eq box19941_9_gram221_right_eq box19941_9_gram222_checked box19941_9_gram223_checked

def box19941_9_gram219 : Tree 12 := .split 0 0x0 1 11 (135438415910916) box19941_9_gram220 box19941_9_gram221
private theorem box19941_9_gram219_checked : box19941_9_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram218_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram219_run box19941_9_gram219_left_eq box19941_9_gram219_right_eq box19941_9_gram220_checked box19941_9_gram221_checked

private def box19941_9_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram218_right.bind (run row19941Orientation.signs 14 0x60b363b260b2b6526532603232b065206320321021b5b683b083b253))).map Grid.toRows)
private def box19941_9_gram224_run0 : Option (Grid 12) := box19941_9_gram224_run0Rows.map Grid.ofRows
private theorem box19941_9_gram224_run0_eq : (box19941_9_gram218_right.bind (run row19941Orientation.signs 14 0x60b363b260b2b6526532603232b065206320321021b5b683b083b253)) = box19941_9_gram224_run0 := by decide +kernel

private theorem box19941_9_gram224_run : box19941_9_gram218_right.bind (run row19941Orientation.signs 14 0x60b363b260b2b6526532603232b065206320321021b5b683b083b253) = box19941_9_gram224_run0 :=
  box19941_9_gram224_run0_eq

def box19941_9_gram224 : Tree 12 := .close 14 0x60b363b260b2b6526532603232b065206320321021b5b683b083b253
private theorem box19941_9_gram224_checked : box19941_9_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram218_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram224_run (by decide +kernel)

def box19941_9_gram218 : Tree 12 := .split 0 0x0 3 11 (-49789570389217) box19941_9_gram219 box19941_9_gram224
private theorem box19941_9_gram218_checked : box19941_9_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram216_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram218_run box19941_9_gram218_left_eq box19941_9_gram218_right_eq box19941_9_gram219_checked box19941_9_gram224_checked

def box19941_9_gram216 : Tree 12 := .split 1 0xb051 4 11 (65241769148657) box19941_9_gram217 box19941_9_gram218
private theorem box19941_9_gram216_checked : box19941_9_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram215_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram216_run box19941_9_gram216_left_eq box19941_9_gram216_right_eq box19941_9_gram217_checked box19941_9_gram218_checked

private def box19941_9_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram215_right.bind (run row19941Orientation.signs 7 0xb081708181b0b671b051b041b731))).map Grid.toRows)
private def box19941_9_gram225_run0 : Option (Grid 12) := box19941_9_gram225_run0Rows.map Grid.ofRows
private theorem box19941_9_gram225_run0_eq : (box19941_9_gram215_right.bind (run row19941Orientation.signs 7 0xb081708181b0b671b051b041b731)) = box19941_9_gram225_run0 := by decide +kernel

private theorem box19941_9_gram225_run : box19941_9_gram215_right.bind (run row19941Orientation.signs 7 0xb081708181b0b671b051b041b731) = box19941_9_gram225_run0 :=
  box19941_9_gram225_run0_eq

private def box19941_9_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram225_run0 0 0 3 11 (-46798399595475) false).map Grid.toRows)
private def box19941_9_gram225_left : Option (Grid 12) := box19941_9_gram225_leftRows.map Grid.ofRows
private theorem box19941_9_gram225_left_eq : splitChild? row19941Orientation.signs box19941_9_gram225_run0 0 0 3 11 (-46798399595475) false = box19941_9_gram225_left := by decide +kernel

private def box19941_9_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram225_run0 0 0 3 11 (-46798399595475) true).map Grid.toRows)
private def box19941_9_gram225_right : Option (Grid 12) := box19941_9_gram225_rightRows.map Grid.ofRows
private theorem box19941_9_gram225_right_eq : splitChild? row19941Orientation.signs box19941_9_gram225_run0 0 0 3 11 (-46798399595475) true = box19941_9_gram225_right := by decide +kernel

private def box19941_9_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram225_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_9_gram226_run0 : Option (Grid 12) := box19941_9_gram226_run0Rows.map Grid.ofRows
private theorem box19941_9_gram226_run0_eq : (box19941_9_gram225_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_9_gram226_run0 := by decide +kernel

private theorem box19941_9_gram226_run : box19941_9_gram225_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_9_gram226_run0 :=
  box19941_9_gram226_run0_eq

def box19941_9_gram226 : Tree 12 := .close 1 0xb031
private theorem box19941_9_gram226_checked : box19941_9_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram225_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram226_run (by decide +kernel)

private def box19941_9_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram225_right.bind (run row19941Orientation.signs 16 0x706363b260b2b682b062638170818671821087b382b381b3b683b083b253b730))).map Grid.toRows)
private def box19941_9_gram227_run0 : Option (Grid 12) := box19941_9_gram227_run0Rows.map Grid.ofRows
private theorem box19941_9_gram227_run0_eq : (box19941_9_gram225_right.bind (run row19941Orientation.signs 16 0x706363b260b2b682b062638170818671821087b382b381b3b683b083b253b730)) = box19941_9_gram227_run0 := by decide +kernel

private theorem box19941_9_gram227_run : box19941_9_gram225_right.bind (run row19941Orientation.signs 16 0x706363b260b2b682b062638170818671821087b382b381b3b683b083b253b730) = box19941_9_gram227_run0 :=
  box19941_9_gram227_run0_eq

def box19941_9_gram227 : Tree 12 := .close 16 0x706363b260b2b682b062638170818671821087b382b381b3b683b083b253b730
private theorem box19941_9_gram227_checked : box19941_9_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram225_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram227_run (by decide +kernel)

def box19941_9_gram225 : Tree 12 := .split 7 0xb081708181b0b671b051b041b731 3 11 (-46798399595475) box19941_9_gram226 box19941_9_gram227
private theorem box19941_9_gram225_checked : box19941_9_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram215_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram225_run box19941_9_gram225_left_eq box19941_9_gram225_right_eq box19941_9_gram226_checked box19941_9_gram227_checked

def box19941_9_gram215 : Tree 12 := .split 3 0xa2b5b083b253 1 11 (158837298165003) box19941_9_gram216 box19941_9_gram225
private theorem box19941_9_gram215_checked : box19941_9_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram197_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram215_run box19941_9_gram215_left_eq box19941_9_gram215_right_eq box19941_9_gram216_checked box19941_9_gram225_checked

def box19941_9_gram197 : Tree 12 := .split 0 0x0 3 11 (-81135136137950) box19941_9_gram198 box19941_9_gram215
private theorem box19941_9_gram197_checked : box19941_9_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram196_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram197_run box19941_9_gram197_left_eq box19941_9_gram197_right_eq box19941_9_gram198_checked box19941_9_gram215_checked

private theorem box19941_9_gram228_run : box19941_9_gram196_right.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram196_right :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram196_right

private def box19941_9_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram196_right 0 0 3 11 (-81135136137950) false).map Grid.toRows)
private def box19941_9_gram228_left : Option (Grid 12) := box19941_9_gram228_leftRows.map Grid.ofRows
private theorem box19941_9_gram228_left_eq : splitChild? row19941Orientation.signs box19941_9_gram196_right 0 0 3 11 (-81135136137950) false = box19941_9_gram228_left := by decide +kernel

private def box19941_9_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram196_right 0 0 3 11 (-81135136137950) true).map Grid.toRows)
private def box19941_9_gram228_right : Option (Grid 12) := box19941_9_gram228_rightRows.map Grid.ofRows
private theorem box19941_9_gram228_right_eq : splitChild? row19941Orientation.signs box19941_9_gram196_right 0 0 3 11 (-81135136137950) true = box19941_9_gram228_right := by decide +kernel

private def box19941_9_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram228_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731))).map Grid.toRows)
private def box19941_9_gram229_run0 : Option (Grid 12) := box19941_9_gram229_run0Rows.map Grid.ofRows
private theorem box19941_9_gram229_run0_eq : (box19941_9_gram228_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731)) = box19941_9_gram229_run0 := by decide +kernel

private theorem box19941_9_gram229_run : box19941_9_gram228_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731) = box19941_9_gram229_run0 :=
  box19941_9_gram229_run0_eq

private def box19941_9_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram229_run0 0 0 4 11 (158837298165003) false).map Grid.toRows)
private def box19941_9_gram229_left : Option (Grid 12) := box19941_9_gram229_leftRows.map Grid.ofRows
private theorem box19941_9_gram229_left_eq : splitChild? row19941Orientation.signs box19941_9_gram229_run0 0 0 4 11 (158837298165003) false = box19941_9_gram229_left := by decide +kernel

private def box19941_9_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram229_run0 0 0 4 11 (158837298165003) true).map Grid.toRows)
private def box19941_9_gram229_right : Option (Grid 12) := box19941_9_gram229_rightRows.map Grid.ofRows
private theorem box19941_9_gram229_right_eq : splitChild? row19941Orientation.signs box19941_9_gram229_run0 0 0 4 11 (158837298165003) true = box19941_9_gram229_right := by decide +kernel

private def box19941_9_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram229_left.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_9_gram230_run0 : Option (Grid 12) := box19941_9_gram230_run0Rows.map Grid.ofRows
private theorem box19941_9_gram230_run0_eq : (box19941_9_gram229_left.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_9_gram230_run0 := by decide +kernel

private theorem box19941_9_gram230_run : box19941_9_gram229_left.bind (run row19941Orientation.signs 1 0x74ba) = box19941_9_gram230_run0 :=
  box19941_9_gram230_run0_eq

private def box19941_9_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram230_run0 0 0 1 11 (147297057649133) false).map Grid.toRows)
private def box19941_9_gram230_left : Option (Grid 12) := box19941_9_gram230_leftRows.map Grid.ofRows
private theorem box19941_9_gram230_left_eq : splitChild? row19941Orientation.signs box19941_9_gram230_run0 0 0 1 11 (147297057649133) false = box19941_9_gram230_left := by decide +kernel

private def box19941_9_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram230_run0 0 0 1 11 (147297057649133) true).map Grid.toRows)
private def box19941_9_gram230_right : Option (Grid 12) := box19941_9_gram230_rightRows.map Grid.ofRows
private theorem box19941_9_gram230_right_eq : splitChild? row19941Orientation.signs box19941_9_gram230_run0 0 0 1 11 (147297057649133) true = box19941_9_gram230_right := by decide +kernel

private def box19941_9_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram230_left.bind (run row19941Orientation.signs 32 0x7192729197619261726121306120321061b960b9b6a7219661b4b7a4b974a67491749074906264b192b1b69190819761b741904174bab6a764a7b7a46194b974a6749174b74174ba64a797b4b7a491a4a974a174b74174bab251b051b741))).map Grid.toRows)
private def box19941_9_gram231_run0 : Option (Grid 12) := box19941_9_gram231_run0Rows.map Grid.ofRows
private theorem box19941_9_gram231_run0_eq : (box19941_9_gram230_left.bind (run row19941Orientation.signs 32 0x7192729197619261726121306120321061b960b9b6a7219661b4b7a4b974a67491749074906264b192b1b69190819761b741904174bab6a764a7b7a46194b974a6749174b74174ba64a797b4b7a491a4a974a174b74174bab251b051b741)) = box19941_9_gram231_run0 := by decide +kernel

private def box19941_9_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram231_run0.bind (run row19941Orientation.signs 15 0x7192729197619261726121306120321061b960b9b6a7219661b4b7a4b974))).map Grid.toRows)
private def box19941_9_gram231_run32 : Option (Grid 12) := box19941_9_gram231_run32Rows.map Grid.ofRows
private theorem box19941_9_gram231_run32_eq : (box19941_9_gram231_run0.bind (run row19941Orientation.signs 15 0x7192729197619261726121306120321061b960b9b6a7219661b4b7a4b974)) = box19941_9_gram231_run32 := by decide +kernel

private theorem box19941_9_gram231_run : box19941_9_gram230_left.bind (run row19941Orientation.signs 47 0x7192729197619261726121306120321061b960b9b6a7219661b4b7a4b974a67491749074906264b192b1b69190819761b741904174bab6a764a7b7a46194b974a6749174b74174ba64a797b4b7a491a4a974a174b74174bab251b051b741) = box19941_9_gram231_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x7192729197619261726121306120321061b960b9b6a7219661b4b7a4b974a67491749074906264b192b1b69190819761b741904174bab6a764a7b7a46194b974a6749174b74174ba64a797b4b7a491a4a974a174b74174bab251b051b741 box19941_9_gram231_run0_eq (box19941_9_gram231_run32_eq)

def box19941_9_gram231 : Tree 12 := .close 47 0x7192729197619261726121306120321061b960b9b6a7219661b4b7a4b974a67491749074906264b192b1b69190819761b741904174bab6a764a7b7a46194b974a6749174b74174ba64a797b4b7a491a4a974a174b74174bab251b051b741
private theorem box19941_9_gram231_checked : box19941_9_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram230_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram231_run (by decide +kernel)

private def box19941_9_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram230_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_9_gram232_run0 : Option (Grid 12) := box19941_9_gram232_run0Rows.map Grid.ofRows
private theorem box19941_9_gram232_run0_eq : (box19941_9_gram230_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_9_gram232_run0 := by decide +kernel

private theorem box19941_9_gram232_run : box19941_9_gram230_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_9_gram232_run0 :=
  box19941_9_gram232_run0_eq

def box19941_9_gram232 : Tree 12 := .close 1 0xb031
private theorem box19941_9_gram232_checked : box19941_9_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram230_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram232_run (by decide +kernel)

def box19941_9_gram230 : Tree 12 := .split 1 0x74ba 1 11 (147297057649133) box19941_9_gram231 box19941_9_gram232
private theorem box19941_9_gram230_checked : box19941_9_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram229_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram230_run box19941_9_gram230_left_eq box19941_9_gram230_right_eq box19941_9_gram231_checked box19941_9_gram232_checked

private def box19941_9_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram229_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0))).map Grid.toRows)
private def box19941_9_gram233_run0 : Option (Grid 12) := box19941_9_gram233_run0Rows.map Grid.ofRows
private theorem box19941_9_gram233_run0_eq : (box19941_9_gram229_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0)) = box19941_9_gram233_run0 := by decide +kernel

private theorem box19941_9_gram233_run : box19941_9_gram229_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0) = box19941_9_gram233_run0 :=
  box19941_9_gram233_run0_eq

def box19941_9_gram233 : Tree 12 := .close 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0
private theorem box19941_9_gram233_checked : box19941_9_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram229_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram233_run (by decide +kernel)

def box19941_9_gram229 : Tree 12 := .split 4 0xb05174ba81b3b731 4 11 (158837298165003) box19941_9_gram230 box19941_9_gram233
private theorem box19941_9_gram229_checked : box19941_9_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram228_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram229_run box19941_9_gram229_left_eq box19941_9_gram229_right_eq box19941_9_gram230_checked box19941_9_gram233_checked

private def box19941_9_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram228_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_9_gram234_run0 : Option (Grid 12) := box19941_9_gram234_run0Rows.map Grid.ofRows
private theorem box19941_9_gram234_run0_eq : (box19941_9_gram228_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_9_gram234_run0 := by decide +kernel

private theorem box19941_9_gram234_run : box19941_9_gram228_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_9_gram234_run0 :=
  box19941_9_gram234_run0_eq

private def box19941_9_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram234_run0 0 0 1 11 (158837298165003) false).map Grid.toRows)
private def box19941_9_gram234_left : Option (Grid 12) := box19941_9_gram234_leftRows.map Grid.ofRows
private theorem box19941_9_gram234_left_eq : splitChild? row19941Orientation.signs box19941_9_gram234_run0 0 0 1 11 (158837298165003) false = box19941_9_gram234_left := by decide +kernel

private def box19941_9_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram234_run0 0 0 1 11 (158837298165003) true).map Grid.toRows)
private def box19941_9_gram234_right : Option (Grid 12) := box19941_9_gram234_rightRows.map Grid.ofRows
private theorem box19941_9_gram234_right_eq : splitChild? row19941Orientation.signs box19941_9_gram234_run0 0 0 1 11 (158837298165003) true = box19941_9_gram234_right := by decide +kernel

private def box19941_9_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram234_left.bind (run row19941Orientation.signs 4 0x81b074bab051b721))).map Grid.toRows)
private def box19941_9_gram235_run0 : Option (Grid 12) := box19941_9_gram235_run0Rows.map Grid.ofRows
private theorem box19941_9_gram235_run0_eq : (box19941_9_gram234_left.bind (run row19941Orientation.signs 4 0x81b074bab051b721)) = box19941_9_gram235_run0 := by decide +kernel

private theorem box19941_9_gram235_run : box19941_9_gram234_left.bind (run row19941Orientation.signs 4 0x81b074bab051b721) = box19941_9_gram235_run0 :=
  box19941_9_gram235_run0_eq

private def box19941_9_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram235_run0 0 0 4 11 (158837298165003) false).map Grid.toRows)
private def box19941_9_gram235_left : Option (Grid 12) := box19941_9_gram235_leftRows.map Grid.ofRows
private theorem box19941_9_gram235_left_eq : splitChild? row19941Orientation.signs box19941_9_gram235_run0 0 0 4 11 (158837298165003) false = box19941_9_gram235_left := by decide +kernel

private def box19941_9_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram235_run0 0 0 4 11 (158837298165003) true).map Grid.toRows)
private def box19941_9_gram235_right : Option (Grid 12) := box19941_9_gram235_rightRows.map Grid.ofRows
private theorem box19941_9_gram235_right_eq : splitChild? row19941Orientation.signs box19941_9_gram235_run0 0 0 4 11 (158837298165003) true = box19941_9_gram235_right := by decide +kernel

private def box19941_9_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram235_left.bind (run row19941Orientation.signs 32 0xb362b6326391b291213093103210b6a72196b7a46194b974a6749174907490b290626152653292b16391b7419041973174ba93b864a7b7a46194b97491749783b74174ba93b864a791a4b974a974a17487b3b74174bab74174bab74174bab741))).map Grid.toRows)
private def box19941_9_gram236_run0 : Option (Grid 12) := box19941_9_gram236_run0Rows.map Grid.ofRows
private theorem box19941_9_gram236_run0_eq : (box19941_9_gram235_left.bind (run row19941Orientation.signs 32 0xb362b6326391b291213093103210b6a72196b7a46194b974a6749174907490b290626152653292b16391b7419041973174ba93b864a7b7a46194b97491749783b74174ba93b864a791a4b974a974a17487b3b74174bab74174bab74174bab741)) = box19941_9_gram236_run0 := by decide +kernel

private def box19941_9_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram236_run0.bind (run row19941Orientation.signs 16 0xb362b6326391b291213093103210b6a72196b7a46194b974a6749174907490b2))).map Grid.toRows)
private def box19941_9_gram236_run32 : Option (Grid 12) := box19941_9_gram236_run32Rows.map Grid.ofRows
private theorem box19941_9_gram236_run32_eq : (box19941_9_gram236_run0.bind (run row19941Orientation.signs 16 0xb362b6326391b291213093103210b6a72196b7a46194b974a6749174907490b2)) = box19941_9_gram236_run32 := by decide +kernel

private theorem box19941_9_gram236_run : box19941_9_gram235_left.bind (run row19941Orientation.signs 48 0xb362b6326391b291213093103210b6a72196b7a46194b974a6749174907490b290626152653292b16391b7419041973174ba93b864a7b7a46194b97491749783b74174ba93b864a791a4b974a974a17487b3b74174bab74174bab74174bab741) = box19941_9_gram236_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0xb362b6326391b291213093103210b6a72196b7a46194b974a6749174907490b290626152653292b16391b7419041973174ba93b864a7b7a46194b97491749783b74174ba93b864a791a4b974a974a17487b3b74174bab74174bab74174bab741 box19941_9_gram236_run0_eq (box19941_9_gram236_run32_eq)

def box19941_9_gram236 : Tree 12 := .close 48 0xb362b6326391b291213093103210b6a72196b7a46194b974a6749174907490b290626152653292b16391b7419041973174ba93b864a7b7a46194b97491749783b74174ba93b864a791a4b974a974a17487b3b74174bab74174bab74174bab741
private theorem box19941_9_gram236_checked : box19941_9_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram235_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram236_run (by decide +kernel)

private def box19941_9_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram235_right.bind (run row19941Orientation.signs 15 0x91b8b194b97491749783b741874174bab7a493b2b74174bab9a4b74184b0))).map Grid.toRows)
private def box19941_9_gram237_run0 : Option (Grid 12) := box19941_9_gram237_run0Rows.map Grid.ofRows
private theorem box19941_9_gram237_run0_eq : (box19941_9_gram235_right.bind (run row19941Orientation.signs 15 0x91b8b194b97491749783b741874174bab7a493b2b74174bab9a4b74184b0)) = box19941_9_gram237_run0 := by decide +kernel

private theorem box19941_9_gram237_run : box19941_9_gram235_right.bind (run row19941Orientation.signs 15 0x91b8b194b97491749783b741874174bab7a493b2b74174bab9a4b74184b0) = box19941_9_gram237_run0 :=
  box19941_9_gram237_run0_eq

def box19941_9_gram237 : Tree 12 := .close 15 0x91b8b194b97491749783b741874174bab7a493b2b74174bab9a4b74184b0
private theorem box19941_9_gram237_checked : box19941_9_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram235_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram237_run (by decide +kernel)

def box19941_9_gram235 : Tree 12 := .split 4 0x81b074bab051b721 4 11 (158837298165003) box19941_9_gram236 box19941_9_gram237
private theorem box19941_9_gram235_checked : box19941_9_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram234_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram235_run box19941_9_gram235_left_eq box19941_9_gram235_right_eq box19941_9_gram236_checked box19941_9_gram237_checked

private def box19941_9_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram234_right.bind (run row19941Orientation.signs 12 0xb73074bab081708181b2821082b381b3b253b351b051b731))).map Grid.toRows)
private def box19941_9_gram238_run0 : Option (Grid 12) := box19941_9_gram238_run0Rows.map Grid.ofRows
private theorem box19941_9_gram238_run0_eq : (box19941_9_gram234_right.bind (run row19941Orientation.signs 12 0xb73074bab081708181b2821082b381b3b253b351b051b731)) = box19941_9_gram238_run0 := by decide +kernel

private theorem box19941_9_gram238_run : box19941_9_gram234_right.bind (run row19941Orientation.signs 12 0xb73074bab081708181b2821082b381b3b253b351b051b731) = box19941_9_gram238_run0 :=
  box19941_9_gram238_run0_eq

private def box19941_9_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram238_run0 0 0 4 11 (158837298165003) false).map Grid.toRows)
private def box19941_9_gram238_left : Option (Grid 12) := box19941_9_gram238_leftRows.map Grid.ofRows
private theorem box19941_9_gram238_left_eq : splitChild? row19941Orientation.signs box19941_9_gram238_run0 0 0 4 11 (158837298165003) false = box19941_9_gram238_left := by decide +kernel

private def box19941_9_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram238_run0 0 0 4 11 (158837298165003) true).map Grid.toRows)
private def box19941_9_gram238_right : Option (Grid 12) := box19941_9_gram238_rightRows.map Grid.ofRows
private theorem box19941_9_gram238_right_eq : splitChild? row19941Orientation.signs box19941_9_gram238_run0 0 0 4 11 (158837298165003) true = box19941_9_gram238_right := by decide +kernel

private def box19941_9_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram238_left.bind (run row19941Orientation.signs 2 0x70818731))).map Grid.toRows)
private def box19941_9_gram239_run0 : Option (Grid 12) := box19941_9_gram239_run0Rows.map Grid.ofRows
private theorem box19941_9_gram239_run0_eq : (box19941_9_gram238_left.bind (run row19941Orientation.signs 2 0x70818731)) = box19941_9_gram239_run0 := by decide +kernel

private theorem box19941_9_gram239_run : box19941_9_gram238_left.bind (run row19941Orientation.signs 2 0x70818731) = box19941_9_gram239_run0 :=
  box19941_9_gram239_run0_eq

private def box19941_9_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram239_run0 0 0 3 11 (-42213772010100) false).map Grid.toRows)
private def box19941_9_gram239_left : Option (Grid 12) := box19941_9_gram239_leftRows.map Grid.ofRows
private theorem box19941_9_gram239_left_eq : splitChild? row19941Orientation.signs box19941_9_gram239_run0 0 0 3 11 (-42213772010100) false = box19941_9_gram239_left := by decide +kernel

private def box19941_9_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram239_run0 0 0 3 11 (-42213772010100) true).map Grid.toRows)
private def box19941_9_gram239_right : Option (Grid 12) := box19941_9_gram239_rightRows.map Grid.ofRows
private theorem box19941_9_gram239_right_eq : splitChild? row19941Orientation.signs box19941_9_gram239_run0 0 0 3 11 (-42213772010100) true = box19941_9_gram239_right := by decide +kernel

private def box19941_9_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram239_left.bind (run row19941Orientation.signs 1 0xb531))).map Grid.toRows)
private def box19941_9_gram240_run0 : Option (Grid 12) := box19941_9_gram240_run0Rows.map Grid.ofRows
private theorem box19941_9_gram240_run0_eq : (box19941_9_gram239_left.bind (run row19941Orientation.signs 1 0xb531)) = box19941_9_gram240_run0 := by decide +kernel

private theorem box19941_9_gram240_run : box19941_9_gram239_left.bind (run row19941Orientation.signs 1 0xb531) = box19941_9_gram240_run0 :=
  box19941_9_gram240_run0_eq

def box19941_9_gram240 : Tree 12 := .close 1 0xb531
private theorem box19941_9_gram240_checked : box19941_9_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram239_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram240_run (by decide +kernel)

private def box19941_9_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram239_right.bind (run row19941Orientation.signs 14 0x615363b2b6826182638186712180821087b382b381b3b683b253b730))).map Grid.toRows)
private def box19941_9_gram241_run0 : Option (Grid 12) := box19941_9_gram241_run0Rows.map Grid.ofRows
private theorem box19941_9_gram241_run0_eq : (box19941_9_gram239_right.bind (run row19941Orientation.signs 14 0x615363b2b6826182638186712180821087b382b381b3b683b253b730)) = box19941_9_gram241_run0 := by decide +kernel

private theorem box19941_9_gram241_run : box19941_9_gram239_right.bind (run row19941Orientation.signs 14 0x615363b2b6826182638186712180821087b382b381b3b683b253b730) = box19941_9_gram241_run0 :=
  box19941_9_gram241_run0_eq

def box19941_9_gram241 : Tree 12 := .close 14 0x615363b2b6826182638186712180821087b382b381b3b683b253b730
private theorem box19941_9_gram241_checked : box19941_9_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram239_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram241_run (by decide +kernel)

def box19941_9_gram239 : Tree 12 := .split 2 0x70818731 3 11 (-42213772010100) box19941_9_gram240 box19941_9_gram241
private theorem box19941_9_gram239_checked : box19941_9_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram238_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram239_run box19941_9_gram239_left_eq box19941_9_gram239_right_eq box19941_9_gram240_checked box19941_9_gram241_checked

private def box19941_9_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram238_right.bind (run row19941Orientation.signs 19 0x41b88497879497848471874184b074bab7a474814081874184b0b73074ba70814081874184b0))).map Grid.toRows)
private def box19941_9_gram242_run0 : Option (Grid 12) := box19941_9_gram242_run0Rows.map Grid.ofRows
private theorem box19941_9_gram242_run0_eq : (box19941_9_gram238_right.bind (run row19941Orientation.signs 19 0x41b88497879497848471874184b074bab7a474814081874184b0b73074ba70814081874184b0)) = box19941_9_gram242_run0 := by decide +kernel

private theorem box19941_9_gram242_run : box19941_9_gram238_right.bind (run row19941Orientation.signs 19 0x41b88497879497848471874184b074bab7a474814081874184b0b73074ba70814081874184b0) = box19941_9_gram242_run0 :=
  box19941_9_gram242_run0_eq

def box19941_9_gram242 : Tree 12 := .close 19 0x41b88497879497848471874184b074bab7a474814081874184b0b73074ba70814081874184b0
private theorem box19941_9_gram242_checked : box19941_9_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram238_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram242_run (by decide +kernel)

def box19941_9_gram238 : Tree 12 := .split 12 0xb73074bab081708181b2821082b381b3b253b351b051b731 4 11 (158837298165003) box19941_9_gram239 box19941_9_gram242
private theorem box19941_9_gram238_checked : box19941_9_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram234_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram238_run box19941_9_gram238_left_eq box19941_9_gram238_right_eq box19941_9_gram239_checked box19941_9_gram242_checked

def box19941_9_gram234 : Tree 12 := .split 2 0xb083b253 1 11 (158837298165003) box19941_9_gram235 box19941_9_gram238
private theorem box19941_9_gram234_checked : box19941_9_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram228_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram234_run box19941_9_gram234_left_eq box19941_9_gram234_right_eq box19941_9_gram235_checked box19941_9_gram238_checked

def box19941_9_gram228 : Tree 12 := .split 0 0x0 3 11 (-81135136137950) box19941_9_gram229 box19941_9_gram234
private theorem box19941_9_gram228_checked : box19941_9_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram196_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram228_run box19941_9_gram228_left_eq box19941_9_gram228_right_eq box19941_9_gram229_checked box19941_9_gram234_checked

def box19941_9_gram196 : Tree 12 := .split 23 0x63206120605275326032502182302130321072536153215321303210215321303210215332102153b35121303210 4 11 (112039533656830) box19941_9_gram197 box19941_9_gram228
theorem box19941_9_gram196_checked : box19941_9_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram196_run box19941_9_gram196_left_eq box19941_9_gram196_right_eq box19941_9_gram197_checked box19941_9_gram228_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
