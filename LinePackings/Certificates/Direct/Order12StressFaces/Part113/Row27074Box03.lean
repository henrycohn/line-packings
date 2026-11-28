module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27074 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27074_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27074Pattern row27074Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27074_3_start : Option (Grid 12) := box27074_3_startRows.map Grid.ofRows
private theorem box27074_3_start_eq : (some (angleStart row27074Pattern row27074Cuts (204896190859312, 205265626766245))) = box27074_3_start := by decide +kernel

private def box27074_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_start.bind (run row27074Orientation.signs 7 0xa253321050212150a04390415021))).map Grid.toRows)
private def box27074_3_gram0_run0 : Option (Grid 12) := box27074_3_gram0_run0Rows.map Grid.ofRows
private theorem box27074_3_gram0_run0_eq : (box27074_3_start.bind (run row27074Orientation.signs 7 0xa253321050212150a04390415021)) = box27074_3_gram0_run0 := by decide +kernel

private theorem box27074_3_gram0_run : box27074_3_start.bind (run row27074Orientation.signs 7 0xa253321050212150a04390415021) = box27074_3_gram0_run0 :=
  box27074_3_gram0_run0_eq

private def box27074_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram0_run0 0 0 0 7 (111046945961443) false).map Grid.toRows)
private def box27074_3_gram0_left : Option (Grid 12) := box27074_3_gram0_leftRows.map Grid.ofRows
private theorem box27074_3_gram0_left_eq : splitChild? row27074Orientation.signs box27074_3_gram0_run0 0 0 0 7 (111046945961443) false = box27074_3_gram0_left := by decide +kernel

private def box27074_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram0_run0 0 0 0 7 (111046945961443) true).map Grid.toRows)
private def box27074_3_gram0_right : Option (Grid 12) := box27074_3_gram0_rightRows.map Grid.ofRows
private theorem box27074_3_gram0_right_eq : splitChild? row27074Orientation.signs box27074_3_gram0_run0 0 0 0 7 (111046945961443) true = box27074_3_gram0_right := by decide +kernel

private theorem box27074_3_gram1_run : box27074_3_gram0_left.bind (run row27074Orientation.signs 0 0x0) = box27074_3_gram0_left :=
  run_from_zero row27074Orientation.signs 0 box27074_3_gram0_left

private def box27074_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram0_left 0 0 4 7 (-111046945961444) false).map Grid.toRows)
private def box27074_3_gram1_left : Option (Grid 12) := box27074_3_gram1_leftRows.map Grid.ofRows
private theorem box27074_3_gram1_left_eq : splitChild? row27074Orientation.signs box27074_3_gram0_left 0 0 4 7 (-111046945961444) false = box27074_3_gram1_left := by decide +kernel

private def box27074_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram0_left 0 0 4 7 (-111046945961444) true).map Grid.toRows)
private def box27074_3_gram1_right : Option (Grid 12) := box27074_3_gram1_rightRows.map Grid.ofRows
private theorem box27074_3_gram1_right_eq : splitChild? row27074Orientation.signs box27074_3_gram0_left 0 0 4 7 (-111046945961444) true = box27074_3_gram1_right := by decide +kernel

private theorem box27074_3_gram2_run : box27074_3_gram1_left.bind (run row27074Orientation.signs 0 0x0) = box27074_3_gram1_left :=
  run_from_zero row27074Orientation.signs 0 box27074_3_gram1_left

private def box27074_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram1_left 0 0 0 7 (63937605559042) false).map Grid.toRows)
private def box27074_3_gram2_left : Option (Grid 12) := box27074_3_gram2_leftRows.map Grid.ofRows
private theorem box27074_3_gram2_left_eq : splitChild? row27074Orientation.signs box27074_3_gram1_left 0 0 0 7 (63937605559042) false = box27074_3_gram2_left := by decide +kernel

private def box27074_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram1_left 0 0 0 7 (63937605559042) true).map Grid.toRows)
private def box27074_3_gram2_right : Option (Grid 12) := box27074_3_gram2_rightRows.map Grid.ofRows
private theorem box27074_3_gram2_right_eq : splitChild? row27074Orientation.signs box27074_3_gram1_left 0 0 0 7 (63937605559042) true = box27074_3_gram2_right := by decide +kernel

private def box27074_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram2_left.bind (run row27074Orientation.signs 22 0xa053a043a372a0725021a570734032404230213042a732a770a4a074a5735073a07242314270327073407430))).map Grid.toRows)
private def box27074_3_gram3_run0 : Option (Grid 12) := box27074_3_gram3_run0Rows.map Grid.ofRows
private theorem box27074_3_gram3_run0_eq : (box27074_3_gram2_left.bind (run row27074Orientation.signs 22 0xa053a043a372a0725021a570734032404230213042a732a770a4a074a5735073a07242314270327073407430)) = box27074_3_gram3_run0 := by decide +kernel

private theorem box27074_3_gram3_run : box27074_3_gram2_left.bind (run row27074Orientation.signs 22 0xa053a043a372a0725021a570734032404230213042a732a770a4a074a5735073a07242314270327073407430) = box27074_3_gram3_run0 :=
  box27074_3_gram3_run0_eq

def box27074_3_gram3 : Tree 12 := .close 22 0xa053a043a372a0725021a570734032404230213042a732a770a4a074a5735073a07242314270327073407430
private theorem box27074_3_gram3_checked : box27074_3_gram3.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27074_3_gram3_run (by decide +kernel)

private def box27074_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram2_right.bind (run row27074Orientation.signs 6 0x7430732032a770a4a0727340))).map Grid.toRows)
private def box27074_3_gram4_run0 : Option (Grid 12) := box27074_3_gram4_run0Rows.map Grid.ofRows
private theorem box27074_3_gram4_run0_eq : (box27074_3_gram2_right.bind (run row27074Orientation.signs 6 0x7430732032a770a4a0727340)) = box27074_3_gram4_run0 := by decide +kernel

private theorem box27074_3_gram4_run : box27074_3_gram2_right.bind (run row27074Orientation.signs 6 0x7430732032a770a4a0727340) = box27074_3_gram4_run0 :=
  box27074_3_gram4_run0_eq

def box27074_3_gram4 : Tree 12 := .close 6 0x7430732032a770a4a0727340
private theorem box27074_3_gram4_checked : box27074_3_gram4.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box27074_3_gram4_run (by decide +kernel)

def box27074_3_gram2 : Tree 12 := .split 0 0x0 0 7 (63937605559042) box27074_3_gram3 box27074_3_gram4
private theorem box27074_3_gram2_checked : box27074_3_gram2.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27074_3_gram2_run box27074_3_gram2_left_eq box27074_3_gram2_right_eq box27074_3_gram3_checked box27074_3_gram4_checked

private theorem box27074_3_gram5_run : box27074_3_gram1_right.bind (run row27074Orientation.signs 0 0x0) = box27074_3_gram1_right :=
  run_from_zero row27074Orientation.signs 0 box27074_3_gram1_right

private def box27074_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram1_right 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box27074_3_gram5_left : Option (Grid 12) := box27074_3_gram5_leftRows.map Grid.ofRows
private theorem box27074_3_gram5_left_eq : splitChild? row27074Orientation.signs box27074_3_gram1_right 0 0 4 7 (-63937605559043) false = box27074_3_gram5_left := by decide +kernel

private def box27074_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram1_right 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box27074_3_gram5_right : Option (Grid 12) := box27074_3_gram5_rightRows.map Grid.ofRows
private theorem box27074_3_gram5_right_eq : splitChild? row27074Orientation.signs box27074_3_gram1_right 0 0 4 7 (-63937605559043) true = box27074_3_gram5_right := by decide +kernel

private def box27074_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram5_left.bind (run row27074Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box27074_3_gram6_run0 : Option (Grid 12) := box27074_3_gram6_run0Rows.map Grid.ofRows
private theorem box27074_3_gram6_run0_eq : (box27074_3_gram5_left.bind (run row27074Orientation.signs 1 0x42a7)) = box27074_3_gram6_run0 := by decide +kernel

private theorem box27074_3_gram6_run : box27074_3_gram5_left.bind (run row27074Orientation.signs 1 0x42a7) = box27074_3_gram6_run0 :=
  box27074_3_gram6_run0_eq

private def box27074_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram6_run0 0 0 0 7 (63937605559042) false).map Grid.toRows)
private def box27074_3_gram6_left : Option (Grid 12) := box27074_3_gram6_leftRows.map Grid.ofRows
private theorem box27074_3_gram6_left_eq : splitChild? row27074Orientation.signs box27074_3_gram6_run0 0 0 0 7 (63937605559042) false = box27074_3_gram6_left := by decide +kernel

private def box27074_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram6_run0 0 0 0 7 (63937605559042) true).map Grid.toRows)
private def box27074_3_gram6_right : Option (Grid 12) := box27074_3_gram6_rightRows.map Grid.ofRows
private theorem box27074_3_gram6_right_eq : splitChild? row27074Orientation.signs box27074_3_gram6_run0 0 0 0 7 (63937605559042) true = box27074_3_gram6_right := by decide +kernel

private def box27074_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram6_left.bind (run row27074Orientation.signs 5 0x31203241213042703270))).map Grid.toRows)
private def box27074_3_gram7_run0 : Option (Grid 12) := box27074_3_gram7_run0Rows.map Grid.ofRows
private theorem box27074_3_gram7_run0_eq : (box27074_3_gram6_left.bind (run row27074Orientation.signs 5 0x31203241213042703270)) = box27074_3_gram7_run0 := by decide +kernel

private theorem box27074_3_gram7_run : box27074_3_gram6_left.bind (run row27074Orientation.signs 5 0x31203241213042703270) = box27074_3_gram7_run0 :=
  box27074_3_gram7_run0_eq

def box27074_3_gram7 : Tree 12 := .close 5 0x31203241213042703270
private theorem box27074_3_gram7_checked : box27074_3_gram7.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27074_3_gram7_run (by decide +kernel)

private def box27074_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram6_right.bind (run row27074Orientation.signs 2 0x70a4a072))).map Grid.toRows)
private def box27074_3_gram8_run0 : Option (Grid 12) := box27074_3_gram8_run0Rows.map Grid.ofRows
private theorem box27074_3_gram8_run0_eq : (box27074_3_gram6_right.bind (run row27074Orientation.signs 2 0x70a4a072)) = box27074_3_gram8_run0 := by decide +kernel

private theorem box27074_3_gram8_run : box27074_3_gram6_right.bind (run row27074Orientation.signs 2 0x70a4a072) = box27074_3_gram8_run0 :=
  box27074_3_gram8_run0_eq

def box27074_3_gram8 : Tree 12 := .close 2 0x70a4a072
private theorem box27074_3_gram8_checked : box27074_3_gram8.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box27074_3_gram8_run (by decide +kernel)

def box27074_3_gram6 : Tree 12 := .split 1 0x42a7 0 7 (63937605559042) box27074_3_gram7 box27074_3_gram8
private theorem box27074_3_gram6_checked : box27074_3_gram6.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box27074_3_gram6_run box27074_3_gram6_left_eq box27074_3_gram6_right_eq box27074_3_gram7_checked box27074_3_gram8_checked

private theorem box27074_3_gram9_run : box27074_3_gram5_right.bind (run row27074Orientation.signs 0 0x0) = box27074_3_gram5_right :=
  run_from_zero row27074Orientation.signs 0 box27074_3_gram5_right

private def box27074_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram5_right 0 0 0 7 (63937605559042) false).map Grid.toRows)
private def box27074_3_gram9_left : Option (Grid 12) := box27074_3_gram9_leftRows.map Grid.ofRows
private theorem box27074_3_gram9_left_eq : splitChild? row27074Orientation.signs box27074_3_gram5_right 0 0 0 7 (63937605559042) false = box27074_3_gram9_left := by decide +kernel

private def box27074_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram5_right 0 0 0 7 (63937605559042) true).map Grid.toRows)
private def box27074_3_gram9_right : Option (Grid 12) := box27074_3_gram9_rightRows.map Grid.ofRows
private theorem box27074_3_gram9_right_eq : splitChild? row27074Orientation.signs box27074_3_gram5_right 0 0 0 7 (63937605559042) true = box27074_3_gram9_right := by decide +kernel

private def box27074_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram9_left.bind (run row27074Orientation.signs 12 0x745154707120541050745021213054105471327073407140))).map Grid.toRows)
private def box27074_3_gram10_run0 : Option (Grid 12) := box27074_3_gram10_run0Rows.map Grid.ofRows
private theorem box27074_3_gram10_run0_eq : (box27074_3_gram9_left.bind (run row27074Orientation.signs 12 0x745154707120541050745021213054105471327073407140)) = box27074_3_gram10_run0 := by decide +kernel

private theorem box27074_3_gram10_run : box27074_3_gram9_left.bind (run row27074Orientation.signs 12 0x745154707120541050745021213054105471327073407140) = box27074_3_gram10_run0 :=
  box27074_3_gram10_run0_eq

def box27074_3_gram10 : Tree 12 := .close 12 0x745154707120541050745021213054105471327073407140
private theorem box27074_3_gram10_checked : box27074_3_gram10.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box27074_3_gram10_run (by decide +kernel)

private def box27074_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram9_right.bind (run row27074Orientation.signs 27 0x321092a6a2538043a9814231982184a08270a5302130321092a6a2538043a041502184a042a0a140a530a130213080a3a07232707340))).map Grid.toRows)
private def box27074_3_gram11_run0 : Option (Grid 12) := box27074_3_gram11_run0Rows.map Grid.ofRows
private theorem box27074_3_gram11_run0_eq : (box27074_3_gram9_right.bind (run row27074Orientation.signs 27 0x321092a6a2538043a9814231982184a08270a5302130321092a6a2538043a041502184a042a0a140a530a130213080a3a07232707340)) = box27074_3_gram11_run0 := by decide +kernel

private theorem box27074_3_gram11_run : box27074_3_gram9_right.bind (run row27074Orientation.signs 27 0x321092a6a2538043a9814231982184a08270a5302130321092a6a2538043a041502184a042a0a140a530a130213080a3a07232707340) = box27074_3_gram11_run0 :=
  box27074_3_gram11_run0_eq

private def box27074_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram11_run0 0 0 0 7 (87492275760242) false).map Grid.toRows)
private def box27074_3_gram11_left : Option (Grid 12) := box27074_3_gram11_leftRows.map Grid.ofRows
private theorem box27074_3_gram11_left_eq : splitChild? row27074Orientation.signs box27074_3_gram11_run0 0 0 0 7 (87492275760242) false = box27074_3_gram11_left := by decide +kernel

private def box27074_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram11_run0 0 0 0 7 (87492275760242) true).map Grid.toRows)
private def box27074_3_gram11_right : Option (Grid 12) := box27074_3_gram11_rightRows.map Grid.ofRows
private theorem box27074_3_gram11_right_eq : splitChild? row27074Orientation.signs box27074_3_gram11_run0 0 0 0 7 (87492275760242) true = box27074_3_gram11_right := by decide +kernel

private def box27074_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram11_left.bind (run row27074Orientation.signs 32 0x624364a263a26492a372637276429281a2414231982132402140823042309120321064a942a792a6a29690748143804376a2a962a98197819281982174a08470a27082703240a1407140213097b842a792a6b75381438043a072a962a9819281982174a08470a270827032707340))).map Grid.toRows)
private def box27074_3_gram12_run0 : Option (Grid 12) := box27074_3_gram12_run0Rows.map Grid.ofRows
private theorem box27074_3_gram12_run0_eq : (box27074_3_gram11_left.bind (run row27074Orientation.signs 32 0x624364a263a26492a372637276429281a2414231982132402140823042309120321064a942a792a6a29690748143804376a2a962a98197819281982174a08470a27082703240a1407140213097b842a792a6b75381438043a072a962a9819281982174a08470a270827032707340)) = box27074_3_gram12_run0 := by decide +kernel

private def box27074_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram12_run0.bind (run row27074Orientation.signs 23 0x624364a263a26492a372637276429281a2414231982132402140823042309120321064a942a792a6a29690748143))).map Grid.toRows)
private def box27074_3_gram12_run32 : Option (Grid 12) := box27074_3_gram12_run32Rows.map Grid.ofRows
private theorem box27074_3_gram12_run32_eq : (box27074_3_gram12_run0.bind (run row27074Orientation.signs 23 0x624364a263a26492a372637276429281a2414231982132402140823042309120321064a942a792a6a29690748143)) = box27074_3_gram12_run32 := by decide +kernel

private theorem box27074_3_gram12_run : box27074_3_gram11_left.bind (run row27074Orientation.signs 55 0x624364a263a26492a372637276429281a2414231982132402140823042309120321064a942a792a6a29690748143804376a2a962a98197819281982174a08470a27082703240a1407140213097b842a792a6b75381438043a072a962a9819281982174a08470a270827032707340) = box27074_3_gram12_run32 :=
  run_from_eq row27074Orientation.signs 32 23 0x624364a263a26492a372637276429281a2414231982132402140823042309120321064a942a792a6a29690748143804376a2a962a98197819281982174a08470a27082703240a1407140213097b842a792a6b75381438043a072a962a9819281982174a08470a270827032707340 box27074_3_gram12_run0_eq (box27074_3_gram12_run32_eq)

def box27074_3_gram12 : Tree 12 := .close 55 0x624364a263a26492a372637276429281a2414231982132402140823042309120321064a942a792a6a29690748143804376a2a962a98197819281982174a08470a27082703240a1407140213097b842a792a6b75381438043a072a962a9819281982174a08470a270827032707340
private theorem box27074_3_gram12_checked : box27074_3_gram12.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box27074_3_gram12_run (by decide +kernel)

private def box27074_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram11_right.bind (run row27074Orientation.signs 22 0x742042969281982182702130321064a992a680a38143a072a962a9819281982121808470a270827032707340))).map Grid.toRows)
private def box27074_3_gram13_run0 : Option (Grid 12) := box27074_3_gram13_run0Rows.map Grid.ofRows
private theorem box27074_3_gram13_run0_eq : (box27074_3_gram11_right.bind (run row27074Orientation.signs 22 0x742042969281982182702130321064a992a680a38143a072a962a9819281982121808470a270827032707340)) = box27074_3_gram13_run0 := by decide +kernel

private theorem box27074_3_gram13_run : box27074_3_gram11_right.bind (run row27074Orientation.signs 22 0x742042969281982182702130321064a992a680a38143a072a962a9819281982121808470a270827032707340) = box27074_3_gram13_run0 :=
  box27074_3_gram13_run0_eq

def box27074_3_gram13 : Tree 12 := .close 22 0x742042969281982182702130321064a992a680a38143a072a962a9819281982121808470a270827032707340
private theorem box27074_3_gram13_checked : box27074_3_gram13.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box27074_3_gram13_run (by decide +kernel)

def box27074_3_gram11 : Tree 12 := .split 27 0x321092a6a2538043a9814231982184a08270a5302130321092a6a2538043a041502184a042a0a140a530a130213080a3a07232707340 0 7 (87492275760242) box27074_3_gram12 box27074_3_gram13
private theorem box27074_3_gram11_checked : box27074_3_gram11.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box27074_3_gram11_run box27074_3_gram11_left_eq box27074_3_gram11_right_eq box27074_3_gram12_checked box27074_3_gram13_checked

def box27074_3_gram9 : Tree 12 := .split 0 0x0 0 7 (63937605559042) box27074_3_gram10 box27074_3_gram11
private theorem box27074_3_gram9_checked : box27074_3_gram9.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box27074_3_gram9_run box27074_3_gram9_left_eq box27074_3_gram9_right_eq box27074_3_gram10_checked box27074_3_gram11_checked

def box27074_3_gram5 : Tree 12 := .split 0 0x0 4 7 (-63937605559043) box27074_3_gram6 box27074_3_gram9
private theorem box27074_3_gram5_checked : box27074_3_gram5.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27074_3_gram5_run box27074_3_gram5_left_eq box27074_3_gram5_right_eq box27074_3_gram6_checked box27074_3_gram9_checked

def box27074_3_gram1 : Tree 12 := .split 0 0x0 4 7 (-111046945961444) box27074_3_gram2 box27074_3_gram5
private theorem box27074_3_gram1_checked : box27074_3_gram1.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27074_3_gram1_run box27074_3_gram1_left_eq box27074_3_gram1_right_eq box27074_3_gram2_checked box27074_3_gram5_checked

private def box27074_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram0_right.bind (run row27074Orientation.signs 3 0xa13080a3a072))).map Grid.toRows)
private def box27074_3_gram14_run0 : Option (Grid 12) := box27074_3_gram14_run0Rows.map Grid.ofRows
private theorem box27074_3_gram14_run0_eq : (box27074_3_gram0_right.bind (run row27074Orientation.signs 3 0xa13080a3a072)) = box27074_3_gram14_run0 := by decide +kernel

private theorem box27074_3_gram14_run : box27074_3_gram0_right.bind (run row27074Orientation.signs 3 0xa13080a3a072) = box27074_3_gram14_run0 :=
  box27074_3_gram14_run0_eq

private def box27074_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram14_run0 0 0 4 7 (-111046945961444) false).map Grid.toRows)
private def box27074_3_gram14_left : Option (Grid 12) := box27074_3_gram14_leftRows.map Grid.ofRows
private theorem box27074_3_gram14_left_eq : splitChild? row27074Orientation.signs box27074_3_gram14_run0 0 0 4 7 (-111046945961444) false = box27074_3_gram14_left := by decide +kernel

private def box27074_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram14_run0 0 0 4 7 (-111046945961444) true).map Grid.toRows)
private def box27074_3_gram14_right : Option (Grid 12) := box27074_3_gram14_rightRows.map Grid.ofRows
private theorem box27074_3_gram14_right_eq : splitChild? row27074Orientation.signs box27074_3_gram14_run0 0 0 4 7 (-111046945961444) true = box27074_3_gram14_right := by decide +kernel

private def box27074_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram14_left.bind (run row27074Orientation.signs 1 0x71a4))).map Grid.toRows)
private def box27074_3_gram15_run0 : Option (Grid 12) := box27074_3_gram15_run0Rows.map Grid.ofRows
private theorem box27074_3_gram15_run0_eq : (box27074_3_gram14_left.bind (run row27074Orientation.signs 1 0x71a4)) = box27074_3_gram15_run0 := by decide +kernel

private theorem box27074_3_gram15_run : box27074_3_gram14_left.bind (run row27074Orientation.signs 1 0x71a4) = box27074_3_gram15_run0 :=
  box27074_3_gram15_run0_eq

private def box27074_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram15_run0 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box27074_3_gram15_left : Option (Grid 12) := box27074_3_gram15_leftRows.map Grid.ofRows
private theorem box27074_3_gram15_left_eq : splitChild? row27074Orientation.signs box27074_3_gram15_run0 0 0 0 7 (158156286363844) false = box27074_3_gram15_left := by decide +kernel

private def box27074_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram15_run0 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box27074_3_gram15_right : Option (Grid 12) := box27074_3_gram15_rightRows.map Grid.ofRows
private theorem box27074_3_gram15_right_eq : splitChild? row27074Orientation.signs box27074_3_gram15_run0 0 0 0 7 (158156286363844) true = box27074_3_gram15_right := by decide +kernel

private def box27074_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram15_left.bind (run row27074Orientation.signs 16 0xa541a140a130541054a75087a17480a350a38043a072a5328470327073407130))).map Grid.toRows)
private def box27074_3_gram16_run0 : Option (Grid 12) := box27074_3_gram16_run0Rows.map Grid.ofRows
private theorem box27074_3_gram16_run0_eq : (box27074_3_gram15_left.bind (run row27074Orientation.signs 16 0xa541a140a130541054a75087a17480a350a38043a072a5328470327073407130)) = box27074_3_gram16_run0 := by decide +kernel

private theorem box27074_3_gram16_run : box27074_3_gram15_left.bind (run row27074Orientation.signs 16 0xa541a140a130541054a75087a17480a350a38043a072a5328470327073407130) = box27074_3_gram16_run0 :=
  box27074_3_gram16_run0_eq

def box27074_3_gram16 : Tree 12 := .close 16 0xa541a140a130541054a75087a17480a350a38043a072a5328470327073407130
private theorem box27074_3_gram16_checked : box27074_3_gram16.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box27074_3_gram16_run (by decide +kernel)

private def box27074_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram15_right.bind (run row27074Orientation.signs 5 0x82708240843042a78071))).map Grid.toRows)
private def box27074_3_gram17_run0 : Option (Grid 12) := box27074_3_gram17_run0Rows.map Grid.ofRows
private theorem box27074_3_gram17_run0_eq : (box27074_3_gram15_right.bind (run row27074Orientation.signs 5 0x82708240843042a78071)) = box27074_3_gram17_run0 := by decide +kernel

private theorem box27074_3_gram17_run : box27074_3_gram15_right.bind (run row27074Orientation.signs 5 0x82708240843042a78071) = box27074_3_gram17_run0 :=
  box27074_3_gram17_run0_eq

def box27074_3_gram17 : Tree 12 := .close 5 0x82708240843042a78071
private theorem box27074_3_gram17_checked : box27074_3_gram17.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box27074_3_gram17_run (by decide +kernel)

def box27074_3_gram15 : Tree 12 := .split 1 0x71a4 0 7 (158156286363844) box27074_3_gram16 box27074_3_gram17
private theorem box27074_3_gram15_checked : box27074_3_gram15.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box27074_3_gram15_run box27074_3_gram15_left_eq box27074_3_gram15_right_eq box27074_3_gram16_checked box27074_3_gram17_checked

private theorem box27074_3_gram18_run : box27074_3_gram14_right.bind (run row27074Orientation.signs 0 0x0) = box27074_3_gram14_right :=
  run_from_zero row27074Orientation.signs 0 box27074_3_gram14_right

private def box27074_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram14_right 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box27074_3_gram18_left : Option (Grid 12) := box27074_3_gram18_leftRows.map Grid.ofRows
private theorem box27074_3_gram18_left_eq : splitChild? row27074Orientation.signs box27074_3_gram14_right 0 0 4 7 (-63937605559043) false = box27074_3_gram18_left := by decide +kernel

private def box27074_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram14_right 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box27074_3_gram18_right : Option (Grid 12) := box27074_3_gram18_rightRows.map Grid.ofRows
private theorem box27074_3_gram18_right_eq : splitChild? row27074Orientation.signs box27074_3_gram14_right 0 0 4 7 (-63937605559043) true = box27074_3_gram18_right := by decide +kernel

private def box27074_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram18_left.bind (run row27074Orientation.signs 16 0xa08380728291a341a140a13092a670a4a981a041a031a130a174a07270417140))).map Grid.toRows)
private def box27074_3_gram19_run0 : Option (Grid 12) := box27074_3_gram19_run0Rows.map Grid.ofRows
private theorem box27074_3_gram19_run0_eq : (box27074_3_gram18_left.bind (run row27074Orientation.signs 16 0xa08380728291a341a140a13092a670a4a981a041a031a130a174a07270417140)) = box27074_3_gram19_run0 := by decide +kernel

private theorem box27074_3_gram19_run : box27074_3_gram18_left.bind (run row27074Orientation.signs 16 0xa08380728291a341a140a13092a670a4a981a041a031a130a174a07270417140) = box27074_3_gram19_run0 :=
  box27074_3_gram19_run0_eq

def box27074_3_gram19 : Tree 12 := .close 16 0xa08380728291a341a140a13092a670a4a981a041a031a130a174a07270417140
private theorem box27074_3_gram19_checked : box27074_3_gram19.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box27074_3_gram19_run (by decide +kernel)

private def box27074_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram18_right.bind (run row27074Orientation.signs 32 0x92a6a2538043a9819081a5719031982184a021808270a140321092a6a2538043a981a571982184a02180827092a68043a072a98184a04270a140a2538043a072a571a041423184a0a1403210a1744283a253a571a04184a021808270a1407140a13042a7a17480a3a07270417140))).map Grid.toRows)
private def box27074_3_gram20_run0 : Option (Grid 12) := box27074_3_gram20_run0Rows.map Grid.ofRows
private theorem box27074_3_gram20_run0_eq : (box27074_3_gram18_right.bind (run row27074Orientation.signs 32 0x92a6a2538043a9819081a5719031982184a021808270a140321092a6a2538043a981a571982184a02180827092a68043a072a98184a04270a140a2538043a072a571a041423184a0a1403210a1744283a253a571a04184a021808270a1407140a13042a7a17480a3a07270417140)) = box27074_3_gram20_run0 := by decide +kernel

private def box27074_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram20_run0.bind (run row27074Orientation.signs 23 0x92a6a2538043a9819081a5719031982184a021808270a140321092a6a2538043a981a571982184a02180827092a6))).map Grid.toRows)
private def box27074_3_gram20_run32 : Option (Grid 12) := box27074_3_gram20_run32Rows.map Grid.ofRows
private theorem box27074_3_gram20_run32_eq : (box27074_3_gram20_run0.bind (run row27074Orientation.signs 23 0x92a6a2538043a9819081a5719031982184a021808270a140321092a6a2538043a981a571982184a02180827092a6)) = box27074_3_gram20_run32 := by decide +kernel

private theorem box27074_3_gram20_run : box27074_3_gram18_right.bind (run row27074Orientation.signs 55 0x92a6a2538043a9819081a5719031982184a021808270a140321092a6a2538043a981a571982184a02180827092a68043a072a98184a04270a140a2538043a072a571a041423184a0a1403210a1744283a253a571a04184a021808270a1407140a13042a7a17480a3a07270417140) = box27074_3_gram20_run32 :=
  run_from_eq row27074Orientation.signs 32 23 0x92a6a2538043a9819081a5719031982184a021808270a140321092a6a2538043a981a571982184a02180827092a68043a072a98184a04270a140a2538043a072a571a041423184a0a1403210a1744283a253a571a04184a021808270a1407140a13042a7a17480a3a07270417140 box27074_3_gram20_run0_eq (box27074_3_gram20_run32_eq)

private def box27074_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram20_run32 0 0 0 7 (140748283805025) false).map Grid.toRows)
private def box27074_3_gram20_left : Option (Grid 12) := box27074_3_gram20_leftRows.map Grid.ofRows
private theorem box27074_3_gram20_left_eq : splitChild? row27074Orientation.signs box27074_3_gram20_run32 0 0 0 7 (140748283805025) false = box27074_3_gram20_left := by decide +kernel

private def box27074_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_3_gram20_run32 0 0 0 7 (140748283805025) true).map Grid.toRows)
private def box27074_3_gram20_right : Option (Grid 12) := box27074_3_gram20_rightRows.map Grid.ofRows
private theorem box27074_3_gram20_right_eq : splitChild? row27074Orientation.signs box27074_3_gram20_run32 0 0 0 7 (140748283805025) true = box27074_3_gram20_right := by decide +kernel

private def box27074_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram20_left.bind (run row27074Orientation.signs 14 0x80728291214042a792a6a29680a3a072928198212180a27082704270))).map Grid.toRows)
private def box27074_3_gram21_run0 : Option (Grid 12) := box27074_3_gram21_run0Rows.map Grid.ofRows
private theorem box27074_3_gram21_run0_eq : (box27074_3_gram20_left.bind (run row27074Orientation.signs 14 0x80728291214042a792a6a29680a3a072928198212180a27082704270)) = box27074_3_gram21_run0 := by decide +kernel

private theorem box27074_3_gram21_run : box27074_3_gram20_left.bind (run row27074Orientation.signs 14 0x80728291214042a792a6a29680a3a072928198212180a27082704270) = box27074_3_gram21_run0 :=
  box27074_3_gram21_run0_eq

def box27074_3_gram21 : Tree 12 := .close 14 0x80728291214042a792a6a29680a3a072928198212180a27082704270
private theorem box27074_3_gram21_checked : box27074_3_gram21.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box27074_3_gram21_run (by decide +kernel)

private def box27074_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_3_gram20_right.bind (run row27074Orientation.signs 13 0x8043807282919871847170419721218082709740714097207420))).map Grid.toRows)
private def box27074_3_gram22_run0 : Option (Grid 12) := box27074_3_gram22_run0Rows.map Grid.ofRows
private theorem box27074_3_gram22_run0_eq : (box27074_3_gram20_right.bind (run row27074Orientation.signs 13 0x8043807282919871847170419721218082709740714097207420)) = box27074_3_gram22_run0 := by decide +kernel

private theorem box27074_3_gram22_run : box27074_3_gram20_right.bind (run row27074Orientation.signs 13 0x8043807282919871847170419721218082709740714097207420) = box27074_3_gram22_run0 :=
  box27074_3_gram22_run0_eq

def box27074_3_gram22 : Tree 12 := .close 13 0x8043807282919871847170419721218082709740714097207420
private theorem box27074_3_gram22_checked : box27074_3_gram22.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box27074_3_gram22_run (by decide +kernel)

def box27074_3_gram20 : Tree 12 := .split 55 0x92a6a2538043a9819081a5719031982184a021808270a140321092a6a2538043a981a571982184a02180827092a68043a072a98184a04270a140a2538043a072a571a041423184a0a1403210a1744283a253a571a04184a021808270a1407140a13042a7a17480a3a07270417140 0 7 (140748283805025) box27074_3_gram21 box27074_3_gram22
private theorem box27074_3_gram20_checked : box27074_3_gram20.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box27074_3_gram20_run box27074_3_gram20_left_eq box27074_3_gram20_right_eq box27074_3_gram21_checked box27074_3_gram22_checked

def box27074_3_gram18 : Tree 12 := .split 0 0x0 4 7 (-63937605559043) box27074_3_gram19 box27074_3_gram20
private theorem box27074_3_gram18_checked : box27074_3_gram18.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box27074_3_gram18_run box27074_3_gram18_left_eq box27074_3_gram18_right_eq box27074_3_gram19_checked box27074_3_gram20_checked

def box27074_3_gram14 : Tree 12 := .split 3 0xa13080a3a072 4 7 (-111046945961444) box27074_3_gram15 box27074_3_gram18
private theorem box27074_3_gram14_checked : box27074_3_gram14.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27074_3_gram14_run box27074_3_gram14_left_eq box27074_3_gram14_right_eq box27074_3_gram15_checked box27074_3_gram18_checked

def box27074_3_gram0 : Tree 12 := .split 7 0xa253321050212150a04390415021 0 7 (111046945961443) box27074_3_gram1 box27074_3_gram14
private theorem box27074_3_gram0_checked : box27074_3_gram0.checkToFrom row27074Orientation.signs (fun _ => false) box27074_3_start = true :=
  Tree.checkToFrom_split_eq box27074_3_gram0_run box27074_3_gram0_left_eq box27074_3_gram0_right_eq box27074_3_gram1_checked box27074_3_gram14_checked

def box27074_3 : CoherenceTree 12 := .box box27074_3_gram0

theorem box27074_3_checked : box27074_3.withAngles row27074Pattern row27074Orientation.signs row27074Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27074Pattern) (s := row27074Orientation.signs) (cuts := row27074Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27074_3_gram0)
    box27074_3_start_eq box27074_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
