module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8410 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8410_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8410Pattern row8410Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box8410_12_start : Option (Grid 12) := box8410_12_startRows.map Grid.ofRows
private theorem box8410_12_start_eq : (some (angleStart row8410Pattern row8410Cuts (208221114021707, 208590549928640))) = box8410_12_start := by decide +kernel

private def box8410_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_12_start.bind (run row8410Orientation.signs 32 0x64a572a5b685b285a285b475a26582654265714340312130321087ba95ba76b964b9b5a865a8b5a682a6b685a285a86543712130321065a8b5a685a682a6b685a685a86571434371a4b965a8b5a685a6a865b194))).map Grid.toRows)
private def box8410_12_gram0_run0 : Option (Grid 12) := box8410_12_gram0_run0Rows.map Grid.ofRows
private theorem box8410_12_gram0_run0_eq : (box8410_12_start.bind (run row8410Orientation.signs 32 0x64a572a5b685b285a285b475a26582654265714340312130321087ba95ba76b964b9b5a865a8b5a682a6b685a285a86543712130321065a8b5a685a682a6b685a685a86571434371a4b965a8b5a685a6a865b194)) = box8410_12_gram0_run0 := by decide +kernel

private def box8410_12_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_12_gram0_run0.bind (run row8410Orientation.signs 10 0x64a572a5b685b285a285b475a265826542657143))).map Grid.toRows)
private def box8410_12_gram0_run32 : Option (Grid 12) := box8410_12_gram0_run32Rows.map Grid.ofRows
private theorem box8410_12_gram0_run32_eq : (box8410_12_gram0_run0.bind (run row8410Orientation.signs 10 0x64a572a5b685b285a285b475a265826542657143)) = box8410_12_gram0_run32 := by decide +kernel

private theorem box8410_12_gram0_run : box8410_12_start.bind (run row8410Orientation.signs 42 0x64a572a5b685b285a285b475a26582654265714340312130321087ba95ba76b964b9b5a865a8b5a682a6b685a285a86543712130321065a8b5a685a682a6b685a685a86571434371a4b965a8b5a685a6a865b194) = box8410_12_gram0_run32 :=
  run_from_eq row8410Orientation.signs 32 10 0x64a572a5b685b285a285b475a26582654265714340312130321087ba95ba76b964b9b5a865a8b5a682a6b685a285a86543712130321065a8b5a685a682a6b685a685a86571434371a4b965a8b5a685a6a865b194 box8410_12_gram0_run0_eq (box8410_12_gram0_run32_eq)

private def box8410_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_12_gram0_run32 0 0 1 11 (86109023945241) false).map Grid.toRows)
private def box8410_12_gram0_left : Option (Grid 12) := box8410_12_gram0_leftRows.map Grid.ofRows
private theorem box8410_12_gram0_left_eq : splitChild? row8410Orientation.signs box8410_12_gram0_run32 0 0 1 11 (86109023945241) false = box8410_12_gram0_left := by decide +kernel

private def box8410_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_12_gram0_run32 0 0 1 11 (86109023945241) true).map Grid.toRows)
private def box8410_12_gram0_right : Option (Grid 12) := box8410_12_gram0_rightRows.map Grid.ofRows
private theorem box8410_12_gram0_right_eq : splitChild? row8410Orientation.signs box8410_12_gram0_run32 0 0 1 11 (86109023945241) true = box8410_12_gram0_right := by decide +kernel

private def box8410_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_12_gram0_left.bind (run row8410Orientation.signs 21 0x72407230321074a972a882a642a54075a243a432703132402140432040755074714343717031715451b9))).map Grid.toRows)
private def box8410_12_gram1_run0 : Option (Grid 12) := box8410_12_gram1_run0Rows.map Grid.ofRows
private theorem box8410_12_gram1_run0_eq : (box8410_12_gram0_left.bind (run row8410Orientation.signs 21 0x72407230321074a972a882a642a54075a243a432703132402140432040755074714343717031715451b9)) = box8410_12_gram1_run0 := by decide +kernel

private theorem box8410_12_gram1_run : box8410_12_gram0_left.bind (run row8410Orientation.signs 21 0x72407230321074a972a882a642a54075a243a432703132402140432040755074714343717031715451b9) = box8410_12_gram1_run0 :=
  box8410_12_gram1_run0_eq

def box8410_12_gram1 : Tree 12 := .close 21 0x72407230321074a972a882a642a54075a243a432703132402140432040755074714343717031715451b9
private theorem box8410_12_gram1_checked : box8410_12_gram1.checkToFrom row8410Orientation.signs (fun _ => false) box8410_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box8410_12_gram1_run (by decide +kernel)

private theorem box8410_12_gram2_run : box8410_12_gram0_right.bind (run row8410Orientation.signs 0 0x0) = box8410_12_gram0_right :=
  run_from_zero row8410Orientation.signs 0 box8410_12_gram0_right

private def box8410_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_12_gram0_right 0 0 1 11 (147349786936940) false).map Grid.toRows)
private def box8410_12_gram2_left : Option (Grid 12) := box8410_12_gram2_leftRows.map Grid.ofRows
private theorem box8410_12_gram2_left_eq : splitChild? row8410Orientation.signs box8410_12_gram0_right 0 0 1 11 (147349786936940) false = box8410_12_gram2_left := by decide +kernel

private def box8410_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_12_gram0_right 0 0 1 11 (147349786936940) true).map Grid.toRows)
private def box8410_12_gram2_right : Option (Grid 12) := box8410_12_gram2_rightRows.map Grid.ofRows
private theorem box8410_12_gram2_right_eq : splitChild? row8410Orientation.signs box8410_12_gram0_right 0 0 1 11 (147349786936940) true = box8410_12_gram2_right := by decide +kernel

private def box8410_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_12_gram2_left.bind (run row8410Orientation.signs 28 0x80a78075a06580a280625062a052605280a6607560745074a243a03132404320a08740758052804140315074a07343717031a1b971b9a1b7))).map Grid.toRows)
private def box8410_12_gram3_run0 : Option (Grid 12) := box8410_12_gram3_run0Rows.map Grid.ofRows
private theorem box8410_12_gram3_run0_eq : (box8410_12_gram2_left.bind (run row8410Orientation.signs 28 0x80a78075a06580a280625062a052605280a6607560745074a243a03132404320a08740758052804140315074a07343717031a1b971b9a1b7)) = box8410_12_gram3_run0 := by decide +kernel

private theorem box8410_12_gram3_run : box8410_12_gram2_left.bind (run row8410Orientation.signs 28 0x80a78075a06580a280625062a052605280a6607560745074a243a03132404320a08740758052804140315074a07343717031a1b971b9a1b7) = box8410_12_gram3_run0 :=
  box8410_12_gram3_run0_eq

def box8410_12_gram3 : Tree 12 := .close 28 0x80a78075a06580a280625062a052605280a6607560745074a243a03132404320a08740758052804140315074a07343717031a1b971b9a1b7
private theorem box8410_12_gram3_checked : box8410_12_gram3.checkToFrom row8410Orientation.signs (fun _ => false) box8410_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box8410_12_gram3_run (by decide +kernel)

private def box8410_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_12_gram2_right.bind (run row8410Orientation.signs 2 0x93bab341))).map Grid.toRows)
private def box8410_12_gram4_run0 : Option (Grid 12) := box8410_12_gram4_run0Rows.map Grid.ofRows
private theorem box8410_12_gram4_run0_eq : (box8410_12_gram2_right.bind (run row8410Orientation.signs 2 0x93bab341)) = box8410_12_gram4_run0 := by decide +kernel

private theorem box8410_12_gram4_run : box8410_12_gram2_right.bind (run row8410Orientation.signs 2 0x93bab341) = box8410_12_gram4_run0 :=
  box8410_12_gram4_run0_eq

private def box8410_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_12_gram4_run0 0 0 4 11 (72970677473232) false).map Grid.toRows)
private def box8410_12_gram4_left : Option (Grid 12) := box8410_12_gram4_leftRows.map Grid.ofRows
private theorem box8410_12_gram4_left_eq : splitChild? row8410Orientation.signs box8410_12_gram4_run0 0 0 4 11 (72970677473232) false = box8410_12_gram4_left := by decide +kernel

private def box8410_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_12_gram4_run0 0 0 4 11 (72970677473232) true).map Grid.toRows)
private def box8410_12_gram4_right : Option (Grid 12) := box8410_12_gram4_rightRows.map Grid.ofRows
private theorem box8410_12_gram4_right_eq : splitChild? row8410Orientation.signs box8410_12_gram4_run0 0 0 4 11 (72970677473232) true = box8410_12_gram4_right := by decide +kernel

private def box8410_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_12_gram4_left.bind (run row8410Orientation.signs 11 0xb19791b471b4b1747143b43174b943a9a4b793b7b341))).map Grid.toRows)
private def box8410_12_gram5_run0 : Option (Grid 12) := box8410_12_gram5_run0Rows.map Grid.ofRows
private theorem box8410_12_gram5_run0_eq : (box8410_12_gram4_left.bind (run row8410Orientation.signs 11 0xb19791b471b4b1747143b43174b943a9a4b793b7b341)) = box8410_12_gram5_run0 := by decide +kernel

private theorem box8410_12_gram5_run : box8410_12_gram4_left.bind (run row8410Orientation.signs 11 0xb19791b471b4b1747143b43174b943a9a4b793b7b341) = box8410_12_gram5_run0 :=
  box8410_12_gram5_run0_eq

def box8410_12_gram5 : Tree 12 := .close 11 0xb19791b471b4b1747143b43174b943a9a4b793b7b341
private theorem box8410_12_gram5_checked : box8410_12_gram5.checkToFrom row8410Orientation.signs (fun _ => false) box8410_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box8410_12_gram5_run (by decide +kernel)

private def box8410_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_12_gram4_right.bind (run row8410Orientation.signs 18 0x403140212130432043a993b742a5a465a265426532a4659443a2a4b964b942b9a49595b4))).map Grid.toRows)
private def box8410_12_gram6_run0 : Option (Grid 12) := box8410_12_gram6_run0Rows.map Grid.ofRows
private theorem box8410_12_gram6_run0_eq : (box8410_12_gram4_right.bind (run row8410Orientation.signs 18 0x403140212130432043a993b742a5a465a265426532a4659443a2a4b964b942b9a49595b4)) = box8410_12_gram6_run0 := by decide +kernel

private theorem box8410_12_gram6_run : box8410_12_gram4_right.bind (run row8410Orientation.signs 18 0x403140212130432043a993b742a5a465a265426532a4659443a2a4b964b942b9a49595b4) = box8410_12_gram6_run0 :=
  box8410_12_gram6_run0_eq

def box8410_12_gram6 : Tree 12 := .close 18 0x403140212130432043a993b742a5a465a265426532a4659443a2a4b964b942b9a49595b4
private theorem box8410_12_gram6_checked : box8410_12_gram6.checkToFrom row8410Orientation.signs (fun _ => false) box8410_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box8410_12_gram6_run (by decide +kernel)

def box8410_12_gram4 : Tree 12 := .split 2 0x93bab341 4 11 (72970677473232) box8410_12_gram5 box8410_12_gram6
private theorem box8410_12_gram4_checked : box8410_12_gram4.checkToFrom row8410Orientation.signs (fun _ => false) box8410_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box8410_12_gram4_run box8410_12_gram4_left_eq box8410_12_gram4_right_eq box8410_12_gram5_checked box8410_12_gram6_checked

def box8410_12_gram2 : Tree 12 := .split 0 0x0 1 11 (147349786936940) box8410_12_gram3 box8410_12_gram4
private theorem box8410_12_gram2_checked : box8410_12_gram2.checkToFrom row8410Orientation.signs (fun _ => false) box8410_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box8410_12_gram2_run box8410_12_gram2_left_eq box8410_12_gram2_right_eq box8410_12_gram3_checked box8410_12_gram4_checked

def box8410_12_gram0 : Tree 12 := .split 42 0x64a572a5b685b285a285b475a26582654265714340312130321087ba95ba76b964b9b5a865a8b5a682a6b685a285a86543712130321065a8b5a685a682a6b685a685a86571434371a4b965a8b5a685a6a865b194 1 11 (86109023945241) box8410_12_gram1 box8410_12_gram2
private theorem box8410_12_gram0_checked : box8410_12_gram0.checkToFrom row8410Orientation.signs (fun _ => false) box8410_12_start = true :=
  Tree.checkToFrom_split_eq box8410_12_gram0_run box8410_12_gram0_left_eq box8410_12_gram0_right_eq box8410_12_gram1_checked box8410_12_gram2_checked

def box8410_12 : CoherenceTree 12 := .box box8410_12_gram0

theorem box8410_12_checked : box8410_12.withAngles row8410Pattern row8410Orientation.signs row8410Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8410Pattern) (s := row8410Orientation.signs) (cuts := row8410Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box8410_12_gram0)
    box8410_12_start_eq box8410_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
