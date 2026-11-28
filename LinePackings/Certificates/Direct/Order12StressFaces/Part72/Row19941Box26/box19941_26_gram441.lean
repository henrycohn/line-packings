module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_26_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram427_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253))).map Grid.toRows)
private def box19941_26_gram441_run0 : Option (Grid 12) := box19941_26_gram441_run0Rows.map Grid.ofRows
private theorem box19941_26_gram441_run0_eq : (box19941_26_gram427_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253)) = box19941_26_gram441_run0 := by decide +kernel

private theorem box19941_26_gram441_run : box19941_26_gram427_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253) = box19941_26_gram441_run0 :=
  box19941_26_gram441_run0_eq

private def box19941_26_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram441_run0 0 0 1 11 (163502023937161) false).map Grid.toRows)
private def box19941_26_gram441_left : Option (Grid 12) := box19941_26_gram441_leftRows.map Grid.ofRows
private theorem box19941_26_gram441_left_eq : splitChild? row19941Orientation.signs box19941_26_gram441_run0 0 0 1 11 (163502023937161) false = box19941_26_gram441_left := by decide +kernel

private def box19941_26_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram441_run0 0 0 1 11 (163502023937161) true).map Grid.toRows)
private def box19941_26_gram441_right : Option (Grid 12) := box19941_26_gram441_rightRows.map Grid.ofRows
private theorem box19941_26_gram441_right_eq : splitChild? row19941Orientation.signs box19941_26_gram441_run0 0 0 1 11 (163502023937161) true = box19941_26_gram441_right := by decide +kernel

private def box19941_26_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram441_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_26_gram442_run0 : Option (Grid 12) := box19941_26_gram442_run0Rows.map Grid.ofRows
private theorem box19941_26_gram442_run0_eq : (box19941_26_gram441_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_26_gram442_run0 := by decide +kernel

private theorem box19941_26_gram442_run : box19941_26_gram441_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_26_gram442_run0 :=
  box19941_26_gram442_run0_eq

private def box19941_26_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram442_run0 0 0 4 11 (72955536047272) false).map Grid.toRows)
private def box19941_26_gram442_left : Option (Grid 12) := box19941_26_gram442_leftRows.map Grid.ofRows
private theorem box19941_26_gram442_left_eq : splitChild? row19941Orientation.signs box19941_26_gram442_run0 0 0 4 11 (72955536047272) false = box19941_26_gram442_left := by decide +kernel

private def box19941_26_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram442_run0 0 0 4 11 (72955536047272) true).map Grid.toRows)
private def box19941_26_gram442_right : Option (Grid 12) := box19941_26_gram442_rightRows.map Grid.ofRows
private theorem box19941_26_gram442_right_eq : splitChild? row19941Orientation.signs box19941_26_gram442_run0 0 0 4 11 (72955536047272) true = box19941_26_gram442_right := by decide +kernel

private def box19941_26_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram442_left.bind (run row19941Orientation.signs 32 0x32a6327663a5a6756375a5b372535362a63265326320321075ba53ba65a7b754b354a5b3b7a374a3a653a2532153605265326571a35143515341504140316320612075ba54ba43bab4a5b3a5b754a5b3b7a36052a53243517541a3415041743043b5b35454b3a2b3a341a531403143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_26_gram443_run0 : Option (Grid 12) := box19941_26_gram443_run0Rows.map Grid.ofRows
private theorem box19941_26_gram443_run0_eq : (box19941_26_gram442_left.bind (run row19941Orientation.signs 32 0x32a6327663a5a6756375a5b372535362a63265326320321075ba53ba65a7b754b354a5b3b7a374a3a653a2532153605265326571a35143515341504140316320612075ba54ba43bab4a5b3a5b754a5b3b7a36052a53243517541a3415041743043b5b35454b3a2b3a341a531403143ba43b5a1b454b1)) = box19941_26_gram443_run0 := by decide +kernel

private def box19941_26_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram443_run0.bind (run row19941Orientation.signs 27 0x32a6327663a5a6756375a5b372535362a63265326320321075ba53ba65a7b754b354a5b3b7a374a3a653a2532153605265326571a351))).map Grid.toRows)
private def box19941_26_gram443_run32 : Option (Grid 12) := box19941_26_gram443_run32Rows.map Grid.ofRows
private theorem box19941_26_gram443_run32_eq : (box19941_26_gram443_run0.bind (run row19941Orientation.signs 27 0x32a6327663a5a6756375a5b372535362a63265326320321075ba53ba65a7b754b354a5b3b7a374a3a653a2532153605265326571a351)) = box19941_26_gram443_run32 := by decide +kernel

private theorem box19941_26_gram443_run : box19941_26_gram442_left.bind (run row19941Orientation.signs 59 0x32a6327663a5a6756375a5b372535362a63265326320321075ba53ba65a7b754b354a5b3b7a374a3a653a2532153605265326571a35143515341504140316320612075ba54ba43bab4a5b3a5b754a5b3b7a36052a53243517541a3415041743043b5b35454b3a2b3a341a531403143ba43b5a1b454b1) = box19941_26_gram443_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x32a6327663a5a6756375a5b372535362a63265326320321075ba53ba65a7b754b354a5b3b7a374a3a653a2532153605265326571a35143515341504140316320612075ba54ba43bab4a5b3a5b754a5b3b7a36052a53243517541a3415041743043b5b35454b3a2b3a341a531403143ba43b5a1b454b1 box19941_26_gram443_run0_eq (box19941_26_gram443_run32_eq)

def box19941_26_gram443 : Tree 12 := .close 59 0x32a6327663a5a6756375a5b372535362a63265326320321075ba53ba65a7b754b354a5b3b7a374a3a653a2532153605265326571a35143515341504140316320612075ba54ba43bab4a5b3a5b754a5b3b7a36052a53243517541a3415041743043b5b35454b3a2b3a341a531403143ba43b5a1b454b1
private theorem box19941_26_gram443_checked : box19941_26_gram443.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram442_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram443_run (by decide +kernel)

private def box19941_26_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram442_right.bind (run row19941Orientation.signs 2 0x43ba54b1))).map Grid.toRows)
private def box19941_26_gram444_run0 : Option (Grid 12) := box19941_26_gram444_run0Rows.map Grid.ofRows
private theorem box19941_26_gram444_run0_eq : (box19941_26_gram442_right.bind (run row19941Orientation.signs 2 0x43ba54b1)) = box19941_26_gram444_run0 := by decide +kernel

private theorem box19941_26_gram444_run : box19941_26_gram442_right.bind (run row19941Orientation.signs 2 0x43ba54b1) = box19941_26_gram444_run0 :=
  box19941_26_gram444_run0_eq

private def box19941_26_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram444_run0 0 0 3 11 (-53718482353669) false).map Grid.toRows)
private def box19941_26_gram444_left : Option (Grid 12) := box19941_26_gram444_leftRows.map Grid.ofRows
private theorem box19941_26_gram444_left_eq : splitChild? row19941Orientation.signs box19941_26_gram444_run0 0 0 3 11 (-53718482353669) false = box19941_26_gram444_left := by decide +kernel

private def box19941_26_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram444_run0 0 0 3 11 (-53718482353669) true).map Grid.toRows)
private def box19941_26_gram444_right : Option (Grid 12) := box19941_26_gram444_rightRows.map Grid.ofRows
private theorem box19941_26_gram444_right_eq : splitChild? row19941Orientation.signs box19941_26_gram444_run0 0 0 3 11 (-53718482353669) true = box19941_26_gram444_right := by decide +kernel

private def box19941_26_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram444_left.bind (run row19941Orientation.signs 2 0x708181b3))).map Grid.toRows)
private def box19941_26_gram445_run0 : Option (Grid 12) := box19941_26_gram445_run0Rows.map Grid.ofRows
private theorem box19941_26_gram445_run0_eq : (box19941_26_gram444_left.bind (run row19941Orientation.signs 2 0x708181b3)) = box19941_26_gram445_run0 := by decide +kernel

private theorem box19941_26_gram445_run : box19941_26_gram444_left.bind (run row19941Orientation.signs 2 0x708181b3) = box19941_26_gram445_run0 :=
  box19941_26_gram445_run0_eq

private def box19941_26_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram445_run0 0 0 4 11 (95592158019744) false).map Grid.toRows)
private def box19941_26_gram445_left : Option (Grid 12) := box19941_26_gram445_leftRows.map Grid.ofRows
private theorem box19941_26_gram445_left_eq : splitChild? row19941Orientation.signs box19941_26_gram445_run0 0 0 4 11 (95592158019744) false = box19941_26_gram445_left := by decide +kernel

private def box19941_26_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram445_run0 0 0 4 11 (95592158019744) true).map Grid.toRows)
private def box19941_26_gram445_right : Option (Grid 12) := box19941_26_gram445_rightRows.map Grid.ofRows
private theorem box19941_26_gram445_right_eq : splitChild? row19941Orientation.signs box19941_26_gram445_run0 0 0 4 11 (95592158019744) true = box19941_26_gram445_right := by decide +kernel

private def box19941_26_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram445_left.bind (run row19941Orientation.signs 22 0xa351a5b3a351a5b3a351a5b3a351a5b3a351a5b3a3514031a5b343517541a341743043ba43b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_26_gram446_run0 : Option (Grid 12) := box19941_26_gram446_run0Rows.map Grid.ofRows
private theorem box19941_26_gram446_run0_eq : (box19941_26_gram445_left.bind (run row19941Orientation.signs 22 0xa351a5b3a351a5b3a351a5b3a351a5b3a351a5b3a3514031a5b343517541a341743043ba43b5a5b4a1b454b1)) = box19941_26_gram446_run0 := by decide +kernel

private theorem box19941_26_gram446_run : box19941_26_gram445_left.bind (run row19941Orientation.signs 22 0xa351a5b3a351a5b3a351a5b3a351a5b3a351a5b3a3514031a5b343517541a341743043ba43b5a5b4a1b454b1) = box19941_26_gram446_run0 :=
  box19941_26_gram446_run0_eq

private def box19941_26_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram446_run0 0 0 1 11 (140865401964689) false).map Grid.toRows)
private def box19941_26_gram446_left : Option (Grid 12) := box19941_26_gram446_leftRows.map Grid.ofRows
private theorem box19941_26_gram446_left_eq : splitChild? row19941Orientation.signs box19941_26_gram446_run0 0 0 1 11 (140865401964689) false = box19941_26_gram446_left := by decide +kernel

private def box19941_26_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram446_run0 0 0 1 11 (140865401964689) true).map Grid.toRows)
private def box19941_26_gram446_right : Option (Grid 12) := box19941_26_gram446_rightRows.map Grid.ofRows
private theorem box19941_26_gram446_right_eq : splitChild? row19941Orientation.signs box19941_26_gram446_run0 0 0 1 11 (140865401964689) true = box19941_26_gram446_right := by decide +kernel

private def box19941_26_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram446_left.bind (run row19941Orientation.signs 25 0x70b474bab73070b46532632074ba605265326571b04150414031b7306320612060524351b0415041403143b0b75454b1b051))).map Grid.toRows)
private def box19941_26_gram447_run0 : Option (Grid 12) := box19941_26_gram447_run0Rows.map Grid.ofRows
private theorem box19941_26_gram447_run0_eq : (box19941_26_gram446_left.bind (run row19941Orientation.signs 25 0x70b474bab73070b46532632074ba605265326571b04150414031b7306320612060524351b0415041403143b0b75454b1b051)) = box19941_26_gram447_run0 := by decide +kernel

private theorem box19941_26_gram447_run : box19941_26_gram446_left.bind (run row19941Orientation.signs 25 0x70b474bab73070b46532632074ba605265326571b04150414031b7306320612060524351b0415041403143b0b75454b1b051) = box19941_26_gram447_run0 :=
  box19941_26_gram447_run0_eq

private def box19941_26_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram447_run0 0 0 3 11 (-66736577479339) false).map Grid.toRows)
private def box19941_26_gram447_left : Option (Grid 12) := box19941_26_gram447_leftRows.map Grid.ofRows
private theorem box19941_26_gram447_left_eq : splitChild? row19941Orientation.signs box19941_26_gram447_run0 0 0 3 11 (-66736577479339) false = box19941_26_gram447_left := by decide +kernel

private def box19941_26_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram447_run0 0 0 3 11 (-66736577479339) true).map Grid.toRows)
private def box19941_26_gram447_right : Option (Grid 12) := box19941_26_gram447_rightRows.map Grid.ofRows
private theorem box19941_26_gram447_right_eq : splitChild? row19941Orientation.signs box19941_26_gram447_run0 0 0 3 11 (-66736577479339) true = box19941_26_gram447_right := by decide +kernel

private def box19941_26_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram447_left.bind (run row19941Orientation.signs 12 0xa35174bab6a7a5b3a653b730a351b041403143baa5b3b253))).map Grid.toRows)
private def box19941_26_gram448_run0 : Option (Grid 12) := box19941_26_gram448_run0Rows.map Grid.ofRows
private theorem box19941_26_gram448_run0_eq : (box19941_26_gram447_left.bind (run row19941Orientation.signs 12 0xa35174bab6a7a5b3a653b730a351b041403143baa5b3b253)) = box19941_26_gram448_run0 := by decide +kernel

private theorem box19941_26_gram448_run : box19941_26_gram447_left.bind (run row19941Orientation.signs 12 0xa35174bab6a7a5b3a653b730a351b041403143baa5b3b253) = box19941_26_gram448_run0 :=
  box19941_26_gram448_run0_eq

private def box19941_26_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram448_run0 0 0 1 11 (129547090978453) false).map Grid.toRows)
private def box19941_26_gram448_left : Option (Grid 12) := box19941_26_gram448_leftRows.map Grid.ofRows
private theorem box19941_26_gram448_left_eq : splitChild? row19941Orientation.signs box19941_26_gram448_run0 0 0 1 11 (129547090978453) false = box19941_26_gram448_left := by decide +kernel

private def box19941_26_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram448_run0 0 0 1 11 (129547090978453) true).map Grid.toRows)
private def box19941_26_gram448_right : Option (Grid 12) := box19941_26_gram448_rightRows.map Grid.ofRows
private theorem box19941_26_gram448_right_eq : splitChild? row19941Orientation.signs box19941_26_gram448_run0 0 0 1 11 (129547090978453) true = box19941_26_gram448_right := by decide +kernel

private def box19941_26_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram448_left.bind (run row19941Orientation.signs 19 0xb38663a5a5b35362b6326532b671b73063206120321065a721b5a5b475b4605254b150b1b051))).map Grid.toRows)
private def box19941_26_gram449_run0 : Option (Grid 12) := box19941_26_gram449_run0Rows.map Grid.ofRows
private theorem box19941_26_gram449_run0_eq : (box19941_26_gram448_left.bind (run row19941Orientation.signs 19 0xb38663a5a5b35362b6326532b671b73063206120321065a721b5a5b475b4605254b150b1b051)) = box19941_26_gram449_run0 := by decide +kernel

private theorem box19941_26_gram449_run : box19941_26_gram448_left.bind (run row19941Orientation.signs 19 0xb38663a5a5b35362b6326532b671b73063206120321065a721b5a5b475b4605254b150b1b051) = box19941_26_gram449_run0 :=
  box19941_26_gram449_run0_eq

def box19941_26_gram449 : Tree 12 := .close 19 0xb38663a5a5b35362b6326532b671b73063206120321065a721b5a5b475b4605254b150b1b051
private theorem box19941_26_gram449_checked : box19941_26_gram449.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram448_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram449_run (by decide +kernel)

private def box19941_26_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram448_right.bind (run row19941Orientation.signs 24 0x53626381534132b0618043ba86a765a775b4a8b387b3a5b381b361b3b7a3b253605254b153b150b1b051b341b041b731))).map Grid.toRows)
private def box19941_26_gram450_run0 : Option (Grid 12) := box19941_26_gram450_run0Rows.map Grid.ofRows
private theorem box19941_26_gram450_run0_eq : (box19941_26_gram448_right.bind (run row19941Orientation.signs 24 0x53626381534132b0618043ba86a765a775b4a8b387b3a5b381b361b3b7a3b253605254b153b150b1b051b341b041b731)) = box19941_26_gram450_run0 := by decide +kernel

private theorem box19941_26_gram450_run : box19941_26_gram448_right.bind (run row19941Orientation.signs 24 0x53626381534132b0618043ba86a765a775b4a8b387b3a5b381b361b3b7a3b253605254b153b150b1b051b341b041b731) = box19941_26_gram450_run0 :=
  box19941_26_gram450_run0_eq

def box19941_26_gram450 : Tree 12 := .close 24 0x53626381534132b0618043ba86a765a775b4a8b387b3a5b381b361b3b7a3b253605254b153b150b1b051b341b041b731
private theorem box19941_26_gram450_checked : box19941_26_gram450.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram448_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram450_run (by decide +kernel)

def box19941_26_gram448 : Tree 12 := .split 12 0xa35174bab6a7a5b3a653b730a351b041403143baa5b3b253 1 11 (129547090978453) box19941_26_gram449 box19941_26_gram450
private theorem box19941_26_gram448_checked : box19941_26_gram448.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram447_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram448_run box19941_26_gram448_left_eq box19941_26_gram448_right_eq box19941_26_gram449_checked box19941_26_gram450_checked

private def box19941_26_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram447_right.bind (run row19941Orientation.signs 23 0x306263526052534150415431403143b0321054ba43ba65a721b575b4a5b3b7a3b083a653b253a341403143b0b730))).map Grid.toRows)
private def box19941_26_gram451_run0 : Option (Grid 12) := box19941_26_gram451_run0Rows.map Grid.ofRows
private theorem box19941_26_gram451_run0_eq : (box19941_26_gram447_right.bind (run row19941Orientation.signs 23 0x306263526052534150415431403143b0321054ba43ba65a721b575b4a5b3b7a3b083a653b253a341403143b0b730)) = box19941_26_gram451_run0 := by decide +kernel

private theorem box19941_26_gram451_run : box19941_26_gram447_right.bind (run row19941Orientation.signs 23 0x306263526052534150415431403143b0321054ba43ba65a721b575b4a5b3b7a3b083a653b253a341403143b0b730) = box19941_26_gram451_run0 :=
  box19941_26_gram451_run0_eq

def box19941_26_gram451 : Tree 12 := .close 23 0x306263526052534150415431403143b0321054ba43ba65a721b575b4a5b3b7a3b083a653b253a341403143b0b730
private theorem box19941_26_gram451_checked : box19941_26_gram451.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram447_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram451_run (by decide +kernel)

def box19941_26_gram447 : Tree 12 := .split 25 0x70b474bab73070b46532632074ba605265326571b04150414031b7306320612060524351b0415041403143b0b75454b1b051 3 11 (-66736577479339) box19941_26_gram448 box19941_26_gram451
private theorem box19941_26_gram447_checked : box19941_26_gram447.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram446_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram447_run box19941_26_gram447_left_eq box19941_26_gram447_right_eq box19941_26_gram448_checked box19941_26_gram451_checked

private def box19941_26_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram446_right.bind (run row19941Orientation.signs 32 0xa38663a5a67575b4a8b386b3a5b3b7a365a3b683a653b63265326381b671a351b3415341a531543132b0612074ba43baa1b4a5b381b3b7a3b253605254b150b1b051b341b041b731))).map Grid.toRows)
private def box19941_26_gram452_run0 : Option (Grid 12) := box19941_26_gram452_run0Rows.map Grid.ofRows
private theorem box19941_26_gram452_run0_eq : (box19941_26_gram446_right.bind (run row19941Orientation.signs 32 0xa38663a5a67575b4a8b386b3a5b3b7a365a3b683a653b63265326381b671a351b3415341a531543132b0612074ba43baa1b4a5b381b3b7a3b253605254b150b1b051b341b041b731)) = box19941_26_gram452_run0 := by decide +kernel

private def box19941_26_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram452_run0.bind (run row19941Orientation.signs 4 0xa38663a5a67575b4))).map Grid.toRows)
private def box19941_26_gram452_run32 : Option (Grid 12) := box19941_26_gram452_run32Rows.map Grid.ofRows
private theorem box19941_26_gram452_run32_eq : (box19941_26_gram452_run0.bind (run row19941Orientation.signs 4 0xa38663a5a67575b4)) = box19941_26_gram452_run32 := by decide +kernel

private theorem box19941_26_gram452_run : box19941_26_gram446_right.bind (run row19941Orientation.signs 36 0xa38663a5a67575b4a8b386b3a5b3b7a365a3b683a653b63265326381b671a351b3415341a531543132b0612074ba43baa1b4a5b381b3b7a3b253605254b150b1b051b341b041b731) = box19941_26_gram452_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xa38663a5a67575b4a8b386b3a5b3b7a365a3b683a653b63265326381b671a351b3415341a531543132b0612074ba43baa1b4a5b381b3b7a3b253605254b150b1b051b341b041b731 box19941_26_gram452_run0_eq (box19941_26_gram452_run32_eq)

def box19941_26_gram452 : Tree 12 := .close 36 0xa38663a5a67575b4a8b386b3a5b3b7a365a3b683a653b63265326381b671a351b3415341a531543132b0612074ba43baa1b4a5b381b3b7a3b253605254b150b1b051b341b041b731
private theorem box19941_26_gram452_checked : box19941_26_gram452.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram446_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram452_run (by decide +kernel)

def box19941_26_gram446 : Tree 12 := .split 22 0xa351a5b3a351a5b3a351a5b3a351a5b3a351a5b3a3514031a5b343517541a341743043ba43b5a5b4a1b454b1 1 11 (140865401964689) box19941_26_gram447 box19941_26_gram452
private theorem box19941_26_gram446_checked : box19941_26_gram446.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram445_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram446_run box19941_26_gram446_left_eq box19941_26_gram446_right_eq box19941_26_gram447_checked box19941_26_gram452_checked

private def box19941_26_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram445_right.bind (run row19941Orientation.signs 4 0x435143baa5b4a1b4))).map Grid.toRows)
private def box19941_26_gram453_run0 : Option (Grid 12) := box19941_26_gram453_run0Rows.map Grid.ofRows
private theorem box19941_26_gram453_run0_eq : (box19941_26_gram445_right.bind (run row19941Orientation.signs 4 0x435143baa5b4a1b4)) = box19941_26_gram453_run0 := by decide +kernel

private theorem box19941_26_gram453_run : box19941_26_gram445_right.bind (run row19941Orientation.signs 4 0x435143baa5b4a1b4) = box19941_26_gram453_run0 :=
  box19941_26_gram453_run0_eq

private def box19941_26_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram453_run0 0 0 1 11 (140865401964689) false).map Grid.toRows)
private def box19941_26_gram453_left : Option (Grid 12) := box19941_26_gram453_leftRows.map Grid.ofRows
private theorem box19941_26_gram453_left_eq : splitChild? row19941Orientation.signs box19941_26_gram453_run0 0 0 1 11 (140865401964689) false = box19941_26_gram453_left := by decide +kernel

private def box19941_26_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram453_run0 0 0 1 11 (140865401964689) true).map Grid.toRows)
private def box19941_26_gram453_right : Option (Grid 12) := box19941_26_gram453_rightRows.map Grid.ofRows
private theorem box19941_26_gram453_right_eq : splitChild? row19941Orientation.signs box19941_26_gram453_run0 0 0 1 11 (140865401964689) true = box19941_26_gram453_right := by decide +kernel

private def box19941_26_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram453_left.bind (run row19941Orientation.signs 32 0x74bab974b74174ba91749783b74174ba93b8b97487b3b74174bab74174bab74174ba91a4a974a354b74174bab73070b4403174baa5b343517541b730a1b454b1a351b051b731))).map Grid.toRows)
private def box19941_26_gram454_run0 : Option (Grid 12) := box19941_26_gram454_run0Rows.map Grid.ofRows
private theorem box19941_26_gram454_run0_eq : (box19941_26_gram453_left.bind (run row19941Orientation.signs 32 0x74bab974b74174ba91749783b74174ba93b8b97487b3b74174bab74174bab74174ba91a4a974a354b74174bab73070b4403174baa5b343517541b730a1b454b1a351b051b731)) = box19941_26_gram454_run0 := by decide +kernel

private def box19941_26_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram454_run0.bind (run row19941Orientation.signs 3 0x74bab974b741))).map Grid.toRows)
private def box19941_26_gram454_run32 : Option (Grid 12) := box19941_26_gram454_run32Rows.map Grid.ofRows
private theorem box19941_26_gram454_run32_eq : (box19941_26_gram454_run0.bind (run row19941Orientation.signs 3 0x74bab974b741)) = box19941_26_gram454_run32 := by decide +kernel

private theorem box19941_26_gram454_run : box19941_26_gram453_left.bind (run row19941Orientation.signs 35 0x74bab974b74174ba91749783b74174ba93b8b97487b3b74174bab74174bab74174ba91a4a974a354b74174bab73070b4403174baa5b343517541b730a1b454b1a351b051b731) = box19941_26_gram454_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x74bab974b74174ba91749783b74174ba93b8b97487b3b74174bab74174bab74174ba91a4a974a354b74174bab73070b4403174baa5b343517541b730a1b454b1a351b051b731 box19941_26_gram454_run0_eq (box19941_26_gram454_run32_eq)

private def box19941_26_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram454_run32 0 0 3 11 (-66736577479339) false).map Grid.toRows)
private def box19941_26_gram454_left : Option (Grid 12) := box19941_26_gram454_leftRows.map Grid.ofRows
private theorem box19941_26_gram454_left_eq : splitChild? row19941Orientation.signs box19941_26_gram454_run32 0 0 3 11 (-66736577479339) false = box19941_26_gram454_left := by decide +kernel

private def box19941_26_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram454_run32 0 0 3 11 (-66736577479339) true).map Grid.toRows)
private def box19941_26_gram454_right : Option (Grid 12) := box19941_26_gram454_rightRows.map Grid.ofRows
private theorem box19941_26_gram454_right_eq : splitChild? row19941Orientation.signs box19941_26_gram454_run32 0 0 3 11 (-66736577479339) true = box19941_26_gram454_right := by decide +kernel

private def box19941_26_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram454_left.bind (run row19941Orientation.signs 2 0x42b1b253))).map Grid.toRows)
private def box19941_26_gram455_run0 : Option (Grid 12) := box19941_26_gram455_run0Rows.map Grid.ofRows
private theorem box19941_26_gram455_run0_eq : (box19941_26_gram454_left.bind (run row19941Orientation.signs 2 0x42b1b253)) = box19941_26_gram455_run0 := by decide +kernel

private theorem box19941_26_gram455_run : box19941_26_gram454_left.bind (run row19941Orientation.signs 2 0x42b1b253) = box19941_26_gram455_run0 :=
  box19941_26_gram455_run0_eq

private def box19941_26_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram455_run0 0 0 4 11 (106910469005980) false).map Grid.toRows)
private def box19941_26_gram455_left : Option (Grid 12) := box19941_26_gram455_leftRows.map Grid.ofRows
private theorem box19941_26_gram455_left_eq : splitChild? row19941Orientation.signs box19941_26_gram455_run0 0 0 4 11 (106910469005980) false = box19941_26_gram455_left := by decide +kernel

private def box19941_26_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram455_run0 0 0 4 11 (106910469005980) true).map Grid.toRows)
private def box19941_26_gram455_right : Option (Grid 12) := box19941_26_gram455_rightRows.map Grid.ofRows
private theorem box19941_26_gram455_right_eq : splitChild? row19941Orientation.signs box19941_26_gram455_run0 0 0 4 11 (106910469005980) true = box19941_26_gram455_right := by decide +kernel

private def box19941_26_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram455_left.bind (run row19941Orientation.signs 32 0x312032baa296a375a5b3a2b3b25321535362a63263b8b6a765a7a296a5b3a6326391a29675b4a2b3a6536153615265326391a35193b8b974a974917461526532b74174ba63b8a5b39783b671a351b741612074ba93b8b97487b3a5b392b3605265719371b741a34150414031612074ba60524351b7415041403174ba43baa9b4a1b454b1b741))).map Grid.toRows)
private def box19941_26_gram456_run0 : Option (Grid 12) := box19941_26_gram456_run0Rows.map Grid.ofRows
private theorem box19941_26_gram456_run0_eq : (box19941_26_gram455_left.bind (run row19941Orientation.signs 32 0x312032baa296a375a5b3a2b3b25321535362a63263b8b6a765a7a296a5b3a6326391a29675b4a2b3a6536153615265326391a35193b8b974a974917461526532b74174ba63b8a5b39783b671a351b741612074ba93b8b97487b3a5b392b3605265719371b741a34150414031612074ba60524351b7415041403174ba43baa9b4a1b454b1b741)) = box19941_26_gram456_run0 := by decide +kernel

private def box19941_26_gram456_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram456_run0.bind (run row19941Orientation.signs 32 0x312032baa296a375a5b3a2b3b25321535362a63263b8b6a765a7a296a5b3a6326391a29675b4a2b3a6536153615265326391a35193b8b974a974917461526532b74174ba63b8))).map Grid.toRows)
private def box19941_26_gram456_run32 : Option (Grid 12) := box19941_26_gram456_run32Rows.map Grid.ofRows
private theorem box19941_26_gram456_run32_eq : (box19941_26_gram456_run0.bind (run row19941Orientation.signs 32 0x312032baa296a375a5b3a2b3b25321535362a63263b8b6a765a7a296a5b3a6326391a29675b4a2b3a6536153615265326391a35193b8b974a974917461526532b74174ba63b8)) = box19941_26_gram456_run32 := by decide +kernel

private def box19941_26_gram456_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram456_run32.bind (run row19941Orientation.signs 3 0x312032baa296))).map Grid.toRows)
private def box19941_26_gram456_run64 : Option (Grid 12) := box19941_26_gram456_run64Rows.map Grid.ofRows
private theorem box19941_26_gram456_run64_eq : (box19941_26_gram456_run32.bind (run row19941Orientation.signs 3 0x312032baa296)) = box19941_26_gram456_run64 := by decide +kernel

private theorem box19941_26_gram456_run : box19941_26_gram455_left.bind (run row19941Orientation.signs 67 0x312032baa296a375a5b3a2b3b25321535362a63263b8b6a765a7a296a5b3a6326391a29675b4a2b3a6536153615265326391a35193b8b974a974917461526532b74174ba63b8a5b39783b671a351b741612074ba93b8b97487b3a5b392b3605265719371b741a34150414031612074ba60524351b7415041403174ba43baa9b4a1b454b1b741) = box19941_26_gram456_run64 :=
  run_from_eq row19941Orientation.signs 32 35 0x312032baa296a375a5b3a2b3b25321535362a63263b8b6a765a7a296a5b3a6326391a29675b4a2b3a6536153615265326391a35193b8b974a974917461526532b74174ba63b8a5b39783b671a351b741612074ba93b8b97487b3a5b392b3605265719371b741a34150414031612074ba60524351b7415041403174ba43baa9b4a1b454b1b741 box19941_26_gram456_run0_eq (run_from_eq row19941Orientation.signs 32 3 0x312032baa296a375a5b3a2b3b25321535362a63263b8b6a765a7a296a5b3a6326391a29675b4a2b3a6536153615265326391a35193b8b974a974917461526532b74174ba63b8 box19941_26_gram456_run32_eq (box19941_26_gram456_run64_eq))

def box19941_26_gram456 : Tree 12 := .close 67 0x312032baa296a375a5b3a2b3b25321535362a63263b8b6a765a7a296a5b3a6326391a29675b4a2b3a6536153615265326391a35193b8b974a974917461526532b74174ba63b8a5b39783b671a351b741612074ba93b8b97487b3a5b392b3605265719371b741a34150414031612074ba60524351b7415041403174ba43baa9b4a1b454b1b741
private theorem box19941_26_gram456_checked : box19941_26_gram456.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram455_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram456_run (by decide +kernel)

private def box19941_26_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram455_right.bind (run row19941Orientation.signs 32 0x42ba429792a6a2967296a675a9b475b47294a6b3a5b3a2b392b3b983b6326532a3916391a9719371973174ba93b8b6a7b97491749783a653615361526532b74174ba93b863b8a5b4a1b4b97487b354b1b671b741))).map Grid.toRows)
private def box19941_26_gram457_run0 : Option (Grid 12) := box19941_26_gram457_run0Rows.map Grid.ofRows
private theorem box19941_26_gram457_run0_eq : (box19941_26_gram455_right.bind (run row19941Orientation.signs 32 0x42ba429792a6a2967296a675a9b475b47294a6b3a5b3a2b392b3b983b6326532a3916391a9719371973174ba93b8b6a7b97491749783a653615361526532b74174ba93b863b8a5b4a1b4b97487b354b1b671b741)) = box19941_26_gram457_run0 := by decide +kernel

private def box19941_26_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram457_run0.bind (run row19941Orientation.signs 10 0x42ba429792a6a2967296a675a9b475b47294a6b3))).map Grid.toRows)
private def box19941_26_gram457_run32 : Option (Grid 12) := box19941_26_gram457_run32Rows.map Grid.ofRows
private theorem box19941_26_gram457_run32_eq : (box19941_26_gram457_run0.bind (run row19941Orientation.signs 10 0x42ba429792a6a2967296a675a9b475b47294a6b3)) = box19941_26_gram457_run32 := by decide +kernel

private theorem box19941_26_gram457_run : box19941_26_gram455_right.bind (run row19941Orientation.signs 42 0x42ba429792a6a2967296a675a9b475b47294a6b3a5b3a2b392b3b983b6326532a3916391a9719371973174ba93b8b6a7b97491749783a653615361526532b74174ba93b863b8a5b4a1b4b97487b354b1b671b741) = box19941_26_gram457_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x42ba429792a6a2967296a675a9b475b47294a6b3a5b3a2b392b3b983b6326532a3916391a9719371973174ba93b8b6a7b97491749783a653615361526532b74174ba93b863b8a5b4a1b4b97487b354b1b671b741 box19941_26_gram457_run0_eq (box19941_26_gram457_run32_eq)

def box19941_26_gram457 : Tree 12 := .close 42 0x42ba429792a6a2967296a675a9b475b47294a6b3a5b3a2b392b3b983b6326532a3916391a9719371973174ba93b8b6a7b97491749783a653615361526532b74174ba93b863b8a5b4a1b4b97487b354b1b671b741
private theorem box19941_26_gram457_checked : box19941_26_gram457.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram455_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram457_run (by decide +kernel)

def box19941_26_gram455 : Tree 12 := .split 2 0x42b1b253 4 11 (106910469005980) box19941_26_gram456 box19941_26_gram457
private theorem box19941_26_gram455_checked : box19941_26_gram455.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram454_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram455_run box19941_26_gram455_left_eq box19941_26_gram455_right_eq box19941_26_gram456_checked box19941_26_gram457_checked

private def box19941_26_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram454_right.bind (run row19941Orientation.signs 32 0x321032ba21baa276a3757294a5b3a2b39783a653b2535362653242b12130321074ba93b863b8729621b5a37575b4b97487b3a5b392b3b983b253b6719371b741))).map Grid.toRows)
private def box19941_26_gram458_run0 : Option (Grid 12) := box19941_26_gram458_run0Rows.map Grid.ofRows
private theorem box19941_26_gram458_run0_eq : (box19941_26_gram454_right.bind (run row19941Orientation.signs 32 0x321032ba21baa276a3757294a5b3a2b39783a653b2535362653242b12130321074ba93b863b8729621b5a37575b4b97487b3a5b392b3b983b253b6719371b741)) = box19941_26_gram458_run0 := by decide +kernel

private theorem box19941_26_gram458_run : box19941_26_gram454_right.bind (run row19941Orientation.signs 32 0x321032ba21baa276a3757294a5b3a2b39783a653b2535362653242b12130321074ba93b863b8729621b5a37575b4b97487b3a5b392b3b983b253b6719371b741) = box19941_26_gram458_run0 :=
  box19941_26_gram458_run0_eq

def box19941_26_gram458 : Tree 12 := .close 32 0x321032ba21baa276a3757294a5b3a2b39783a653b2535362653242b12130321074ba93b863b8729621b5a37575b4b97487b3a5b392b3b983b253b6719371b741
private theorem box19941_26_gram458_checked : box19941_26_gram458.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram454_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram458_run (by decide +kernel)

def box19941_26_gram454 : Tree 12 := .split 35 0x74bab974b74174ba91749783b74174ba93b8b97487b3b74174bab74174bab74174ba91a4a974a354b74174bab73070b4403174baa5b343517541b730a1b454b1a351b051b731 3 11 (-66736577479339) box19941_26_gram455 box19941_26_gram458
private theorem box19941_26_gram454_checked : box19941_26_gram454.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram453_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram454_run box19941_26_gram454_left_eq box19941_26_gram454_right_eq box19941_26_gram455_checked box19941_26_gram458_checked

private def box19941_26_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram453_right.bind (run row19941Orientation.signs 30 0x536263b032b0b620b6a765a775b4a5b360b3a653b65265326381b081a3517541b34174ba43baa1b4a5b381b3b683b25354b143b1a351b051b341b731))).map Grid.toRows)
private def box19941_26_gram459_run0 : Option (Grid 12) := box19941_26_gram459_run0Rows.map Grid.ofRows
private theorem box19941_26_gram459_run0_eq : (box19941_26_gram453_right.bind (run row19941Orientation.signs 30 0x536263b032b0b620b6a765a775b4a5b360b3a653b65265326381b081a3517541b34174ba43baa1b4a5b381b3b683b25354b143b1a351b051b341b731)) = box19941_26_gram459_run0 := by decide +kernel

private theorem box19941_26_gram459_run : box19941_26_gram453_right.bind (run row19941Orientation.signs 30 0x536263b032b0b620b6a765a775b4a5b360b3a653b65265326381b081a3517541b34174ba43baa1b4a5b381b3b683b25354b143b1a351b051b341b731) = box19941_26_gram459_run0 :=
  box19941_26_gram459_run0_eq

def box19941_26_gram459 : Tree 12 := .close 30 0x536263b032b0b620b6a765a775b4a5b360b3a653b65265326381b081a3517541b34174ba43baa1b4a5b381b3b683b25354b143b1a351b051b341b731
private theorem box19941_26_gram459_checked : box19941_26_gram459.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram453_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram459_run (by decide +kernel)

def box19941_26_gram453 : Tree 12 := .split 4 0x435143baa5b4a1b4 1 11 (140865401964689) box19941_26_gram454 box19941_26_gram459
private theorem box19941_26_gram453_checked : box19941_26_gram453.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram445_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram453_run box19941_26_gram453_left_eq box19941_26_gram453_right_eq box19941_26_gram454_checked box19941_26_gram459_checked

def box19941_26_gram445 : Tree 12 := .split 2 0x708181b3 4 11 (95592158019744) box19941_26_gram446 box19941_26_gram453
private theorem box19941_26_gram445_checked : box19941_26_gram445.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram444_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram445_run box19941_26_gram445_left_eq box19941_26_gram445_right_eq box19941_26_gram446_checked box19941_26_gram453_checked

private def box19941_26_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram444_right.bind (run row19941Orientation.signs 16 0xb63163b0b6306130632060b26052b671b72132b050b4b683b083b253403143b0))).map Grid.toRows)
private def box19941_26_gram460_run0 : Option (Grid 12) := box19941_26_gram460_run0Rows.map Grid.ofRows
private theorem box19941_26_gram460_run0_eq : (box19941_26_gram444_right.bind (run row19941Orientation.signs 16 0xb63163b0b6306130632060b26052b671b72132b050b4b683b083b253403143b0)) = box19941_26_gram460_run0 := by decide +kernel

private theorem box19941_26_gram460_run : box19941_26_gram444_right.bind (run row19941Orientation.signs 16 0xb63163b0b6306130632060b26052b671b72132b050b4b683b083b253403143b0) = box19941_26_gram460_run0 :=
  box19941_26_gram460_run0_eq

def box19941_26_gram460 : Tree 12 := .close 16 0xb63163b0b6306130632060b26052b671b72132b050b4b683b083b253403143b0
private theorem box19941_26_gram460_checked : box19941_26_gram460.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram444_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram460_run (by decide +kernel)

def box19941_26_gram444 : Tree 12 := .split 2 0x43ba54b1 3 11 (-53718482353669) box19941_26_gram445 box19941_26_gram460
private theorem box19941_26_gram444_checked : box19941_26_gram444.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram442_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram444_run box19941_26_gram444_left_eq box19941_26_gram444_right_eq box19941_26_gram445_checked box19941_26_gram460_checked

def box19941_26_gram442 : Tree 12 := .split 1 0xb051 4 11 (72955536047272) box19941_26_gram443 box19941_26_gram444
private theorem box19941_26_gram442_checked : box19941_26_gram442.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram441_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram442_run box19941_26_gram442_left_eq box19941_26_gram442_right_eq box19941_26_gram443_checked box19941_26_gram444_checked

private def box19941_26_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram441_right.bind (run row19941Orientation.signs 23 0x706363b260b2b682605282b150b1b6816381b281b081708186718731b130821081b3b25380b1b081b351b05181b0))).map Grid.toRows)
private def box19941_26_gram461_run0 : Option (Grid 12) := box19941_26_gram461_run0Rows.map Grid.ofRows
private theorem box19941_26_gram461_run0_eq : (box19941_26_gram441_right.bind (run row19941Orientation.signs 23 0x706363b260b2b682605282b150b1b6816381b281b081708186718731b130821081b3b25380b1b081b351b05181b0)) = box19941_26_gram461_run0 := by decide +kernel

private theorem box19941_26_gram461_run : box19941_26_gram441_right.bind (run row19941Orientation.signs 23 0x706363b260b2b682605282b150b1b6816381b281b081708186718731b130821081b3b25380b1b081b351b05181b0) = box19941_26_gram461_run0 :=
  box19941_26_gram461_run0_eq

def box19941_26_gram461 : Tree 12 := .close 23 0x706363b260b2b682605282b150b1b6816381b281b081708186718731b130821081b3b25380b1b081b351b05181b0
private theorem box19941_26_gram461_checked : box19941_26_gram461.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram441_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram461_run (by decide +kernel)

def box19941_26_gram441 : Tree 12 := .split 3 0xa2b5b083b253 1 11 (163502023937161) box19941_26_gram442 box19941_26_gram461
theorem box19941_26_gram441_checked : box19941_26_gram441.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram427_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram441_run box19941_26_gram441_left_eq box19941_26_gram441_right_eq box19941_26_gram442_checked box19941_26_gram461_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
