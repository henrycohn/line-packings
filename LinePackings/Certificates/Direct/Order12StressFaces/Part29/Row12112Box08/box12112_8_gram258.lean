module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

/-! # Gram checks for row 12112 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_8_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram208_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_8_gram258_run0 : Option (Grid 12) := box12112_8_gram258_run0Rows.map Grid.ofRows
private theorem box12112_8_gram258_run0_eq : (box12112_8_gram208_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_8_gram258_run0 := by decide +kernel

private theorem box12112_8_gram258_run : box12112_8_gram208_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_8_gram258_run0 :=
  box12112_8_gram258_run0_eq

private def box12112_8_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram258_run0 0 0 2 8 (-64791291125861) false).map Grid.toRows)
private def box12112_8_gram258_left : Option (Grid 12) := box12112_8_gram258_leftRows.map Grid.ofRows
private theorem box12112_8_gram258_left_eq : splitChild? row12112Orientation.signs box12112_8_gram258_run0 0 0 2 8 (-64791291125861) false = box12112_8_gram258_left := by decide +kernel

private def box12112_8_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram258_run0 0 0 2 8 (-64791291125861) true).map Grid.toRows)
private def box12112_8_gram258_right : Option (Grid 12) := box12112_8_gram258_rightRows.map Grid.ofRows
private theorem box12112_8_gram258_right_eq : splitChild? row12112Orientation.signs box12112_8_gram258_run0 0 0 2 8 (-64791291125861) true = box12112_8_gram258_right := by decide +kernel

private theorem box12112_8_gram259_run : box12112_8_gram258_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram258_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram258_left

private def box12112_8_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram258_left 0 0 2 3 (50884853689072) false).map Grid.toRows)
private def box12112_8_gram259_left : Option (Grid 12) := box12112_8_gram259_leftRows.map Grid.ofRows
private theorem box12112_8_gram259_left_eq : splitChild? row12112Orientation.signs box12112_8_gram258_left 0 0 2 3 (50884853689072) false = box12112_8_gram259_left := by decide +kernel

private def box12112_8_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram258_left 0 0 2 3 (50884853689072) true).map Grid.toRows)
private def box12112_8_gram259_right : Option (Grid 12) := box12112_8_gram259_rightRows.map Grid.ofRows
private theorem box12112_8_gram259_right_eq : splitChild? row12112Orientation.signs box12112_8_gram258_left 0 0 2 3 (50884853689072) true = box12112_8_gram259_right := by decide +kernel

private def box12112_8_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram259_left.bind (run row12112Orientation.signs 9 0x512053865086726360828632768386526532))).map Grid.toRows)
private def box12112_8_gram260_run0 : Option (Grid 12) := box12112_8_gram260_run0Rows.map Grid.ofRows
private theorem box12112_8_gram260_run0_eq : (box12112_8_gram259_left.bind (run row12112Orientation.signs 9 0x512053865086726360828632768386526532)) = box12112_8_gram260_run0 := by decide +kernel

private theorem box12112_8_gram260_run : box12112_8_gram259_left.bind (run row12112Orientation.signs 9 0x512053865086726360828632768386526532) = box12112_8_gram260_run0 :=
  box12112_8_gram260_run0_eq

private def box12112_8_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram260_run0 0 0 3 6 (-11435552781389) false).map Grid.toRows)
private def box12112_8_gram260_left : Option (Grid 12) := box12112_8_gram260_leftRows.map Grid.ofRows
private theorem box12112_8_gram260_left_eq : splitChild? row12112Orientation.signs box12112_8_gram260_run0 0 0 3 6 (-11435552781389) false = box12112_8_gram260_left := by decide +kernel

private def box12112_8_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram260_run0 0 0 3 6 (-11435552781389) true).map Grid.toRows)
private def box12112_8_gram260_right : Option (Grid 12) := box12112_8_gram260_rightRows.map Grid.ofRows
private theorem box12112_8_gram260_right_eq : splitChild? row12112Orientation.signs box12112_8_gram260_run0 0 0 3 6 (-11435552781389) true = box12112_8_gram260_right := by decide +kernel

private def box12112_8_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram260_left.bind (run row12112Orientation.signs 10 0x81638153653253867683b2635163653261326130))).map Grid.toRows)
private def box12112_8_gram261_run0 : Option (Grid 12) := box12112_8_gram261_run0Rows.map Grid.ofRows
private theorem box12112_8_gram261_run0_eq : (box12112_8_gram260_left.bind (run row12112Orientation.signs 10 0x81638153653253867683b2635163653261326130)) = box12112_8_gram261_run0 := by decide +kernel

private theorem box12112_8_gram261_run : box12112_8_gram260_left.bind (run row12112Orientation.signs 10 0x81638153653253867683b2635163653261326130) = box12112_8_gram261_run0 :=
  box12112_8_gram261_run0_eq

private def box12112_8_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram261_run0 0 0 2 8 (-90686812038996) false).map Grid.toRows)
private def box12112_8_gram261_left : Option (Grid 12) := box12112_8_gram261_leftRows.map Grid.ofRows
private theorem box12112_8_gram261_left_eq : splitChild? row12112Orientation.signs box12112_8_gram261_run0 0 0 2 8 (-90686812038996) false = box12112_8_gram261_left := by decide +kernel

private def box12112_8_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram261_run0 0 0 2 8 (-90686812038996) true).map Grid.toRows)
private def box12112_8_gram261_right : Option (Grid 12) := box12112_8_gram261_rightRows.map Grid.ofRows
private theorem box12112_8_gram261_right_eq : splitChild? row12112Orientation.signs box12112_8_gram261_run0 0 0 2 8 (-90686812038996) true = box12112_8_gram261_right := by decide +kernel

private def box12112_8_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram261_left.bind (run row12112Orientation.signs 32 0xa0525032a2312130a320a3b8a2b832b8a0b8b387a1875386a8b5a38586b382b3b283b873b563b263b082a052b83265328132b0322130a7b832b7b3875386a8b586b3b873b863b563b263b063b387b873b863b387b873b863b372b27672835082))).map Grid.toRows)
private def box12112_8_gram262_run0 : Option (Grid 12) := box12112_8_gram262_run0Rows.map Grid.ofRows
private theorem box12112_8_gram262_run0_eq : (box12112_8_gram261_left.bind (run row12112Orientation.signs 32 0xa0525032a2312130a320a3b8a2b832b8a0b8b387a1875386a8b5a38586b382b3b283b873b563b263b082a052b83265328132b0322130a7b832b7b3875386a8b586b3b873b863b563b263b063b387b873b863b387b873b863b372b27672835082)) = box12112_8_gram262_run0 := by decide +kernel

private def box12112_8_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram262_run0.bind (run row12112Orientation.signs 16 0xa0525032a2312130a320a3b8a2b832b8a0b8b387a1875386a8b5a38586b382b3))).map Grid.toRows)
private def box12112_8_gram262_run32 : Option (Grid 12) := box12112_8_gram262_run32Rows.map Grid.ofRows
private theorem box12112_8_gram262_run32_eq : (box12112_8_gram262_run0.bind (run row12112Orientation.signs 16 0xa0525032a2312130a320a3b8a2b832b8a0b8b387a1875386a8b5a38586b382b3)) = box12112_8_gram262_run32 := by decide +kernel

private theorem box12112_8_gram262_run : box12112_8_gram261_left.bind (run row12112Orientation.signs 48 0xa0525032a2312130a320a3b8a2b832b8a0b8b387a1875386a8b5a38586b382b3b283b873b563b263b082a052b83265328132b0322130a7b832b7b3875386a8b586b3b873b863b563b263b063b387b873b863b387b873b863b372b27672835082) = box12112_8_gram262_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xa0525032a2312130a320a3b8a2b832b8a0b8b387a1875386a8b5a38586b382b3b283b873b563b263b082a052b83265328132b0322130a7b832b7b3875386a8b586b3b873b863b563b263b063b387b873b863b387b873b863b372b27672835082 box12112_8_gram262_run0_eq (box12112_8_gram262_run32_eq)

def box12112_8_gram262 : Tree 12 := .close 48 0xa0525032a2312130a320a3b8a2b832b8a0b8b387a1875386a8b5a38586b382b3b283b873b563b263b082a052b83265328132b0322130a7b832b7b3875386a8b586b3b873b863b563b263b063b387b873b863b387b873b863b372b27672835082
private theorem box12112_8_gram262_checked : box12112_8_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram261_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram262_run (by decide +kernel)

private def box12112_8_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram261_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_8_gram263_run0 : Option (Grid 12) := box12112_8_gram263_run0Rows.map Grid.ofRows
private theorem box12112_8_gram263_run0_eq : (box12112_8_gram261_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_8_gram263_run0 := by decide +kernel

private theorem box12112_8_gram263_run : box12112_8_gram261_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_8_gram263_run0 :=
  box12112_8_gram263_run0_eq

def box12112_8_gram263 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_8_gram263_checked : box12112_8_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram261_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram263_run (by decide +kernel)

def box12112_8_gram261 : Tree 12 := .split 10 0x81638153653253867683b2635163653261326130 2 8 (-90686812038996) box12112_8_gram262 box12112_8_gram263
private theorem box12112_8_gram261_checked : box12112_8_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram260_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram261_run box12112_8_gram261_left_eq box12112_8_gram261_right_eq box12112_8_gram262_checked box12112_8_gram263_checked

private def box12112_8_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram260_right.bind (run row12112Orientation.signs 16 0x837676b3863263b7b3877683b873b863b372863263b7b2767683728382638632))).map Grid.toRows)
private def box12112_8_gram264_run0 : Option (Grid 12) := box12112_8_gram264_run0Rows.map Grid.ofRows
private theorem box12112_8_gram264_run0_eq : (box12112_8_gram260_right.bind (run row12112Orientation.signs 16 0x837676b3863263b7b3877683b873b863b372863263b7b2767683728382638632)) = box12112_8_gram264_run0 := by decide +kernel

private theorem box12112_8_gram264_run : box12112_8_gram260_right.bind (run row12112Orientation.signs 16 0x837676b3863263b7b3877683b873b863b372863263b7b2767683728382638632) = box12112_8_gram264_run0 :=
  box12112_8_gram264_run0_eq

def box12112_8_gram264 : Tree 12 := .close 16 0x837676b3863263b7b3877683b873b863b372863263b7b2767683728382638632
private theorem box12112_8_gram264_checked : box12112_8_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram260_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram264_run (by decide +kernel)

def box12112_8_gram260 : Tree 12 := .split 9 0x512053865086726360828632768386526532 3 6 (-11435552781389) box12112_8_gram261 box12112_8_gram264
private theorem box12112_8_gram260_checked : box12112_8_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram259_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram260_run box12112_8_gram260_left_eq box12112_8_gram260_right_eq box12112_8_gram261_checked box12112_8_gram264_checked

private def box12112_8_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram259_right.bind (run row12112Orientation.signs 5 0x51205063653260322130))).map Grid.toRows)
private def box12112_8_gram265_run0 : Option (Grid 12) := box12112_8_gram265_run0Rows.map Grid.ofRows
private theorem box12112_8_gram265_run0_eq : (box12112_8_gram259_right.bind (run row12112Orientation.signs 5 0x51205063653260322130)) = box12112_8_gram265_run0 := by decide +kernel

private theorem box12112_8_gram265_run : box12112_8_gram259_right.bind (run row12112Orientation.signs 5 0x51205063653260322130) = box12112_8_gram265_run0 :=
  box12112_8_gram265_run0_eq

private def box12112_8_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram265_run0 0 0 3 6 (-11435552781389) false).map Grid.toRows)
private def box12112_8_gram265_left : Option (Grid 12) := box12112_8_gram265_leftRows.map Grid.ofRows
private theorem box12112_8_gram265_left_eq : splitChild? row12112Orientation.signs box12112_8_gram265_run0 0 0 3 6 (-11435552781389) false = box12112_8_gram265_left := by decide +kernel

private def box12112_8_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram265_run0 0 0 3 6 (-11435552781389) true).map Grid.toRows)
private def box12112_8_gram265_right : Option (Grid 12) := box12112_8_gram265_rightRows.map Grid.ofRows
private theorem box12112_8_gram265_right_eq : splitChild? row12112Orientation.signs box12112_8_gram265_run0 0 0 3 6 (-11435552781389) true = box12112_8_gram265_right := by decide +kernel

private def box12112_8_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram265_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_8_gram266_run0 : Option (Grid 12) := box12112_8_gram266_run0Rows.map Grid.ofRows
private theorem box12112_8_gram266_run0_eq : (box12112_8_gram265_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_8_gram266_run0 := by decide +kernel

private theorem box12112_8_gram266_run : box12112_8_gram265_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_8_gram266_run0 :=
  box12112_8_gram266_run0_eq

private def box12112_8_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram266_run0 0 0 2 8 (-88234466724836) false).map Grid.toRows)
private def box12112_8_gram266_left : Option (Grid 12) := box12112_8_gram266_leftRows.map Grid.ofRows
private theorem box12112_8_gram266_left_eq : splitChild? row12112Orientation.signs box12112_8_gram266_run0 0 0 2 8 (-88234466724836) false = box12112_8_gram266_left := by decide +kernel

private def box12112_8_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram266_run0 0 0 2 8 (-88234466724836) true).map Grid.toRows)
private def box12112_8_gram266_right : Option (Grid 12) := box12112_8_gram266_rightRows.map Grid.ofRows
private theorem box12112_8_gram266_right_eq : splitChild? row12112Orientation.signs box12112_8_gram266_run0 0 0 2 8 (-88234466724836) true = box12112_8_gram266_right := by decide +kernel

private theorem box12112_8_gram267_run : box12112_8_gram266_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram266_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram266_left

private def box12112_8_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram266_left 0 0 2 3 (67374810569653) false).map Grid.toRows)
private def box12112_8_gram267_left : Option (Grid 12) := box12112_8_gram267_leftRows.map Grid.ofRows
private theorem box12112_8_gram267_left_eq : splitChild? row12112Orientation.signs box12112_8_gram266_left 0 0 2 3 (67374810569653) false = box12112_8_gram267_left := by decide +kernel

private def box12112_8_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram266_left 0 0 2 3 (67374810569653) true).map Grid.toRows)
private def box12112_8_gram267_right : Option (Grid 12) := box12112_8_gram267_rightRows.map Grid.ofRows
private theorem box12112_8_gram267_right_eq : splitChild? row12112Orientation.signs box12112_8_gram266_left 0 0 2 3 (67374810569653) true = box12112_8_gram267_right := by decide +kernel

private def box12112_8_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram267_left.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b563b263b832b532b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b263b832b387b873b263b372b832b263b372b263b372b276b16576838632728353825182865265328132613251322130))).map Grid.toRows)
private def box12112_8_gram268_run0 : Option (Grid 12) := box12112_8_gram268_run0Rows.map Grid.ofRows
private theorem box12112_8_gram268_run0_eq : (box12112_8_gram267_left.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b563b263b832b532b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b263b832b387b873b263b372b832b263b372b263b372b276b16576838632728353825182865265328132613251322130)) = box12112_8_gram268_run0 := by decide +kernel

private def box12112_8_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram268_run0.bind (run row12112Orientation.signs 22 0xa2b8b387a8b5b873b563b263b832b532b38776b3b873b263b832b387b873b263b832b387b873b263b832b387))).map Grid.toRows)
private def box12112_8_gram268_run32 : Option (Grid 12) := box12112_8_gram268_run32Rows.map Grid.ofRows
private theorem box12112_8_gram268_run32_eq : (box12112_8_gram268_run0.bind (run row12112Orientation.signs 22 0xa2b8b387a8b5b873b563b263b832b532b38776b3b873b263b832b387b873b263b832b387b873b263b832b387)) = box12112_8_gram268_run32 := by decide +kernel

private theorem box12112_8_gram268_run : box12112_8_gram267_left.bind (run row12112Orientation.signs 54 0xa2b8b387a8b5b873b563b263b832b532b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b263b832b387b873b263b372b832b263b372b263b372b276b16576838632728353825182865265328132613251322130) = box12112_8_gram268_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xa2b8b387a8b5b873b563b263b832b532b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b263b832b387b873b263b372b832b263b372b263b372b276b16576838632728353825182865265328132613251322130 box12112_8_gram268_run0_eq (box12112_8_gram268_run32_eq)

private def box12112_8_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram268_run32 0 0 3 6 (-23484769309228) false).map Grid.toRows)
private def box12112_8_gram268_left : Option (Grid 12) := box12112_8_gram268_leftRows.map Grid.ofRows
private theorem box12112_8_gram268_left_eq : splitChild? row12112Orientation.signs box12112_8_gram268_run32 0 0 3 6 (-23484769309228) false = box12112_8_gram268_left := by decide +kernel

private def box12112_8_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram268_run32 0 0 3 6 (-23484769309228) true).map Grid.toRows)
private def box12112_8_gram268_right : Option (Grid 12) := box12112_8_gram268_rightRows.map Grid.ofRows
private theorem box12112_8_gram268_right_eq : splitChild? row12112Orientation.signs box12112_8_gram268_run32 0 0 3 6 (-23484769309228) true = box12112_8_gram268_right := by decide +kernel

private def box12112_8_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram268_left.bind (run row12112Orientation.signs 8 0xb1a5a194b56391826532b132928686b3))).map Grid.toRows)
private def box12112_8_gram269_run0 : Option (Grid 12) := box12112_8_gram269_run0Rows.map Grid.ofRows
private theorem box12112_8_gram269_run0_eq : (box12112_8_gram268_left.bind (run row12112Orientation.signs 8 0xb1a5a194b56391826532b132928686b3)) = box12112_8_gram269_run0 := by decide +kernel

private theorem box12112_8_gram269_run : box12112_8_gram268_left.bind (run row12112Orientation.signs 8 0xb1a5a194b56391826532b132928686b3) = box12112_8_gram269_run0 :=
  box12112_8_gram269_run0_eq

def box12112_8_gram269 : Tree 12 := .close 8 0xb1a5a194b56391826532b132928686b3
private theorem box12112_8_gram269_checked : box12112_8_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram268_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram269_run (by decide +kernel)

private def box12112_8_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram268_right.bind (run row12112Orientation.signs 15 0x81535182815281328251532151ba5386b1a58673b563a15286326532b132))).map Grid.toRows)
private def box12112_8_gram270_run0 : Option (Grid 12) := box12112_8_gram270_run0Rows.map Grid.ofRows
private theorem box12112_8_gram270_run0_eq : (box12112_8_gram268_right.bind (run row12112Orientation.signs 15 0x81535182815281328251532151ba5386b1a58673b563a15286326532b132)) = box12112_8_gram270_run0 := by decide +kernel

private theorem box12112_8_gram270_run : box12112_8_gram268_right.bind (run row12112Orientation.signs 15 0x81535182815281328251532151ba5386b1a58673b563a15286326532b132) = box12112_8_gram270_run0 :=
  box12112_8_gram270_run0_eq

def box12112_8_gram270 : Tree 12 := .close 15 0x81535182815281328251532151ba5386b1a58673b563a15286326532b132
private theorem box12112_8_gram270_checked : box12112_8_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram268_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram270_run (by decide +kernel)

def box12112_8_gram268 : Tree 12 := .split 54 0xa2b8b387a8b5b873b563b263b832b532b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b263b832b387b873b263b372b832b263b372b263b372b276b16576838632728353825182865265328132613251322130 3 6 (-23484769309228) box12112_8_gram269 box12112_8_gram270
private theorem box12112_8_gram268_checked : box12112_8_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram267_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram268_run box12112_8_gram268_left_eq box12112_8_gram268_right_eq box12112_8_gram269_checked box12112_8_gram270_checked

private def box12112_8_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram267_right.bind (run row12112Orientation.signs 14 0x90717632713270327283728190219182813292717283815251322130))).map Grid.toRows)
private def box12112_8_gram271_run0 : Option (Grid 12) := box12112_8_gram271_run0Rows.map Grid.ofRows
private theorem box12112_8_gram271_run0_eq : (box12112_8_gram267_right.bind (run row12112Orientation.signs 14 0x90717632713270327283728190219182813292717283815251322130)) = box12112_8_gram271_run0 := by decide +kernel

private theorem box12112_8_gram271_run : box12112_8_gram267_right.bind (run row12112Orientation.signs 14 0x90717632713270327283728190219182813292717283815251322130) = box12112_8_gram271_run0 :=
  box12112_8_gram271_run0_eq

private def box12112_8_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram271_run0 0 0 3 6 (-23484769309228) false).map Grid.toRows)
private def box12112_8_gram271_left : Option (Grid 12) := box12112_8_gram271_leftRows.map Grid.ofRows
private theorem box12112_8_gram271_left_eq : splitChild? row12112Orientation.signs box12112_8_gram271_run0 0 0 3 6 (-23484769309228) false = box12112_8_gram271_left := by decide +kernel

private def box12112_8_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram271_run0 0 0 3 6 (-23484769309228) true).map Grid.toRows)
private def box12112_8_gram271_right : Option (Grid 12) := box12112_8_gram271_rightRows.map Grid.ofRows
private theorem box12112_8_gram271_right_eq : splitChild? row12112Orientation.signs box12112_8_gram271_run0 0 0 3 6 (-23484769309228) true = box12112_8_gram271_right := by decide +kernel

private def box12112_8_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram271_left.bind (run row12112Orientation.signs 32 0x429692868163869064808063908290528491425186905496928661949063806395826582918293629271907186906480928690638063918250829562936286909286906380639362927190718690928690638063918293628690928690638063936286909286806386908063869080638690806386908673906393628632653261326032))).map Grid.toRows)
private def box12112_8_gram272_run0 : Option (Grid 12) := box12112_8_gram272_run0Rows.map Grid.ofRows
private theorem box12112_8_gram272_run0_eq : (box12112_8_gram271_left.bind (run row12112Orientation.signs 32 0x429692868163869064808063908290528491425186905496928661949063806395826582918293629271907186906480928690638063918250829562936286909286906380639362927190718690928690638063918293628690928690638063936286909286806386908063869080638690806386908673906393628632653261326032)) = box12112_8_gram272_run0 := by decide +kernel

private def box12112_8_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram272_run0.bind (run row12112Orientation.signs 32 0x4296928681638690648080639082905284914251869054969286619490638063958265829182936292719071869064809286906380639182508295629362869092869063))).map Grid.toRows)
private def box12112_8_gram272_run32 : Option (Grid 12) := box12112_8_gram272_run32Rows.map Grid.ofRows
private theorem box12112_8_gram272_run32_eq : (box12112_8_gram272_run0.bind (run row12112Orientation.signs 32 0x4296928681638690648080639082905284914251869054969286619490638063958265829182936292719071869064809286906380639182508295629362869092869063)) = box12112_8_gram272_run32 := by decide +kernel

private def box12112_8_gram272_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram272_run32.bind (run row12112Orientation.signs 2 0x42969286))).map Grid.toRows)
private def box12112_8_gram272_run64 : Option (Grid 12) := box12112_8_gram272_run64Rows.map Grid.ofRows
private theorem box12112_8_gram272_run64_eq : (box12112_8_gram272_run32.bind (run row12112Orientation.signs 2 0x42969286)) = box12112_8_gram272_run64 := by decide +kernel

private theorem box12112_8_gram272_run : box12112_8_gram271_left.bind (run row12112Orientation.signs 66 0x429692868163869064808063908290528491425186905496928661949063806395826582918293629271907186906480928690638063918250829562936286909286906380639362927190718690928690638063918293628690928690638063936286909286806386908063869080638690806386908673906393628632653261326032) = box12112_8_gram272_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0x429692868163869064808063908290528491425186905496928661949063806395826582918293629271907186906480928690638063918250829562936286909286906380639362927190718690928690638063918293628690928690638063936286909286806386908063869080638690806386908673906393628632653261326032 box12112_8_gram272_run0_eq (run_from_eq row12112Orientation.signs 32 2 0x4296928681638690648080639082905284914251869054969286619490638063958265829182936292719071869064809286906380639182508295629362869092869063 box12112_8_gram272_run32_eq (box12112_8_gram272_run64_eq))

private def box12112_8_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram272_run64 0 0 2 8 (-99956054524324) false).map Grid.toRows)
private def box12112_8_gram272_left : Option (Grid 12) := box12112_8_gram272_leftRows.map Grid.ofRows
private theorem box12112_8_gram272_left_eq : splitChild? row12112Orientation.signs box12112_8_gram272_run64 0 0 2 8 (-99956054524324) false = box12112_8_gram272_left := by decide +kernel

private def box12112_8_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram272_run64 0 0 2 8 (-99956054524324) true).map Grid.toRows)
private def box12112_8_gram272_right : Option (Grid 12) := box12112_8_gram272_rightRows.map Grid.ofRows
private theorem box12112_8_gram272_right_eq : splitChild? row12112Orientation.signs box12112_8_gram272_run64 0 0 2 8 (-99956054524324) true = box12112_8_gram272_right := by decide +kernel

private def box12112_8_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram272_left.bind (run row12112Orientation.signs 4 0x8641843143216480))).map Grid.toRows)
private def box12112_8_gram273_run0 : Option (Grid 12) := box12112_8_gram273_run0Rows.map Grid.ofRows
private theorem box12112_8_gram273_run0_eq : (box12112_8_gram272_left.bind (run row12112Orientation.signs 4 0x8641843143216480)) = box12112_8_gram273_run0 := by decide +kernel

private theorem box12112_8_gram273_run : box12112_8_gram272_left.bind (run row12112Orientation.signs 4 0x8641843143216480) = box12112_8_gram273_run0 :=
  box12112_8_gram273_run0_eq

def box12112_8_gram273 : Tree 12 := .close 4 0x8641843143216480
private theorem box12112_8_gram273_checked : box12112_8_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram272_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram273_run (by decide +kernel)

private def box12112_8_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram272_right.bind (run row12112Orientation.signs 4 0x8641843143216480))).map Grid.toRows)
private def box12112_8_gram274_run0 : Option (Grid 12) := box12112_8_gram274_run0Rows.map Grid.ofRows
private theorem box12112_8_gram274_run0_eq : (box12112_8_gram272_right.bind (run row12112Orientation.signs 4 0x8641843143216480)) = box12112_8_gram274_run0 := by decide +kernel

private theorem box12112_8_gram274_run : box12112_8_gram272_right.bind (run row12112Orientation.signs 4 0x8641843143216480) = box12112_8_gram274_run0 :=
  box12112_8_gram274_run0_eq

def box12112_8_gram274 : Tree 12 := .close 4 0x8641843143216480
private theorem box12112_8_gram274_checked : box12112_8_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram272_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram274_run (by decide +kernel)

def box12112_8_gram272 : Tree 12 := .split 66 0x429692868163869064808063908290528491425186905496928661949063806395826582918293629271907186906480928690638063918250829562936286909286906380639362927190718690928690638063918293628690928690638063936286909286806386908063869080638690806386908673906393628632653261326032 2 8 (-99956054524324) box12112_8_gram273 box12112_8_gram274
private theorem box12112_8_gram272_checked : box12112_8_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram271_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram272_run box12112_8_gram272_left_eq box12112_8_gram272_right_eq box12112_8_gram273_checked box12112_8_gram274_checked

private def box12112_8_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram271_right.bind (run row12112Orientation.signs 32 0xb2638063b37290718690b263806370639071869076b380637063b37276b3b263b372b263b372b263b372b263b372b263b372b263b372b263b37676838632867390639362b1627632653261326032))).map Grid.toRows)
private def box12112_8_gram275_run0 : Option (Grid 12) := box12112_8_gram275_run0Rows.map Grid.ofRows
private theorem box12112_8_gram275_run0_eq : (box12112_8_gram271_right.bind (run row12112Orientation.signs 32 0xb2638063b37290718690b263806370639071869076b380637063b37276b3b263b372b263b372b263b372b263b372b263b372b263b372b263b37676838632867390639362b1627632653261326032)) = box12112_8_gram275_run0 := by decide +kernel

private def box12112_8_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram275_run0.bind (run row12112Orientation.signs 7 0xb2638063b37290718690b2638063))).map Grid.toRows)
private def box12112_8_gram275_run32 : Option (Grid 12) := box12112_8_gram275_run32Rows.map Grid.ofRows
private theorem box12112_8_gram275_run32_eq : (box12112_8_gram275_run0.bind (run row12112Orientation.signs 7 0xb2638063b37290718690b2638063)) = box12112_8_gram275_run32 := by decide +kernel

private theorem box12112_8_gram275_run : box12112_8_gram271_right.bind (run row12112Orientation.signs 39 0xb2638063b37290718690b263806370639071869076b380637063b37276b3b263b372b263b372b263b372b263b372b263b372b263b372b263b37676838632867390639362b1627632653261326032) = box12112_8_gram275_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb2638063b37290718690b263806370639071869076b380637063b37276b3b263b372b263b372b263b372b263b372b263b372b263b372b263b37676838632867390639362b1627632653261326032 box12112_8_gram275_run0_eq (box12112_8_gram275_run32_eq)

private def box12112_8_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram275_run32 0 0 2 8 (-99956054524324) false).map Grid.toRows)
private def box12112_8_gram275_left : Option (Grid 12) := box12112_8_gram275_leftRows.map Grid.ofRows
private theorem box12112_8_gram275_left_eq : splitChild? row12112Orientation.signs box12112_8_gram275_run32 0 0 2 8 (-99956054524324) false = box12112_8_gram275_left := by decide +kernel

private def box12112_8_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram275_run32 0 0 2 8 (-99956054524324) true).map Grid.toRows)
private def box12112_8_gram275_right : Option (Grid 12) := box12112_8_gram275_rightRows.map Grid.ofRows
private theorem box12112_8_gram275_right_eq : splitChild? row12112Orientation.signs box12112_8_gram275_run32 0 0 2 8 (-99956054524324) true = box12112_8_gram275_right := by decide +kernel

private def box12112_8_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram275_left.bind (run row12112Orientation.signs 17 0xb172713272b1b271b1a5a19472837183b5636582538291825182b372863281328690))).map Grid.toRows)
private def box12112_8_gram276_run0 : Option (Grid 12) := box12112_8_gram276_run0Rows.map Grid.ofRows
private theorem box12112_8_gram276_run0_eq : (box12112_8_gram275_left.bind (run row12112Orientation.signs 17 0xb172713272b1b271b1a5a19472837183b5636582538291825182b372863281328690)) = box12112_8_gram276_run0 := by decide +kernel

private theorem box12112_8_gram276_run : box12112_8_gram275_left.bind (run row12112Orientation.signs 17 0xb172713272b1b271b1a5a19472837183b5636582538291825182b372863281328690) = box12112_8_gram276_run0 :=
  box12112_8_gram276_run0_eq

def box12112_8_gram276 : Tree 12 := .close 17 0xb172713272b1b271b1a5a19472837183b5636582538291825182b372863281328690
private theorem box12112_8_gram276_checked : box12112_8_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram275_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram276_run (by decide +kernel)

private def box12112_8_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram275_right.bind (run row12112Orientation.signs 10 0x21b7b1a5a1947283b56365829182518286328132))).map Grid.toRows)
private def box12112_8_gram277_run0 : Option (Grid 12) := box12112_8_gram277_run0Rows.map Grid.ofRows
private theorem box12112_8_gram277_run0_eq : (box12112_8_gram275_right.bind (run row12112Orientation.signs 10 0x21b7b1a5a1947283b56365829182518286328132)) = box12112_8_gram277_run0 := by decide +kernel

private theorem box12112_8_gram277_run : box12112_8_gram275_right.bind (run row12112Orientation.signs 10 0x21b7b1a5a1947283b56365829182518286328132) = box12112_8_gram277_run0 :=
  box12112_8_gram277_run0_eq

def box12112_8_gram277 : Tree 12 := .close 10 0x21b7b1a5a1947283b56365829182518286328132
private theorem box12112_8_gram277_checked : box12112_8_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram275_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram277_run (by decide +kernel)

def box12112_8_gram275 : Tree 12 := .split 39 0xb2638063b37290718690b263806370639071869076b380637063b37276b3b263b372b263b372b263b372b263b372b263b372b263b372b263b37676838632867390639362b1627632653261326032 2 8 (-99956054524324) box12112_8_gram276 box12112_8_gram277
private theorem box12112_8_gram275_checked : box12112_8_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram271_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram275_run box12112_8_gram275_left_eq box12112_8_gram275_right_eq box12112_8_gram276_checked box12112_8_gram277_checked

def box12112_8_gram271 : Tree 12 := .split 14 0x90717632713270327283728190219182813292717283815251322130 3 6 (-23484769309228) box12112_8_gram272 box12112_8_gram275
private theorem box12112_8_gram271_checked : box12112_8_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram267_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram271_run box12112_8_gram271_left_eq box12112_8_gram271_right_eq box12112_8_gram272_checked box12112_8_gram275_checked

def box12112_8_gram267 : Tree 12 := .split 0 0x0 2 3 (67374810569653) box12112_8_gram268 box12112_8_gram271
private theorem box12112_8_gram267_checked : box12112_8_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram266_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram267_run box12112_8_gram267_left_eq box12112_8_gram267_right_eq box12112_8_gram268_checked box12112_8_gram271_checked

private def box12112_8_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram266_right.bind (run row12112Orientation.signs 3 0x768386328652))).map Grid.toRows)
private def box12112_8_gram278_run0 : Option (Grid 12) := box12112_8_gram278_run0Rows.map Grid.ofRows
private theorem box12112_8_gram278_run0_eq : (box12112_8_gram266_right.bind (run row12112Orientation.signs 3 0x768386328652)) = box12112_8_gram278_run0 := by decide +kernel

private theorem box12112_8_gram278_run : box12112_8_gram266_right.bind (run row12112Orientation.signs 3 0x768386328652) = box12112_8_gram278_run0 :=
  box12112_8_gram278_run0_eq

private def box12112_8_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram278_run0 0 0 2 3 (67374810569653) false).map Grid.toRows)
private def box12112_8_gram278_left : Option (Grid 12) := box12112_8_gram278_leftRows.map Grid.ofRows
private theorem box12112_8_gram278_left_eq : splitChild? row12112Orientation.signs box12112_8_gram278_run0 0 0 2 3 (67374810569653) false = box12112_8_gram278_left := by decide +kernel

private def box12112_8_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram278_run0 0 0 2 3 (67374810569653) true).map Grid.toRows)
private def box12112_8_gram278_right : Option (Grid 12) := box12112_8_gram278_rightRows.map Grid.ofRows
private theorem box12112_8_gram278_right_eq : splitChild? row12112Orientation.signs box12112_8_gram278_run0 0 0 2 3 (67374810569653) true = box12112_8_gram278_right := by decide +kernel

private def box12112_8_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram278_left.bind (run row12112Orientation.signs 10 0x4321439842859362846142109286863281326132))).map Grid.toRows)
private def box12112_8_gram279_run0 : Option (Grid 12) := box12112_8_gram279_run0Rows.map Grid.ofRows
private theorem box12112_8_gram279_run0_eq : (box12112_8_gram278_left.bind (run row12112Orientation.signs 10 0x4321439842859362846142109286863281326132)) = box12112_8_gram279_run0 := by decide +kernel

private theorem box12112_8_gram279_run : box12112_8_gram278_left.bind (run row12112Orientation.signs 10 0x4321439842859362846142109286863281326132) = box12112_8_gram279_run0 :=
  box12112_8_gram279_run0_eq

def box12112_8_gram279 : Tree 12 := .close 10 0x4321439842859362846142109286863281326132
private theorem box12112_8_gram279_checked : box12112_8_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram278_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram279_run (by decide +kernel)

private def box12112_8_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram278_right.bind (run row12112Orientation.signs 32 0xb1a5a1949182b532b132b387928686b3b873b263b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b276728353825182b1628132613251322130))).map Grid.toRows)
private def box12112_8_gram280_run0 : Option (Grid 12) := box12112_8_gram280_run0Rows.map Grid.ofRows
private theorem box12112_8_gram280_run0_eq : (box12112_8_gram278_right.bind (run row12112Orientation.signs 32 0xb1a5a1949182b532b132b387928686b3b873b263b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b276728353825182b1628132613251322130)) = box12112_8_gram280_run0 := by decide +kernel

private def box12112_8_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram280_run0.bind (run row12112Orientation.signs 10 0xb1a5a1949182b532b132b387928686b3b873b263))).map Grid.toRows)
private def box12112_8_gram280_run32 : Option (Grid 12) := box12112_8_gram280_run32Rows.map Grid.ofRows
private theorem box12112_8_gram280_run32_eq : (box12112_8_gram280_run0.bind (run row12112Orientation.signs 10 0xb1a5a1949182b532b132b387928686b3b873b263)) = box12112_8_gram280_run32 := by decide +kernel

private theorem box12112_8_gram280_run : box12112_8_gram278_right.bind (run row12112Orientation.signs 42 0xb1a5a1949182b532b132b387928686b3b873b263b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b276728353825182b1628132613251322130) = box12112_8_gram280_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1a5a1949182b532b132b387928686b3b873b263b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b276728353825182b1628132613251322130 box12112_8_gram280_run0_eq (box12112_8_gram280_run32_eq)

def box12112_8_gram280 : Tree 12 := .close 42 0xb1a5a1949182b532b132b387928686b3b873b263b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b276728353825182b1628132613251322130
private theorem box12112_8_gram280_checked : box12112_8_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram278_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram280_run (by decide +kernel)

def box12112_8_gram278 : Tree 12 := .split 3 0x768386328652 2 3 (67374810569653) box12112_8_gram279 box12112_8_gram280
private theorem box12112_8_gram278_checked : box12112_8_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram266_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram278_run box12112_8_gram278_left_eq box12112_8_gram278_right_eq box12112_8_gram279_checked box12112_8_gram280_checked

def box12112_8_gram266 : Tree 12 := .split 1 0x7263 2 8 (-88234466724836) box12112_8_gram267 box12112_8_gram278
private theorem box12112_8_gram266_checked : box12112_8_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram265_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram266_run box12112_8_gram266_left_eq box12112_8_gram266_right_eq box12112_8_gram267_checked box12112_8_gram278_checked

private def box12112_8_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram265_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_8_gram281_run0 : Option (Grid 12) := box12112_8_gram281_run0Rows.map Grid.ofRows
private theorem box12112_8_gram281_run0_eq : (box12112_8_gram265_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_8_gram281_run0 := by decide +kernel

private theorem box12112_8_gram281_run : box12112_8_gram265_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_8_gram281_run0 :=
  box12112_8_gram281_run0_eq

private def box12112_8_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram281_run0 0 0 2 8 (-88234466724836) false).map Grid.toRows)
private def box12112_8_gram281_left : Option (Grid 12) := box12112_8_gram281_leftRows.map Grid.ofRows
private theorem box12112_8_gram281_left_eq : splitChild? row12112Orientation.signs box12112_8_gram281_run0 0 0 2 8 (-88234466724836) false = box12112_8_gram281_left := by decide +kernel

private def box12112_8_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram281_run0 0 0 2 8 (-88234466724836) true).map Grid.toRows)
private def box12112_8_gram281_right : Option (Grid 12) := box12112_8_gram281_rightRows.map Grid.ofRows
private theorem box12112_8_gram281_right_eq : splitChild? row12112Orientation.signs box12112_8_gram281_run0 0 0 2 8 (-88234466724836) true = box12112_8_gram281_right := by decide +kernel

private theorem box12112_8_gram282_run : box12112_8_gram281_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram281_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram281_left

private def box12112_8_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram281_left 0 0 2 3 (67374810569653) false).map Grid.toRows)
private def box12112_8_gram282_left : Option (Grid 12) := box12112_8_gram282_leftRows.map Grid.ofRows
private theorem box12112_8_gram282_left_eq : splitChild? row12112Orientation.signs box12112_8_gram281_left 0 0 2 3 (67374810569653) false = box12112_8_gram282_left := by decide +kernel

private def box12112_8_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram281_left 0 0 2 3 (67374810569653) true).map Grid.toRows)
private def box12112_8_gram282_right : Option (Grid 12) := box12112_8_gram282_rightRows.map Grid.ofRows
private theorem box12112_8_gram282_right_eq : splitChild? row12112Orientation.signs box12112_8_gram281_left 0 0 2 3 (67374810569653) true = box12112_8_gram282_right := by decide +kernel

private def box12112_8_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram282_left.bind (run row12112Orientation.signs 32 0x21b7b1a5b273b563b263a1825132b321b3875386a8b5b1a5b873b863b563b263b372b172653251325386b263b372b1628632653271327283b2637263538286526532813261322130))).map Grid.toRows)
private def box12112_8_gram283_run0 : Option (Grid 12) := box12112_8_gram283_run0Rows.map Grid.ofRows
private theorem box12112_8_gram283_run0_eq : (box12112_8_gram282_left.bind (run row12112Orientation.signs 32 0x21b7b1a5b273b563b263a1825132b321b3875386a8b5b1a5b873b863b563b263b372b172653251325386b263b372b1628632653271327283b2637263538286526532813261322130)) = box12112_8_gram283_run0 := by decide +kernel

private def box12112_8_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram283_run0.bind (run row12112Orientation.signs 4 0x21b7b1a5b273b563))).map Grid.toRows)
private def box12112_8_gram283_run32 : Option (Grid 12) := box12112_8_gram283_run32Rows.map Grid.ofRows
private theorem box12112_8_gram283_run32_eq : (box12112_8_gram283_run0.bind (run row12112Orientation.signs 4 0x21b7b1a5b273b563)) = box12112_8_gram283_run32 := by decide +kernel

private theorem box12112_8_gram283_run : box12112_8_gram282_left.bind (run row12112Orientation.signs 36 0x21b7b1a5b273b563b263a1825132b321b3875386a8b5b1a5b873b863b563b263b372b172653251325386b263b372b1628632653271327283b2637263538286526532813261322130) = box12112_8_gram283_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x21b7b1a5b273b563b263a1825132b321b3875386a8b5b1a5b873b863b563b263b372b172653251325386b263b372b1628632653271327283b2637263538286526532813261322130 box12112_8_gram283_run0_eq (box12112_8_gram283_run32_eq)

def box12112_8_gram283 : Tree 12 := .close 36 0x21b7b1a5b273b563b263a1825132b321b3875386a8b5b1a5b873b863b563b263b372b172653251325386b263b372b1628632653271327283b2637263538286526532813261322130
private theorem box12112_8_gram283_checked : box12112_8_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram282_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram283_run (by decide +kernel)

private def box12112_8_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram282_right.bind (run row12112Orientation.signs 10 0x728372818132b162815261325132927172302130))).map Grid.toRows)
private def box12112_8_gram284_run0 : Option (Grid 12) := box12112_8_gram284_run0Rows.map Grid.ofRows
private theorem box12112_8_gram284_run0_eq : (box12112_8_gram282_right.bind (run row12112Orientation.signs 10 0x728372818132b162815261325132927172302130)) = box12112_8_gram284_run0 := by decide +kernel

private theorem box12112_8_gram284_run : box12112_8_gram282_right.bind (run row12112Orientation.signs 10 0x728372818132b162815261325132927172302130) = box12112_8_gram284_run0 :=
  box12112_8_gram284_run0_eq

private def box12112_8_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram284_run0 0 0 3 6 (613663746450) false).map Grid.toRows)
private def box12112_8_gram284_left : Option (Grid 12) := box12112_8_gram284_leftRows.map Grid.ofRows
private theorem box12112_8_gram284_left_eq : splitChild? row12112Orientation.signs box12112_8_gram284_run0 0 0 3 6 (613663746450) false = box12112_8_gram284_left := by decide +kernel

private def box12112_8_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram284_run0 0 0 3 6 (613663746450) true).map Grid.toRows)
private def box12112_8_gram284_right : Option (Grid 12) := box12112_8_gram284_rightRows.map Grid.ofRows
private theorem box12112_8_gram284_right_eq : splitChild? row12112Orientation.signs box12112_8_gram284_run0 0 0 3 6 (613663746450) true = box12112_8_gram284_right := by decide +kernel

private def box12112_8_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram284_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b372b2636532))).map Grid.toRows)
private def box12112_8_gram285_run0 : Option (Grid 12) := box12112_8_gram285_run0Rows.map Grid.ofRows
private theorem box12112_8_gram285_run0_eq : (box12112_8_gram284_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b372b2636532)) = box12112_8_gram285_run0 := by decide +kernel

private theorem box12112_8_gram285_run : box12112_8_gram284_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b372b2636532) = box12112_8_gram285_run0 :=
  box12112_8_gram285_run0_eq

private def box12112_8_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram285_run0 0 0 2 8 (-99956054524324) false).map Grid.toRows)
private def box12112_8_gram285_left : Option (Grid 12) := box12112_8_gram285_leftRows.map Grid.ofRows
private theorem box12112_8_gram285_left_eq : splitChild? row12112Orientation.signs box12112_8_gram285_run0 0 0 2 8 (-99956054524324) false = box12112_8_gram285_left := by decide +kernel

private def box12112_8_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram285_run0 0 0 2 8 (-99956054524324) true).map Grid.toRows)
private def box12112_8_gram285_right : Option (Grid 12) := box12112_8_gram285_rightRows.map Grid.ofRows
private theorem box12112_8_gram285_right_eq : splitChild? row12112Orientation.signs box12112_8_gram285_run0 0 0 2 8 (-99956054524324) true = box12112_8_gram285_right := by decide +kernel

private def box12112_8_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram285_left.bind (run row12112Orientation.signs 10 0x21b7b1a5a19472837183b5635382918251828132))).map Grid.toRows)
private def box12112_8_gram286_run0 : Option (Grid 12) := box12112_8_gram286_run0Rows.map Grid.ofRows
private theorem box12112_8_gram286_run0_eq : (box12112_8_gram285_left.bind (run row12112Orientation.signs 10 0x21b7b1a5a19472837183b5635382918251828132)) = box12112_8_gram286_run0 := by decide +kernel

private theorem box12112_8_gram286_run : box12112_8_gram285_left.bind (run row12112Orientation.signs 10 0x21b7b1a5a19472837183b5635382918251828132) = box12112_8_gram286_run0 :=
  box12112_8_gram286_run0_eq

def box12112_8_gram286 : Tree 12 := .close 10 0x21b7b1a5a19472837183b5635382918251828132
private theorem box12112_8_gram286_checked : box12112_8_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram285_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram286_run (by decide +kernel)

private def box12112_8_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram285_right.bind (run row12112Orientation.signs 8 0x21b7b1a5a1947183b563918251828132))).map Grid.toRows)
private def box12112_8_gram287_run0 : Option (Grid 12) := box12112_8_gram287_run0Rows.map Grid.ofRows
private theorem box12112_8_gram287_run0_eq : (box12112_8_gram285_right.bind (run row12112Orientation.signs 8 0x21b7b1a5a1947183b563918251828132)) = box12112_8_gram287_run0 := by decide +kernel

private theorem box12112_8_gram287_run : box12112_8_gram285_right.bind (run row12112Orientation.signs 8 0x21b7b1a5a1947183b563918251828132) = box12112_8_gram287_run0 :=
  box12112_8_gram287_run0_eq

def box12112_8_gram287 : Tree 12 := .close 8 0x21b7b1a5a1947183b563918251828132
private theorem box12112_8_gram287_checked : box12112_8_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram285_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram287_run (by decide +kernel)

def box12112_8_gram285 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b372b263b372b2636532 2 8 (-99956054524324) box12112_8_gram286 box12112_8_gram287
private theorem box12112_8_gram285_checked : box12112_8_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram284_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram285_run box12112_8_gram285_left_eq box12112_8_gram285_right_eq box12112_8_gram286_checked box12112_8_gram287_checked

private def box12112_8_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram284_right.bind (run row12112Orientation.signs 17 0x8673b263b372726376b3b263b372b263726376b3b372b263b372b263b372b2637632))).map Grid.toRows)
private def box12112_8_gram288_run0 : Option (Grid 12) := box12112_8_gram288_run0Rows.map Grid.ofRows
private theorem box12112_8_gram288_run0_eq : (box12112_8_gram284_right.bind (run row12112Orientation.signs 17 0x8673b263b372726376b3b263b372b263726376b3b372b263b372b263b372b2637632)) = box12112_8_gram288_run0 := by decide +kernel

private theorem box12112_8_gram288_run : box12112_8_gram284_right.bind (run row12112Orientation.signs 17 0x8673b263b372726376b3b263b372b263726376b3b372b263b372b263b372b2637632) = box12112_8_gram288_run0 :=
  box12112_8_gram288_run0_eq

private def box12112_8_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram288_run0 0 0 2 8 (-99956054524324) false).map Grid.toRows)
private def box12112_8_gram288_left : Option (Grid 12) := box12112_8_gram288_leftRows.map Grid.ofRows
private theorem box12112_8_gram288_left_eq : splitChild? row12112Orientation.signs box12112_8_gram288_run0 0 0 2 8 (-99956054524324) false = box12112_8_gram288_left := by decide +kernel

private def box12112_8_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram288_run0 0 0 2 8 (-99956054524324) true).map Grid.toRows)
private def box12112_8_gram288_right : Option (Grid 12) := box12112_8_gram288_rightRows.map Grid.ofRows
private theorem box12112_8_gram288_right_eq : splitChild? row12112Orientation.signs box12112_8_gram288_run0 0 0 2 8 (-99956054524324) true = box12112_8_gram288_right := by decide +kernel

private def box12112_8_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram288_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5636582538291825182b37286326532b1328132))).map Grid.toRows)
private def box12112_8_gram289_run0 : Option (Grid 12) := box12112_8_gram289_run0Rows.map Grid.ofRows
private theorem box12112_8_gram289_run0_eq : (box12112_8_gram288_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5636582538291825182b37286326532b1328132)) = box12112_8_gram289_run0 := by decide +kernel

private theorem box12112_8_gram289_run : box12112_8_gram288_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5636582538291825182b37286326532b1328132) = box12112_8_gram289_run0 :=
  box12112_8_gram289_run0_eq

def box12112_8_gram289 : Tree 12 := .close 12 0xb1a5a194b5636582538291825182b37286326532b1328132
private theorem box12112_8_gram289_checked : box12112_8_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram288_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram289_run (by decide +kernel)

private def box12112_8_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram288_right.bind (run row12112Orientation.signs 9 0xb1a5a194b5635382918251826532b1328132))).map Grid.toRows)
private def box12112_8_gram290_run0 : Option (Grid 12) := box12112_8_gram290_run0Rows.map Grid.ofRows
private theorem box12112_8_gram290_run0_eq : (box12112_8_gram288_right.bind (run row12112Orientation.signs 9 0xb1a5a194b5635382918251826532b1328132)) = box12112_8_gram290_run0 := by decide +kernel

private theorem box12112_8_gram290_run : box12112_8_gram288_right.bind (run row12112Orientation.signs 9 0xb1a5a194b5635382918251826532b1328132) = box12112_8_gram290_run0 :=
  box12112_8_gram290_run0_eq

def box12112_8_gram290 : Tree 12 := .close 9 0xb1a5a194b5635382918251826532b1328132
private theorem box12112_8_gram290_checked : box12112_8_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram288_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram290_run (by decide +kernel)

def box12112_8_gram288 : Tree 12 := .split 17 0x8673b263b372726376b3b263b372b263726376b3b372b263b372b263b372b2637632 2 8 (-99956054524324) box12112_8_gram289 box12112_8_gram290
private theorem box12112_8_gram288_checked : box12112_8_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram284_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram288_run box12112_8_gram288_left_eq box12112_8_gram288_right_eq box12112_8_gram289_checked box12112_8_gram290_checked

def box12112_8_gram284 : Tree 12 := .split 10 0x728372818132b162815261325132927172302130 3 6 (613663746450) box12112_8_gram285 box12112_8_gram288
private theorem box12112_8_gram284_checked : box12112_8_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram282_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram284_run box12112_8_gram284_left_eq box12112_8_gram284_right_eq box12112_8_gram285_checked box12112_8_gram288_checked

def box12112_8_gram282 : Tree 12 := .split 0 0x0 2 3 (67374810569653) box12112_8_gram283 box12112_8_gram284
private theorem box12112_8_gram282_checked : box12112_8_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram281_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram282_run box12112_8_gram282_left_eq box12112_8_gram282_right_eq box12112_8_gram283_checked box12112_8_gram284_checked

private def box12112_8_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram281_right.bind (run row12112Orientation.signs 32 0x61a4a194a6b3a65391826182a15265322130a310a2b832b8a0b8b38753869286a8b586b382b3b873b073b563a152b8326532513270816480a2b8b3875386a086a8b5b873b863b563b2638163b0638063a6536082a0526532a3b7b387b873b863b3875386b873b863b37676838063658261826082863286528132))).map Grid.toRows)
private def box12112_8_gram291_run0 : Option (Grid 12) := box12112_8_gram291_run0Rows.map Grid.ofRows
private theorem box12112_8_gram291_run0_eq : (box12112_8_gram281_right.bind (run row12112Orientation.signs 32 0x61a4a194a6b3a65391826182a15265322130a310a2b832b8a0b8b38753869286a8b586b382b3b873b073b563a152b8326532513270816480a2b8b3875386a086a8b5b873b863b563b2638163b0638063a6536082a0526532a3b7b387b873b863b3875386b873b863b37676838063658261826082863286528132)) = box12112_8_gram291_run0 := by decide +kernel

private def box12112_8_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram291_run0.bind (run row12112Orientation.signs 29 0x61a4a194a6b3a65391826182a15265322130a310a2b832b8a0b8b38753869286a8b586b382b3b873b073b563a152b8326532513270816480a2b8))).map Grid.toRows)
private def box12112_8_gram291_run32 : Option (Grid 12) := box12112_8_gram291_run32Rows.map Grid.ofRows
private theorem box12112_8_gram291_run32_eq : (box12112_8_gram291_run0.bind (run row12112Orientation.signs 29 0x61a4a194a6b3a65391826182a15265322130a310a2b832b8a0b8b38753869286a8b586b382b3b873b073b563a152b8326532513270816480a2b8)) = box12112_8_gram291_run32 := by decide +kernel

private theorem box12112_8_gram291_run : box12112_8_gram281_right.bind (run row12112Orientation.signs 61 0x61a4a194a6b3a65391826182a15265322130a310a2b832b8a0b8b38753869286a8b586b382b3b873b073b563a152b8326532513270816480a2b8b3875386a086a8b5b873b863b563b2638163b0638063a6536082a0526532a3b7b387b873b863b3875386b873b863b37676838063658261826082863286528132) = box12112_8_gram291_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0x61a4a194a6b3a65391826182a15265322130a310a2b832b8a0b8b38753869286a8b586b382b3b873b073b563a152b8326532513270816480a2b8b3875386a086a8b5b873b863b563b2638163b0638063a6536082a0526532a3b7b387b873b863b3875386b873b863b37676838063658261826082863286528132 box12112_8_gram291_run0_eq (box12112_8_gram291_run32_eq)

def box12112_8_gram291 : Tree 12 := .close 61 0x61a4a194a6b3a65391826182a15265322130a310a2b832b8a0b8b38753869286a8b586b382b3b873b073b563a152b8326532513270816480a2b8b3875386a086a8b5b873b863b563b2638163b0638063a6536082a0526532a3b7b387b873b863b3875386b873b863b37676838063658261826082863286528132
private theorem box12112_8_gram291_checked : box12112_8_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram281_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram291_run (by decide +kernel)

def box12112_8_gram281 : Tree 12 := .split 1 0x6532 2 8 (-88234466724836) box12112_8_gram282 box12112_8_gram291
private theorem box12112_8_gram281_checked : box12112_8_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram265_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram281_run box12112_8_gram281_left_eq box12112_8_gram281_right_eq box12112_8_gram282_checked box12112_8_gram291_checked

def box12112_8_gram265 : Tree 12 := .split 5 0x51205063653260322130 3 6 (-11435552781389) box12112_8_gram266 box12112_8_gram281
private theorem box12112_8_gram265_checked : box12112_8_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram259_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram265_run box12112_8_gram265_left_eq box12112_8_gram265_right_eq box12112_8_gram266_checked box12112_8_gram281_checked

def box12112_8_gram259 : Tree 12 := .split 0 0x0 2 3 (50884853689072) box12112_8_gram260 box12112_8_gram265
private theorem box12112_8_gram259_checked : box12112_8_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram258_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram259_run box12112_8_gram259_left_eq box12112_8_gram259_right_eq box12112_8_gram260_checked box12112_8_gram265_checked

private def box12112_8_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram258_right.bind (run row12112Orientation.signs 3 0x865265324285))).map Grid.toRows)
private def box12112_8_gram292_run0 : Option (Grid 12) := box12112_8_gram292_run0Rows.map Grid.ofRows
private theorem box12112_8_gram292_run0_eq : (box12112_8_gram258_right.bind (run row12112Orientation.signs 3 0x865265324285)) = box12112_8_gram292_run0 := by decide +kernel

private theorem box12112_8_gram292_run : box12112_8_gram258_right.bind (run row12112Orientation.signs 3 0x865265324285) = box12112_8_gram292_run0 :=
  box12112_8_gram292_run0_eq

private def box12112_8_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram292_run0 0 0 2 3 (55436039508697) false).map Grid.toRows)
private def box12112_8_gram292_left : Option (Grid 12) := box12112_8_gram292_leftRows.map Grid.ofRows
private theorem box12112_8_gram292_left_eq : splitChild? row12112Orientation.signs box12112_8_gram292_run0 0 0 2 3 (55436039508697) false = box12112_8_gram292_left := by decide +kernel

private def box12112_8_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram292_run0 0 0 2 3 (55436039508697) true).map Grid.toRows)
private def box12112_8_gram292_right : Option (Grid 12) := box12112_8_gram292_rightRows.map Grid.ofRows
private theorem box12112_8_gram292_right_eq : splitChild? row12112Orientation.signs box12112_8_gram292_run0 0 0 2 3 (55436039508697) true = box12112_8_gram292_right := by decide +kernel

private def box12112_8_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram292_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_8_gram293_run0 : Option (Grid 12) := box12112_8_gram293_run0Rows.map Grid.ofRows
private theorem box12112_8_gram293_run0_eq : (box12112_8_gram292_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_8_gram293_run0 := by decide +kernel

private theorem box12112_8_gram293_run : box12112_8_gram292_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_8_gram293_run0 :=
  box12112_8_gram293_run0_eq

def box12112_8_gram293 : Tree 12 := .close 1 0x8632
private theorem box12112_8_gram293_checked : box12112_8_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram292_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram293_run (by decide +kernel)

private def box12112_8_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram292_right.bind (run row12112Orientation.signs 17 0x61949184918281328421648042108263816380636382618260828632813292712130))).map Grid.toRows)
private def box12112_8_gram294_run0 : Option (Grid 12) := box12112_8_gram294_run0Rows.map Grid.ofRows
private theorem box12112_8_gram294_run0_eq : (box12112_8_gram292_right.bind (run row12112Orientation.signs 17 0x61949184918281328421648042108263816380636382618260828632813292712130)) = box12112_8_gram294_run0 := by decide +kernel

private theorem box12112_8_gram294_run : box12112_8_gram292_right.bind (run row12112Orientation.signs 17 0x61949184918281328421648042108263816380636382618260828632813292712130) = box12112_8_gram294_run0 :=
  box12112_8_gram294_run0_eq

def box12112_8_gram294 : Tree 12 := .close 17 0x61949184918281328421648042108263816380636382618260828632813292712130
private theorem box12112_8_gram294_checked : box12112_8_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram292_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram294_run (by decide +kernel)

def box12112_8_gram292 : Tree 12 := .split 3 0x865265324285 2 3 (55436039508697) box12112_8_gram293 box12112_8_gram294
private theorem box12112_8_gram292_checked : box12112_8_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram258_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram292_run box12112_8_gram292_left_eq box12112_8_gram292_right_eq box12112_8_gram293_checked box12112_8_gram294_checked

def box12112_8_gram258 : Tree 12 := .split 1 0x6130 2 8 (-64791291125861) box12112_8_gram259 box12112_8_gram292
theorem box12112_8_gram258_checked : box12112_8_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram208_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram258_run box12112_8_gram258_left_eq box12112_8_gram258_right_eq box12112_8_gram259_checked box12112_8_gram292_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
