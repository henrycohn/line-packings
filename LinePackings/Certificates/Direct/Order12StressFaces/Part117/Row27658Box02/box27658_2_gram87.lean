module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.Bounds

/-! # Gram checks for row 27658 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram86_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
private def box27658_2_gram87_run0 : Option (Grid 12) := box27658_2_gram87_run0Rows.map Grid.ofRows
private theorem box27658_2_gram87_run0_eq : (box27658_2_gram86_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_2_gram87_run0 := by decide +kernel

private theorem box27658_2_gram87_run : box27658_2_gram86_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_2_gram87_run0 :=
  box27658_2_gram87_run0_eq

private def box27658_2_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram87_run0 0 0 0 7 (153121957291243) false).map Grid.toRows)
private def box27658_2_gram87_left : Option (Grid 12) := box27658_2_gram87_leftRows.map Grid.ofRows
private theorem box27658_2_gram87_left_eq : splitChild? row27658Orientation.signs box27658_2_gram87_run0 0 0 0 7 (153121957291243) false = box27658_2_gram87_left := by decide +kernel

private def box27658_2_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram87_run0 0 0 0 7 (153121957291243) true).map Grid.toRows)
private def box27658_2_gram87_right : Option (Grid 12) := box27658_2_gram87_rightRows.map Grid.ofRows
private theorem box27658_2_gram87_right_eq : splitChild? row27658Orientation.signs box27658_2_gram87_run0 0 0 0 7 (153121957291243) true = box27658_2_gram87_right := by decide +kernel

private theorem box27658_2_gram88_run : box27658_2_gram87_left.bind (run row27658Orientation.signs 0 0x0) = box27658_2_gram87_left :=
  run_from_zero row27658Orientation.signs 0 box27658_2_gram87_left

private def box27658_2_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram87_left 0 0 1 7 (-100136636125022) false).map Grid.toRows)
private def box27658_2_gram88_left : Option (Grid 12) := box27658_2_gram88_leftRows.map Grid.ofRows
private theorem box27658_2_gram88_left_eq : splitChild? row27658Orientation.signs box27658_2_gram87_left 0 0 1 7 (-100136636125022) false = box27658_2_gram88_left := by decide +kernel

private def box27658_2_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram87_left 0 0 1 7 (-100136636125022) true).map Grid.toRows)
private def box27658_2_gram88_right : Option (Grid 12) := box27658_2_gram88_rightRows.map Grid.ofRows
private theorem box27658_2_gram88_right_eq : splitChild? row27658Orientation.signs box27658_2_gram87_left 0 0 1 7 (-100136636125022) true = box27658_2_gram88_right := by decide +kernel

private def box27658_2_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram88_left.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_2_gram89_run0 : Option (Grid 12) := box27658_2_gram89_run0Rows.map Grid.ofRows
private theorem box27658_2_gram89_run0_eq : (box27658_2_gram88_left.bind (run row27658Orientation.signs 1 0x7210)) = box27658_2_gram89_run0 := by decide +kernel

private theorem box27658_2_gram89_run : box27658_2_gram88_left.bind (run row27658Orientation.signs 1 0x7210) = box27658_2_gram89_run0 :=
  box27658_2_gram89_run0_eq

def box27658_2_gram89 : Tree 12 := .close 1 0x7210
private theorem box27658_2_gram89_checked : box27658_2_gram89.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram88_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram89_run (by decide +kernel)

private def box27658_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram88_right.bind (run row27658Orientation.signs 5 0xb3848541435054715071))).map Grid.toRows)
private def box27658_2_gram90_run0 : Option (Grid 12) := box27658_2_gram90_run0Rows.map Grid.ofRows
private theorem box27658_2_gram90_run0_eq : (box27658_2_gram88_right.bind (run row27658Orientation.signs 5 0xb3848541435054715071)) = box27658_2_gram90_run0 := by decide +kernel

private theorem box27658_2_gram90_run : box27658_2_gram88_right.bind (run row27658Orientation.signs 5 0xb3848541435054715071) = box27658_2_gram90_run0 :=
  box27658_2_gram90_run0_eq

private def box27658_2_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram90_run0 0 0 0 7 (131723408841421) false).map Grid.toRows)
private def box27658_2_gram90_left : Option (Grid 12) := box27658_2_gram90_leftRows.map Grid.ofRows
private theorem box27658_2_gram90_left_eq : splitChild? row27658Orientation.signs box27658_2_gram90_run0 0 0 0 7 (131723408841421) false = box27658_2_gram90_left := by decide +kernel

private def box27658_2_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram90_run0 0 0 0 7 (131723408841421) true).map Grid.toRows)
private def box27658_2_gram90_right : Option (Grid 12) := box27658_2_gram90_rightRows.map Grid.ofRows
private theorem box27658_2_gram90_right_eq : splitChild? row27658Orientation.signs box27658_2_gram90_run0 0 0 0 7 (131723408841421) true = box27658_2_gram90_right := by decide +kernel

private theorem box27658_2_gram91_run : box27658_2_gram90_left.bind (run row27658Orientation.signs 0 0x0) = box27658_2_gram90_left :=
  run_from_zero row27658Orientation.signs 0 box27658_2_gram90_left

private def box27658_2_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram90_left 0 0 1 7 (-88744493483948) false).map Grid.toRows)
private def box27658_2_gram91_left : Option (Grid 12) := box27658_2_gram91_leftRows.map Grid.ofRows
private theorem box27658_2_gram91_left_eq : splitChild? row27658Orientation.signs box27658_2_gram90_left 0 0 1 7 (-88744493483948) false = box27658_2_gram91_left := by decide +kernel

private def box27658_2_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram90_left 0 0 1 7 (-88744493483948) true).map Grid.toRows)
private def box27658_2_gram91_right : Option (Grid 12) := box27658_2_gram91_rightRows.map Grid.ofRows
private theorem box27658_2_gram91_right_eq : splitChild? row27658Orientation.signs box27658_2_gram90_left 0 0 1 7 (-88744493483948) true = box27658_2_gram91_right := by decide +kernel

private def box27658_2_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram91_left.bind (run row27658Orientation.signs 22 0x9053954065ba90535031b5409540b0849753905353415041403142509540b083547143718271807150717310))).map Grid.toRows)
private def box27658_2_gram92_run0 : Option (Grid 12) := box27658_2_gram92_run0Rows.map Grid.ofRows
private theorem box27658_2_gram92_run0_eq : (box27658_2_gram91_left.bind (run row27658Orientation.signs 22 0x9053954065ba90535031b5409540b0849753905353415041403142509540b083547143718271807150717310)) = box27658_2_gram92_run0 := by decide +kernel

private theorem box27658_2_gram92_run : box27658_2_gram91_left.bind (run row27658Orientation.signs 22 0x9053954065ba90535031b5409540b0849753905353415041403142509540b083547143718271807150717310) = box27658_2_gram92_run0 :=
  box27658_2_gram92_run0_eq

private def box27658_2_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram92_run0 0 0 0 7 (121024134616510) false).map Grid.toRows)
private def box27658_2_gram92_left : Option (Grid 12) := box27658_2_gram92_leftRows.map Grid.ofRows
private theorem box27658_2_gram92_left_eq : splitChild? row27658Orientation.signs box27658_2_gram92_run0 0 0 0 7 (121024134616510) false = box27658_2_gram92_left := by decide +kernel

private def box27658_2_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram92_run0 0 0 0 7 (121024134616510) true).map Grid.toRows)
private def box27658_2_gram92_right : Option (Grid 12) := box27658_2_gram92_rightRows.map Grid.ofRows
private theorem box27658_2_gram92_right_eq : splitChild? row27658Orientation.signs box27658_2_gram92_run0 0 0 0 7 (121024134616510) true = box27658_2_gram92_right := by decide +kernel

private def box27658_2_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram92_left.bind (run row27658Orientation.signs 32 0xa0b4a493b083a453b3a253a2a452a352a052a450a3b9a296b352a950b287b2a5b763a052a296b6a5a45165baa9b6b6a5a165b593a06265324231b3845273617321736073763243719270827042703270b74097407310))).map Grid.toRows)
private def box27658_2_gram93_run0 : Option (Grid 12) := box27658_2_gram93_run0Rows.map Grid.ofRows
private theorem box27658_2_gram93_run0_eq : (box27658_2_gram92_left.bind (run row27658Orientation.signs 32 0xa0b4a493b083a453b3a253a2a452a352a052a450a3b9a296b352a950b287b2a5b763a052a296b6a5a45165baa9b6b6a5a165b593a06265324231b3845273617321736073763243719270827042703270b74097407310)) = box27658_2_gram93_run0 := by decide +kernel

private def box27658_2_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram93_run0.bind (run row27658Orientation.signs 11 0xa0b4a493b083a453b3a253a2a452a352a052a450a3b9))).map Grid.toRows)
private def box27658_2_gram93_run32 : Option (Grid 12) := box27658_2_gram93_run32Rows.map Grid.ofRows
private theorem box27658_2_gram93_run32_eq : (box27658_2_gram93_run0.bind (run row27658Orientation.signs 11 0xa0b4a493b083a453b3a253a2a452a352a052a450a3b9)) = box27658_2_gram93_run32 := by decide +kernel

private theorem box27658_2_gram93_run : box27658_2_gram92_left.bind (run row27658Orientation.signs 43 0xa0b4a493b083a453b3a253a2a452a352a052a450a3b9a296b352a950b287b2a5b763a052a296b6a5a45165baa9b6b6a5a165b593a06265324231b3845273617321736073763243719270827042703270b74097407310) = box27658_2_gram93_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0xa0b4a493b083a453b3a253a2a452a352a052a450a3b9a296b352a950b287b2a5b763a052a296b6a5a45165baa9b6b6a5a165b593a06265324231b3845273617321736073763243719270827042703270b74097407310 box27658_2_gram93_run0_eq (box27658_2_gram93_run32_eq)

def box27658_2_gram93 : Tree 12 := .close 43 0xa0b4a493b083a453b3a253a2a452a352a052a450a3b9a296b352a950b287b2a5b763a052a296b6a5a45165baa9b6b6a5a165b593a06265324231b3845273617321736073763243719270827042703270b74097407310
private theorem box27658_2_gram93_checked : box27658_2_gram93.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram92_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram93_run (by decide +kernel)

private def box27658_2_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram92_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_2_gram94_run0 : Option (Grid 12) := box27658_2_gram94_run0Rows.map Grid.ofRows
private theorem box27658_2_gram94_run0_eq : (box27658_2_gram92_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_2_gram94_run0 := by decide +kernel

private theorem box27658_2_gram94_run : box27658_2_gram92_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_2_gram94_run0 :=
  box27658_2_gram94_run0_eq

def box27658_2_gram94 : Tree 12 := .close 1 0x7210
private theorem box27658_2_gram94_checked : box27658_2_gram94.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram92_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram94_run (by decide +kernel)

def box27658_2_gram92 : Tree 12 := .split 22 0x9053954065ba90535031b5409540b0849753905353415041403142509540b083547143718271807150717310 0 7 (121024134616510) box27658_2_gram93 box27658_2_gram94
private theorem box27658_2_gram92_checked : box27658_2_gram92.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram91_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram92_run box27658_2_gram92_left_eq box27658_2_gram92_right_eq box27658_2_gram93_checked box27658_2_gram94_checked

private def box27658_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram91_right.bind (run row27658Orientation.signs 6 0xb08343509753954054715071))).map Grid.toRows)
private def box27658_2_gram95_run0 : Option (Grid 12) := box27658_2_gram95_run0Rows.map Grid.ofRows
private theorem box27658_2_gram95_run0_eq : (box27658_2_gram91_right.bind (run row27658Orientation.signs 6 0xb08343509753954054715071)) = box27658_2_gram95_run0 := by decide +kernel

private theorem box27658_2_gram95_run : box27658_2_gram91_right.bind (run row27658Orientation.signs 6 0xb08343509753954054715071) = box27658_2_gram95_run0 :=
  box27658_2_gram95_run0_eq

private def box27658_2_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram95_run0 0 0 0 7 (121024134616510) false).map Grid.toRows)
private def box27658_2_gram95_left : Option (Grid 12) := box27658_2_gram95_leftRows.map Grid.ofRows
private theorem box27658_2_gram95_left_eq : splitChild? row27658Orientation.signs box27658_2_gram95_run0 0 0 0 7 (121024134616510) false = box27658_2_gram95_left := by decide +kernel

private def box27658_2_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram95_run0 0 0 0 7 (121024134616510) true).map Grid.toRows)
private def box27658_2_gram95_right : Option (Grid 12) := box27658_2_gram95_rightRows.map Grid.ofRows
private theorem box27658_2_gram95_right_eq : splitChild? row27658Orientation.signs box27658_2_gram95_run0 0 0 0 7 (121024134616510) true = box27658_2_gram95_right := by decide +kernel

private def box27658_2_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram95_left.bind (run row27658Orientation.signs 4 0x5341403143717310))).map Grid.toRows)
private def box27658_2_gram96_run0 : Option (Grid 12) := box27658_2_gram96_run0Rows.map Grid.ofRows
private theorem box27658_2_gram96_run0_eq : (box27658_2_gram95_left.bind (run row27658Orientation.signs 4 0x5341403143717310)) = box27658_2_gram96_run0 := by decide +kernel

private theorem box27658_2_gram96_run : box27658_2_gram95_left.bind (run row27658Orientation.signs 4 0x5341403143717310) = box27658_2_gram96_run0 :=
  box27658_2_gram96_run0_eq

private def box27658_2_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram96_run0 0 0 1 7 (-83048422163411) false).map Grid.toRows)
private def box27658_2_gram96_left : Option (Grid 12) := box27658_2_gram96_leftRows.map Grid.ofRows
private theorem box27658_2_gram96_left_eq : splitChild? row27658Orientation.signs box27658_2_gram96_run0 0 0 1 7 (-83048422163411) false = box27658_2_gram96_left := by decide +kernel

private def box27658_2_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram96_run0 0 0 1 7 (-83048422163411) true).map Grid.toRows)
private def box27658_2_gram96_right : Option (Grid 12) := box27658_2_gram96_rightRows.map Grid.ofRows
private theorem box27658_2_gram96_right_eq : splitChild? row27658Orientation.signs box27658_2_gram96_run0 0 0 1 7 (-83048422163411) true = box27658_2_gram96_right := by decide +kernel

private def box27658_2_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram96_left.bind (run row27658Orientation.signs 21 0x65bab184b593b19390539540917490535031974095409053534140319540b38484715471437150717310))).map Grid.toRows)
private def box27658_2_gram97_run0 : Option (Grid 12) := box27658_2_gram97_run0Rows.map Grid.ofRows
private theorem box27658_2_gram97_run0_eq : (box27658_2_gram96_left.bind (run row27658Orientation.signs 21 0x65bab184b593b19390539540917490535031974095409053534140319540b38484715471437150717310)) = box27658_2_gram97_run0 := by decide +kernel

private theorem box27658_2_gram97_run : box27658_2_gram96_left.bind (run row27658Orientation.signs 21 0x65bab184b593b19390539540917490535031974095409053534140319540b38484715471437150717310) = box27658_2_gram97_run0 :=
  box27658_2_gram97_run0_eq

private def box27658_2_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram97_run0 0 0 0 7 (115674497504054) false).map Grid.toRows)
private def box27658_2_gram97_left : Option (Grid 12) := box27658_2_gram97_leftRows.map Grid.ofRows
private theorem box27658_2_gram97_left_eq : splitChild? row27658Orientation.signs box27658_2_gram97_run0 0 0 0 7 (115674497504054) false = box27658_2_gram97_left := by decide +kernel

private def box27658_2_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram97_run0 0 0 0 7 (115674497504054) true).map Grid.toRows)
private def box27658_2_gram97_right : Option (Grid 12) := box27658_2_gram97_rightRows.map Grid.ofRows
private theorem box27658_2_gram97_right_eq : splitChild? row27658Orientation.signs box27658_2_gram97_run0 0 0 0 7 (115674497504054) true = box27658_2_gram97_right := by decide +kernel

private def box27658_2_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram97_left.bind (run row27658Orientation.signs 20 0x65bab5a6b6a5b5936532b6715341b7409540b384b084507452736173807376324371407132707310))).map Grid.toRows)
private def box27658_2_gram98_run0 : Option (Grid 12) := box27658_2_gram98_run0Rows.map Grid.ofRows
private theorem box27658_2_gram98_run0_eq : (box27658_2_gram97_left.bind (run row27658Orientation.signs 20 0x65bab5a6b6a5b5936532b6715341b7409540b384b084507452736173807376324371407132707310)) = box27658_2_gram98_run0 := by decide +kernel

private theorem box27658_2_gram98_run : box27658_2_gram97_left.bind (run row27658Orientation.signs 20 0x65bab5a6b6a5b5936532b6715341b7409540b384b084507452736173807376324371407132707310) = box27658_2_gram98_run0 :=
  box27658_2_gram98_run0_eq

def box27658_2_gram98 : Tree 12 := .close 20 0x65bab5a6b6a5b5936532b6715341b7409540b384b084507452736173807376324371407132707310
private theorem box27658_2_gram98_checked : box27658_2_gram98.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram97_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram98_run (by decide +kernel)

private def box27658_2_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram97_right.bind (run row27658Orientation.signs 32 0xb2a5a265b593526395626352b2819270974065bab376b6a5b6952174b59390536532b290927082704270b7409540b384b0845273905376324371827180715071407142313270217097407310))).map Grid.toRows)
private def box27658_2_gram99_run0 : Option (Grid 12) := box27658_2_gram99_run0Rows.map Grid.ofRows
private theorem box27658_2_gram99_run0_eq : (box27658_2_gram97_right.bind (run row27658Orientation.signs 32 0xb2a5a265b593526395626352b2819270974065bab376b6a5b6952174b59390536532b290927082704270b7409540b384b0845273905376324371827180715071407142313270217097407310)) = box27658_2_gram99_run0 := by decide +kernel

private def box27658_2_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram99_run0.bind (run row27658Orientation.signs 6 0xb2a5a265b593526395626352))).map Grid.toRows)
private def box27658_2_gram99_run32 : Option (Grid 12) := box27658_2_gram99_run32Rows.map Grid.ofRows
private theorem box27658_2_gram99_run32_eq : (box27658_2_gram99_run0.bind (run row27658Orientation.signs 6 0xb2a5a265b593526395626352)) = box27658_2_gram99_run32 := by decide +kernel

private theorem box27658_2_gram99_run : box27658_2_gram97_right.bind (run row27658Orientation.signs 38 0xb2a5a265b593526395626352b2819270974065bab376b6a5b6952174b59390536532b290927082704270b7409540b384b0845273905376324371827180715071407142313270217097407310) = box27658_2_gram99_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0xb2a5a265b593526395626352b2819270974065bab376b6a5b6952174b59390536532b290927082704270b7409540b384b0845273905376324371827180715071407142313270217097407310 box27658_2_gram99_run0_eq (box27658_2_gram99_run32_eq)

def box27658_2_gram99 : Tree 12 := .close 38 0xb2a5a265b593526395626352b2819270974065bab376b6a5b6952174b59390536532b290927082704270b7409540b384b0845273905376324371827180715071407142313270217097407310
private theorem box27658_2_gram99_checked : box27658_2_gram99.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram97_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram99_run (by decide +kernel)

def box27658_2_gram97 : Tree 12 := .split 21 0x65bab184b593b19390539540917490535031974095409053534140319540b38484715471437150717310 0 7 (115674497504054) box27658_2_gram98 box27658_2_gram99
private theorem box27658_2_gram97_checked : box27658_2_gram97.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram96_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram97_run box27658_2_gram97_left_eq box27658_2_gram97_right_eq box27658_2_gram98_checked box27658_2_gram99_checked

private def box27658_2_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram96_right.bind (run row27658Orientation.signs 32 0x65bab67161979174b7819740b184b1939174217490534270b7409740b5409540b084507490534071534140319540b3848073425390537632847154714371507132707310))).map Grid.toRows)
private def box27658_2_gram100_run0 : Option (Grid 12) := box27658_2_gram100_run0Rows.map Grid.ofRows
private theorem box27658_2_gram100_run0_eq : (box27658_2_gram96_right.bind (run row27658Orientation.signs 32 0x65bab67161979174b7819740b184b1939174217490534270b7409740b5409540b084507490534071534140319540b3848073425390537632847154714371507132707310)) = box27658_2_gram100_run0 := by decide +kernel

private def box27658_2_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram100_run0.bind (run row27658Orientation.signs 2 0x65bab671))).map Grid.toRows)
private def box27658_2_gram100_run32 : Option (Grid 12) := box27658_2_gram100_run32Rows.map Grid.ofRows
private theorem box27658_2_gram100_run32_eq : (box27658_2_gram100_run0.bind (run row27658Orientation.signs 2 0x65bab671)) = box27658_2_gram100_run32 := by decide +kernel

private theorem box27658_2_gram100_run : box27658_2_gram96_right.bind (run row27658Orientation.signs 34 0x65bab67161979174b7819740b184b1939174217490534270b7409740b5409540b084507490534071534140319540b3848073425390537632847154714371507132707310) = box27658_2_gram100_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0x65bab67161979174b7819740b184b1939174217490534270b7409740b5409540b084507490534071534140319540b3848073425390537632847154714371507132707310 box27658_2_gram100_run0_eq (box27658_2_gram100_run32_eq)

private def box27658_2_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram100_run32 0 0 0 7 (115674497504054) false).map Grid.toRows)
private def box27658_2_gram100_left : Option (Grid 12) := box27658_2_gram100_leftRows.map Grid.ofRows
private theorem box27658_2_gram100_left_eq : splitChild? row27658Orientation.signs box27658_2_gram100_run32 0 0 0 7 (115674497504054) false = box27658_2_gram100_left := by decide +kernel

private def box27658_2_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram100_run32 0 0 0 7 (115674497504054) true).map Grid.toRows)
private def box27658_2_gram100_right : Option (Grid 12) := box27658_2_gram100_rightRows.map Grid.ofRows
private theorem box27658_2_gram100_right_eq : splitChild? row27658Orientation.signs box27658_2_gram100_run32 0 0 0 7 (115674497504054) true = box27658_2_gram100_right := by decide +kernel

private def box27658_2_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram100_left.bind (run row27658Orientation.signs 14 0x21b8b176b6a5b2a5a26576326532613282715271b290327021707310))).map Grid.toRows)
private def box27658_2_gram101_run0 : Option (Grid 12) := box27658_2_gram101_run0Rows.map Grid.ofRows
private theorem box27658_2_gram101_run0_eq : (box27658_2_gram100_left.bind (run row27658Orientation.signs 14 0x21b8b176b6a5b2a5a26576326532613282715271b290327021707310)) = box27658_2_gram101_run0 := by decide +kernel

private theorem box27658_2_gram101_run : box27658_2_gram100_left.bind (run row27658Orientation.signs 14 0x21b8b176b6a5b2a5a26576326532613282715271b290327021707310) = box27658_2_gram101_run0 :=
  box27658_2_gram101_run0_eq

def box27658_2_gram101 : Tree 12 := .close 14 0x21b8b176b6a5b2a5a26576326532613282715271b290327021707310
private theorem box27658_2_gram101_checked : box27658_2_gram101.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram100_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram101_run (by decide +kernel)

private def box27658_2_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram100_right.bind (run row27658Orientation.signs 30 0x108381b2b1a2b182b152a152b28182715271b261a261b621b2902170b296b6a56175a165b08421748073763265326132807192704270327021707310))).map Grid.toRows)
private def box27658_2_gram102_run0 : Option (Grid 12) := box27658_2_gram102_run0Rows.map Grid.ofRows
private theorem box27658_2_gram102_run0_eq : (box27658_2_gram100_right.bind (run row27658Orientation.signs 30 0x108381b2b1a2b182b152a152b28182715271b261a261b621b2902170b296b6a56175a165b08421748073763265326132807192704270327021707310)) = box27658_2_gram102_run0 := by decide +kernel

private theorem box27658_2_gram102_run : box27658_2_gram100_right.bind (run row27658Orientation.signs 30 0x108381b2b1a2b182b152a152b28182715271b261a261b621b2902170b296b6a56175a165b08421748073763265326132807192704270327021707310) = box27658_2_gram102_run0 :=
  box27658_2_gram102_run0_eq

def box27658_2_gram102 : Tree 12 := .close 30 0x108381b2b1a2b182b152a152b28182715271b261a261b621b2902170b296b6a56175a165b08421748073763265326132807192704270327021707310
private theorem box27658_2_gram102_checked : box27658_2_gram102.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram100_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram102_run (by decide +kernel)

def box27658_2_gram100 : Tree 12 := .split 34 0x65bab67161979174b7819740b184b1939174217490534270b7409740b5409540b084507490534071534140319540b3848073425390537632847154714371507132707310 0 7 (115674497504054) box27658_2_gram101 box27658_2_gram102
private theorem box27658_2_gram100_checked : box27658_2_gram100.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram96_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram100_run box27658_2_gram100_left_eq box27658_2_gram100_right_eq box27658_2_gram101_checked box27658_2_gram102_checked

def box27658_2_gram96 : Tree 12 := .split 4 0x5341403143717310 1 7 (-83048422163411) box27658_2_gram97 box27658_2_gram100
private theorem box27658_2_gram96_checked : box27658_2_gram96.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram95_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram96_run box27658_2_gram96_left_eq box27658_2_gram96_right_eq box27658_2_gram97_checked box27658_2_gram100_checked

private def box27658_2_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram95_right.bind (run row27658Orientation.signs 17 0xb1939140917497409540905353414031b38461738672763243718071507132707310))).map Grid.toRows)
private def box27658_2_gram103_run0 : Option (Grid 12) := box27658_2_gram103_run0Rows.map Grid.ofRows
private theorem box27658_2_gram103_run0_eq : (box27658_2_gram95_right.bind (run row27658Orientation.signs 17 0xb1939140917497409540905353414031b38461738672763243718071507132707310)) = box27658_2_gram103_run0 := by decide +kernel

private theorem box27658_2_gram103_run : box27658_2_gram95_right.bind (run row27658Orientation.signs 17 0xb1939140917497409540905353414031b38461738672763243718071507132707310) = box27658_2_gram103_run0 :=
  box27658_2_gram103_run0_eq

private def box27658_2_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram103_run0 0 0 1 7 (-83048422163411) false).map Grid.toRows)
private def box27658_2_gram103_left : Option (Grid 12) := box27658_2_gram103_leftRows.map Grid.ofRows
private theorem box27658_2_gram103_left_eq : splitChild? row27658Orientation.signs box27658_2_gram103_run0 0 0 1 7 (-83048422163411) false = box27658_2_gram103_left := by decide +kernel

private def box27658_2_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram103_run0 0 0 1 7 (-83048422163411) true).map Grid.toRows)
private def box27658_2_gram103_right : Option (Grid 12) := box27658_2_gram103_rightRows.map Grid.ofRows
private theorem box27658_2_gram103_right_eq : splitChild? row27658Orientation.signs box27658_2_gram103_run0 0 0 1 7 (-83048422163411) true = box27658_2_gram103_right := by decide +kernel

private def box27658_2_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram103_left.bind (run row27658Orientation.signs 16 0x65bab5a6b6a5b69565325341b5909540b0845273905354718071507132707310))).map Grid.toRows)
private def box27658_2_gram104_run0 : Option (Grid 12) := box27658_2_gram104_run0Rows.map Grid.ofRows
private theorem box27658_2_gram104_run0_eq : (box27658_2_gram103_left.bind (run row27658Orientation.signs 16 0x65bab5a6b6a5b69565325341b5909540b0845273905354718071507132707310)) = box27658_2_gram104_run0 := by decide +kernel

private theorem box27658_2_gram104_run : box27658_2_gram103_left.bind (run row27658Orientation.signs 16 0x65bab5a6b6a5b69565325341b5909540b0845273905354718071507132707310) = box27658_2_gram104_run0 :=
  box27658_2_gram104_run0_eq

def box27658_2_gram104 : Tree 12 := .close 16 0x65bab5a6b6a5b69565325341b5909540b0845273905354718071507132707310
private theorem box27658_2_gram104_checked : box27658_2_gram104.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram103_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram104_run (by decide +kernel)

private def box27658_2_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram103_right.bind (run row27658Orientation.signs 32 0x50baa0b950b9b587a9b6b5a6b6a5b0a5b684b593b683b763a062b352a0528671647165ba86b964b961b9b587b2a6a296b6a5b695b7639853914065baa9b6b6a5b6956053b590b290927098409740954065bab695905365325031b590954065bab084b593527392539053534140319540b384b18490536132857184715471437150712170))).map Grid.toRows)
private def box27658_2_gram105_run0 : Option (Grid 12) := box27658_2_gram105_run0Rows.map Grid.ofRows
private theorem box27658_2_gram105_run0_eq : (box27658_2_gram103_right.bind (run row27658Orientation.signs 32 0x50baa0b950b9b587a9b6b5a6b6a5b0a5b684b593b683b763a062b352a0528671647165ba86b964b961b9b587b2a6a296b6a5b695b7639853914065baa9b6b6a5b6956053b590b290927098409740954065bab695905365325031b590954065bab084b593527392539053534140319540b384b18490536132857184715471437150712170)) = box27658_2_gram105_run0 := by decide +kernel

private def box27658_2_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram105_run0.bind (run row27658Orientation.signs 32 0x50baa0b950b9b587a9b6b5a6b6a5b0a5b684b593b683b763a062b352a0528671647165ba86b964b961b9b587b2a6a296b6a5b695b7639853914065baa9b6b6a5b6956053))).map Grid.toRows)
private def box27658_2_gram105_run32 : Option (Grid 12) := box27658_2_gram105_run32Rows.map Grid.ofRows
private theorem box27658_2_gram105_run32_eq : (box27658_2_gram105_run0.bind (run row27658Orientation.signs 32 0x50baa0b950b9b587a9b6b5a6b6a5b0a5b684b593b683b763a062b352a0528671647165ba86b964b961b9b587b2a6a296b6a5b695b7639853914065baa9b6b6a5b6956053)) = box27658_2_gram105_run32 := by decide +kernel

private def box27658_2_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram105_run32.bind (run row27658Orientation.signs 2 0x50baa0b9))).map Grid.toRows)
private def box27658_2_gram105_run64 : Option (Grid 12) := box27658_2_gram105_run64Rows.map Grid.ofRows
private theorem box27658_2_gram105_run64_eq : (box27658_2_gram105_run32.bind (run row27658Orientation.signs 2 0x50baa0b9)) = box27658_2_gram105_run64 := by decide +kernel

private theorem box27658_2_gram105_run : box27658_2_gram103_right.bind (run row27658Orientation.signs 66 0x50baa0b950b9b587a9b6b5a6b6a5b0a5b684b593b683b763a062b352a0528671647165ba86b964b961b9b587b2a6a296b6a5b695b7639853914065baa9b6b6a5b6956053b590b290927098409740954065bab695905365325031b590954065bab084b593527392539053534140319540b384b18490536132857184715471437150712170) = box27658_2_gram105_run64 :=
  run_from_eq row27658Orientation.signs 32 34 0x50baa0b950b9b587a9b6b5a6b6a5b0a5b684b593b683b763a062b352a0528671647165ba86b964b961b9b587b2a6a296b6a5b695b7639853914065baa9b6b6a5b6956053b590b290927098409740954065bab695905365325031b590954065bab084b593527392539053534140319540b384b18490536132857184715471437150712170 box27658_2_gram105_run0_eq (run_from_eq row27658Orientation.signs 32 2 0x50baa0b950b9b587a9b6b5a6b6a5b0a5b684b593b683b763a062b352a0528671647165ba86b964b961b9b587b2a6a296b6a5b695b7639853914065baa9b6b6a5b6956053 box27658_2_gram105_run32_eq (box27658_2_gram105_run64_eq))

def box27658_2_gram105 : Tree 12 := .close 66 0x50baa0b950b9b587a9b6b5a6b6a5b0a5b684b593b683b763a062b352a0528671647165ba86b964b961b9b587b2a6a296b6a5b695b7639853914065baa9b6b6a5b6956053b590b290927098409740954065bab695905365325031b590954065bab084b593527392539053534140319540b384b18490536132857184715471437150712170
private theorem box27658_2_gram105_checked : box27658_2_gram105.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram103_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram105_run (by decide +kernel)

def box27658_2_gram103 : Tree 12 := .split 17 0xb1939140917497409540905353414031b38461738672763243718071507132707310 1 7 (-83048422163411) box27658_2_gram104 box27658_2_gram105
private theorem box27658_2_gram103_checked : box27658_2_gram103.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram95_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram103_run box27658_2_gram103_left_eq box27658_2_gram103_right_eq box27658_2_gram104_checked box27658_2_gram105_checked

def box27658_2_gram95 : Tree 12 := .split 6 0xb08343509753954054715071 0 7 (121024134616510) box27658_2_gram96 box27658_2_gram103
private theorem box27658_2_gram95_checked : box27658_2_gram95.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram91_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram95_run box27658_2_gram95_left_eq box27658_2_gram95_right_eq box27658_2_gram96_checked box27658_2_gram103_checked

def box27658_2_gram91 : Tree 12 := .split 0 0x0 1 7 (-88744493483948) box27658_2_gram92 box27658_2_gram95
private theorem box27658_2_gram91_checked : box27658_2_gram91.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram90_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram91_run box27658_2_gram91_left_eq box27658_2_gram91_right_eq box27658_2_gram92_checked box27658_2_gram95_checked

private def box27658_2_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram90_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_2_gram106_run0 : Option (Grid 12) := box27658_2_gram106_run0Rows.map Grid.ofRows
private theorem box27658_2_gram106_run0_eq : (box27658_2_gram90_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_2_gram106_run0 := by decide +kernel

private theorem box27658_2_gram106_run : box27658_2_gram90_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_2_gram106_run0 :=
  box27658_2_gram106_run0_eq

def box27658_2_gram106 : Tree 12 := .close 1 0x7210
private theorem box27658_2_gram106_checked : box27658_2_gram106.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram90_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram106_run (by decide +kernel)

def box27658_2_gram90 : Tree 12 := .split 5 0xb3848541435054715071 0 7 (131723408841421) box27658_2_gram91 box27658_2_gram106
private theorem box27658_2_gram90_checked : box27658_2_gram90.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram88_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram90_run box27658_2_gram90_left_eq box27658_2_gram90_right_eq box27658_2_gram91_checked box27658_2_gram106_checked

def box27658_2_gram88 : Tree 12 := .split 0 0x0 1 7 (-100136636125022) box27658_2_gram89 box27658_2_gram90
private theorem box27658_2_gram88_checked : box27658_2_gram88.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram87_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram88_run box27658_2_gram88_left_eq box27658_2_gram88_right_eq box27658_2_gram89_checked box27658_2_gram90_checked

private def box27658_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram87_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_2_gram107_run0 : Option (Grid 12) := box27658_2_gram107_run0Rows.map Grid.ofRows
private theorem box27658_2_gram107_run0_eq : (box27658_2_gram87_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_2_gram107_run0 := by decide +kernel

private theorem box27658_2_gram107_run : box27658_2_gram87_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_2_gram107_run0 :=
  box27658_2_gram107_run0_eq

def box27658_2_gram107 : Tree 12 := .close 1 0x7210
private theorem box27658_2_gram107_checked : box27658_2_gram107.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram87_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram107_run (by decide +kernel)

def box27658_2_gram87 : Tree 12 := .split 1 0x8071 0 7 (153121957291243) box27658_2_gram88 box27658_2_gram107
theorem box27658_2_gram87_checked : box27658_2_gram87.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram86_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram87_run box27658_2_gram87_left_eq box27658_2_gram87_right_eq box27658_2_gram88_checked box27658_2_gram107_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
