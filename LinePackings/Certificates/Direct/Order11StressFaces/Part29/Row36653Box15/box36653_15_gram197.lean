module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_15_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram196_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram197_run0 : Option (Grid 11) := box36653_15_gram197_run0Rows.map Grid.ofRows
private theorem box36653_15_gram197_run0_eq : (box36653_15_gram196_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram197_run0 := by decide +kernel

private theorem box36653_15_gram197_run : box36653_15_gram196_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram197_run0 :=
  box36653_15_gram197_run0_eq

private def box36653_15_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram197_run0 0 0 0 8 (53751889668118) false).map Grid.toRows)
private def box36653_15_gram197_left : Option (Grid 11) := box36653_15_gram197_leftRows.map Grid.ofRows
private theorem box36653_15_gram197_left_eq : splitChild? row36653Orientation.signs box36653_15_gram197_run0 0 0 0 8 (53751889668118) false = box36653_15_gram197_left := by decide +kernel

private def box36653_15_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram197_run0 0 0 0 8 (53751889668118) true).map Grid.toRows)
private def box36653_15_gram197_right : Option (Grid 11) := box36653_15_gram197_rightRows.map Grid.ofRows
private theorem box36653_15_gram197_right_eq : splitChild? row36653Orientation.signs box36653_15_gram197_run0 0 0 0 8 (53751889668118) true = box36653_15_gram197_right := by decide +kernel

private def box36653_15_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram197_left.bind (run row36653Orientation.signs 2 0xa0833180))).map Grid.toRows)
private def box36653_15_gram198_run0 : Option (Grid 11) := box36653_15_gram198_run0Rows.map Grid.ofRows
private theorem box36653_15_gram198_run0_eq : (box36653_15_gram197_left.bind (run row36653Orientation.signs 2 0xa0833180)) = box36653_15_gram198_run0 := by decide +kernel

private theorem box36653_15_gram198_run : box36653_15_gram197_left.bind (run row36653Orientation.signs 2 0xa0833180) = box36653_15_gram198_run0 :=
  box36653_15_gram198_run0_eq

private def box36653_15_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram198_run0 0 0 5 8 (-151981013213558) false).map Grid.toRows)
private def box36653_15_gram198_left : Option (Grid 11) := box36653_15_gram198_leftRows.map Grid.ofRows
private theorem box36653_15_gram198_left_eq : splitChild? row36653Orientation.signs box36653_15_gram198_run0 0 0 5 8 (-151981013213558) false = box36653_15_gram198_left := by decide +kernel

private def box36653_15_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram198_run0 0 0 5 8 (-151981013213558) true).map Grid.toRows)
private def box36653_15_gram198_right : Option (Grid 11) := box36653_15_gram198_rightRows.map Grid.ofRows
private theorem box36653_15_gram198_right_eq : splitChild? row36653Orientation.signs box36653_15_gram198_run0 0 0 5 8 (-151981013213558) true = box36653_15_gram198_right := by decide +kernel

private def box36653_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram198_left.bind (run row36653Orientation.signs 8 0xa052a685a2856052821065a854a881a5))).map Grid.toRows)
private def box36653_15_gram199_run0 : Option (Grid 11) := box36653_15_gram199_run0Rows.map Grid.ofRows
private theorem box36653_15_gram199_run0_eq : (box36653_15_gram198_left.bind (run row36653Orientation.signs 8 0xa052a685a2856052821065a854a881a5)) = box36653_15_gram199_run0 := by decide +kernel

private theorem box36653_15_gram199_run : box36653_15_gram198_left.bind (run row36653Orientation.signs 8 0xa052a685a2856052821065a854a881a5) = box36653_15_gram199_run0 :=
  box36653_15_gram199_run0_eq

private def box36653_15_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram199_run0 0 0 0 5 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram199_left : Option (Grid 11) := box36653_15_gram199_leftRows.map Grid.ofRows
private theorem box36653_15_gram199_left_eq : splitChild? row36653Orientation.signs box36653_15_gram199_run0 0 0 0 5 (127423732327198) false = box36653_15_gram199_left := by decide +kernel

private def box36653_15_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram199_run0 0 0 0 5 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram199_right : Option (Grid 11) := box36653_15_gram199_rightRows.map Grid.ofRows
private theorem box36653_15_gram199_right_eq : splitChild? row36653Orientation.signs box36653_15_gram199_run0 0 0 0 5 (127423732327198) true = box36653_15_gram199_right := by decide +kernel

private def box36653_15_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram199_left.bind (run row36653Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box36653_15_gram200_run0 : Option (Grid 11) := box36653_15_gram200_run0Rows.map Grid.ofRows
private theorem box36653_15_gram200_run0_eq : (box36653_15_gram199_left.bind (run row36653Orientation.signs 2 0xa0522150)) = box36653_15_gram200_run0 := by decide +kernel

private theorem box36653_15_gram200_run : box36653_15_gram199_left.bind (run row36653Orientation.signs 2 0xa0522150) = box36653_15_gram200_run0 :=
  box36653_15_gram200_run0_eq

private def box36653_15_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram200_run0 0 0 0 8 (29194608781758) false).map Grid.toRows)
private def box36653_15_gram200_left : Option (Grid 11) := box36653_15_gram200_leftRows.map Grid.ofRows
private theorem box36653_15_gram200_left_eq : splitChild? row36653Orientation.signs box36653_15_gram200_run0 0 0 0 8 (29194608781758) false = box36653_15_gram200_left := by decide +kernel

private def box36653_15_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram200_run0 0 0 0 8 (29194608781758) true).map Grid.toRows)
private def box36653_15_gram200_right : Option (Grid 11) := box36653_15_gram200_rightRows.map Grid.ofRows
private theorem box36653_15_gram200_right_eq : splitChild? row36653Orientation.signs box36653_15_gram200_run0 0 0 0 8 (29194608781758) true = box36653_15_gram200_right := by decide +kernel

private def box36653_15_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram200_left.bind (run row36653Orientation.signs 8 0xa065a063a653653253606520321053a8a3866083a6803180))).map Grid.toRows)
private def box36653_15_gram201_run0 : Option (Grid 11) := box36653_15_gram201_run0Rows.map Grid.ofRows
private theorem box36653_15_gram201_run0_eq : (box36653_15_gram200_left.bind (run row36653Orientation.signs 8 0xa065a063a653653253606520321053a8a3866083a6803180)) = box36653_15_gram201_run0 := by decide +kernel

private def box36653_15_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram201_run0.bind (run row36653Orientation.signs 4 0xa065a063a6536532))).map Grid.toRows)
private def box36653_15_gram201_run8 : Option (Grid 11) := box36653_15_gram201_run8Rows.map Grid.ofRows
private theorem box36653_15_gram201_run8_eq : (box36653_15_gram201_run0.bind (run row36653Orientation.signs 4 0xa065a063a6536532)) = box36653_15_gram201_run8 := by decide +kernel

private theorem box36653_15_gram201_run : box36653_15_gram200_left.bind (run row36653Orientation.signs 12 0xa065a063a653653253606520321053a8a3866083a6803180) = box36653_15_gram201_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa065a063a653653253606520321053a8a3866083a6803180 box36653_15_gram201_run0_eq (box36653_15_gram201_run8_eq)

def box36653_15_gram201 : Tree 11 := .close 12 0xa065a063a653653253606520321053a8a3866083a6803180
private theorem box36653_15_gram201_checked : box36653_15_gram201.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram200_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram201_run (by decide +kernel)

private def box36653_15_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram200_right.bind (run row36653Orientation.signs 8 0x653265a0a680325053a850a8a365a0546532541053a840a5a083a3604086658264a0a680531082103210a08331808150))).map Grid.toRows)
private def box36653_15_gram202_run0 : Option (Grid 11) := box36653_15_gram202_run0Rows.map Grid.ofRows
private theorem box36653_15_gram202_run0_eq : (box36653_15_gram200_right.bind (run row36653Orientation.signs 8 0x653265a0a680325053a850a8a365a0546532541053a840a5a083a3604086658264a0a680531082103210a08331808150)) = box36653_15_gram202_run0 := by decide +kernel

private def box36653_15_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram202_run0.bind (run row36653Orientation.signs 8 0x653265a0a680325053a850a8a365a0546532541053a840a5a083a36040866582))).map Grid.toRows)
private def box36653_15_gram202_run8 : Option (Grid 11) := box36653_15_gram202_run8Rows.map Grid.ofRows
private theorem box36653_15_gram202_run8_eq : (box36653_15_gram202_run0.bind (run row36653Orientation.signs 8 0x653265a0a680325053a850a8a365a0546532541053a840a5a083a36040866582)) = box36653_15_gram202_run8 := by decide +kernel

private def box36653_15_gram202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram202_run8.bind (run row36653Orientation.signs 8 0x653265a0a680325053a850a8a365a054))).map Grid.toRows)
private def box36653_15_gram202_run16 : Option (Grid 11) := box36653_15_gram202_run16Rows.map Grid.ofRows
private theorem box36653_15_gram202_run16_eq : (box36653_15_gram202_run8.bind (run row36653Orientation.signs 8 0x653265a0a680325053a850a8a365a054)) = box36653_15_gram202_run16 := by decide +kernel

private theorem box36653_15_gram202_run : box36653_15_gram200_right.bind (run row36653Orientation.signs 24 0x653265a0a680325053a850a8a365a0546532541053a840a5a083a3604086658264a0a680531082103210a08331808150) = box36653_15_gram202_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x653265a0a680325053a850a8a365a0546532541053a840a5a083a3604086658264a0a680531082103210a08331808150 box36653_15_gram202_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x653265a0a680325053a850a8a365a0546532541053a840a5a083a36040866582 box36653_15_gram202_run8_eq (box36653_15_gram202_run16_eq))

def box36653_15_gram202 : Tree 11 := .close 24 0x653265a0a680325053a850a8a365a0546532541053a840a5a083a3604086658264a0a680531082103210a08331808150
private theorem box36653_15_gram202_checked : box36653_15_gram202.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram200_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram202_run (by decide +kernel)

def box36653_15_gram200 : Tree 11 := .split 2 0xa0522150 0 8 (29194608781758) box36653_15_gram201 box36653_15_gram202
private theorem box36653_15_gram200_checked : box36653_15_gram200.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram199_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram200_run box36653_15_gram200_left_eq box36653_15_gram200_right_eq box36653_15_gram201_checked box36653_15_gram202_checked

private def box36653_15_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram199_right.bind (run row36653Orientation.signs 8 0x60535062605265a05360652053a860a4a063a680a360a0545410408664a0a680a685652060524051))).map Grid.toRows)
private def box36653_15_gram203_run0 : Option (Grid 11) := box36653_15_gram203_run0Rows.map Grid.ofRows
private theorem box36653_15_gram203_run0_eq : (box36653_15_gram199_right.bind (run row36653Orientation.signs 8 0x60535062605265a05360652053a860a4a063a680a360a0545410408664a0a680a685652060524051)) = box36653_15_gram203_run0 := by decide +kernel

private def box36653_15_gram203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram203_run0.bind (run row36653Orientation.signs 8 0x60535062605265a05360652053a860a4a063a680a360a054))).map Grid.toRows)
private def box36653_15_gram203_run8 : Option (Grid 11) := box36653_15_gram203_run8Rows.map Grid.ofRows
private theorem box36653_15_gram203_run8_eq : (box36653_15_gram203_run0.bind (run row36653Orientation.signs 8 0x60535062605265a05360652053a860a4a063a680a360a054)) = box36653_15_gram203_run8 := by decide +kernel

private def box36653_15_gram203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram203_run8.bind (run row36653Orientation.signs 4 0x60535062605265a0))).map Grid.toRows)
private def box36653_15_gram203_run16 : Option (Grid 11) := box36653_15_gram203_run16Rows.map Grid.ofRows
private theorem box36653_15_gram203_run16_eq : (box36653_15_gram203_run8.bind (run row36653Orientation.signs 4 0x60535062605265a0)) = box36653_15_gram203_run16 := by decide +kernel

private theorem box36653_15_gram203_run : box36653_15_gram199_right.bind (run row36653Orientation.signs 20 0x60535062605265a05360652053a860a4a063a680a360a0545410408664a0a680a685652060524051) = box36653_15_gram203_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x60535062605265a05360652053a860a4a063a680a360a0545410408664a0a680a685652060524051 box36653_15_gram203_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x60535062605265a05360652053a860a4a063a680a360a054 box36653_15_gram203_run8_eq (box36653_15_gram203_run16_eq))

def box36653_15_gram203 : Tree 11 := .close 20 0x60535062605265a05360652053a860a4a063a680a360a0545410408664a0a680a685652060524051
private theorem box36653_15_gram203_checked : box36653_15_gram203.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram199_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram203_run (by decide +kernel)

def box36653_15_gram199 : Tree 11 := .split 8 0xa052a685a2856052821065a854a881a5 0 5 (127423732327198) box36653_15_gram200 box36653_15_gram203
private theorem box36653_15_gram199_checked : box36653_15_gram199.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram198_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram199_run box36653_15_gram199_left_eq box36653_15_gram199_right_eq box36653_15_gram200_checked box36653_15_gram203_checked

private def box36653_15_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram198_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_15_gram204_run0 : Option (Grid 11) := box36653_15_gram204_run0Rows.map Grid.ofRows
private theorem box36653_15_gram204_run0_eq : (box36653_15_gram198_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_15_gram204_run0 := by decide +kernel

private theorem box36653_15_gram204_run : box36653_15_gram198_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_15_gram204_run0 :=
  box36653_15_gram204_run0_eq

private def box36653_15_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram204_run0 0 0 0 5 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram204_left : Option (Grid 11) := box36653_15_gram204_leftRows.map Grid.ofRows
private theorem box36653_15_gram204_left_eq : splitChild? row36653Orientation.signs box36653_15_gram204_run0 0 0 0 5 (127423732327198) false = box36653_15_gram204_left := by decide +kernel

private def box36653_15_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram204_run0 0 0 0 5 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram204_right : Option (Grid 11) := box36653_15_gram204_rightRows.map Grid.ofRows
private theorem box36653_15_gram204_right_eq : splitChild? row36653Orientation.signs box36653_15_gram204_run0 0 0 0 5 (127423732327198) true = box36653_15_gram204_right := by decide +kernel

private def box36653_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram204_left.bind (run row36653Orientation.signs 5 0x603231203210a0522150))).map Grid.toRows)
private def box36653_15_gram205_run0 : Option (Grid 11) := box36653_15_gram205_run0Rows.map Grid.ofRows
private theorem box36653_15_gram205_run0_eq : (box36653_15_gram204_left.bind (run row36653Orientation.signs 5 0x603231203210a0522150)) = box36653_15_gram205_run0 := by decide +kernel

private theorem box36653_15_gram205_run : box36653_15_gram204_left.bind (run row36653Orientation.signs 5 0x603231203210a0522150) = box36653_15_gram205_run0 :=
  box36653_15_gram205_run0_eq

private def box36653_15_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram205_run0 0 0 0 8 (29194608781758) false).map Grid.toRows)
private def box36653_15_gram205_left : Option (Grid 11) := box36653_15_gram205_leftRows.map Grid.ofRows
private theorem box36653_15_gram205_left_eq : splitChild? row36653Orientation.signs box36653_15_gram205_run0 0 0 0 8 (29194608781758) false = box36653_15_gram205_left := by decide +kernel

private def box36653_15_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram205_run0 0 0 0 8 (29194608781758) true).map Grid.toRows)
private def box36653_15_gram205_right : Option (Grid 11) := box36653_15_gram205_rightRows.map Grid.ofRows
private theorem box36653_15_gram205_right_eq : splitChild? row36653Orientation.signs box36653_15_gram205_run0 0 0 0 8 (29194608781758) true = box36653_15_gram205_right := by decide +kernel

private def box36653_15_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram205_left.bind (run row36653Orientation.signs 8 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a64086a16561a487a360536532603264a14051a68053206120321054a6a365a165618460536532315064a853a8a365a680a180a085a0656580a68560326580612053103210a08360836582318082508150))).map Grid.toRows)
private def box36653_15_gram206_run0 : Option (Grid 11) := box36653_15_gram206_run0Rows.map Grid.ofRows
private theorem box36653_15_gram206_run0_eq : (box36653_15_gram205_left.bind (run row36653Orientation.signs 8 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a64086a16561a487a360536532603264a14051a68053206120321054a6a365a165618460536532315064a853a8a365a680a180a085a0656580a68560326580612053103210a08360836582318082508150)) = box36653_15_gram206_run0 := by decide +kernel

private def box36653_15_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram206_run0.bind (run row36653Orientation.signs 8 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a64086a16561a487a360536532603264a14051a68053206120321054a6a365a165618460536532315064a853a8a365a680a180a085a0656580a685603265806120))).map Grid.toRows)
private def box36653_15_gram206_run8 : Option (Grid 11) := box36653_15_gram206_run8Rows.map Grid.ofRows
private theorem box36653_15_gram206_run8_eq : (box36653_15_gram206_run0.bind (run row36653Orientation.signs 8 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a64086a16561a487a360536532603264a14051a68053206120321054a6a365a165618460536532315064a853a8a365a680a180a085a0656580a685603265806120)) = box36653_15_gram206_run8 := by decide +kernel

private def box36653_15_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram206_run8.bind (run row36653Orientation.signs 8 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a64086a16561a487a360536532603264a14051a68053206120321054a6a365a165618460536532315064a853a8a365a680))).map Grid.toRows)
private def box36653_15_gram206_run16 : Option (Grid 11) := box36653_15_gram206_run16Rows.map Grid.ofRows
private theorem box36653_15_gram206_run16_eq : (box36653_15_gram206_run8.bind (run row36653Orientation.signs 8 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a64086a16561a487a360536532603264a14051a68053206120321054a6a365a165618460536532315064a853a8a365a680)) = box36653_15_gram206_run16 := by decide +kernel

private def box36653_15_gram206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram206_run16.bind (run row36653Orientation.signs 8 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a64086a16561a487a360536532603264a14051a68053206120321054a6a365a165))).map Grid.toRows)
private def box36653_15_gram206_run24 : Option (Grid 11) := box36653_15_gram206_run24Rows.map Grid.ofRows
private theorem box36653_15_gram206_run24_eq : (box36653_15_gram206_run16.bind (run row36653Orientation.signs 8 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a64086a16561a487a360536532603264a14051a68053206120321054a6a365a165)) = box36653_15_gram206_run24 := by decide +kernel

private def box36653_15_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram206_run24.bind (run row36653Orientation.signs 8 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a64086a16561a487a360536532603264a1))).map Grid.toRows)
private def box36653_15_gram206_run32 : Option (Grid 11) := box36653_15_gram206_run32Rows.map Grid.ofRows
private theorem box36653_15_gram206_run32_eq : (box36653_15_gram206_run24.bind (run row36653Orientation.signs 8 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a64086a16561a487a360536532603264a1)) = box36653_15_gram206_run32 := by decide +kernel

private def box36653_15_gram206_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram206_run32.bind (run row36653Orientation.signs 8 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a6))).map Grid.toRows)
private def box36653_15_gram206_run40 : Option (Grid 11) := box36653_15_gram206_run40Rows.map Grid.ofRows
private theorem box36653_15_gram206_run40_eq : (box36653_15_gram206_run32.bind (run row36653Orientation.signs 8 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a6)) = box36653_15_gram206_run40 := by decide +kernel

private def box36653_15_gram206_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram206_run40.bind (run row36653Orientation.signs 8 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a4))).map Grid.toRows)
private def box36653_15_gram206_run48 : Option (Grid 11) := box36653_15_gram206_run48Rows.map Grid.ofRows
private theorem box36653_15_gram206_run48_eq : (box36653_15_gram206_run40.bind (run row36653Orientation.signs 8 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a4)) = box36653_15_gram206_run48 := by decide +kernel

private def box36653_15_gram206_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram206_run48.bind (run row36653Orientation.signs 8 0x10a8a16561a48164a654a0737063653276a164a1a681546181407130))).map Grid.toRows)
private def box36653_15_gram206_run56 : Option (Grid 11) := box36653_15_gram206_run56Rows.map Grid.ofRows
private theorem box36653_15_gram206_run56_eq : (box36653_15_gram206_run48.bind (run row36653Orientation.signs 8 0x10a8a16561a48164a654a0737063653276a164a1a681546181407130)) = box36653_15_gram206_run56 := by decide +kernel

private def box36653_15_gram206_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram206_run56.bind (run row36653Orientation.signs 6 0x10a8a16561a48164a654a073))).map Grid.toRows)
private def box36653_15_gram206_run64 : Option (Grid 11) := box36653_15_gram206_run64Rows.map Grid.ofRows
private theorem box36653_15_gram206_run64_eq : (box36653_15_gram206_run56.bind (run row36653Orientation.signs 6 0x10a8a16561a48164a654a073)) = box36653_15_gram206_run64 := by decide +kernel

private theorem box36653_15_gram206_run : box36653_15_gram205_left.bind (run row36653Orientation.signs 70 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a64086a16561a487a360536532603264a14051a68053206120321054a6a365a165618460536532315064a853a8a365a680a180a085a0656580a68560326580612053103210a08360836582318082508150) = box36653_15_gram206_run64 :=
  run_from_eq row36653Orientation.signs 8 62 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a64086a16561a487a360536532603264a14051a68053206120321054a6a365a165618460536532315064a853a8a365a680a180a085a0656580a68560326580612053103210a08360836582318082508150 box36653_15_gram206_run0_eq (run_from_eq row36653Orientation.signs 8 54 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a64086a16561a487a360536532603264a14051a68053206120321054a6a365a165618460536532315064a853a8a365a680a180a085a0656580a685603265806120 box36653_15_gram206_run8_eq (run_from_eq row36653Orientation.signs 8 46 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a64086a16561a487a360536532603264a14051a68053206120321054a6a365a165618460536532315064a853a8a365a680 box36653_15_gram206_run16_eq (run_from_eq row36653Orientation.signs 8 38 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a64086a16561a487a360536532603264a14051a68053206120321054a6a365a165 box36653_15_gram206_run24_eq (run_from_eq row36653Orientation.signs 8 30 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a64086a16561a487a360536532603264a1 box36653_15_gram206_run32_eq (run_from_eq row36653Orientation.signs 8 22 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a6 box36653_15_gram206_run40_eq (run_from_eq row36653Orientation.signs 8 14 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a4 box36653_15_gram206_run48_eq (run_from_eq row36653Orientation.signs 8 6 0x10a8a16561a48164a654a0737063653276a164a1a681546181407130 box36653_15_gram206_run56_eq (box36653_15_gram206_run64_eq))))))))

def box36653_15_gram206 : Tree 11 := .close 70 0x10a8a16561a48164a654a0737063653276a164a1a68154618140713063206120541032104086a365a16561a460847083653240516480315054a653a64086a16561a487a360536532603264a14051a68053206120321054a6a365a165618460536532315064a853a8a365a680a180a085a0656580a68560326580612053103210a08360836582318082508150
private theorem box36653_15_gram206_checked : box36653_15_gram206.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram205_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram206_run (by decide +kernel)

private def box36653_15_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram205_right.bind (run row36653Orientation.signs 3 0x321031808150))).map Grid.toRows)
private def box36653_15_gram207_run0 : Option (Grid 11) := box36653_15_gram207_run0Rows.map Grid.ofRows
private theorem box36653_15_gram207_run0_eq : (box36653_15_gram205_right.bind (run row36653Orientation.signs 3 0x321031808150)) = box36653_15_gram207_run0 := by decide +kernel

private theorem box36653_15_gram207_run : box36653_15_gram205_right.bind (run row36653Orientation.signs 3 0x321031808150) = box36653_15_gram207_run0 :=
  box36653_15_gram207_run0_eq

private def box36653_15_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram207_run0 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram207_left : Option (Grid 11) := box36653_15_gram207_leftRows.map Grid.ofRows
private theorem box36653_15_gram207_left_eq : splitChild? row36653Orientation.signs box36653_15_gram207_run0 0 0 5 8 (-127423732327198) false = box36653_15_gram207_left := by decide +kernel

private def box36653_15_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram207_run0 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram207_right : Option (Grid 11) := box36653_15_gram207_rightRows.map Grid.ofRows
private theorem box36653_15_gram207_right_eq : splitChild? row36653Orientation.signs box36653_15_gram207_run0 0 0 5 8 (-127423732327198) true = box36653_15_gram207_right := by decide +kernel

private def box36653_15_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram207_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a362a052a685a28565828250))).map Grid.toRows)
private def box36653_15_gram208_run0 : Option (Grid 11) := box36653_15_gram208_run0Rows.map Grid.ofRows
private theorem box36653_15_gram208_run0_eq : (box36653_15_gram207_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a362a052a685a28565828250)) = box36653_15_gram208_run0 := by decide +kernel

private def box36653_15_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram208_run0.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_15_gram208_run8 : Option (Grid 11) := box36653_15_gram208_run8Rows.map Grid.ofRows
private theorem box36653_15_gram208_run8_eq : (box36653_15_gram208_run0.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_15_gram208_run8 := by decide +kernel

private theorem box36653_15_gram208_run : box36653_15_gram207_left.bind (run row36653Orientation.signs 9 0x80a5a085a083a362a052a685a28565828250) = box36653_15_gram208_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80a5a085a083a362a052a685a28565828250 box36653_15_gram208_run0_eq (box36653_15_gram208_run8_eq)

def box36653_15_gram208 : Tree 11 := .close 9 0x80a5a085a083a362a052a685a28565828250
private theorem box36653_15_gram208_checked : box36653_15_gram208.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram207_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram208_run (by decide +kernel)

private def box36653_15_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram207_right.bind (run row36653Orientation.signs 8 0x80a5a083a362a0523210a685a2856582318082508150))).map Grid.toRows)
private def box36653_15_gram209_run0 : Option (Grid 11) := box36653_15_gram209_run0Rows.map Grid.ofRows
private theorem box36653_15_gram209_run0_eq : (box36653_15_gram207_right.bind (run row36653Orientation.signs 8 0x80a5a083a362a0523210a685a2856582318082508150)) = box36653_15_gram209_run0 := by decide +kernel

private def box36653_15_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram209_run0.bind (run row36653Orientation.signs 3 0x80a5a083a362))).map Grid.toRows)
private def box36653_15_gram209_run8 : Option (Grid 11) := box36653_15_gram209_run8Rows.map Grid.ofRows
private theorem box36653_15_gram209_run8_eq : (box36653_15_gram209_run0.bind (run row36653Orientation.signs 3 0x80a5a083a362)) = box36653_15_gram209_run8 := by decide +kernel

private theorem box36653_15_gram209_run : box36653_15_gram207_right.bind (run row36653Orientation.signs 11 0x80a5a083a362a0523210a685a2856582318082508150) = box36653_15_gram209_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a362a0523210a685a2856582318082508150 box36653_15_gram209_run0_eq (box36653_15_gram209_run8_eq)

def box36653_15_gram209 : Tree 11 := .close 11 0x80a5a083a362a0523210a685a2856582318082508150
private theorem box36653_15_gram209_checked : box36653_15_gram209.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram207_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram209_run (by decide +kernel)

def box36653_15_gram207 : Tree 11 := .split 3 0x321031808150 5 8 (-127423732327198) box36653_15_gram208 box36653_15_gram209
private theorem box36653_15_gram207_checked : box36653_15_gram207.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram205_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram207_run box36653_15_gram207_left_eq box36653_15_gram207_right_eq box36653_15_gram208_checked box36653_15_gram209_checked

def box36653_15_gram205 : Tree 11 := .split 5 0x603231203210a0522150 0 8 (29194608781758) box36653_15_gram206 box36653_15_gram207
private theorem box36653_15_gram205_checked : box36653_15_gram205.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram204_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram205_run box36653_15_gram205_left_eq box36653_15_gram205_right_eq box36653_15_gram206_checked box36653_15_gram207_checked

private def box36653_15_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram204_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram210_run0 : Option (Grid 11) := box36653_15_gram210_run0Rows.map Grid.ofRows
private theorem box36653_15_gram210_run0_eq : (box36653_15_gram204_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram210_run0 := by decide +kernel

private theorem box36653_15_gram210_run : box36653_15_gram204_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram210_run0 :=
  box36653_15_gram210_run0_eq

private def box36653_15_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram210_run0 0 0 0 8 (29194608781758) false).map Grid.toRows)
private def box36653_15_gram210_left : Option (Grid 11) := box36653_15_gram210_leftRows.map Grid.ofRows
private theorem box36653_15_gram210_left_eq : splitChild? row36653Orientation.signs box36653_15_gram210_run0 0 0 0 8 (29194608781758) false = box36653_15_gram210_left := by decide +kernel

private def box36653_15_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram210_run0 0 0 0 8 (29194608781758) true).map Grid.toRows)
private def box36653_15_gram210_right : Option (Grid 11) := box36653_15_gram210_rightRows.map Grid.ofRows
private theorem box36653_15_gram210_right_eq : splitChild? row36653Orientation.signs box36653_15_gram210_run0 0 0 0 8 (29194608781758) true = box36653_15_gram210_right := by decide +kernel

private def box36653_15_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram210_left.bind (run row36653Orientation.signs 8 0xa6856520612053103210608331808150))).map Grid.toRows)
private def box36653_15_gram211_run0 : Option (Grid 11) := box36653_15_gram211_run0Rows.map Grid.ofRows
private theorem box36653_15_gram211_run0_eq : (box36653_15_gram210_left.bind (run row36653Orientation.signs 8 0xa6856520612053103210608331808150)) = box36653_15_gram211_run0 := by decide +kernel

private theorem box36653_15_gram211_run : box36653_15_gram210_left.bind (run row36653Orientation.signs 8 0xa6856520612053103210608331808150) = box36653_15_gram211_run0 :=
  box36653_15_gram211_run0_eq

private def box36653_15_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram211_run0 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram211_left : Option (Grid 11) := box36653_15_gram211_leftRows.map Grid.ofRows
private theorem box36653_15_gram211_left_eq : splitChild? row36653Orientation.signs box36653_15_gram211_run0 0 0 5 8 (-127423732327198) false = box36653_15_gram211_left := by decide +kernel

private def box36653_15_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram211_run0 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram211_right : Option (Grid 11) := box36653_15_gram211_rightRows.map Grid.ofRows
private theorem box36653_15_gram211_right_eq : splitChild? row36653Orientation.signs box36653_15_gram211_run0 0 0 5 8 (-127423732327198) true = box36653_15_gram211_right := by decide +kernel

private def box36653_15_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram211_left.bind (run row36653Orientation.signs 8 0x6084405164a854a6408660536532a68064a853a8a685a085a365a065a0526052653265a853a8a386a68565325380))).map Grid.toRows)
private def box36653_15_gram212_run0 : Option (Grid 11) := box36653_15_gram212_run0Rows.map Grid.ofRows
private theorem box36653_15_gram212_run0_eq : (box36653_15_gram211_left.bind (run row36653Orientation.signs 8 0x6084405164a854a6408660536532a68064a853a8a685a085a365a065a0526052653265a853a8a386a68565325380)) = box36653_15_gram212_run0 := by decide +kernel

private def box36653_15_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram212_run0.bind (run row36653Orientation.signs 8 0x6084405164a854a6408660536532a68064a853a8a685a085a365a065a052))).map Grid.toRows)
private def box36653_15_gram212_run8 : Option (Grid 11) := box36653_15_gram212_run8Rows.map Grid.ofRows
private theorem box36653_15_gram212_run8_eq : (box36653_15_gram212_run0.bind (run row36653Orientation.signs 8 0x6084405164a854a6408660536532a68064a853a8a685a085a365a065a052)) = box36653_15_gram212_run8 := by decide +kernel

private def box36653_15_gram212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram212_run8.bind (run row36653Orientation.signs 7 0x6084405164a854a6408660536532))).map Grid.toRows)
private def box36653_15_gram212_run16 : Option (Grid 11) := box36653_15_gram212_run16Rows.map Grid.ofRows
private theorem box36653_15_gram212_run16_eq : (box36653_15_gram212_run8.bind (run row36653Orientation.signs 7 0x6084405164a854a6408660536532)) = box36653_15_gram212_run16 := by decide +kernel

private theorem box36653_15_gram212_run : box36653_15_gram211_left.bind (run row36653Orientation.signs 23 0x6084405164a854a6408660536532a68064a853a8a685a085a365a065a0526052653265a853a8a386a68565325380) = box36653_15_gram212_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x6084405164a854a6408660536532a68064a853a8a685a085a365a065a0526052653265a853a8a386a68565325380 box36653_15_gram212_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x6084405164a854a6408660536532a68064a853a8a685a085a365a065a052 box36653_15_gram212_run8_eq (box36653_15_gram212_run16_eq))

def box36653_15_gram212 : Tree 11 := .close 23 0x6084405164a854a6408660536532a68064a853a8a685a085a365a065a0526052653265a853a8a386a68565325380
private theorem box36653_15_gram212_checked : box36653_15_gram212.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram211_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram212_run (by decide +kernel)

private def box36653_15_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram211_right.bind (run row36653Orientation.signs 8 0x5041542121405420421021a642864086a68561a460846532603264a140516120321054a6a685a165618465326051a680315064a853a8a685a085a3656184a05265326032321064a853a8a685a285a36565805380318082508150))).map Grid.toRows)
private def box36653_15_gram213_run0 : Option (Grid 11) := box36653_15_gram213_run0Rows.map Grid.ofRows
private theorem box36653_15_gram213_run0_eq : (box36653_15_gram211_right.bind (run row36653Orientation.signs 8 0x5041542121405420421021a642864086a68561a460846532603264a140516120321054a6a685a165618465326051a680315064a853a8a685a085a3656184a05265326032321064a853a8a685a285a36565805380318082508150)) = box36653_15_gram213_run0 := by decide +kernel

private def box36653_15_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram213_run0.bind (run row36653Orientation.signs 8 0x5041542121405420421021a642864086a68561a460846532603264a140516120321054a6a685a165618465326051a680315064a853a8a685a085a3656184a05265326032321064a853a8))).map Grid.toRows)
private def box36653_15_gram213_run8 : Option (Grid 11) := box36653_15_gram213_run8Rows.map Grid.ofRows
private theorem box36653_15_gram213_run8_eq : (box36653_15_gram213_run0.bind (run row36653Orientation.signs 8 0x5041542121405420421021a642864086a68561a460846532603264a140516120321054a6a685a165618465326051a680315064a853a8a685a085a3656184a05265326032321064a853a8)) = box36653_15_gram213_run8 := by decide +kernel

private def box36653_15_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram213_run8.bind (run row36653Orientation.signs 8 0x5041542121405420421021a642864086a68561a460846532603264a140516120321054a6a685a165618465326051a680315064a853a8a685a085))).map Grid.toRows)
private def box36653_15_gram213_run16 : Option (Grid 11) := box36653_15_gram213_run16Rows.map Grid.ofRows
private theorem box36653_15_gram213_run16_eq : (box36653_15_gram213_run8.bind (run row36653Orientation.signs 8 0x5041542121405420421021a642864086a68561a460846532603264a140516120321054a6a685a165618465326051a680315064a853a8a685a085)) = box36653_15_gram213_run16 := by decide +kernel

private def box36653_15_gram213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram213_run16.bind (run row36653Orientation.signs 8 0x5041542121405420421021a642864086a68561a460846532603264a140516120321054a6a685a1656184))).map Grid.toRows)
private def box36653_15_gram213_run24 : Option (Grid 11) := box36653_15_gram213_run24Rows.map Grid.ofRows
private theorem box36653_15_gram213_run24_eq : (box36653_15_gram213_run16.bind (run row36653Orientation.signs 8 0x5041542121405420421021a642864086a68561a460846532603264a140516120321054a6a685a1656184)) = box36653_15_gram213_run24 := by decide +kernel

private def box36653_15_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram213_run24.bind (run row36653Orientation.signs 8 0x5041542121405420421021a642864086a68561a4608465326032))).map Grid.toRows)
private def box36653_15_gram213_run32 : Option (Grid 11) := box36653_15_gram213_run32Rows.map Grid.ofRows
private theorem box36653_15_gram213_run32_eq : (box36653_15_gram213_run24.bind (run row36653Orientation.signs 8 0x5041542121405420421021a642864086a68561a4608465326032)) = box36653_15_gram213_run32 := by decide +kernel

private def box36653_15_gram213_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram213_run32.bind (run row36653Orientation.signs 5 0x50415421214054204210))).map Grid.toRows)
private def box36653_15_gram213_run40 : Option (Grid 11) := box36653_15_gram213_run40Rows.map Grid.ofRows
private theorem box36653_15_gram213_run40_eq : (box36653_15_gram213_run32.bind (run row36653Orientation.signs 5 0x50415421214054204210)) = box36653_15_gram213_run40 := by decide +kernel

private theorem box36653_15_gram213_run : box36653_15_gram211_right.bind (run row36653Orientation.signs 45 0x5041542121405420421021a642864086a68561a460846532603264a140516120321054a6a685a165618465326051a680315064a853a8a685a085a3656184a05265326032321064a853a8a685a285a36565805380318082508150) = box36653_15_gram213_run40 :=
  run_from_eq row36653Orientation.signs 8 37 0x5041542121405420421021a642864086a68561a460846532603264a140516120321054a6a685a165618465326051a680315064a853a8a685a085a3656184a05265326032321064a853a8a685a285a36565805380318082508150 box36653_15_gram213_run0_eq (run_from_eq row36653Orientation.signs 8 29 0x5041542121405420421021a642864086a68561a460846532603264a140516120321054a6a685a165618465326051a680315064a853a8a685a085a3656184a05265326032321064a853a8 box36653_15_gram213_run8_eq (run_from_eq row36653Orientation.signs 8 21 0x5041542121405420421021a642864086a68561a460846532603264a140516120321054a6a685a165618465326051a680315064a853a8a685a085 box36653_15_gram213_run16_eq (run_from_eq row36653Orientation.signs 8 13 0x5041542121405420421021a642864086a68561a460846532603264a140516120321054a6a685a1656184 box36653_15_gram213_run24_eq (run_from_eq row36653Orientation.signs 8 5 0x5041542121405420421021a642864086a68561a4608465326032 box36653_15_gram213_run32_eq (box36653_15_gram213_run40_eq)))))

def box36653_15_gram213 : Tree 11 := .close 45 0x5041542121405420421021a642864086a68561a460846532603264a140516120321054a6a685a165618465326051a680315064a853a8a685a085a3656184a05265326032321064a853a8a685a285a36565805380318082508150
private theorem box36653_15_gram213_checked : box36653_15_gram213.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram211_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram213_run (by decide +kernel)

def box36653_15_gram211 : Tree 11 := .split 8 0xa6856520612053103210608331808150 5 8 (-127423732327198) box36653_15_gram212 box36653_15_gram213
private theorem box36653_15_gram211_checked : box36653_15_gram211.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram210_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram211_run box36653_15_gram211_left_eq box36653_15_gram211_right_eq box36653_15_gram212_checked box36653_15_gram213_checked

private theorem box36653_15_gram214_run : box36653_15_gram210_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram210_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram210_right

private def box36653_15_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram210_right 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram214_left : Option (Grid 11) := box36653_15_gram214_leftRows.map Grid.ofRows
private theorem box36653_15_gram214_left_eq : splitChild? row36653Orientation.signs box36653_15_gram210_right 0 0 5 8 (-127423732327198) false = box36653_15_gram214_left := by decide +kernel

private def box36653_15_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram210_right 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram214_right : Option (Grid 11) := box36653_15_gram214_rightRows.map Grid.ofRows
private theorem box36653_15_gram214_right_eq : splitChild? row36653Orientation.signs box36653_15_gram210_right 0 0 5 8 (-127423732327198) true = box36653_15_gram214_right := by decide +kernel

private def box36653_15_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram214_left.bind (run row36653Orientation.signs 8 0x80a5a083a386a680a685a085a052605265a8a28565828250))).map Grid.toRows)
private def box36653_15_gram215_run0 : Option (Grid 11) := box36653_15_gram215_run0Rows.map Grid.ofRows
private theorem box36653_15_gram215_run0_eq : (box36653_15_gram214_left.bind (run row36653Orientation.signs 8 0x80a5a083a386a680a685a085a052605265a8a28565828250)) = box36653_15_gram215_run0 := by decide +kernel

private def box36653_15_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram215_run0.bind (run row36653Orientation.signs 4 0x80a5a083a386a680))).map Grid.toRows)
private def box36653_15_gram215_run8 : Option (Grid 11) := box36653_15_gram215_run8Rows.map Grid.ofRows
private theorem box36653_15_gram215_run8_eq : (box36653_15_gram215_run0.bind (run row36653Orientation.signs 4 0x80a5a083a386a680)) = box36653_15_gram215_run8 := by decide +kernel

private theorem box36653_15_gram215_run : box36653_15_gram214_left.bind (run row36653Orientation.signs 12 0x80a5a083a386a680a685a085a052605265a8a28565828250) = box36653_15_gram215_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80a5a083a386a680a685a085a052605265a8a28565828250 box36653_15_gram215_run0_eq (box36653_15_gram215_run8_eq)

def box36653_15_gram215 : Tree 11 := .close 12 0x80a5a083a386a680a685a085a052605265a8a28565828250
private theorem box36653_15_gram215_checked : box36653_15_gram215.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram214_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram215_run (by decide +kernel)

private def box36653_15_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram214_right.bind (run row36653Orientation.signs 8 0x85a050a880a5a083a3656532a68053a8a085a365a083a05260325310321053a8a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_15_gram216_run0 : Option (Grid 11) := box36653_15_gram216_run0Rows.map Grid.ofRows
private theorem box36653_15_gram216_run0_eq : (box36653_15_gram214_right.bind (run row36653Orientation.signs 8 0x85a050a880a5a083a3656532a68053a8a085a365a083a05260325310321053a8a386a685a2856582318082508150)) = box36653_15_gram216_run0 := by decide +kernel

private def box36653_15_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram216_run0.bind (run row36653Orientation.signs 8 0x85a050a880a5a083a3656532a68053a8a085a365a083a052603253103210))).map Grid.toRows)
private def box36653_15_gram216_run8 : Option (Grid 11) := box36653_15_gram216_run8Rows.map Grid.ofRows
private theorem box36653_15_gram216_run8_eq : (box36653_15_gram216_run0.bind (run row36653Orientation.signs 8 0x85a050a880a5a083a3656532a68053a8a085a365a083a052603253103210)) = box36653_15_gram216_run8 := by decide +kernel

private def box36653_15_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram216_run8.bind (run row36653Orientation.signs 7 0x85a050a880a5a083a3656532a680))).map Grid.toRows)
private def box36653_15_gram216_run16 : Option (Grid 11) := box36653_15_gram216_run16Rows.map Grid.ofRows
private theorem box36653_15_gram216_run16_eq : (box36653_15_gram216_run8.bind (run row36653Orientation.signs 7 0x85a050a880a5a083a3656532a680)) = box36653_15_gram216_run16 := by decide +kernel

private theorem box36653_15_gram216_run : box36653_15_gram214_right.bind (run row36653Orientation.signs 23 0x85a050a880a5a083a3656532a68053a8a085a365a083a05260325310321053a8a386a685a2856582318082508150) = box36653_15_gram216_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x85a050a880a5a083a3656532a68053a8a085a365a083a05260325310321053a8a386a685a2856582318082508150 box36653_15_gram216_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x85a050a880a5a083a3656532a68053a8a085a365a083a052603253103210 box36653_15_gram216_run8_eq (box36653_15_gram216_run16_eq))

def box36653_15_gram216 : Tree 11 := .close 23 0x85a050a880a5a083a3656532a68053a8a085a365a083a05260325310321053a8a386a685a2856582318082508150
private theorem box36653_15_gram216_checked : box36653_15_gram216.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram214_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram216_run (by decide +kernel)

def box36653_15_gram214 : Tree 11 := .split 0 0x0 5 8 (-127423732327198) box36653_15_gram215 box36653_15_gram216
private theorem box36653_15_gram214_checked : box36653_15_gram214.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram210_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram214_run box36653_15_gram214_left_eq box36653_15_gram214_right_eq box36653_15_gram215_checked box36653_15_gram216_checked

def box36653_15_gram210 : Tree 11 := .split 1 0x2150 0 8 (29194608781758) box36653_15_gram211 box36653_15_gram214
private theorem box36653_15_gram210_checked : box36653_15_gram210.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram204_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram210_run box36653_15_gram210_left_eq box36653_15_gram210_right_eq box36653_15_gram211_checked box36653_15_gram214_checked

def box36653_15_gram204 : Tree 11 := .split 1 0xa285 0 5 (127423732327198) box36653_15_gram205 box36653_15_gram210
private theorem box36653_15_gram204_checked : box36653_15_gram204.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram198_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram204_run box36653_15_gram204_left_eq box36653_15_gram204_right_eq box36653_15_gram205_checked box36653_15_gram210_checked

def box36653_15_gram198 : Tree 11 := .split 2 0xa0833180 5 8 (-151981013213558) box36653_15_gram199 box36653_15_gram204
private theorem box36653_15_gram198_checked : box36653_15_gram198.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram197_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram198_run box36653_15_gram198_left_eq box36653_15_gram198_right_eq box36653_15_gram199_checked box36653_15_gram204_checked

private def box36653_15_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram197_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_15_gram217_run0 : Option (Grid 11) := box36653_15_gram217_run0Rows.map Grid.ofRows
private theorem box36653_15_gram217_run0_eq : (box36653_15_gram197_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_15_gram217_run0 := by decide +kernel

private theorem box36653_15_gram217_run : box36653_15_gram197_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_15_gram217_run0 :=
  box36653_15_gram217_run0_eq

private def box36653_15_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram217_run0 0 0 5 8 (-151981013213558) false).map Grid.toRows)
private def box36653_15_gram217_left : Option (Grid 11) := box36653_15_gram217_leftRows.map Grid.ofRows
private theorem box36653_15_gram217_left_eq : splitChild? row36653Orientation.signs box36653_15_gram217_run0 0 0 5 8 (-151981013213558) false = box36653_15_gram217_left := by decide +kernel

private def box36653_15_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram217_run0 0 0 5 8 (-151981013213558) true).map Grid.toRows)
private def box36653_15_gram217_right : Option (Grid 11) := box36653_15_gram217_rightRows.map Grid.ofRows
private theorem box36653_15_gram217_right_eq : splitChild? row36653Orientation.signs box36653_15_gram217_run0 0 0 5 8 (-151981013213558) true = box36653_15_gram217_right := by decide +kernel

private def box36653_15_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram217_left.bind (run row36653Orientation.signs 5 0xa685a154605265a854a8))).map Grid.toRows)
private def box36653_15_gram218_run0 : Option (Grid 11) := box36653_15_gram218_run0Rows.map Grid.ofRows
private theorem box36653_15_gram218_run0_eq : (box36653_15_gram217_left.bind (run row36653Orientation.signs 5 0xa685a154605265a854a8)) = box36653_15_gram218_run0 := by decide +kernel

private theorem box36653_15_gram218_run : box36653_15_gram217_left.bind (run row36653Orientation.signs 5 0xa685a154605265a854a8) = box36653_15_gram218_run0 :=
  box36653_15_gram218_run0_eq

private def box36653_15_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram218_run0 0 0 0 5 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram218_left : Option (Grid 11) := box36653_15_gram218_leftRows.map Grid.ofRows
private theorem box36653_15_gram218_left_eq : splitChild? row36653Orientation.signs box36653_15_gram218_run0 0 0 0 5 (127423732327198) false = box36653_15_gram218_left := by decide +kernel

private def box36653_15_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram218_run0 0 0 0 5 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram218_right : Option (Grid 11) := box36653_15_gram218_rightRows.map Grid.ofRows
private theorem box36653_15_gram218_right_eq : splitChild? row36653Orientation.signs box36653_15_gram218_run0 0 0 0 5 (127423732327198) true = box36653_15_gram218_right := by decide +kernel

private def box36653_15_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram218_left.bind (run row36653Orientation.signs 6 0xa054a052a285821081502150))).map Grid.toRows)
private def box36653_15_gram219_run0 : Option (Grid 11) := box36653_15_gram219_run0Rows.map Grid.ofRows
private theorem box36653_15_gram219_run0_eq : (box36653_15_gram218_left.bind (run row36653Orientation.signs 6 0xa054a052a285821081502150)) = box36653_15_gram219_run0 := by decide +kernel

private theorem box36653_15_gram219_run : box36653_15_gram218_left.bind (run row36653Orientation.signs 6 0xa054a052a285821081502150) = box36653_15_gram219_run0 :=
  box36653_15_gram219_run0_eq

private def box36653_15_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram219_run0 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram219_left : Option (Grid 11) := box36653_15_gram219_leftRows.map Grid.ofRows
private theorem box36653_15_gram219_left_eq : splitChild? row36653Orientation.signs box36653_15_gram219_run0 0 0 0 8 (78309170554478) false = box36653_15_gram219_left := by decide +kernel

private def box36653_15_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram219_run0 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram219_right : Option (Grid 11) := box36653_15_gram219_rightRows.map Grid.ofRows
private theorem box36653_15_gram219_right_eq : splitChild? row36653Orientation.signs box36653_15_gram219_run0 0 0 0 8 (78309170554478) true = box36653_15_gram219_right := by decide +kernel

private def box36653_15_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram219_left.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a680))).map Grid.toRows)
private def box36653_15_gram220_run0 : Option (Grid 11) := box36653_15_gram220_run0Rows.map Grid.ofRows
private theorem box36653_15_gram220_run0_eq : (box36653_15_gram219_left.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a680)) = box36653_15_gram220_run0 := by decide +kernel

private theorem box36653_15_gram220_run : box36653_15_gram219_left.bind (run row36653Orientation.signs 6 0xa450541040a5a083a360a680) = box36653_15_gram220_run0 :=
  box36653_15_gram220_run0_eq

def box36653_15_gram220 : Tree 11 := .close 6 0xa450541040a5a083a360a680
private theorem box36653_15_gram220_checked : box36653_15_gram220.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram219_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram220_run (by decide +kernel)

private def box36653_15_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram219_right.bind (run row36653Orientation.signs 2 0xa2858210))).map Grid.toRows)
private def box36653_15_gram221_run0 : Option (Grid 11) := box36653_15_gram221_run0Rows.map Grid.ofRows
private theorem box36653_15_gram221_run0_eq : (box36653_15_gram219_right.bind (run row36653Orientation.signs 2 0xa2858210)) = box36653_15_gram221_run0 := by decide +kernel

private theorem box36653_15_gram221_run : box36653_15_gram219_right.bind (run row36653Orientation.signs 2 0xa2858210) = box36653_15_gram221_run0 :=
  box36653_15_gram221_run0_eq

private def box36653_15_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram221_run0 0 0 5 8 (-176538294099918) false).map Grid.toRows)
private def box36653_15_gram221_left : Option (Grid 11) := box36653_15_gram221_leftRows.map Grid.ofRows
private theorem box36653_15_gram221_left_eq : splitChild? row36653Orientation.signs box36653_15_gram221_run0 0 0 5 8 (-176538294099918) false = box36653_15_gram221_left := by decide +kernel

private def box36653_15_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram221_run0 0 0 5 8 (-176538294099918) true).map Grid.toRows)
private def box36653_15_gram221_right : Option (Grid 11) := box36653_15_gram221_rightRows.map Grid.ofRows
private theorem box36653_15_gram221_right_eq : splitChild? row36653Orientation.signs box36653_15_gram221_run0 0 0 5 8 (-176538294099918) true = box36653_15_gram221_right := by decide +kernel

private def box36653_15_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram221_left.bind (run row36653Orientation.signs 8 0xa540a410541040a550a4a154a054a083a36054a8a685a083a321658031808150))).map Grid.toRows)
private def box36653_15_gram222_run0 : Option (Grid 11) := box36653_15_gram222_run0Rows.map Grid.ofRows
private theorem box36653_15_gram222_run0_eq : (box36653_15_gram221_left.bind (run row36653Orientation.signs 8 0xa540a410541040a550a4a154a054a083a36054a8a685a083a321658031808150)) = box36653_15_gram222_run0 := by decide +kernel

private def box36653_15_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram222_run0.bind (run row36653Orientation.signs 8 0xa540a410541040a550a4a154a054a083))).map Grid.toRows)
private def box36653_15_gram222_run8 : Option (Grid 11) := box36653_15_gram222_run8Rows.map Grid.ofRows
private theorem box36653_15_gram222_run8_eq : (box36653_15_gram222_run0.bind (run row36653Orientation.signs 8 0xa540a410541040a550a4a154a054a083)) = box36653_15_gram222_run8 := by decide +kernel

private theorem box36653_15_gram222_run : box36653_15_gram221_left.bind (run row36653Orientation.signs 16 0xa540a410541040a550a4a154a054a083a36054a8a685a083a321658031808150) = box36653_15_gram222_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa540a410541040a550a4a154a054a083a36054a8a685a083a321658031808150 box36653_15_gram222_run0_eq (box36653_15_gram222_run8_eq)

def box36653_15_gram222 : Tree 11 := .close 16 0xa540a410541040a550a4a154a054a083a36054a8a685a083a321658031808150
private theorem box36653_15_gram222_checked : box36653_15_gram222.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram221_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram222_run (by decide +kernel)

private def box36653_15_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram221_right.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a386a680a685a085))).map Grid.toRows)
private def box36653_15_gram223_run0 : Option (Grid 11) := box36653_15_gram223_run0Rows.map Grid.ofRows
private theorem box36653_15_gram223_run0_eq : (box36653_15_gram221_right.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a386a680a685a085)) = box36653_15_gram223_run0 := by decide +kernel

private theorem box36653_15_gram223_run : box36653_15_gram221_right.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a386a680a685a085) = box36653_15_gram223_run0 :=
  box36653_15_gram223_run0_eq

def box36653_15_gram223 : Tree 11 := .close 8 0xa45040a5a083a360a386a680a685a085
private theorem box36653_15_gram223_checked : box36653_15_gram223.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram221_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram223_run (by decide +kernel)

def box36653_15_gram221 : Tree 11 := .split 2 0xa2858210 5 8 (-176538294099918) box36653_15_gram222 box36653_15_gram223
private theorem box36653_15_gram221_checked : box36653_15_gram221.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram219_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram221_run box36653_15_gram221_left_eq box36653_15_gram221_right_eq box36653_15_gram222_checked box36653_15_gram223_checked

def box36653_15_gram219 : Tree 11 := .split 6 0xa054a052a285821081502150 0 8 (78309170554478) box36653_15_gram220 box36653_15_gram221
private theorem box36653_15_gram219_checked : box36653_15_gram219.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram218_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram219_run box36653_15_gram219_left_eq box36653_15_gram219_right_eq box36653_15_gram220_checked box36653_15_gram221_checked

private def box36653_15_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram218_right.bind (run row36653Orientation.signs 6 0xa68565206052405181502150))).map Grid.toRows)
private def box36653_15_gram224_run0 : Option (Grid 11) := box36653_15_gram224_run0Rows.map Grid.ofRows
private theorem box36653_15_gram224_run0_eq : (box36653_15_gram218_right.bind (run row36653Orientation.signs 6 0xa68565206052405181502150)) = box36653_15_gram224_run0 := by decide +kernel

private theorem box36653_15_gram224_run : box36653_15_gram218_right.bind (run row36653Orientation.signs 6 0xa68565206052405181502150) = box36653_15_gram224_run0 :=
  box36653_15_gram224_run0_eq

private def box36653_15_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram224_run0 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram224_left : Option (Grid 11) := box36653_15_gram224_leftRows.map Grid.ofRows
private theorem box36653_15_gram224_left_eq : splitChild? row36653Orientation.signs box36653_15_gram224_run0 0 0 0 8 (78309170554478) false = box36653_15_gram224_left := by decide +kernel

private def box36653_15_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram224_run0 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram224_right : Option (Grid 11) := box36653_15_gram224_rightRows.map Grid.ofRows
private theorem box36653_15_gram224_right_eq : splitChild? row36653Orientation.signs box36653_15_gram224_run0 0 0 0 8 (78309170554478) true = box36653_15_gram224_right := by decide +kernel

private def box36653_15_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram224_left.bind (run row36653Orientation.signs 8 0xa65065206084a083a360408664a0a680a054a052a28582108150))).map Grid.toRows)
private def box36653_15_gram225_run0 : Option (Grid 11) := box36653_15_gram225_run0Rows.map Grid.ofRows
private theorem box36653_15_gram225_run0_eq : (box36653_15_gram224_left.bind (run row36653Orientation.signs 8 0xa65065206084a083a360408664a0a680a054a052a28582108150)) = box36653_15_gram225_run0 := by decide +kernel

private def box36653_15_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram225_run0.bind (run row36653Orientation.signs 5 0xa65065206084a083a360))).map Grid.toRows)
private def box36653_15_gram225_run8 : Option (Grid 11) := box36653_15_gram225_run8Rows.map Grid.ofRows
private theorem box36653_15_gram225_run8_eq : (box36653_15_gram225_run0.bind (run row36653Orientation.signs 5 0xa65065206084a083a360)) = box36653_15_gram225_run8 := by decide +kernel

private theorem box36653_15_gram225_run : box36653_15_gram224_left.bind (run row36653Orientation.signs 13 0xa65065206084a083a360408664a0a680a054a052a28582108150) = box36653_15_gram225_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa65065206084a083a360408664a0a680a054a052a28582108150 box36653_15_gram225_run0_eq (box36653_15_gram225_run8_eq)

def box36653_15_gram225 : Tree 11 := .close 13 0xa65065206084a083a360408664a0a680a054a052a28582108150
private theorem box36653_15_gram225_checked : box36653_15_gram225.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram224_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram225_run (by decide +kernel)

private def box36653_15_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram224_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a680a054a052a28540858210))).map Grid.toRows)
private def box36653_15_gram226_run0 : Option (Grid 11) := box36653_15_gram226_run0Rows.map Grid.ofRows
private theorem box36653_15_gram226_run0_eq : (box36653_15_gram224_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a680a054a052a28540858210)) = box36653_15_gram226_run0 := by decide +kernel

private def box36653_15_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram226_run0.bind (run row36653Orientation.signs 3 0xa450541040a5))).map Grid.toRows)
private def box36653_15_gram226_run8 : Option (Grid 11) := box36653_15_gram226_run8Rows.map Grid.ofRows
private theorem box36653_15_gram226_run8_eq : (box36653_15_gram226_run0.bind (run row36653Orientation.signs 3 0xa450541040a5)) = box36653_15_gram226_run8 := by decide +kernel

private theorem box36653_15_gram226_run : box36653_15_gram224_right.bind (run row36653Orientation.signs 11 0xa450541040a5a083a360a680a054a052a28540858210) = box36653_15_gram226_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa450541040a5a083a360a680a054a052a28540858210 box36653_15_gram226_run0_eq (box36653_15_gram226_run8_eq)

def box36653_15_gram226 : Tree 11 := .close 11 0xa450541040a5a083a360a680a054a052a28540858210
private theorem box36653_15_gram226_checked : box36653_15_gram226.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram224_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram226_run (by decide +kernel)

def box36653_15_gram224 : Tree 11 := .split 6 0xa68565206052405181502150 0 8 (78309170554478) box36653_15_gram225 box36653_15_gram226
private theorem box36653_15_gram224_checked : box36653_15_gram224.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram218_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram224_run box36653_15_gram224_left_eq box36653_15_gram224_right_eq box36653_15_gram225_checked box36653_15_gram226_checked

def box36653_15_gram218 : Tree 11 := .split 5 0xa685a154605265a854a8 0 5 (127423732327198) box36653_15_gram219 box36653_15_gram224
private theorem box36653_15_gram218_checked : box36653_15_gram218.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram217_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram218_run box36653_15_gram218_left_eq box36653_15_gram218_right_eq box36653_15_gram219_checked box36653_15_gram224_checked

private theorem box36653_15_gram227_run : box36653_15_gram217_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram217_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram217_right

private def box36653_15_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram217_right 0 0 0 5 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram227_left : Option (Grid 11) := box36653_15_gram227_leftRows.map Grid.ofRows
private theorem box36653_15_gram227_left_eq : splitChild? row36653Orientation.signs box36653_15_gram217_right 0 0 0 5 (127423732327198) false = box36653_15_gram227_left := by decide +kernel

private def box36653_15_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram217_right 0 0 0 5 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram227_right : Option (Grid 11) := box36653_15_gram227_rightRows.map Grid.ofRows
private theorem box36653_15_gram227_right_eq : splitChild? row36653Orientation.signs box36653_15_gram217_right 0 0 0 5 (127423732327198) true = box36653_15_gram227_right := by decide +kernel

private def box36653_15_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram227_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram228_run0 : Option (Grid 11) := box36653_15_gram228_run0Rows.map Grid.ofRows
private theorem box36653_15_gram228_run0_eq : (box36653_15_gram227_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram228_run0 := by decide +kernel

private theorem box36653_15_gram228_run : box36653_15_gram227_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram228_run0 :=
  box36653_15_gram228_run0_eq

private def box36653_15_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram228_run0 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram228_left : Option (Grid 11) := box36653_15_gram228_leftRows.map Grid.ofRows
private theorem box36653_15_gram228_left_eq : splitChild? row36653Orientation.signs box36653_15_gram228_run0 0 0 0 8 (78309170554478) false = box36653_15_gram228_left := by decide +kernel

private def box36653_15_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram228_run0 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram228_right : Option (Grid 11) := box36653_15_gram228_rightRows.map Grid.ofRows
private theorem box36653_15_gram228_right_eq : splitChild? row36653Orientation.signs box36653_15_gram228_run0 0 0 0 8 (78309170554478) true = box36653_15_gram228_right := by decide +kernel

private theorem box36653_15_gram229_run : box36653_15_gram228_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram228_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram228_left

private def box36653_15_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram228_left 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram229_left : Option (Grid 11) := box36653_15_gram229_leftRows.map Grid.ofRows
private theorem box36653_15_gram229_left_eq : splitChild? row36653Orientation.signs box36653_15_gram228_left 0 0 5 8 (-127423732327198) false = box36653_15_gram229_left := by decide +kernel

private def box36653_15_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram228_left 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram229_right : Option (Grid 11) := box36653_15_gram229_rightRows.map Grid.ofRows
private theorem box36653_15_gram229_right_eq : splitChild? row36653Orientation.signs box36653_15_gram228_left 0 0 5 8 (-127423732327198) true = box36653_15_gram229_right := by decide +kernel

private def box36653_15_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram229_left.bind (run row36653Orientation.signs 6 0x80a5a083a380a085a052a285))).map Grid.toRows)
private def box36653_15_gram230_run0 : Option (Grid 11) := box36653_15_gram230_run0Rows.map Grid.ofRows
private theorem box36653_15_gram230_run0_eq : (box36653_15_gram229_left.bind (run row36653Orientation.signs 6 0x80a5a083a380a085a052a285)) = box36653_15_gram230_run0 := by decide +kernel

private theorem box36653_15_gram230_run : box36653_15_gram229_left.bind (run row36653Orientation.signs 6 0x80a5a083a380a085a052a285) = box36653_15_gram230_run0 :=
  box36653_15_gram230_run0_eq

def box36653_15_gram230 : Tree 11 := .close 6 0x80a5a083a380a085a052a285
private theorem box36653_15_gram230_checked : box36653_15_gram230.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram229_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram230_run (by decide +kernel)

private def box36653_15_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram229_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_15_gram231_run0 : Option (Grid 11) := box36653_15_gram231_run0Rows.map Grid.ofRows
private theorem box36653_15_gram231_run0_eq : (box36653_15_gram229_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150)) = box36653_15_gram231_run0 := by decide +kernel

private def box36653_15_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram231_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_15_gram231_run8 : Option (Grid 11) := box36653_15_gram231_run8Rows.map Grid.ofRows
private theorem box36653_15_gram231_run8_eq : (box36653_15_gram231_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_15_gram231_run8 := by decide +kernel

private theorem box36653_15_gram231_run : box36653_15_gram229_right.bind (run row36653Orientation.signs 11 0x80a5a083a350a085a05253805310a285318082508150) = box36653_15_gram231_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a350a085a05253805310a285318082508150 box36653_15_gram231_run0_eq (box36653_15_gram231_run8_eq)

def box36653_15_gram231 : Tree 11 := .close 11 0x80a5a083a350a085a05253805310a285318082508150
private theorem box36653_15_gram231_checked : box36653_15_gram231.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram229_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram231_run (by decide +kernel)

def box36653_15_gram229 : Tree 11 := .split 0 0x0 5 8 (-127423732327198) box36653_15_gram230 box36653_15_gram231
private theorem box36653_15_gram229_checked : box36653_15_gram229.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram228_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram229_run box36653_15_gram229_left_eq box36653_15_gram229_right_eq box36653_15_gram230_checked box36653_15_gram231_checked

private theorem box36653_15_gram232_run : box36653_15_gram228_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram228_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram228_right

private def box36653_15_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram228_right 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram232_left : Option (Grid 11) := box36653_15_gram232_leftRows.map Grid.ofRows
private theorem box36653_15_gram232_left_eq : splitChild? row36653Orientation.signs box36653_15_gram228_right 0 0 5 8 (-127423732327198) false = box36653_15_gram232_left := by decide +kernel

private def box36653_15_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram228_right 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram232_right : Option (Grid 11) := box36653_15_gram232_rightRows.map Grid.ofRows
private theorem box36653_15_gram232_right_eq : splitChild? row36653Orientation.signs box36653_15_gram228_right 0 0 5 8 (-127423732327198) true = box36653_15_gram232_right := by decide +kernel

private def box36653_15_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram232_left.bind (run row36653Orientation.signs 8 0xa085a0523260a2856052821065a88150))).map Grid.toRows)
private def box36653_15_gram233_run0 : Option (Grid 11) := box36653_15_gram233_run0Rows.map Grid.ofRows
private theorem box36653_15_gram233_run0_eq : (box36653_15_gram232_left.bind (run row36653Orientation.signs 8 0xa085a0523260a2856052821065a88150)) = box36653_15_gram233_run0 := by decide +kernel

private theorem box36653_15_gram233_run : box36653_15_gram232_left.bind (run row36653Orientation.signs 8 0xa085a0523260a2856052821065a88150) = box36653_15_gram233_run0 :=
  box36653_15_gram233_run0_eq

private def box36653_15_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram233_run0 0 0 0 5 (115145091884018) false).map Grid.toRows)
private def box36653_15_gram233_left : Option (Grid 11) := box36653_15_gram233_leftRows.map Grid.ofRows
private theorem box36653_15_gram233_left_eq : splitChild? row36653Orientation.signs box36653_15_gram233_run0 0 0 0 5 (115145091884018) false = box36653_15_gram233_left := by decide +kernel

private def box36653_15_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram233_run0 0 0 0 5 (115145091884018) true).map Grid.toRows)
private def box36653_15_gram233_right : Option (Grid 11) := box36653_15_gram233_rightRows.map Grid.ofRows
private theorem box36653_15_gram233_right_eq : splitChild? row36653Orientation.signs box36653_15_gram233_run0 0 0 0 5 (115145091884018) true = box36653_15_gram233_right := by decide +kernel

private def box36653_15_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram233_left.bind (run row36653Orientation.signs 7 0x80a5a083a321a180318081502150))).map Grid.toRows)
private def box36653_15_gram234_run0 : Option (Grid 11) := box36653_15_gram234_run0Rows.map Grid.ofRows
private theorem box36653_15_gram234_run0_eq : (box36653_15_gram233_left.bind (run row36653Orientation.signs 7 0x80a5a083a321a180318081502150)) = box36653_15_gram234_run0 := by decide +kernel

private theorem box36653_15_gram234_run : box36653_15_gram233_left.bind (run row36653Orientation.signs 7 0x80a5a083a321a180318081502150) = box36653_15_gram234_run0 :=
  box36653_15_gram234_run0_eq

def box36653_15_gram234 : Tree 11 := .close 7 0x80a5a083a321a180318081502150
private theorem box36653_15_gram234_checked : box36653_15_gram234.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram233_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram234_run (by decide +kernel)

private def box36653_15_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram233_right.bind (run row36653Orientation.signs 8 0xa85050a880a5a085a083a321a180318081502150))).map Grid.toRows)
private def box36653_15_gram235_run0 : Option (Grid 11) := box36653_15_gram235_run0Rows.map Grid.ofRows
private theorem box36653_15_gram235_run0_eq : (box36653_15_gram233_right.bind (run row36653Orientation.signs 8 0xa85050a880a5a085a083a321a180318081502150)) = box36653_15_gram235_run0 := by decide +kernel

private def box36653_15_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram235_run0.bind (run row36653Orientation.signs 2 0xa85050a8))).map Grid.toRows)
private def box36653_15_gram235_run8 : Option (Grid 11) := box36653_15_gram235_run8Rows.map Grid.ofRows
private theorem box36653_15_gram235_run8_eq : (box36653_15_gram235_run0.bind (run row36653Orientation.signs 2 0xa85050a8)) = box36653_15_gram235_run8 := by decide +kernel

private theorem box36653_15_gram235_run : box36653_15_gram233_right.bind (run row36653Orientation.signs 10 0xa85050a880a5a085a083a321a180318081502150) = box36653_15_gram235_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa85050a880a5a085a083a321a180318081502150 box36653_15_gram235_run0_eq (box36653_15_gram235_run8_eq)

def box36653_15_gram235 : Tree 11 := .close 10 0xa85050a880a5a085a083a321a180318081502150
private theorem box36653_15_gram235_checked : box36653_15_gram235.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram233_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram235_run (by decide +kernel)

def box36653_15_gram233 : Tree 11 := .split 8 0xa085a0523260a2856052821065a88150 0 5 (115145091884018) box36653_15_gram234 box36653_15_gram235
private theorem box36653_15_gram233_checked : box36653_15_gram233.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram232_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram233_run box36653_15_gram233_left_eq box36653_15_gram233_right_eq box36653_15_gram234_checked box36653_15_gram235_checked

private def box36653_15_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram232_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553805310821031808150))).map Grid.toRows)
private def box36653_15_gram236_run0 : Option (Grid 11) := box36653_15_gram236_run0Rows.map Grid.ofRows
private theorem box36653_15_gram236_run0_eq : (box36653_15_gram232_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553805310821031808150)) = box36653_15_gram236_run0 := by decide +kernel

private def box36653_15_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram236_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_15_gram236_run8 : Option (Grid 11) := box36653_15_gram236_run8Rows.map Grid.ofRows
private theorem box36653_15_gram236_run8_eq : (box36653_15_gram236_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_15_gram236_run8 := by decide +kernel

private theorem box36653_15_gram236_run : box36653_15_gram232_right.bind (run row36653Orientation.signs 11 0x80a5a083a350a085a052a28553805310821031808150) = box36653_15_gram236_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a350a085a052a28553805310821031808150 box36653_15_gram236_run0_eq (box36653_15_gram236_run8_eq)

def box36653_15_gram236 : Tree 11 := .close 11 0x80a5a083a350a085a052a28553805310821031808150
private theorem box36653_15_gram236_checked : box36653_15_gram236.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram232_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram236_run (by decide +kernel)

def box36653_15_gram232 : Tree 11 := .split 0 0x0 5 8 (-127423732327198) box36653_15_gram233 box36653_15_gram236
private theorem box36653_15_gram232_checked : box36653_15_gram232.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram228_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram232_run box36653_15_gram232_left_eq box36653_15_gram232_right_eq box36653_15_gram233_checked box36653_15_gram236_checked

def box36653_15_gram228 : Tree 11 := .split 1 0x2150 0 8 (78309170554478) box36653_15_gram229 box36653_15_gram232
private theorem box36653_15_gram228_checked : box36653_15_gram228.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram227_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram228_run box36653_15_gram228_left_eq box36653_15_gram228_right_eq box36653_15_gram229_checked box36653_15_gram232_checked

private def box36653_15_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram227_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_15_gram237_run0 : Option (Grid 11) := box36653_15_gram237_run0Rows.map Grid.ofRows
private theorem box36653_15_gram237_run0_eq : (box36653_15_gram227_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_15_gram237_run0 := by decide +kernel

private theorem box36653_15_gram237_run : box36653_15_gram227_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_15_gram237_run0 :=
  box36653_15_gram237_run0_eq

private def box36653_15_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram237_run0 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram237_left : Option (Grid 11) := box36653_15_gram237_leftRows.map Grid.ofRows
private theorem box36653_15_gram237_left_eq : splitChild? row36653Orientation.signs box36653_15_gram237_run0 0 0 0 8 (78309170554478) false = box36653_15_gram237_left := by decide +kernel

private def box36653_15_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram237_run0 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram237_right : Option (Grid 11) := box36653_15_gram237_rightRows.map Grid.ofRows
private theorem box36653_15_gram237_right_eq : splitChild? row36653Orientation.signs box36653_15_gram237_run0 0 0 0 8 (78309170554478) true = box36653_15_gram237_right := by decide +kernel

private def box36653_15_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram237_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_15_gram238_run0 : Option (Grid 11) := box36653_15_gram238_run0Rows.map Grid.ofRows
private theorem box36653_15_gram238_run0_eq : (box36653_15_gram237_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_15_gram238_run0 := by decide +kernel

private theorem box36653_15_gram238_run : box36653_15_gram237_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_15_gram238_run0 :=
  box36653_15_gram238_run0_eq

private def box36653_15_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram238_run0 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram238_left : Option (Grid 11) := box36653_15_gram238_leftRows.map Grid.ofRows
private theorem box36653_15_gram238_left_eq : splitChild? row36653Orientation.signs box36653_15_gram238_run0 0 0 5 8 (-127423732327198) false = box36653_15_gram238_left := by decide +kernel

private def box36653_15_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram238_run0 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram238_right : Option (Grid 11) := box36653_15_gram238_rightRows.map Grid.ofRows
private theorem box36653_15_gram238_right_eq : splitChild? row36653Orientation.signs box36653_15_gram238_run0 0 0 5 8 (-127423732327198) true = box36653_15_gram238_right := by decide +kernel

private def box36653_15_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram238_left.bind (run row36653Orientation.signs 3 0x605265a8a285))).map Grid.toRows)
private def box36653_15_gram239_run0 : Option (Grid 11) := box36653_15_gram239_run0Rows.map Grid.ofRows
private theorem box36653_15_gram239_run0_eq : (box36653_15_gram238_left.bind (run row36653Orientation.signs 3 0x605265a8a285)) = box36653_15_gram239_run0 := by decide +kernel

private theorem box36653_15_gram239_run : box36653_15_gram238_left.bind (run row36653Orientation.signs 3 0x605265a8a285) = box36653_15_gram239_run0 :=
  box36653_15_gram239_run0_eq

private def box36653_15_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram239_run0 0 0 0 5 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram239_left : Option (Grid 11) := box36653_15_gram239_leftRows.map Grid.ofRows
private theorem box36653_15_gram239_left_eq : splitChild? row36653Orientation.signs box36653_15_gram239_run0 0 0 0 5 (139702372770378) false = box36653_15_gram239_left := by decide +kernel

private def box36653_15_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram239_run0 0 0 0 5 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram239_right : Option (Grid 11) := box36653_15_gram239_rightRows.map Grid.ofRows
private theorem box36653_15_gram239_right_eq : splitChild? row36653Orientation.signs box36653_15_gram239_run0 0 0 0 5 (139702372770378) true = box36653_15_gram239_right := by decide +kernel

private def box36653_15_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram239_left.bind (run row36653Orientation.signs 8 0x8053853053a8a386a68053805310a685a0856582a052318082508150))).map Grid.toRows)
private def box36653_15_gram240_run0 : Option (Grid 11) := box36653_15_gram240_run0Rows.map Grid.ofRows
private theorem box36653_15_gram240_run0_eq : (box36653_15_gram239_left.bind (run row36653Orientation.signs 8 0x8053853053a8a386a68053805310a685a0856582a052318082508150)) = box36653_15_gram240_run0 := by decide +kernel

private def box36653_15_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram240_run0.bind (run row36653Orientation.signs 6 0x8053853053a8a386a6805380))).map Grid.toRows)
private def box36653_15_gram240_run8 : Option (Grid 11) := box36653_15_gram240_run8Rows.map Grid.ofRows
private theorem box36653_15_gram240_run8_eq : (box36653_15_gram240_run0.bind (run row36653Orientation.signs 6 0x8053853053a8a386a6805380)) = box36653_15_gram240_run8 := by decide +kernel

private theorem box36653_15_gram240_run : box36653_15_gram239_left.bind (run row36653Orientation.signs 14 0x8053853053a8a386a68053805310a685a0856582a052318082508150) = box36653_15_gram240_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x8053853053a8a386a68053805310a685a0856582a052318082508150 box36653_15_gram240_run0_eq (box36653_15_gram240_run8_eq)

def box36653_15_gram240 : Tree 11 := .close 14 0x8053853053a8a386a68053805310a685a0856582a052318082508150
private theorem box36653_15_gram240_checked : box36653_15_gram240.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram239_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram240_run (by decide +kernel)

private def box36653_15_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram239_right.bind (run row36653Orientation.signs 8 0x618464a0a685a0526120a28560524051825081502150))).map Grid.toRows)
private def box36653_15_gram241_run0 : Option (Grid 11) := box36653_15_gram241_run0Rows.map Grid.ofRows
private theorem box36653_15_gram241_run0_eq : (box36653_15_gram239_right.bind (run row36653Orientation.signs 8 0x618464a0a685a0526120a28560524051825081502150)) = box36653_15_gram241_run0 := by decide +kernel

private def box36653_15_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram241_run0.bind (run row36653Orientation.signs 3 0x618464a0a685))).map Grid.toRows)
private def box36653_15_gram241_run8 : Option (Grid 11) := box36653_15_gram241_run8Rows.map Grid.ofRows
private theorem box36653_15_gram241_run8_eq : (box36653_15_gram241_run0.bind (run row36653Orientation.signs 3 0x618464a0a685)) = box36653_15_gram241_run8 := by decide +kernel

private theorem box36653_15_gram241_run : box36653_15_gram239_right.bind (run row36653Orientation.signs 11 0x618464a0a685a0526120a28560524051825081502150) = box36653_15_gram241_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x618464a0a685a0526120a28560524051825081502150 box36653_15_gram241_run0_eq (box36653_15_gram241_run8_eq)

private def box36653_15_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram241_run8 0 0 0 8 (66030530111298) false).map Grid.toRows)
private def box36653_15_gram241_left : Option (Grid 11) := box36653_15_gram241_leftRows.map Grid.ofRows
private theorem box36653_15_gram241_left_eq : splitChild? row36653Orientation.signs box36653_15_gram241_run8 0 0 0 8 (66030530111298) false = box36653_15_gram241_left := by decide +kernel

private def box36653_15_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram241_run8 0 0 0 8 (66030530111298) true).map Grid.toRows)
private def box36653_15_gram241_right : Option (Grid 11) := box36653_15_gram241_rightRows.map Grid.ofRows
private theorem box36653_15_gram241_right_eq : splitChild? row36653Orientation.signs box36653_15_gram241_run8 0 0 0 8 (66030530111298) true = box36653_15_gram241_right := by decide +kernel

private def box36653_15_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram241_left.bind (run row36653Orientation.signs 8 0x618481626132326164a0a68082103210a08561846132643143803280318082508150))).map Grid.toRows)
private def box36653_15_gram242_run0 : Option (Grid 11) := box36653_15_gram242_run0Rows.map Grid.ofRows
private theorem box36653_15_gram242_run0_eq : (box36653_15_gram241_left.bind (run row36653Orientation.signs 8 0x618481626132326164a0a68082103210a08561846132643143803280318082508150)) = box36653_15_gram242_run0 := by decide +kernel

private def box36653_15_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram242_run0.bind (run row36653Orientation.signs 8 0x618481626132326164a0a68082103210a085))).map Grid.toRows)
private def box36653_15_gram242_run8 : Option (Grid 11) := box36653_15_gram242_run8Rows.map Grid.ofRows
private theorem box36653_15_gram242_run8_eq : (box36653_15_gram242_run0.bind (run row36653Orientation.signs 8 0x618481626132326164a0a68082103210a085)) = box36653_15_gram242_run8 := by decide +kernel

private def box36653_15_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram242_run8.bind (run row36653Orientation.signs 1 0x6184))).map Grid.toRows)
private def box36653_15_gram242_run16 : Option (Grid 11) := box36653_15_gram242_run16Rows.map Grid.ofRows
private theorem box36653_15_gram242_run16_eq : (box36653_15_gram242_run8.bind (run row36653Orientation.signs 1 0x6184)) = box36653_15_gram242_run16 := by decide +kernel

private theorem box36653_15_gram242_run : box36653_15_gram241_left.bind (run row36653Orientation.signs 17 0x618481626132326164a0a68082103210a08561846132643143803280318082508150) = box36653_15_gram242_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x618481626132326164a0a68082103210a08561846132643143803280318082508150 box36653_15_gram242_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x618481626132326164a0a68082103210a085 box36653_15_gram242_run8_eq (box36653_15_gram242_run16_eq))

def box36653_15_gram242 : Tree 11 := .close 17 0x618481626132326164a0a68082103210a08561846132643143803280318082508150
private theorem box36653_15_gram242_checked : box36653_15_gram242.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram241_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram242_run (by decide +kernel)

private def box36653_15_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram241_right.bind (run row36653Orientation.signs 8 0x80a5a083a361a680a180a0856184a0546431548043803180))).map Grid.toRows)
private def box36653_15_gram243_run0 : Option (Grid 11) := box36653_15_gram243_run0Rows.map Grid.ofRows
private theorem box36653_15_gram243_run0_eq : (box36653_15_gram241_right.bind (run row36653Orientation.signs 8 0x80a5a083a361a680a180a0856184a0546431548043803180)) = box36653_15_gram243_run0 := by decide +kernel

private def box36653_15_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram243_run0.bind (run row36653Orientation.signs 4 0x80a5a083a361a680))).map Grid.toRows)
private def box36653_15_gram243_run8 : Option (Grid 11) := box36653_15_gram243_run8Rows.map Grid.ofRows
private theorem box36653_15_gram243_run8_eq : (box36653_15_gram243_run0.bind (run row36653Orientation.signs 4 0x80a5a083a361a680)) = box36653_15_gram243_run8 := by decide +kernel

private theorem box36653_15_gram243_run : box36653_15_gram241_right.bind (run row36653Orientation.signs 12 0x80a5a083a361a680a180a0856184a0546431548043803180) = box36653_15_gram243_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80a5a083a361a680a180a0856184a0546431548043803180 box36653_15_gram243_run0_eq (box36653_15_gram243_run8_eq)

def box36653_15_gram243 : Tree 11 := .close 12 0x80a5a083a361a680a180a0856184a0546431548043803180
private theorem box36653_15_gram243_checked : box36653_15_gram243.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram241_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram243_run (by decide +kernel)

def box36653_15_gram241 : Tree 11 := .split 11 0x618464a0a685a0526120a28560524051825081502150 0 8 (66030530111298) box36653_15_gram242 box36653_15_gram243
private theorem box36653_15_gram241_checked : box36653_15_gram241.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram239_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram241_run box36653_15_gram241_left_eq box36653_15_gram241_right_eq box36653_15_gram242_checked box36653_15_gram243_checked

def box36653_15_gram239 : Tree 11 := .split 3 0x605265a8a285 0 5 (139702372770378) box36653_15_gram240 box36653_15_gram241
private theorem box36653_15_gram239_checked : box36653_15_gram239.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram238_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram239_run box36653_15_gram239_left_eq box36653_15_gram239_right_eq box36653_15_gram240_checked box36653_15_gram241_checked

private def box36653_15_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram238_right.bind (run row36653Orientation.signs 8 0xa085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_15_gram244_run0 : Option (Grid 11) := box36653_15_gram244_run0Rows.map Grid.ofRows
private theorem box36653_15_gram244_run0_eq : (box36653_15_gram238_right.bind (run row36653Orientation.signs 8 0xa085a05253805310a285318082508150)) = box36653_15_gram244_run0 := by decide +kernel

private theorem box36653_15_gram244_run : box36653_15_gram238_right.bind (run row36653Orientation.signs 8 0xa085a05253805310a285318082508150) = box36653_15_gram244_run0 :=
  box36653_15_gram244_run0_eq

private def box36653_15_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram244_run0 0 0 0 5 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram244_left : Option (Grid 11) := box36653_15_gram244_leftRows.map Grid.ofRows
private theorem box36653_15_gram244_left_eq : splitChild? row36653Orientation.signs box36653_15_gram244_run0 0 0 0 5 (139702372770378) false = box36653_15_gram244_left := by decide +kernel

private def box36653_15_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram244_run0 0 0 0 5 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram244_right : Option (Grid 11) := box36653_15_gram244_rightRows.map Grid.ofRows
private theorem box36653_15_gram244_right_eq : splitChild? row36653Orientation.signs box36653_15_gram244_run0 0 0 0 5 (139702372770378) true = box36653_15_gram244_right := by decide +kernel

private def box36653_15_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram244_left.bind (run row36653Orientation.signs 4 0x80a5a083a350a085))).map Grid.toRows)
private def box36653_15_gram245_run0 : Option (Grid 11) := box36653_15_gram245_run0Rows.map Grid.ofRows
private theorem box36653_15_gram245_run0_eq : (box36653_15_gram244_left.bind (run row36653Orientation.signs 4 0x80a5a083a350a085)) = box36653_15_gram245_run0 := by decide +kernel

private theorem box36653_15_gram245_run : box36653_15_gram244_left.bind (run row36653Orientation.signs 4 0x80a5a083a350a085) = box36653_15_gram245_run0 :=
  box36653_15_gram245_run0_eq

def box36653_15_gram245 : Tree 11 := .close 4 0x80a5a083a350a085
private theorem box36653_15_gram245_checked : box36653_15_gram245.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram244_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram245_run (by decide +kernel)

private def box36653_15_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram244_right.bind (run row36653Orientation.signs 6 0xa085a08385a080a5a083a350))).map Grid.toRows)
private def box36653_15_gram246_run0 : Option (Grid 11) := box36653_15_gram246_run0Rows.map Grid.ofRows
private theorem box36653_15_gram246_run0_eq : (box36653_15_gram244_right.bind (run row36653Orientation.signs 6 0xa085a08385a080a5a083a350)) = box36653_15_gram246_run0 := by decide +kernel

private theorem box36653_15_gram246_run : box36653_15_gram244_right.bind (run row36653Orientation.signs 6 0xa085a08385a080a5a083a350) = box36653_15_gram246_run0 :=
  box36653_15_gram246_run0_eq

def box36653_15_gram246 : Tree 11 := .close 6 0xa085a08385a080a5a083a350
private theorem box36653_15_gram246_checked : box36653_15_gram246.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram244_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram246_run (by decide +kernel)

def box36653_15_gram244 : Tree 11 := .split 8 0xa085a05253805310a285318082508150 0 5 (139702372770378) box36653_15_gram245 box36653_15_gram246
private theorem box36653_15_gram244_checked : box36653_15_gram244.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram238_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram244_run box36653_15_gram244_left_eq box36653_15_gram244_right_eq box36653_15_gram245_checked box36653_15_gram246_checked

def box36653_15_gram238 : Tree 11 := .split 1 0xa083 5 8 (-127423732327198) box36653_15_gram239 box36653_15_gram244
private theorem box36653_15_gram238_checked : box36653_15_gram238.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram237_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram238_run box36653_15_gram238_left_eq box36653_15_gram238_right_eq box36653_15_gram239_checked box36653_15_gram244_checked

private theorem box36653_15_gram247_run : box36653_15_gram237_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram237_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram237_right

private def box36653_15_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram237_right 0 0 5 8 (-127423732327198) false).map Grid.toRows)
private def box36653_15_gram247_left : Option (Grid 11) := box36653_15_gram247_leftRows.map Grid.ofRows
private theorem box36653_15_gram247_left_eq : splitChild? row36653Orientation.signs box36653_15_gram237_right 0 0 5 8 (-127423732327198) false = box36653_15_gram247_left := by decide +kernel

private def box36653_15_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram237_right 0 0 5 8 (-127423732327198) true).map Grid.toRows)
private def box36653_15_gram247_right : Option (Grid 11) := box36653_15_gram247_rightRows.map Grid.ofRows
private theorem box36653_15_gram247_right_eq : splitChild? row36653Orientation.signs box36653_15_gram237_right 0 0 5 8 (-127423732327198) true = box36653_15_gram247_right := by decide +kernel

private def box36653_15_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram247_left.bind (run row36653Orientation.signs 5 0xa052605265a8a2858250))).map Grid.toRows)
private def box36653_15_gram248_run0 : Option (Grid 11) := box36653_15_gram248_run0Rows.map Grid.ofRows
private theorem box36653_15_gram248_run0_eq : (box36653_15_gram247_left.bind (run row36653Orientation.signs 5 0xa052605265a8a2858250)) = box36653_15_gram248_run0 := by decide +kernel

private theorem box36653_15_gram248_run : box36653_15_gram247_left.bind (run row36653Orientation.signs 5 0xa052605265a8a2858250) = box36653_15_gram248_run0 :=
  box36653_15_gram248_run0_eq

private def box36653_15_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram248_run0 0 0 0 5 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram248_left : Option (Grid 11) := box36653_15_gram248_leftRows.map Grid.ofRows
private theorem box36653_15_gram248_left_eq : splitChild? row36653Orientation.signs box36653_15_gram248_run0 0 0 0 5 (139702372770378) false = box36653_15_gram248_left := by decide +kernel

private def box36653_15_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram248_run0 0 0 0 5 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram248_right : Option (Grid 11) := box36653_15_gram248_rightRows.map Grid.ofRows
private theorem box36653_15_gram248_right_eq : splitChild? row36653Orientation.signs box36653_15_gram248_run0 0 0 0 5 (139702372770378) true = box36653_15_gram248_right := by decide +kernel

private def box36653_15_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram248_left.bind (run row36653Orientation.signs 8 0xa052a28582103210a1545480318081502150))).map Grid.toRows)
private def box36653_15_gram249_run0 : Option (Grid 11) := box36653_15_gram249_run0Rows.map Grid.ofRows
private theorem box36653_15_gram249_run0_eq : (box36653_15_gram248_left.bind (run row36653Orientation.signs 8 0xa052a28582103210a1545480318081502150)) = box36653_15_gram249_run0 := by decide +kernel

private def box36653_15_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram249_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_15_gram249_run8 : Option (Grid 11) := box36653_15_gram249_run8Rows.map Grid.ofRows
private theorem box36653_15_gram249_run8_eq : (box36653_15_gram249_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_15_gram249_run8 := by decide +kernel

private theorem box36653_15_gram249_run : box36653_15_gram248_left.bind (run row36653Orientation.signs 9 0xa052a28582103210a1545480318081502150) = box36653_15_gram249_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa052a28582103210a1545480318081502150 box36653_15_gram249_run0_eq (box36653_15_gram249_run8_eq)

private def box36653_15_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram249_run8 0 0 0 8 (90587810997658) false).map Grid.toRows)
private def box36653_15_gram249_left : Option (Grid 11) := box36653_15_gram249_leftRows.map Grid.ofRows
private theorem box36653_15_gram249_left_eq : splitChild? row36653Orientation.signs box36653_15_gram249_run8 0 0 0 8 (90587810997658) false = box36653_15_gram249_left := by decide +kernel

private def box36653_15_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram249_run8 0 0 0 8 (90587810997658) true).map Grid.toRows)
private def box36653_15_gram249_right : Option (Grid 11) := box36653_15_gram249_rightRows.map Grid.ofRows
private theorem box36653_15_gram249_right_eq : splitChild? row36653Orientation.signs box36653_15_gram249_run8 0 0 0 8 (90587810997658) true = box36653_15_gram249_right := by decide +kernel

private def box36653_15_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram249_left.bind (run row36653Orientation.signs 8 0xa853a3805380a360a340531053a8a685a085a08365824081a321438031808150))).map Grid.toRows)
private def box36653_15_gram250_run0 : Option (Grid 11) := box36653_15_gram250_run0Rows.map Grid.ofRows
private theorem box36653_15_gram250_run0_eq : (box36653_15_gram249_left.bind (run row36653Orientation.signs 8 0xa853a3805380a360a340531053a8a685a085a08365824081a321438031808150)) = box36653_15_gram250_run0 := by decide +kernel

private def box36653_15_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram250_run0.bind (run row36653Orientation.signs 8 0xa853a3805380a360a340531053a8a685))).map Grid.toRows)
private def box36653_15_gram250_run8 : Option (Grid 11) := box36653_15_gram250_run8Rows.map Grid.ofRows
private theorem box36653_15_gram250_run8_eq : (box36653_15_gram250_run0.bind (run row36653Orientation.signs 8 0xa853a3805380a360a340531053a8a685)) = box36653_15_gram250_run8 := by decide +kernel

private theorem box36653_15_gram250_run : box36653_15_gram249_left.bind (run row36653Orientation.signs 16 0xa853a3805380a360a340531053a8a685a085a08365824081a321438031808150) = box36653_15_gram250_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa853a3805380a360a340531053a8a685a085a08365824081a321438031808150 box36653_15_gram250_run0_eq (box36653_15_gram250_run8_eq)

def box36653_15_gram250 : Tree 11 := .close 16 0xa853a3805380a360a340531053a8a685a085a08365824081a321438031808150
private theorem box36653_15_gram250_checked : box36653_15_gram250.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram249_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram250_run (by decide +kernel)

private def box36653_15_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram249_right.bind (run row36653Orientation.signs 8 0xa853a3805380a360a340531053a8a685a085a054a083a3215480438031808150))).map Grid.toRows)
private def box36653_15_gram251_run0 : Option (Grid 11) := box36653_15_gram251_run0Rows.map Grid.ofRows
private theorem box36653_15_gram251_run0_eq : (box36653_15_gram249_right.bind (run row36653Orientation.signs 8 0xa853a3805380a360a340531053a8a685a085a054a083a3215480438031808150)) = box36653_15_gram251_run0 := by decide +kernel

private def box36653_15_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram251_run0.bind (run row36653Orientation.signs 8 0xa853a3805380a360a340531053a8a685))).map Grid.toRows)
private def box36653_15_gram251_run8 : Option (Grid 11) := box36653_15_gram251_run8Rows.map Grid.ofRows
private theorem box36653_15_gram251_run8_eq : (box36653_15_gram251_run0.bind (run row36653Orientation.signs 8 0xa853a3805380a360a340531053a8a685)) = box36653_15_gram251_run8 := by decide +kernel

private theorem box36653_15_gram251_run : box36653_15_gram249_right.bind (run row36653Orientation.signs 16 0xa853a3805380a360a340531053a8a685a085a054a083a3215480438031808150) = box36653_15_gram251_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa853a3805380a360a340531053a8a685a085a054a083a3215480438031808150 box36653_15_gram251_run0_eq (box36653_15_gram251_run8_eq)

def box36653_15_gram251 : Tree 11 := .close 16 0xa853a3805380a360a340531053a8a685a085a054a083a3215480438031808150
private theorem box36653_15_gram251_checked : box36653_15_gram251.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram249_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram251_run (by decide +kernel)

def box36653_15_gram249 : Tree 11 := .split 9 0xa052a28582103210a1545480318081502150 0 8 (90587810997658) box36653_15_gram250 box36653_15_gram251
private theorem box36653_15_gram249_checked : box36653_15_gram249.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram248_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram249_run box36653_15_gram249_left_eq box36653_15_gram249_right_eq box36653_15_gram250_checked box36653_15_gram251_checked

private def box36653_15_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram248_right.bind (run row36653Orientation.signs 8 0xa4505410a085a08340a2a342a0514380a250a120a08340a2a342428664a0a685a083a321a285a154a0545480438032606520821042103210408560524051318081502150))).map Grid.toRows)
private def box36653_15_gram252_run0 : Option (Grid 11) := box36653_15_gram252_run0Rows.map Grid.ofRows
private theorem box36653_15_gram252_run0_eq : (box36653_15_gram248_right.bind (run row36653Orientation.signs 8 0xa4505410a085a08340a2a342a0514380a250a120a08340a2a342428664a0a685a083a321a285a154a0545480438032606520821042103210408560524051318081502150)) = box36653_15_gram252_run0 := by decide +kernel

private def box36653_15_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram252_run0.bind (run row36653Orientation.signs 8 0xa4505410a085a08340a2a342a0514380a250a120a08340a2a342428664a0a685a083a321a285a154a05454804380326065208210))).map Grid.toRows)
private def box36653_15_gram252_run8 : Option (Grid 11) := box36653_15_gram252_run8Rows.map Grid.ofRows
private theorem box36653_15_gram252_run8_eq : (box36653_15_gram252_run0.bind (run row36653Orientation.signs 8 0xa4505410a085a08340a2a342a0514380a250a120a08340a2a342428664a0a685a083a321a285a154a05454804380326065208210)) = box36653_15_gram252_run8 := by decide +kernel

private def box36653_15_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram252_run8.bind (run row36653Orientation.signs 8 0xa4505410a085a08340a2a342a0514380a250a120a08340a2a342428664a0a685a083a321))).map Grid.toRows)
private def box36653_15_gram252_run16 : Option (Grid 11) := box36653_15_gram252_run16Rows.map Grid.ofRows
private theorem box36653_15_gram252_run16_eq : (box36653_15_gram252_run8.bind (run row36653Orientation.signs 8 0xa4505410a085a08340a2a342a0514380a250a120a08340a2a342428664a0a685a083a321)) = box36653_15_gram252_run16 := by decide +kernel

private def box36653_15_gram252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram252_run16.bind (run row36653Orientation.signs 8 0xa4505410a085a08340a2a342a0514380a250a120))).map Grid.toRows)
private def box36653_15_gram252_run24 : Option (Grid 11) := box36653_15_gram252_run24Rows.map Grid.ofRows
private theorem box36653_15_gram252_run24_eq : (box36653_15_gram252_run16.bind (run row36653Orientation.signs 8 0xa4505410a085a08340a2a342a0514380a250a120)) = box36653_15_gram252_run24 := by decide +kernel

private def box36653_15_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram252_run24.bind (run row36653Orientation.signs 2 0xa4505410))).map Grid.toRows)
private def box36653_15_gram252_run32 : Option (Grid 11) := box36653_15_gram252_run32Rows.map Grid.ofRows
private theorem box36653_15_gram252_run32_eq : (box36653_15_gram252_run24.bind (run row36653Orientation.signs 2 0xa4505410)) = box36653_15_gram252_run32 := by decide +kernel

private theorem box36653_15_gram252_run : box36653_15_gram248_right.bind (run row36653Orientation.signs 34 0xa4505410a085a08340a2a342a0514380a250a120a08340a2a342428664a0a685a083a321a285a154a0545480438032606520821042103210408560524051318081502150) = box36653_15_gram252_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0xa4505410a085a08340a2a342a0514380a250a120a08340a2a342428664a0a685a083a321a285a154a0545480438032606520821042103210408560524051318081502150 box36653_15_gram252_run0_eq (run_from_eq row36653Orientation.signs 8 18 0xa4505410a085a08340a2a342a0514380a250a120a08340a2a342428664a0a685a083a321a285a154a05454804380326065208210 box36653_15_gram252_run8_eq (run_from_eq row36653Orientation.signs 8 10 0xa4505410a085a08340a2a342a0514380a250a120a08340a2a342428664a0a685a083a321 box36653_15_gram252_run16_eq (run_from_eq row36653Orientation.signs 8 2 0xa4505410a085a08340a2a342a0514380a250a120 box36653_15_gram252_run24_eq (box36653_15_gram252_run32_eq))))

def box36653_15_gram252 : Tree 11 := .close 34 0xa4505410a085a08340a2a342a0514380a250a120a08340a2a342428664a0a685a083a321a285a154a0545480438032606520821042103210408560524051318081502150
private theorem box36653_15_gram252_checked : box36653_15_gram252.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram248_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram252_run (by decide +kernel)

def box36653_15_gram248 : Tree 11 := .split 5 0xa052605265a8a2858250 0 5 (139702372770378) box36653_15_gram249 box36653_15_gram252
private theorem box36653_15_gram248_checked : box36653_15_gram248.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram247_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram248_run box36653_15_gram248_left_eq box36653_15_gram248_right_eq box36653_15_gram249_checked box36653_15_gram252_checked

private theorem box36653_15_gram253_run : box36653_15_gram247_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram247_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram247_right

private def box36653_15_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram247_right 0 0 0 5 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram253_left : Option (Grid 11) := box36653_15_gram253_leftRows.map Grid.ofRows
private theorem box36653_15_gram253_left_eq : splitChild? row36653Orientation.signs box36653_15_gram247_right 0 0 0 5 (139702372770378) false = box36653_15_gram253_left := by decide +kernel

private def box36653_15_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram247_right 0 0 0 5 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram253_right : Option (Grid 11) := box36653_15_gram253_rightRows.map Grid.ofRows
private theorem box36653_15_gram253_right_eq : splitChild? row36653Orientation.signs box36653_15_gram247_right 0 0 0 5 (139702372770378) true = box36653_15_gram253_right := by decide +kernel

private def box36653_15_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram253_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_15_gram254_run0 : Option (Grid 11) := box36653_15_gram254_run0Rows.map Grid.ofRows
private theorem box36653_15_gram254_run0_eq : (box36653_15_gram253_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150)) = box36653_15_gram254_run0 := by decide +kernel

private def box36653_15_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram254_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_15_gram254_run8 : Option (Grid 11) := box36653_15_gram254_run8Rows.map Grid.ofRows
private theorem box36653_15_gram254_run8_eq : (box36653_15_gram254_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_15_gram254_run8 := by decide +kernel

private theorem box36653_15_gram254_run : box36653_15_gram253_left.bind (run row36653Orientation.signs 11 0x80a5a083a350a085a05253805310a285318082508150) = box36653_15_gram254_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a350a085a05253805310a285318082508150 box36653_15_gram254_run0_eq (box36653_15_gram254_run8_eq)

def box36653_15_gram254 : Tree 11 := .close 11 0x80a5a083a350a085a05253805310a285318082508150
private theorem box36653_15_gram254_checked : box36653_15_gram254.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram253_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram254_run (by decide +kernel)

private def box36653_15_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram253_right.bind (run row36653Orientation.signs 8 0x61205310618442514051318081502150))).map Grid.toRows)
private def box36653_15_gram255_run0 : Option (Grid 11) := box36653_15_gram255_run0Rows.map Grid.ofRows
private theorem box36653_15_gram255_run0_eq : (box36653_15_gram253_right.bind (run row36653Orientation.signs 8 0x61205310618442514051318081502150)) = box36653_15_gram255_run0 := by decide +kernel

private theorem box36653_15_gram255_run : box36653_15_gram253_right.bind (run row36653Orientation.signs 8 0x61205310618442514051318081502150) = box36653_15_gram255_run0 :=
  box36653_15_gram255_run0_eq

private def box36653_15_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram255_run0 0 0 0 8 (90587810997658) false).map Grid.toRows)
private def box36653_15_gram255_left : Option (Grid 11) := box36653_15_gram255_leftRows.map Grid.ofRows
private theorem box36653_15_gram255_left_eq : splitChild? row36653Orientation.signs box36653_15_gram255_run0 0 0 0 8 (90587810997658) false = box36653_15_gram255_left := by decide +kernel

private def box36653_15_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram255_run0 0 0 0 8 (90587810997658) true).map Grid.toRows)
private def box36653_15_gram255_right : Option (Grid 11) := box36653_15_gram255_rightRows.map Grid.ofRows
private theorem box36653_15_gram255_right_eq : splitChild? row36653Orientation.signs box36653_15_gram255_run0 0 0 0 8 (90587810997658) true = box36653_15_gram255_right := by decide +kernel

private def box36653_15_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram255_left.bind (run row36653Orientation.signs 8 0x53a8a365a364658243808210a6856582538082508150))).map Grid.toRows)
private def box36653_15_gram256_run0 : Option (Grid 11) := box36653_15_gram256_run0Rows.map Grid.ofRows
private theorem box36653_15_gram256_run0_eq : (box36653_15_gram255_left.bind (run row36653Orientation.signs 8 0x53a8a365a364658243808210a6856582538082508150)) = box36653_15_gram256_run0 := by decide +kernel

private def box36653_15_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram256_run0.bind (run row36653Orientation.signs 3 0x53a8a365a364))).map Grid.toRows)
private def box36653_15_gram256_run8 : Option (Grid 11) := box36653_15_gram256_run8Rows.map Grid.ofRows
private theorem box36653_15_gram256_run8_eq : (box36653_15_gram256_run0.bind (run row36653Orientation.signs 3 0x53a8a365a364)) = box36653_15_gram256_run8 := by decide +kernel

private theorem box36653_15_gram256_run : box36653_15_gram255_left.bind (run row36653Orientation.signs 11 0x53a8a365a364658243808210a6856582538082508150) = box36653_15_gram256_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x53a8a365a364658243808210a6856582538082508150 box36653_15_gram256_run0_eq (box36653_15_gram256_run8_eq)

def box36653_15_gram256 : Tree 11 := .close 11 0x53a8a365a364658243808210a6856582538082508150
private theorem box36653_15_gram256_checked : box36653_15_gram256.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram255_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram256_run (by decide +kernel)

private def box36653_15_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram255_right.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a3424286a28564314380318082508150))).map Grid.toRows)
private def box36653_15_gram257_run0 : Option (Grid 11) := box36653_15_gram257_run0Rows.map Grid.ofRows
private theorem box36653_15_gram257_run0_eq : (box36653_15_gram255_right.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a3424286a28564314380318082508150)) = box36653_15_gram257_run0 := by decide +kernel

private def box36653_15_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram257_run0.bind (run row36653Orientation.signs 4 0x80a5a085a083a052))).map Grid.toRows)
private def box36653_15_gram257_run8 : Option (Grid 11) := box36653_15_gram257_run8Rows.map Grid.ofRows
private theorem box36653_15_gram257_run8_eq : (box36653_15_gram257_run0.bind (run row36653Orientation.signs 4 0x80a5a085a083a052)) = box36653_15_gram257_run8 := by decide +kernel

private theorem box36653_15_gram257_run : box36653_15_gram255_right.bind (run row36653Orientation.signs 12 0x80a5a085a083a052a3424286a28564314380318082508150) = box36653_15_gram257_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80a5a085a083a052a3424286a28564314380318082508150 box36653_15_gram257_run0_eq (box36653_15_gram257_run8_eq)

def box36653_15_gram257 : Tree 11 := .close 12 0x80a5a085a083a052a3424286a28564314380318082508150
private theorem box36653_15_gram257_checked : box36653_15_gram257.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram255_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram257_run (by decide +kernel)

def box36653_15_gram255 : Tree 11 := .split 8 0x61205310618442514051318081502150 0 8 (90587810997658) box36653_15_gram256 box36653_15_gram257
private theorem box36653_15_gram255_checked : box36653_15_gram255.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram253_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram255_run box36653_15_gram255_left_eq box36653_15_gram255_right_eq box36653_15_gram256_checked box36653_15_gram257_checked

def box36653_15_gram253 : Tree 11 := .split 0 0x0 0 5 (139702372770378) box36653_15_gram254 box36653_15_gram255
private theorem box36653_15_gram253_checked : box36653_15_gram253.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram247_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram253_run box36653_15_gram253_left_eq box36653_15_gram253_right_eq box36653_15_gram254_checked box36653_15_gram255_checked

def box36653_15_gram247 : Tree 11 := .split 0 0x0 5 8 (-127423732327198) box36653_15_gram248 box36653_15_gram253
private theorem box36653_15_gram247_checked : box36653_15_gram247.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram237_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram247_run box36653_15_gram247_left_eq box36653_15_gram247_right_eq box36653_15_gram248_checked box36653_15_gram253_checked

def box36653_15_gram237 : Tree 11 := .split 1 0x4051 0 8 (78309170554478) box36653_15_gram238 box36653_15_gram247
private theorem box36653_15_gram237_checked : box36653_15_gram237.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram227_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram237_run box36653_15_gram237_left_eq box36653_15_gram237_right_eq box36653_15_gram238_checked box36653_15_gram247_checked

def box36653_15_gram227 : Tree 11 := .split 0 0x0 0 5 (127423732327198) box36653_15_gram228 box36653_15_gram237
private theorem box36653_15_gram227_checked : box36653_15_gram227.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram217_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram227_run box36653_15_gram227_left_eq box36653_15_gram227_right_eq box36653_15_gram228_checked box36653_15_gram237_checked

def box36653_15_gram217 : Tree 11 := .split 1 0xa083 5 8 (-151981013213558) box36653_15_gram218 box36653_15_gram227
private theorem box36653_15_gram217_checked : box36653_15_gram217.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram197_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram217_run box36653_15_gram217_left_eq box36653_15_gram217_right_eq box36653_15_gram218_checked box36653_15_gram227_checked

def box36653_15_gram197 : Tree 11 := .split 1 0x2150 0 8 (53751889668118) box36653_15_gram198 box36653_15_gram217
theorem box36653_15_gram197_checked : box36653_15_gram197.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram196_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram197_run box36653_15_gram197_left_eq box36653_15_gram197_right_eq box36653_15_gram198_checked box36653_15_gram217_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
