module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

/-! # Gram checks for row 36653 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_8_gram291_run : box36653_8_gram273_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram273_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram273_right

private def box36653_8_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram273_right 0 0 5 8 (-46612339976207) false).map Grid.toRows)
private def box36653_8_gram291_left : Option (Grid 11) := box36653_8_gram291_leftRows.map Grid.ofRows
private theorem box36653_8_gram291_left_eq : splitChild? row36653Orientation.signs box36653_8_gram273_right 0 0 5 8 (-46612339976207) false = box36653_8_gram291_left := by decide +kernel

private def box36653_8_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram273_right 0 0 5 8 (-46612339976207) true).map Grid.toRows)
private def box36653_8_gram291_right : Option (Grid 11) := box36653_8_gram291_rightRows.map Grid.ofRows
private theorem box36653_8_gram291_right_eq : splitChild? row36653Orientation.signs box36653_8_gram273_right 0 0 5 8 (-46612339976207) true = box36653_8_gram291_right := by decide +kernel

private theorem box36653_8_gram292_run : box36653_8_gram291_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram291_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram291_left

private def box36653_8_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram291_left 0 0 0 5 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram292_left : Option (Grid 11) := box36653_8_gram292_leftRows.map Grid.ofRows
private theorem box36653_8_gram292_left_eq : splitChild? row36653Orientation.signs box36653_8_gram291_left 0 0 0 5 (172840822932959) false = box36653_8_gram292_left := by decide +kernel

private def box36653_8_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram291_left 0 0 0 5 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram292_right : Option (Grid 11) := box36653_8_gram292_rightRows.map Grid.ofRows
private theorem box36653_8_gram292_right_eq : splitChild? row36653Orientation.signs box36653_8_gram291_left 0 0 0 5 (172840822932959) true = box36653_8_gram292_right := by decide +kernel

private def box36653_8_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram292_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram293_run0 : Option (Grid 11) := box36653_8_gram293_run0Rows.map Grid.ofRows
private theorem box36653_8_gram293_run0_eq : (box36653_8_gram292_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram293_run0 := by decide +kernel

private theorem box36653_8_gram293_run : box36653_8_gram292_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram293_run0 :=
  box36653_8_gram293_run0_eq

private def box36653_8_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram293_run0 0 0 0 8 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram293_left : Option (Grid 11) := box36653_8_gram293_leftRows.map Grid.ofRows
private theorem box36653_8_gram293_left_eq : splitChild? row36653Orientation.signs box36653_8_gram293_run0 0 0 0 8 (71858036567557) false = box36653_8_gram293_left := by decide +kernel

private def box36653_8_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram293_run0 0 0 0 8 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram293_right : Option (Grid 11) := box36653_8_gram293_rightRows.map Grid.ofRows
private theorem box36653_8_gram293_right_eq : splitChild? row36653Orientation.signs box36653_8_gram293_run0 0 0 0 8 (71858036567557) true = box36653_8_gram293_right := by decide +kernel

private def box36653_8_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram293_left.bind (run row36653Orientation.signs 4 0x4051531031808150))).map Grid.toRows)
private def box36653_8_gram294_run0 : Option (Grid 11) := box36653_8_gram294_run0Rows.map Grid.ofRows
private theorem box36653_8_gram294_run0_eq : (box36653_8_gram293_left.bind (run row36653Orientation.signs 4 0x4051531031808150)) = box36653_8_gram294_run0 := by decide +kernel

private theorem box36653_8_gram294_run : box36653_8_gram293_left.bind (run row36653Orientation.signs 4 0x4051531031808150) = box36653_8_gram294_run0 :=
  box36653_8_gram294_run0_eq

private def box36653_8_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram294_run0 0 0 5 8 (-71858036567558) false).map Grid.toRows)
private def box36653_8_gram294_left : Option (Grid 11) := box36653_8_gram294_leftRows.map Grid.ofRows
private theorem box36653_8_gram294_left_eq : splitChild? row36653Orientation.signs box36653_8_gram294_run0 0 0 5 8 (-71858036567558) false = box36653_8_gram294_left := by decide +kernel

private def box36653_8_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram294_run0 0 0 5 8 (-71858036567558) true).map Grid.toRows)
private def box36653_8_gram294_right : Option (Grid 11) := box36653_8_gram294_rightRows.map Grid.ofRows
private theorem box36653_8_gram294_right_eq : splitChild? row36653Orientation.signs box36653_8_gram294_run0 0 0 5 8 (-71858036567558) true = box36653_8_gram294_right := by decide +kernel

private def box36653_8_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram294_left.bind (run row36653Orientation.signs 3 0xa68565828250))).map Grid.toRows)
private def box36653_8_gram295_run0 : Option (Grid 11) := box36653_8_gram295_run0Rows.map Grid.ofRows
private theorem box36653_8_gram295_run0_eq : (box36653_8_gram294_left.bind (run row36653Orientation.signs 3 0xa68565828250)) = box36653_8_gram295_run0 := by decide +kernel

private theorem box36653_8_gram295_run : box36653_8_gram294_left.bind (run row36653Orientation.signs 3 0xa68565828250) = box36653_8_gram295_run0 :=
  box36653_8_gram295_run0_eq

private def box36653_8_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram295_run0 0 0 0 5 (160217974637284) false).map Grid.toRows)
private def box36653_8_gram295_left : Option (Grid 11) := box36653_8_gram295_leftRows.map Grid.ofRows
private theorem box36653_8_gram295_left_eq : splitChild? row36653Orientation.signs box36653_8_gram295_run0 0 0 0 5 (160217974637284) false = box36653_8_gram295_left := by decide +kernel

private def box36653_8_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram295_run0 0 0 0 5 (160217974637284) true).map Grid.toRows)
private def box36653_8_gram295_right : Option (Grid 11) := box36653_8_gram295_rightRows.map Grid.ofRows
private theorem box36653_8_gram295_right_eq : splitChild? row36653Orientation.signs box36653_8_gram295_run0 0 0 0 5 (160217974637284) true = box36653_8_gram295_right := by decide +kernel

private def box36653_8_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram295_left.bind (run row36653Orientation.signs 6 0x853053a8a365658253808250))).map Grid.toRows)
private def box36653_8_gram296_run0 : Option (Grid 11) := box36653_8_gram296_run0Rows.map Grid.ofRows
private theorem box36653_8_gram296_run0_eq : (box36653_8_gram295_left.bind (run row36653Orientation.signs 6 0x853053a8a365658253808250)) = box36653_8_gram296_run0 := by decide +kernel

private theorem box36653_8_gram296_run : box36653_8_gram295_left.bind (run row36653Orientation.signs 6 0x853053a8a365658253808250) = box36653_8_gram296_run0 :=
  box36653_8_gram296_run0_eq

def box36653_8_gram296 : Tree 11 := .close 6 0x853053a8a365658253808250
private theorem box36653_8_gram296_checked : box36653_8_gram296.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram295_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram296_run (by decide +kernel)

private def box36653_8_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram295_right.bind (run row36653Orientation.signs 8 0x6184645365326132438032506120321053a8a3656582408153803180825081502150))).map Grid.toRows)
private def box36653_8_gram297_run0 : Option (Grid 11) := box36653_8_gram297_run0Rows.map Grid.ofRows
private theorem box36653_8_gram297_run0_eq : (box36653_8_gram295_right.bind (run row36653Orientation.signs 8 0x6184645365326132438032506120321053a8a3656582408153803180825081502150)) = box36653_8_gram297_run0 := by decide +kernel

private def box36653_8_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram297_run0.bind (run row36653Orientation.signs 8 0x6184645365326132438032506120321053a8))).map Grid.toRows)
private def box36653_8_gram297_run8 : Option (Grid 11) := box36653_8_gram297_run8Rows.map Grid.ofRows
private theorem box36653_8_gram297_run8_eq : (box36653_8_gram297_run0.bind (run row36653Orientation.signs 8 0x6184645365326132438032506120321053a8)) = box36653_8_gram297_run8 := by decide +kernel

private def box36653_8_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram297_run8.bind (run row36653Orientation.signs 1 0x6184))).map Grid.toRows)
private def box36653_8_gram297_run16 : Option (Grid 11) := box36653_8_gram297_run16Rows.map Grid.ofRows
private theorem box36653_8_gram297_run16_eq : (box36653_8_gram297_run8.bind (run row36653Orientation.signs 1 0x6184)) = box36653_8_gram297_run16 := by decide +kernel

private theorem box36653_8_gram297_run : box36653_8_gram295_right.bind (run row36653Orientation.signs 17 0x6184645365326132438032506120321053a8a3656582408153803180825081502150) = box36653_8_gram297_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x6184645365326132438032506120321053a8a3656582408153803180825081502150 box36653_8_gram297_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x6184645365326132438032506120321053a8 box36653_8_gram297_run8_eq (box36653_8_gram297_run16_eq))

def box36653_8_gram297 : Tree 11 := .close 17 0x6184645365326132438032506120321053a8a3656582408153803180825081502150
private theorem box36653_8_gram297_checked : box36653_8_gram297.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram295_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram297_run (by decide +kernel)

def box36653_8_gram295 : Tree 11 := .split 3 0xa68565828250 0 5 (160217974637284) box36653_8_gram296 box36653_8_gram297
private theorem box36653_8_gram295_checked : box36653_8_gram295.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram294_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram295_run box36653_8_gram295_left_eq box36653_8_gram295_right_eq box36653_8_gram296_checked box36653_8_gram297_checked

private def box36653_8_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram294_right.bind (run row36653Orientation.signs 8 0xa064a0836453605265324051a34032405420421065a853a84286a3646453a643a05254a1405154804380a685a285a185658240515480538082508150))).map Grid.toRows)
private def box36653_8_gram298_run0 : Option (Grid 11) := box36653_8_gram298_run0Rows.map Grid.ofRows
private theorem box36653_8_gram298_run0_eq : (box36653_8_gram294_right.bind (run row36653Orientation.signs 8 0xa064a0836453605265324051a34032405420421065a853a84286a3646453a643a05254a1405154804380a685a285a185658240515480538082508150)) = box36653_8_gram298_run0 := by decide +kernel

private def box36653_8_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram298_run0.bind (run row36653Orientation.signs 8 0xa064a0836453605265324051a34032405420421065a853a84286a3646453a643a05254a1405154804380a685))).map Grid.toRows)
private def box36653_8_gram298_run8 : Option (Grid 11) := box36653_8_gram298_run8Rows.map Grid.ofRows
private theorem box36653_8_gram298_run8_eq : (box36653_8_gram298_run0.bind (run row36653Orientation.signs 8 0xa064a0836453605265324051a34032405420421065a853a84286a3646453a643a05254a1405154804380a685)) = box36653_8_gram298_run8 := by decide +kernel

private def box36653_8_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram298_run8.bind (run row36653Orientation.signs 8 0xa064a0836453605265324051a34032405420421065a853a84286a364))).map Grid.toRows)
private def box36653_8_gram298_run16 : Option (Grid 11) := box36653_8_gram298_run16Rows.map Grid.ofRows
private theorem box36653_8_gram298_run16_eq : (box36653_8_gram298_run8.bind (run row36653Orientation.signs 8 0xa064a0836453605265324051a34032405420421065a853a84286a364)) = box36653_8_gram298_run16 := by decide +kernel

private def box36653_8_gram298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram298_run16.bind (run row36653Orientation.signs 6 0xa064a0836453605265324051))).map Grid.toRows)
private def box36653_8_gram298_run24 : Option (Grid 11) := box36653_8_gram298_run24Rows.map Grid.ofRows
private theorem box36653_8_gram298_run24_eq : (box36653_8_gram298_run16.bind (run row36653Orientation.signs 6 0xa064a0836453605265324051)) = box36653_8_gram298_run24 := by decide +kernel

private theorem box36653_8_gram298_run : box36653_8_gram294_right.bind (run row36653Orientation.signs 30 0xa064a0836453605265324051a34032405420421065a853a84286a3646453a643a05254a1405154804380a685a285a185658240515480538082508150) = box36653_8_gram298_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0xa064a0836453605265324051a34032405420421065a853a84286a3646453a643a05254a1405154804380a685a285a185658240515480538082508150 box36653_8_gram298_run0_eq (run_from_eq row36653Orientation.signs 8 14 0xa064a0836453605265324051a34032405420421065a853a84286a3646453a643a05254a1405154804380a685 box36653_8_gram298_run8_eq (run_from_eq row36653Orientation.signs 8 6 0xa064a0836453605265324051a34032405420421065a853a84286a364 box36653_8_gram298_run16_eq (box36653_8_gram298_run24_eq)))

def box36653_8_gram298 : Tree 11 := .close 30 0xa064a0836453605265324051a34032405420421065a853a84286a3646453a643a05254a1405154804380a685a285a185658240515480538082508150
private theorem box36653_8_gram298_checked : box36653_8_gram298.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram294_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram298_run (by decide +kernel)

def box36653_8_gram294 : Tree 11 := .split 4 0x4051531031808150 5 8 (-71858036567558) box36653_8_gram295 box36653_8_gram298
private theorem box36653_8_gram294_checked : box36653_8_gram294.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram293_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram294_run box36653_8_gram294_left_eq box36653_8_gram294_right_eq box36653_8_gram295_checked box36653_8_gram298_checked

private def box36653_8_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram293_right.bind (run row36653Orientation.signs 4 0x4051531031808150))).map Grid.toRows)
private def box36653_8_gram299_run0 : Option (Grid 11) := box36653_8_gram299_run0Rows.map Grid.ofRows
private theorem box36653_8_gram299_run0_eq : (box36653_8_gram293_right.bind (run row36653Orientation.signs 4 0x4051531031808150)) = box36653_8_gram299_run0 := by decide +kernel

private theorem box36653_8_gram299_run : box36653_8_gram293_right.bind (run row36653Orientation.signs 4 0x4051531031808150) = box36653_8_gram299_run0 :=
  box36653_8_gram299_run0_eq

private def box36653_8_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram299_run0 0 0 5 8 (-71858036567558) false).map Grid.toRows)
private def box36653_8_gram299_left : Option (Grid 11) := box36653_8_gram299_leftRows.map Grid.ofRows
private theorem box36653_8_gram299_left_eq : splitChild? row36653Orientation.signs box36653_8_gram299_run0 0 0 5 8 (-71858036567558) false = box36653_8_gram299_left := by decide +kernel

private def box36653_8_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram299_run0 0 0 5 8 (-71858036567558) true).map Grid.toRows)
private def box36653_8_gram299_right : Option (Grid 11) := box36653_8_gram299_rightRows.map Grid.ofRows
private theorem box36653_8_gram299_right_eq : splitChild? row36653Orientation.signs box36653_8_gram299_run0 0 0 5 8 (-71858036567558) true = box36653_8_gram299_right := by decide +kernel

private theorem box36653_8_gram300_run : box36653_8_gram299_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram299_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram299_left

private def box36653_8_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram299_left 0 0 0 8 (84480884863232) false).map Grid.toRows)
private def box36653_8_gram300_left : Option (Grid 11) := box36653_8_gram300_leftRows.map Grid.ofRows
private theorem box36653_8_gram300_left_eq : splitChild? row36653Orientation.signs box36653_8_gram299_left 0 0 0 8 (84480884863232) false = box36653_8_gram300_left := by decide +kernel

private def box36653_8_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram299_left 0 0 0 8 (84480884863232) true).map Grid.toRows)
private def box36653_8_gram300_right : Option (Grid 11) := box36653_8_gram300_rightRows.map Grid.ofRows
private theorem box36653_8_gram300_right_eq : splitChild? row36653Orientation.signs box36653_8_gram299_left 0 0 0 8 (84480884863232) true = box36653_8_gram300_right := by decide +kernel

private def box36653_8_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram300_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a083a052a28543808250))).map Grid.toRows)
private def box36653_8_gram301_run0 : Option (Grid 11) := box36653_8_gram301_run0Rows.map Grid.ofRows
private theorem box36653_8_gram301_run0_eq : (box36653_8_gram300_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a083a052a28543808250)) = box36653_8_gram301_run0 := by decide +kernel

private def box36653_8_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram301_run0.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_8_gram301_run8 : Option (Grid 11) := box36653_8_gram301_run8Rows.map Grid.ofRows
private theorem box36653_8_gram301_run8_eq : (box36653_8_gram301_run0.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_8_gram301_run8 := by decide +kernel

private theorem box36653_8_gram301_run : box36653_8_gram300_left.bind (run row36653Orientation.signs 9 0x80a5a083a340a085a083a052a28543808250) = box36653_8_gram301_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80a5a083a340a085a083a052a28543808250 box36653_8_gram301_run0_eq (box36653_8_gram301_run8_eq)

def box36653_8_gram301 : Tree 11 := .close 9 0x80a5a083a340a085a083a052a28543808250
private theorem box36653_8_gram301_checked : box36653_8_gram301.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram300_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram301_run (by decide +kernel)

private def box36653_8_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram300_right.bind (run row36653Orientation.signs 4 0x53a8a38443804210))).map Grid.toRows)
private def box36653_8_gram302_run0 : Option (Grid 11) := box36653_8_gram302_run0Rows.map Grid.ofRows
private theorem box36653_8_gram302_run0_eq : (box36653_8_gram300_right.bind (run row36653Orientation.signs 4 0x53a8a38443804210)) = box36653_8_gram302_run0 := by decide +kernel

private theorem box36653_8_gram302_run : box36653_8_gram300_right.bind (run row36653Orientation.signs 4 0x53a8a38443804210) = box36653_8_gram302_run0 :=
  box36653_8_gram302_run0_eq

private def box36653_8_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram302_run0 0 0 0 5 (160217974637284) false).map Grid.toRows)
private def box36653_8_gram302_left : Option (Grid 11) := box36653_8_gram302_leftRows.map Grid.ofRows
private theorem box36653_8_gram302_left_eq : splitChild? row36653Orientation.signs box36653_8_gram302_run0 0 0 0 5 (160217974637284) false = box36653_8_gram302_left := by decide +kernel

private def box36653_8_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram302_run0 0 0 0 5 (160217974637284) true).map Grid.toRows)
private def box36653_8_gram302_right : Option (Grid 11) := box36653_8_gram302_rightRows.map Grid.ofRows
private theorem box36653_8_gram302_right_eq : splitChild? row36653Orientation.signs box36653_8_gram302_run0 0 0 0 5 (160217974637284) true = box36653_8_gram302_right := by decide +kernel

private def box36653_8_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram302_left.bind (run row36653Orientation.signs 8 0x432143803210428664536582408153803180825081502150))).map Grid.toRows)
private def box36653_8_gram303_run0 : Option (Grid 11) := box36653_8_gram303_run0Rows.map Grid.ofRows
private theorem box36653_8_gram303_run0_eq : (box36653_8_gram302_left.bind (run row36653Orientation.signs 8 0x432143803210428664536582408153803180825081502150)) = box36653_8_gram303_run0 := by decide +kernel

private def box36653_8_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram303_run0.bind (run row36653Orientation.signs 4 0x4321438032104286))).map Grid.toRows)
private def box36653_8_gram303_run8 : Option (Grid 11) := box36653_8_gram303_run8Rows.map Grid.ofRows
private theorem box36653_8_gram303_run8_eq : (box36653_8_gram303_run0.bind (run row36653Orientation.signs 4 0x4321438032104286)) = box36653_8_gram303_run8 := by decide +kernel

private theorem box36653_8_gram303_run : box36653_8_gram302_left.bind (run row36653Orientation.signs 12 0x432143803210428664536582408153803180825081502150) = box36653_8_gram303_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x432143803210428664536582408153803180825081502150 box36653_8_gram303_run0_eq (box36653_8_gram303_run8_eq)

def box36653_8_gram303 : Tree 11 := .close 12 0x432143803210428664536582408153803180825081502150
private theorem box36653_8_gram303_checked : box36653_8_gram303.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram302_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram303_run (by decide +kernel)

private def box36653_8_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram302_right.bind (run row36653Orientation.signs 8 0x403242514051324154314321438032104286546364536582408153803180825081502150))).map Grid.toRows)
private def box36653_8_gram304_run0 : Option (Grid 11) := box36653_8_gram304_run0Rows.map Grid.ofRows
private theorem box36653_8_gram304_run0_eq : (box36653_8_gram302_right.bind (run row36653Orientation.signs 8 0x403242514051324154314321438032104286546364536582408153803180825081502150)) = box36653_8_gram304_run0 := by decide +kernel

private def box36653_8_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram304_run0.bind (run row36653Orientation.signs 8 0x4032425140513241543143214380321042865463))).map Grid.toRows)
private def box36653_8_gram304_run8 : Option (Grid 11) := box36653_8_gram304_run8Rows.map Grid.ofRows
private theorem box36653_8_gram304_run8_eq : (box36653_8_gram304_run0.bind (run row36653Orientation.signs 8 0x4032425140513241543143214380321042865463)) = box36653_8_gram304_run8 := by decide +kernel

private def box36653_8_gram304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram304_run8.bind (run row36653Orientation.signs 2 0x40324251))).map Grid.toRows)
private def box36653_8_gram304_run16 : Option (Grid 11) := box36653_8_gram304_run16Rows.map Grid.ofRows
private theorem box36653_8_gram304_run16_eq : (box36653_8_gram304_run8.bind (run row36653Orientation.signs 2 0x40324251)) = box36653_8_gram304_run16 := by decide +kernel

private theorem box36653_8_gram304_run : box36653_8_gram302_right.bind (run row36653Orientation.signs 18 0x403242514051324154314321438032104286546364536582408153803180825081502150) = box36653_8_gram304_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x403242514051324154314321438032104286546364536582408153803180825081502150 box36653_8_gram304_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x4032425140513241543143214380321042865463 box36653_8_gram304_run8_eq (box36653_8_gram304_run16_eq))

def box36653_8_gram304 : Tree 11 := .close 18 0x403242514051324154314321438032104286546364536582408153803180825081502150
private theorem box36653_8_gram304_checked : box36653_8_gram304.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram302_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram304_run (by decide +kernel)

def box36653_8_gram302 : Tree 11 := .split 4 0x53a8a38443804210 0 5 (160217974637284) box36653_8_gram303 box36653_8_gram304
private theorem box36653_8_gram302_checked : box36653_8_gram302.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram300_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram302_run box36653_8_gram302_left_eq box36653_8_gram302_right_eq box36653_8_gram303_checked box36653_8_gram304_checked

def box36653_8_gram300 : Tree 11 := .split 0 0x0 0 8 (84480884863232) box36653_8_gram301 box36653_8_gram302
private theorem box36653_8_gram300_checked : box36653_8_gram300.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram299_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram300_run box36653_8_gram300_left_eq box36653_8_gram300_right_eq box36653_8_gram301_checked box36653_8_gram302_checked

private def box36653_8_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram299_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a285405154808250))).map Grid.toRows)
private def box36653_8_gram305_run0 : Option (Grid 11) := box36653_8_gram305_run0Rows.map Grid.ofRows
private theorem box36653_8_gram305_run0_eq : (box36653_8_gram299_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a285405154808250)) = box36653_8_gram305_run0 := by decide +kernel

private def box36653_8_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram305_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_8_gram305_run8 : Option (Grid 11) := box36653_8_gram305_run8Rows.map Grid.ofRows
private theorem box36653_8_gram305_run8_eq : (box36653_8_gram305_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_8_gram305_run8 := by decide +kernel

private theorem box36653_8_gram305_run : box36653_8_gram299_right.bind (run row36653Orientation.signs 10 0x80a5a083a340a085a0524380a285405154808250) = box36653_8_gram305_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a340a085a0524380a285405154808250 box36653_8_gram305_run0_eq (box36653_8_gram305_run8_eq)

def box36653_8_gram305 : Tree 11 := .close 10 0x80a5a083a340a085a0524380a285405154808250
private theorem box36653_8_gram305_checked : box36653_8_gram305.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram299_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram305_run (by decide +kernel)

def box36653_8_gram299 : Tree 11 := .split 4 0x4051531031808150 5 8 (-71858036567558) box36653_8_gram300 box36653_8_gram305
private theorem box36653_8_gram299_checked : box36653_8_gram299.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram293_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram299_run box36653_8_gram299_left_eq box36653_8_gram299_right_eq box36653_8_gram300_checked box36653_8_gram305_checked

def box36653_8_gram293 : Tree 11 := .split 1 0x2150 0 8 (71858036567557) box36653_8_gram294 box36653_8_gram299
private theorem box36653_8_gram293_checked : box36653_8_gram293.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram292_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram293_run box36653_8_gram293_left_eq box36653_8_gram293_right_eq box36653_8_gram294_checked box36653_8_gram299_checked

private theorem box36653_8_gram306_run : box36653_8_gram292_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram292_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram292_right

private def box36653_8_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram292_right 0 0 0 8 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram306_left : Option (Grid 11) := box36653_8_gram306_leftRows.map Grid.ofRows
private theorem box36653_8_gram306_left_eq : splitChild? row36653Orientation.signs box36653_8_gram292_right 0 0 0 8 (71858036567557) false = box36653_8_gram306_left := by decide +kernel

private def box36653_8_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram292_right 0 0 0 8 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram306_right : Option (Grid 11) := box36653_8_gram306_rightRows.map Grid.ofRows
private theorem box36653_8_gram306_right_eq : splitChild? row36653Orientation.signs box36653_8_gram292_right 0 0 0 8 (71858036567557) true = box36653_8_gram306_right := by decide +kernel

private def box36653_8_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram306_left.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_8_gram307_run0 : Option (Grid 11) := box36653_8_gram307_run0Rows.map Grid.ofRows
private theorem box36653_8_gram307_run0_eq : (box36653_8_gram306_left.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_8_gram307_run0 := by decide +kernel

private theorem box36653_8_gram307_run : box36653_8_gram306_left.bind (run row36653Orientation.signs 2 0x31808150) = box36653_8_gram307_run0 :=
  box36653_8_gram307_run0_eq

private def box36653_8_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram307_run0 0 0 5 8 (-71858036567558) false).map Grid.toRows)
private def box36653_8_gram307_left : Option (Grid 11) := box36653_8_gram307_leftRows.map Grid.ofRows
private theorem box36653_8_gram307_left_eq : splitChild? row36653Orientation.signs box36653_8_gram307_run0 0 0 5 8 (-71858036567558) false = box36653_8_gram307_left := by decide +kernel

private def box36653_8_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram307_run0 0 0 5 8 (-71858036567558) true).map Grid.toRows)
private def box36653_8_gram307_right : Option (Grid 11) := box36653_8_gram307_rightRows.map Grid.ofRows
private theorem box36653_8_gram307_right_eq : splitChild? row36653Orientation.signs box36653_8_gram307_run0 0 0 5 8 (-71858036567558) true = box36653_8_gram307_right := by decide +kernel

private def box36653_8_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram307_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_8_gram308_run0 : Option (Grid 11) := box36653_8_gram308_run0Rows.map Grid.ofRows
private theorem box36653_8_gram308_run0_eq : (box36653_8_gram307_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_8_gram308_run0 := by decide +kernel

private theorem box36653_8_gram308_run : box36653_8_gram307_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_8_gram308_run0 :=
  box36653_8_gram308_run0_eq

private def box36653_8_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram308_run0 0 0 0 5 (185463671228634) false).map Grid.toRows)
private def box36653_8_gram308_left : Option (Grid 11) := box36653_8_gram308_leftRows.map Grid.ofRows
private theorem box36653_8_gram308_left_eq : splitChild? row36653Orientation.signs box36653_8_gram308_run0 0 0 0 5 (185463671228634) false = box36653_8_gram308_left := by decide +kernel

private def box36653_8_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram308_run0 0 0 0 5 (185463671228634) true).map Grid.toRows)
private def box36653_8_gram308_right : Option (Grid 11) := box36653_8_gram308_rightRows.map Grid.ofRows
private theorem box36653_8_gram308_right_eq : splitChild? row36653Orientation.signs box36653_8_gram308_run0 0 0 0 5 (185463671228634) true = box36653_8_gram308_right := by decide +kernel

private def box36653_8_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram308_left.bind (run row36653Orientation.signs 8 0x6032326160516520612060a46184a08364536052653253a8a36543803210a685a0856582a0524081538031808250815021505310))).map Grid.toRows)
private def box36653_8_gram309_run0 : Option (Grid 11) := box36653_8_gram309_run0Rows.map Grid.ofRows
private theorem box36653_8_gram309_run0_eq : (box36653_8_gram308_left.bind (run row36653Orientation.signs 8 0x6032326160516520612060a46184a08364536052653253a8a36543803210a685a0856582a0524081538031808250815021505310)) = box36653_8_gram309_run0 := by decide +kernel

private def box36653_8_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram309_run0.bind (run row36653Orientation.signs 8 0x6032326160516520612060a46184a08364536052653253a8a36543803210a685a0856582))).map Grid.toRows)
private def box36653_8_gram309_run8 : Option (Grid 11) := box36653_8_gram309_run8Rows.map Grid.ofRows
private theorem box36653_8_gram309_run8_eq : (box36653_8_gram309_run0.bind (run row36653Orientation.signs 8 0x6032326160516520612060a46184a08364536052653253a8a36543803210a685a0856582)) = box36653_8_gram309_run8 := by decide +kernel

private def box36653_8_gram309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram309_run8.bind (run row36653Orientation.signs 8 0x6032326160516520612060a46184a08364536052))).map Grid.toRows)
private def box36653_8_gram309_run16 : Option (Grid 11) := box36653_8_gram309_run16Rows.map Grid.ofRows
private theorem box36653_8_gram309_run16_eq : (box36653_8_gram309_run8.bind (run row36653Orientation.signs 8 0x6032326160516520612060a46184a08364536052)) = box36653_8_gram309_run16 := by decide +kernel

private def box36653_8_gram309_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram309_run16.bind (run row36653Orientation.signs 2 0x60323261))).map Grid.toRows)
private def box36653_8_gram309_run24 : Option (Grid 11) := box36653_8_gram309_run24Rows.map Grid.ofRows
private theorem box36653_8_gram309_run24_eq : (box36653_8_gram309_run16.bind (run row36653Orientation.signs 2 0x60323261)) = box36653_8_gram309_run24 := by decide +kernel

private theorem box36653_8_gram309_run : box36653_8_gram308_left.bind (run row36653Orientation.signs 26 0x6032326160516520612060a46184a08364536052653253a8a36543803210a685a0856582a0524081538031808250815021505310) = box36653_8_gram309_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x6032326160516520612060a46184a08364536052653253a8a36543803210a685a0856582a0524081538031808250815021505310 box36653_8_gram309_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x6032326160516520612060a46184a08364536052653253a8a36543803210a685a0856582 box36653_8_gram309_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x6032326160516520612060a46184a08364536052 box36653_8_gram309_run16_eq (box36653_8_gram309_run24_eq)))

def box36653_8_gram309 : Tree 11 := .close 26 0x6032326160516520612060a46184a08364536052653253a8a36543803210a685a0856582a0524081538031808250815021505310
private theorem box36653_8_gram309_checked : box36653_8_gram309.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram308_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram309_run (by decide +kernel)

private def box36653_8_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram308_right.bind (run row36653Orientation.signs 8 0x4051612054a15310a685a1856582825081502150))).map Grid.toRows)
private def box36653_8_gram310_run0 : Option (Grid 11) := box36653_8_gram310_run0Rows.map Grid.ofRows
private theorem box36653_8_gram310_run0_eq : (box36653_8_gram308_right.bind (run row36653Orientation.signs 8 0x4051612054a15310a685a1856582825081502150)) = box36653_8_gram310_run0 := by decide +kernel

private def box36653_8_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram310_run0.bind (run row36653Orientation.signs 2 0x40516120))).map Grid.toRows)
private def box36653_8_gram310_run8 : Option (Grid 11) := box36653_8_gram310_run8Rows.map Grid.ofRows
private theorem box36653_8_gram310_run8_eq : (box36653_8_gram310_run0.bind (run row36653Orientation.signs 2 0x40516120)) = box36653_8_gram310_run8 := by decide +kernel

private theorem box36653_8_gram310_run : box36653_8_gram308_right.bind (run row36653Orientation.signs 10 0x4051612054a15310a685a1856582825081502150) = box36653_8_gram310_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4051612054a15310a685a1856582825081502150 box36653_8_gram310_run0_eq (box36653_8_gram310_run8_eq)

private def box36653_8_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram310_run8 0 0 0 8 (59235188271882) false).map Grid.toRows)
private def box36653_8_gram310_left : Option (Grid 11) := box36653_8_gram310_leftRows.map Grid.ofRows
private theorem box36653_8_gram310_left_eq : splitChild? row36653Orientation.signs box36653_8_gram310_run8 0 0 0 8 (59235188271882) false = box36653_8_gram310_left := by decide +kernel

private def box36653_8_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram310_run8 0 0 0 8 (59235188271882) true).map Grid.toRows)
private def box36653_8_gram310_right : Option (Grid 11) := box36653_8_gram310_rightRows.map Grid.ofRows
private theorem box36653_8_gram310_right_eq : splitChild? row36653Orientation.signs box36653_8_gram310_run8 0 0 0 8 (59235188271882) true = box36653_8_gram310_right := by decide +kernel

private def box36653_8_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram310_left.bind (run row36653Orientation.signs 8 0x215331626132326163216120321061846084645365826052408153804380318082508150))).map Grid.toRows)
private def box36653_8_gram311_run0 : Option (Grid 11) := box36653_8_gram311_run0Rows.map Grid.ofRows
private theorem box36653_8_gram311_run0_eq : (box36653_8_gram310_left.bind (run row36653Orientation.signs 8 0x215331626132326163216120321061846084645365826052408153804380318082508150)) = box36653_8_gram311_run0 := by decide +kernel

private def box36653_8_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram311_run0.bind (run row36653Orientation.signs 8 0x2153316261323261632161203210618460846453))).map Grid.toRows)
private def box36653_8_gram311_run8 : Option (Grid 11) := box36653_8_gram311_run8Rows.map Grid.ofRows
private theorem box36653_8_gram311_run8_eq : (box36653_8_gram311_run0.bind (run row36653Orientation.signs 8 0x2153316261323261632161203210618460846453)) = box36653_8_gram311_run8 := by decide +kernel

private def box36653_8_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram311_run8.bind (run row36653Orientation.signs 2 0x21533162))).map Grid.toRows)
private def box36653_8_gram311_run16 : Option (Grid 11) := box36653_8_gram311_run16Rows.map Grid.ofRows
private theorem box36653_8_gram311_run16_eq : (box36653_8_gram311_run8.bind (run row36653Orientation.signs 2 0x21533162)) = box36653_8_gram311_run16 := by decide +kernel

private theorem box36653_8_gram311_run : box36653_8_gram310_left.bind (run row36653Orientation.signs 18 0x215331626132326163216120321061846084645365826052408153804380318082508150) = box36653_8_gram311_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x215331626132326163216120321061846084645365826052408153804380318082508150 box36653_8_gram311_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x2153316261323261632161203210618460846453 box36653_8_gram311_run8_eq (box36653_8_gram311_run16_eq))

def box36653_8_gram311 : Tree 11 := .close 18 0x215331626132326163216120321061846084645365826052408153804380318082508150
private theorem box36653_8_gram311_checked : box36653_8_gram311.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram310_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram311_run (by decide +kernel)

private def box36653_8_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram310_right.bind (run row36653Orientation.signs 8 0x50616051653131606520612060a46184a0836453a05260323261548043803210a685a285a365618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_8_gram312_run0 : Option (Grid 11) := box36653_8_gram312_run0Rows.map Grid.ofRows
private theorem box36653_8_gram312_run0_eq : (box36653_8_gram310_right.bind (run row36653Orientation.signs 8 0x50616051653131606520612060a46184a0836453a05260323261548043803210a685a285a365618464536582408153804380318082508150)) = box36653_8_gram312_run0 := by decide +kernel

private def box36653_8_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram312_run0.bind (run row36653Orientation.signs 8 0x50616051653131606520612060a46184a0836453a05260323261548043803210a685a285a3656184))).map Grid.toRows)
private def box36653_8_gram312_run8 : Option (Grid 11) := box36653_8_gram312_run8Rows.map Grid.ofRows
private theorem box36653_8_gram312_run8_eq : (box36653_8_gram312_run0.bind (run row36653Orientation.signs 8 0x50616051653131606520612060a46184a0836453a05260323261548043803210a685a285a3656184)) = box36653_8_gram312_run8 := by decide +kernel

private def box36653_8_gram312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram312_run8.bind (run row36653Orientation.signs 8 0x50616051653131606520612060a46184a0836453a0526032))).map Grid.toRows)
private def box36653_8_gram312_run16 : Option (Grid 11) := box36653_8_gram312_run16Rows.map Grid.ofRows
private theorem box36653_8_gram312_run16_eq : (box36653_8_gram312_run8.bind (run row36653Orientation.signs 8 0x50616051653131606520612060a46184a0836453a0526032)) = box36653_8_gram312_run16 := by decide +kernel

private def box36653_8_gram312_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram312_run16.bind (run row36653Orientation.signs 4 0x5061605165313160))).map Grid.toRows)
private def box36653_8_gram312_run24 : Option (Grid 11) := box36653_8_gram312_run24Rows.map Grid.ofRows
private theorem box36653_8_gram312_run24_eq : (box36653_8_gram312_run16.bind (run row36653Orientation.signs 4 0x5061605165313160)) = box36653_8_gram312_run24 := by decide +kernel

private theorem box36653_8_gram312_run : box36653_8_gram310_right.bind (run row36653Orientation.signs 28 0x50616051653131606520612060a46184a0836453a05260323261548043803210a685a285a365618464536582408153804380318082508150) = box36653_8_gram312_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x50616051653131606520612060a46184a0836453a05260323261548043803210a685a285a365618464536582408153804380318082508150 box36653_8_gram312_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x50616051653131606520612060a46184a0836453a05260323261548043803210a685a285a3656184 box36653_8_gram312_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x50616051653131606520612060a46184a0836453a0526032 box36653_8_gram312_run16_eq (box36653_8_gram312_run24_eq)))

def box36653_8_gram312 : Tree 11 := .close 28 0x50616051653131606520612060a46184a0836453a05260323261548043803210a685a285a365618464536582408153804380318082508150
private theorem box36653_8_gram312_checked : box36653_8_gram312.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram310_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram312_run (by decide +kernel)

def box36653_8_gram310 : Tree 11 := .split 10 0x4051612054a15310a685a1856582825081502150 0 8 (59235188271882) box36653_8_gram311 box36653_8_gram312
private theorem box36653_8_gram310_checked : box36653_8_gram310.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram308_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram310_run box36653_8_gram310_left_eq box36653_8_gram310_right_eq box36653_8_gram311_checked box36653_8_gram312_checked

def box36653_8_gram308 : Tree 11 := .split 2 0xa2858250 0 5 (185463671228634) box36653_8_gram309 box36653_8_gram310
private theorem box36653_8_gram308_checked : box36653_8_gram308.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram307_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram308_run box36653_8_gram308_left_eq box36653_8_gram308_right_eq box36653_8_gram309_checked box36653_8_gram310_checked

private def box36653_8_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram307_right.bind (run row36653Orientation.signs 8 0xa05254a14380a285a185408182508150))).map Grid.toRows)
private def box36653_8_gram313_run0 : Option (Grid 11) := box36653_8_gram313_run0Rows.map Grid.ofRows
private theorem box36653_8_gram313_run0_eq : (box36653_8_gram307_right.bind (run row36653Orientation.signs 8 0xa05254a14380a285a185408182508150)) = box36653_8_gram313_run0 := by decide +kernel

private theorem box36653_8_gram313_run : box36653_8_gram307_right.bind (run row36653Orientation.signs 8 0xa05254a14380a285a185408182508150) = box36653_8_gram313_run0 :=
  box36653_8_gram313_run0_eq

private def box36653_8_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram313_run0 0 0 0 5 (185463671228634) false).map Grid.toRows)
private def box36653_8_gram313_left : Option (Grid 11) := box36653_8_gram313_leftRows.map Grid.ofRows
private theorem box36653_8_gram313_left_eq : splitChild? row36653Orientation.signs box36653_8_gram313_run0 0 0 0 5 (185463671228634) false = box36653_8_gram313_left := by decide +kernel

private def box36653_8_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram313_run0 0 0 0 5 (185463671228634) true).map Grid.toRows)
private def box36653_8_gram313_right : Option (Grid 11) := box36653_8_gram313_rightRows.map Grid.ofRows
private theorem box36653_8_gram313_right_eq : splitChild? row36653Orientation.signs box36653_8_gram313_run0 0 0 0 5 (185463671228634) true = box36653_8_gram313_right := by decide +kernel

private def box36653_8_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram313_left.bind (run row36653Orientation.signs 8 0x6432326142516321432143803240542061204210428660a46184a083605254a1405164a054804380a180a340a685a0856582405154803180825081502150))).map Grid.toRows)
private def box36653_8_gram314_run0 : Option (Grid 11) := box36653_8_gram314_run0Rows.map Grid.ofRows
private theorem box36653_8_gram314_run0_eq : (box36653_8_gram313_left.bind (run row36653Orientation.signs 8 0x6432326142516321432143803240542061204210428660a46184a083605254a1405164a054804380a180a340a685a0856582405154803180825081502150)) = box36653_8_gram314_run0 := by decide +kernel

private def box36653_8_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram314_run0.bind (run row36653Orientation.signs 8 0x6432326142516321432143803240542061204210428660a46184a083605254a1405164a054804380a180a340a685))).map Grid.toRows)
private def box36653_8_gram314_run8 : Option (Grid 11) := box36653_8_gram314_run8Rows.map Grid.ofRows
private theorem box36653_8_gram314_run8_eq : (box36653_8_gram314_run0.bind (run row36653Orientation.signs 8 0x6432326142516321432143803240542061204210428660a46184a083605254a1405164a054804380a180a340a685)) = box36653_8_gram314_run8 := by decide +kernel

private def box36653_8_gram314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram314_run8.bind (run row36653Orientation.signs 8 0x6432326142516321432143803240542061204210428660a46184a0836052))).map Grid.toRows)
private def box36653_8_gram314_run16 : Option (Grid 11) := box36653_8_gram314_run16Rows.map Grid.ofRows
private theorem box36653_8_gram314_run16_eq : (box36653_8_gram314_run8.bind (run row36653Orientation.signs 8 0x6432326142516321432143803240542061204210428660a46184a0836052)) = box36653_8_gram314_run16 := by decide +kernel

private def box36653_8_gram314_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram314_run16.bind (run row36653Orientation.signs 7 0x6432326142516321432143803240))).map Grid.toRows)
private def box36653_8_gram314_run24 : Option (Grid 11) := box36653_8_gram314_run24Rows.map Grid.ofRows
private theorem box36653_8_gram314_run24_eq : (box36653_8_gram314_run16.bind (run row36653Orientation.signs 7 0x6432326142516321432143803240)) = box36653_8_gram314_run24 := by decide +kernel

private theorem box36653_8_gram314_run : box36653_8_gram313_left.bind (run row36653Orientation.signs 31 0x6432326142516321432143803240542061204210428660a46184a083605254a1405164a054804380a180a340a685a0856582405154803180825081502150) = box36653_8_gram314_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x6432326142516321432143803240542061204210428660a46184a083605254a1405164a054804380a180a340a685a0856582405154803180825081502150 box36653_8_gram314_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x6432326142516321432143803240542061204210428660a46184a083605254a1405164a054804380a180a340a685 box36653_8_gram314_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x6432326142516321432143803240542061204210428660a46184a0836052 box36653_8_gram314_run16_eq (box36653_8_gram314_run24_eq)))

def box36653_8_gram314 : Tree 11 := .close 31 0x6432326142516321432143803240542061204210428660a46184a083605254a1405164a054804380a180a340a685a0856582405154803180825081502150
private theorem box36653_8_gram314_checked : box36653_8_gram314.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram313_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram314_run (by decide +kernel)

private def box36653_8_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram313_right.bind (run row36653Orientation.signs 8 0x32616120321060a46184a08331626052405164a0a3406520542061204210428660a461846453605254a140515480438053103210a685a185a08565824081538031808250815021505310))).map Grid.toRows)
private def box36653_8_gram315_run0 : Option (Grid 11) := box36653_8_gram315_run0Rows.map Grid.ofRows
private theorem box36653_8_gram315_run0_eq : (box36653_8_gram313_right.bind (run row36653Orientation.signs 8 0x32616120321060a46184a08331626052405164a0a3406520542061204210428660a461846453605254a140515480438053103210a685a185a08565824081538031808250815021505310)) = box36653_8_gram315_run0 := by decide +kernel

private def box36653_8_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram315_run0.bind (run row36653Orientation.signs 8 0x32616120321060a46184a08331626052405164a0a3406520542061204210428660a461846453605254a140515480438053103210a685a185a085))).map Grid.toRows)
private def box36653_8_gram315_run8 : Option (Grid 11) := box36653_8_gram315_run8Rows.map Grid.ofRows
private theorem box36653_8_gram315_run8_eq : (box36653_8_gram315_run0.bind (run row36653Orientation.signs 8 0x32616120321060a46184a08331626052405164a0a3406520542061204210428660a461846453605254a140515480438053103210a685a185a085)) = box36653_8_gram315_run8 := by decide +kernel

private def box36653_8_gram315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram315_run8.bind (run row36653Orientation.signs 8 0x32616120321060a46184a08331626052405164a0a3406520542061204210428660a461846453605254a1))).map Grid.toRows)
private def box36653_8_gram315_run16 : Option (Grid 11) := box36653_8_gram315_run16Rows.map Grid.ofRows
private theorem box36653_8_gram315_run16_eq : (box36653_8_gram315_run8.bind (run row36653Orientation.signs 8 0x32616120321060a46184a08331626052405164a0a3406520542061204210428660a461846453605254a1)) = box36653_8_gram315_run16 := by decide +kernel

private def box36653_8_gram315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram315_run16.bind (run row36653Orientation.signs 8 0x32616120321060a46184a08331626052405164a0a34065205420))).map Grid.toRows)
private def box36653_8_gram315_run24 : Option (Grid 11) := box36653_8_gram315_run24Rows.map Grid.ofRows
private theorem box36653_8_gram315_run24_eq : (box36653_8_gram315_run16.bind (run row36653Orientation.signs 8 0x32616120321060a46184a08331626052405164a0a34065205420)) = box36653_8_gram315_run24 := by decide +kernel

private def box36653_8_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram315_run24.bind (run row36653Orientation.signs 5 0x32616120321060a46184))).map Grid.toRows)
private def box36653_8_gram315_run32 : Option (Grid 11) := box36653_8_gram315_run32Rows.map Grid.ofRows
private theorem box36653_8_gram315_run32_eq : (box36653_8_gram315_run24.bind (run row36653Orientation.signs 5 0x32616120321060a46184)) = box36653_8_gram315_run32 := by decide +kernel

private theorem box36653_8_gram315_run : box36653_8_gram313_right.bind (run row36653Orientation.signs 37 0x32616120321060a46184a08331626052405164a0a3406520542061204210428660a461846453605254a140515480438053103210a685a185a08565824081538031808250815021505310) = box36653_8_gram315_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x32616120321060a46184a08331626052405164a0a3406520542061204210428660a461846453605254a140515480438053103210a685a185a08565824081538031808250815021505310 box36653_8_gram315_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x32616120321060a46184a08331626052405164a0a3406520542061204210428660a461846453605254a140515480438053103210a685a185a085 box36653_8_gram315_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x32616120321060a46184a08331626052405164a0a3406520542061204210428660a461846453605254a1 box36653_8_gram315_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x32616120321060a46184a08331626052405164a0a34065205420 box36653_8_gram315_run24_eq (box36653_8_gram315_run32_eq))))

def box36653_8_gram315 : Tree 11 := .close 37 0x32616120321060a46184a08331626052405164a0a3406520542061204210428660a461846453605254a140515480438053103210a685a185a08565824081538031808250815021505310
private theorem box36653_8_gram315_checked : box36653_8_gram315.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram313_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram315_run (by decide +kernel)

def box36653_8_gram313 : Tree 11 := .split 8 0xa05254a14380a285a185408182508150 0 5 (185463671228634) box36653_8_gram314 box36653_8_gram315
private theorem box36653_8_gram313_checked : box36653_8_gram313.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram307_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram313_run box36653_8_gram313_left_eq box36653_8_gram313_right_eq box36653_8_gram314_checked box36653_8_gram315_checked

def box36653_8_gram307 : Tree 11 := .split 2 0x31808150 5 8 (-71858036567558) box36653_8_gram308 box36653_8_gram313
private theorem box36653_8_gram307_checked : box36653_8_gram307.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram306_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram307_run box36653_8_gram307_left_eq box36653_8_gram307_right_eq box36653_8_gram308_checked box36653_8_gram313_checked

private theorem box36653_8_gram316_run : box36653_8_gram306_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram306_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram306_right

private def box36653_8_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram306_right 0 0 5 8 (-71858036567558) false).map Grid.toRows)
private def box36653_8_gram316_left : Option (Grid 11) := box36653_8_gram316_leftRows.map Grid.ofRows
private theorem box36653_8_gram316_left_eq : splitChild? row36653Orientation.signs box36653_8_gram306_right 0 0 5 8 (-71858036567558) false = box36653_8_gram316_left := by decide +kernel

private def box36653_8_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram306_right 0 0 5 8 (-71858036567558) true).map Grid.toRows)
private def box36653_8_gram316_right : Option (Grid 11) := box36653_8_gram316_rightRows.map Grid.ofRows
private theorem box36653_8_gram316_right_eq : splitChild? row36653Orientation.signs box36653_8_gram306_right 0 0 5 8 (-71858036567558) true = box36653_8_gram316_right := by decide +kernel

private theorem box36653_8_gram317_run : box36653_8_gram316_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram316_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram316_left

private def box36653_8_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram316_left 0 0 0 5 (185463671228634) false).map Grid.toRows)
private def box36653_8_gram317_left : Option (Grid 11) := box36653_8_gram317_leftRows.map Grid.ofRows
private theorem box36653_8_gram317_left_eq : splitChild? row36653Orientation.signs box36653_8_gram316_left 0 0 0 5 (185463671228634) false = box36653_8_gram317_left := by decide +kernel

private def box36653_8_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram316_left 0 0 0 5 (185463671228634) true).map Grid.toRows)
private def box36653_8_gram317_right : Option (Grid 11) := box36653_8_gram317_rightRows.map Grid.ofRows
private theorem box36653_8_gram317_right_eq : splitChild? row36653Orientation.signs box36653_8_gram316_left 0 0 0 5 (185463671228634) true = box36653_8_gram317_right := by decide +kernel

private def box36653_8_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram317_left.bind (run row36653Orientation.signs 8 0x612042106032405154a153103210a185318081502150))).map Grid.toRows)
private def box36653_8_gram318_run0 : Option (Grid 11) := box36653_8_gram318_run0Rows.map Grid.ofRows
private theorem box36653_8_gram318_run0_eq : (box36653_8_gram317_left.bind (run row36653Orientation.signs 8 0x612042106032405154a153103210a185318081502150)) = box36653_8_gram318_run0 := by decide +kernel

private def box36653_8_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram318_run0.bind (run row36653Orientation.signs 3 0x612042106032))).map Grid.toRows)
private def box36653_8_gram318_run8 : Option (Grid 11) := box36653_8_gram318_run8Rows.map Grid.ofRows
private theorem box36653_8_gram318_run8_eq : (box36653_8_gram318_run0.bind (run row36653Orientation.signs 3 0x612042106032)) = box36653_8_gram318_run8 := by decide +kernel

private theorem box36653_8_gram318_run : box36653_8_gram317_left.bind (run row36653Orientation.signs 11 0x612042106032405154a153103210a185318081502150) = box36653_8_gram318_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x612042106032405154a153103210a185318081502150 box36653_8_gram318_run0_eq (box36653_8_gram318_run8_eq)

private def box36653_8_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram318_run8 0 0 0 8 (84480884863232) false).map Grid.toRows)
private def box36653_8_gram318_left : Option (Grid 11) := box36653_8_gram318_leftRows.map Grid.ofRows
private theorem box36653_8_gram318_left_eq : splitChild? row36653Orientation.signs box36653_8_gram318_run8 0 0 0 8 (84480884863232) false = box36653_8_gram318_left := by decide +kernel

private def box36653_8_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram318_run8 0 0 0 8 (84480884863232) true).map Grid.toRows)
private def box36653_8_gram318_right : Option (Grid 11) := box36653_8_gram318_rightRows.map Grid.ofRows
private theorem box36653_8_gram318_right_eq : splitChild? row36653Orientation.signs box36653_8_gram318_run8 0 0 0 8 (84480884863232) true = box36653_8_gram318_right := by decide +kernel

private def box36653_8_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram318_left.bind (run row36653Orientation.signs 8 0x321021633162615232414380321043a64286a685618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_8_gram319_run0 : Option (Grid 11) := box36653_8_gram319_run0Rows.map Grid.ofRows
private theorem box36653_8_gram319_run0_eq : (box36653_8_gram318_left.bind (run row36653Orientation.signs 8 0x321021633162615232414380321043a64286a685618464536582408153804380318082508150)) = box36653_8_gram319_run0 := by decide +kernel

private def box36653_8_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram319_run0.bind (run row36653Orientation.signs 8 0x321021633162615232414380321043a64286a6856184))).map Grid.toRows)
private def box36653_8_gram319_run8 : Option (Grid 11) := box36653_8_gram319_run8Rows.map Grid.ofRows
private theorem box36653_8_gram319_run8_eq : (box36653_8_gram319_run0.bind (run row36653Orientation.signs 8 0x321021633162615232414380321043a64286a6856184)) = box36653_8_gram319_run8 := by decide +kernel

private def box36653_8_gram319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram319_run8.bind (run row36653Orientation.signs 3 0x321021633162))).map Grid.toRows)
private def box36653_8_gram319_run16 : Option (Grid 11) := box36653_8_gram319_run16Rows.map Grid.ofRows
private theorem box36653_8_gram319_run16_eq : (box36653_8_gram319_run8.bind (run row36653Orientation.signs 3 0x321021633162)) = box36653_8_gram319_run16 := by decide +kernel

private theorem box36653_8_gram319_run : box36653_8_gram318_left.bind (run row36653Orientation.signs 19 0x321021633162615232414380321043a64286a685618464536582408153804380318082508150) = box36653_8_gram319_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x321021633162615232414380321043a64286a685618464536582408153804380318082508150 box36653_8_gram319_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x321021633162615232414380321043a64286a6856184 box36653_8_gram319_run8_eq (box36653_8_gram319_run16_eq))

def box36653_8_gram319 : Tree 11 := .close 19 0x321021633162615232414380321043a64286a685618464536582408153804380318082508150
private theorem box36653_8_gram319_checked : box36653_8_gram319.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram318_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram319_run (by decide +kernel)

private def box36653_8_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram318_right.bind (run row36653Orientation.signs 8 0x3241432143803120321040a64286218681a561a5a68531656184a0836453a6436582a052a342a1426032326182415431423154804380321053a84286a285a384618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_8_gram320_run0 : Option (Grid 11) := box36653_8_gram320_run0Rows.map Grid.ofRows
private theorem box36653_8_gram320_run0_eq : (box36653_8_gram318_right.bind (run row36653Orientation.signs 8 0x3241432143803120321040a64286218681a561a5a68531656184a0836453a6436582a052a342a1426032326182415431423154804380321053a84286a285a384618464536582408153804380318082508150)) = box36653_8_gram320_run0 := by decide +kernel

private def box36653_8_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram320_run0.bind (run row36653Orientation.signs 8 0x3241432143803120321040a64286218681a561a5a68531656184a0836453a6436582a052a342a1426032326182415431423154804380321053a84286a285a3846184))).map Grid.toRows)
private def box36653_8_gram320_run8 : Option (Grid 11) := box36653_8_gram320_run8Rows.map Grid.ofRows
private theorem box36653_8_gram320_run8_eq : (box36653_8_gram320_run0.bind (run row36653Orientation.signs 8 0x3241432143803120321040a64286218681a561a5a68531656184a0836453a6436582a052a342a1426032326182415431423154804380321053a84286a285a3846184)) = box36653_8_gram320_run8 := by decide +kernel

private def box36653_8_gram320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram320_run8.bind (run row36653Orientation.signs 8 0x3241432143803120321040a64286218681a561a5a68531656184a0836453a6436582a052a342a14260323261824154314231))).map Grid.toRows)
private def box36653_8_gram320_run16 : Option (Grid 11) := box36653_8_gram320_run16Rows.map Grid.ofRows
private theorem box36653_8_gram320_run16_eq : (box36653_8_gram320_run8.bind (run row36653Orientation.signs 8 0x3241432143803120321040a64286218681a561a5a68531656184a0836453a6436582a052a342a14260323261824154314231)) = box36653_8_gram320_run16 := by decide +kernel

private def box36653_8_gram320_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram320_run16.bind (run row36653Orientation.signs 8 0x3241432143803120321040a64286218681a561a5a68531656184a0836453a6436582))).map Grid.toRows)
private def box36653_8_gram320_run24 : Option (Grid 11) := box36653_8_gram320_run24Rows.map Grid.ofRows
private theorem box36653_8_gram320_run24_eq : (box36653_8_gram320_run16.bind (run row36653Orientation.signs 8 0x3241432143803120321040a64286218681a561a5a68531656184a0836453a6436582)) = box36653_8_gram320_run24 := by decide +kernel

private def box36653_8_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram320_run24.bind (run row36653Orientation.signs 8 0x3241432143803120321040a64286218681a5))).map Grid.toRows)
private def box36653_8_gram320_run32 : Option (Grid 11) := box36653_8_gram320_run32Rows.map Grid.ofRows
private theorem box36653_8_gram320_run32_eq : (box36653_8_gram320_run24.bind (run row36653Orientation.signs 8 0x3241432143803120321040a64286218681a5)) = box36653_8_gram320_run32 := by decide +kernel

private def box36653_8_gram320_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram320_run32.bind (run row36653Orientation.signs 1 0x3241))).map Grid.toRows)
private def box36653_8_gram320_run40 : Option (Grid 11) := box36653_8_gram320_run40Rows.map Grid.ofRows
private theorem box36653_8_gram320_run40_eq : (box36653_8_gram320_run32.bind (run row36653Orientation.signs 1 0x3241)) = box36653_8_gram320_run40 := by decide +kernel

private theorem box36653_8_gram320_run : box36653_8_gram318_right.bind (run row36653Orientation.signs 41 0x3241432143803120321040a64286218681a561a5a68531656184a0836453a6436582a052a342a1426032326182415431423154804380321053a84286a285a384618464536582408153804380318082508150) = box36653_8_gram320_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x3241432143803120321040a64286218681a561a5a68531656184a0836453a6436582a052a342a1426032326182415431423154804380321053a84286a285a384618464536582408153804380318082508150 box36653_8_gram320_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x3241432143803120321040a64286218681a561a5a68531656184a0836453a6436582a052a342a1426032326182415431423154804380321053a84286a285a3846184 box36653_8_gram320_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x3241432143803120321040a64286218681a561a5a68531656184a0836453a6436582a052a342a14260323261824154314231 box36653_8_gram320_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x3241432143803120321040a64286218681a561a5a68531656184a0836453a6436582 box36653_8_gram320_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x3241432143803120321040a64286218681a5 box36653_8_gram320_run32_eq (box36653_8_gram320_run40_eq)))))

def box36653_8_gram320 : Tree 11 := .close 41 0x3241432143803120321040a64286218681a561a5a68531656184a0836453a6436582a052a342a1426032326182415431423154804380321053a84286a285a384618464536582408153804380318082508150
private theorem box36653_8_gram320_checked : box36653_8_gram320.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram318_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram320_run (by decide +kernel)

def box36653_8_gram318 : Tree 11 := .split 11 0x612042106032405154a153103210a185318081502150 0 8 (84480884863232) box36653_8_gram319 box36653_8_gram320
private theorem box36653_8_gram318_checked : box36653_8_gram318.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram317_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram318_run box36653_8_gram318_left_eq box36653_8_gram318_right_eq box36653_8_gram319_checked box36653_8_gram320_checked

private def box36653_8_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram317_right.bind (run row36653Orientation.signs 8 0x612042106032405153103210318081502150))).map Grid.toRows)
private def box36653_8_gram321_run0 : Option (Grid 11) := box36653_8_gram321_run0Rows.map Grid.ofRows
private theorem box36653_8_gram321_run0_eq : (box36653_8_gram317_right.bind (run row36653Orientation.signs 8 0x612042106032405153103210318081502150)) = box36653_8_gram321_run0 := by decide +kernel

private def box36653_8_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram321_run0.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_8_gram321_run8 : Option (Grid 11) := box36653_8_gram321_run8Rows.map Grid.ofRows
private theorem box36653_8_gram321_run8_eq : (box36653_8_gram321_run0.bind (run row36653Orientation.signs 1 0x6120)) = box36653_8_gram321_run8 := by decide +kernel

private theorem box36653_8_gram321_run : box36653_8_gram317_right.bind (run row36653Orientation.signs 9 0x612042106032405153103210318081502150) = box36653_8_gram321_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x612042106032405153103210318081502150 box36653_8_gram321_run0_eq (box36653_8_gram321_run8_eq)

private def box36653_8_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram321_run8 0 0 0 8 (84480884863232) false).map Grid.toRows)
private def box36653_8_gram321_left : Option (Grid 11) := box36653_8_gram321_leftRows.map Grid.ofRows
private theorem box36653_8_gram321_left_eq : splitChild? row36653Orientation.signs box36653_8_gram321_run8 0 0 0 8 (84480884863232) false = box36653_8_gram321_left := by decide +kernel

private def box36653_8_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram321_run8 0 0 0 8 (84480884863232) true).map Grid.toRows)
private def box36653_8_gram321_right : Option (Grid 11) := box36653_8_gram321_rightRows.map Grid.ofRows
private theorem box36653_8_gram321_right_eq : splitChild? row36653Orientation.signs box36653_8_gram321_run8 0 0 0 8 (84480884863232) true = box36653_8_gram321_right := by decide +kernel

private def box36653_8_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram321_left.bind (run row36653Orientation.signs 8 0x10844083816261323261432132608230612031204286603232618241643142866184643142316120618464536032548043803210658240815380318082508150))).map Grid.toRows)
private def box36653_8_gram322_run0 : Option (Grid 11) := box36653_8_gram322_run0Rows.map Grid.ofRows
private theorem box36653_8_gram322_run0_eq : (box36653_8_gram321_left.bind (run row36653Orientation.signs 8 0x10844083816261323261432132608230612031204286603232618241643142866184643142316120618464536032548043803210658240815380318082508150)) = box36653_8_gram322_run0 := by decide +kernel

private def box36653_8_gram322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram322_run0.bind (run row36653Orientation.signs 8 0x108440838162613232614321326082306120312042866032326182416431428661846431423161206184645360325480))).map Grid.toRows)
private def box36653_8_gram322_run8 : Option (Grid 11) := box36653_8_gram322_run8Rows.map Grid.ofRows
private theorem box36653_8_gram322_run8_eq : (box36653_8_gram322_run0.bind (run row36653Orientation.signs 8 0x108440838162613232614321326082306120312042866032326182416431428661846431423161206184645360325480)) = box36653_8_gram322_run8 := by decide +kernel

private def box36653_8_gram322_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram322_run8.bind (run row36653Orientation.signs 8 0x1084408381626132326143213260823061203120428660323261824164314286))).map Grid.toRows)
private def box36653_8_gram322_run16 : Option (Grid 11) := box36653_8_gram322_run16Rows.map Grid.ofRows
private theorem box36653_8_gram322_run16_eq : (box36653_8_gram322_run8.bind (run row36653Orientation.signs 8 0x1084408381626132326143213260823061203120428660323261824164314286)) = box36653_8_gram322_run16 := by decide +kernel

private def box36653_8_gram322_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram322_run16.bind (run row36653Orientation.signs 8 0x10844083816261323261432132608230))).map Grid.toRows)
private def box36653_8_gram322_run24 : Option (Grid 11) := box36653_8_gram322_run24Rows.map Grid.ofRows
private theorem box36653_8_gram322_run24_eq : (box36653_8_gram322_run16.bind (run row36653Orientation.signs 8 0x10844083816261323261432132608230)) = box36653_8_gram322_run24 := by decide +kernel

private theorem box36653_8_gram322_run : box36653_8_gram321_left.bind (run row36653Orientation.signs 32 0x10844083816261323261432132608230612031204286603232618241643142866184643142316120618464536032548043803210658240815380318082508150) = box36653_8_gram322_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x10844083816261323261432132608230612031204286603232618241643142866184643142316120618464536032548043803210658240815380318082508150 box36653_8_gram322_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x108440838162613232614321326082306120312042866032326182416431428661846431423161206184645360325480 box36653_8_gram322_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x1084408381626132326143213260823061203120428660323261824164314286 box36653_8_gram322_run16_eq (box36653_8_gram322_run24_eq)))

def box36653_8_gram322 : Tree 11 := .close 32 0x10844083816261323261432132608230612031204286603232618241643142866184643142316120618464536032548043803210658240815380318082508150
private theorem box36653_8_gram322_checked : box36653_8_gram322.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram321_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram322_run (by decide +kernel)

private def box36653_8_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram321_right.bind (run row36653Orientation.signs 8 0x504140835463658282414321428664314231538043805310321061846483405154804380318082508150))).map Grid.toRows)
private def box36653_8_gram323_run0 : Option (Grid 11) := box36653_8_gram323_run0Rows.map Grid.ofRows
private theorem box36653_8_gram323_run0_eq : (box36653_8_gram321_right.bind (run row36653Orientation.signs 8 0x504140835463658282414321428664314231538043805310321061846483405154804380318082508150)) = box36653_8_gram323_run0 := by decide +kernel

private def box36653_8_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram323_run0.bind (run row36653Orientation.signs 8 0x5041408354636582824143214286643142315380438053103210))).map Grid.toRows)
private def box36653_8_gram323_run8 : Option (Grid 11) := box36653_8_gram323_run8Rows.map Grid.ofRows
private theorem box36653_8_gram323_run8_eq : (box36653_8_gram323_run0.bind (run row36653Orientation.signs 8 0x5041408354636582824143214286643142315380438053103210)) = box36653_8_gram323_run8 := by decide +kernel

private def box36653_8_gram323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram323_run8.bind (run row36653Orientation.signs 5 0x50414083546365828241))).map Grid.toRows)
private def box36653_8_gram323_run16 : Option (Grid 11) := box36653_8_gram323_run16Rows.map Grid.ofRows
private theorem box36653_8_gram323_run16_eq : (box36653_8_gram323_run8.bind (run row36653Orientation.signs 5 0x50414083546365828241)) = box36653_8_gram323_run16 := by decide +kernel

private theorem box36653_8_gram323_run : box36653_8_gram321_right.bind (run row36653Orientation.signs 21 0x504140835463658282414321428664314231538043805310321061846483405154804380318082508150) = box36653_8_gram323_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x504140835463658282414321428664314231538043805310321061846483405154804380318082508150 box36653_8_gram323_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x5041408354636582824143214286643142315380438053103210 box36653_8_gram323_run8_eq (box36653_8_gram323_run16_eq))

def box36653_8_gram323 : Tree 11 := .close 21 0x504140835463658282414321428664314231538043805310321061846483405154804380318082508150
private theorem box36653_8_gram323_checked : box36653_8_gram323.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram321_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram323_run (by decide +kernel)

def box36653_8_gram321 : Tree 11 := .split 9 0x612042106032405153103210318081502150 0 8 (84480884863232) box36653_8_gram322 box36653_8_gram323
private theorem box36653_8_gram321_checked : box36653_8_gram321.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram317_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram321_run box36653_8_gram321_left_eq box36653_8_gram321_right_eq box36653_8_gram322_checked box36653_8_gram323_checked

def box36653_8_gram317 : Tree 11 := .split 0 0x0 0 5 (185463671228634) box36653_8_gram318 box36653_8_gram321
private theorem box36653_8_gram317_checked : box36653_8_gram317.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram316_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram317_run box36653_8_gram317_left_eq box36653_8_gram317_right_eq box36653_8_gram318_checked box36653_8_gram321_checked

private def box36653_8_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram316_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_8_gram324_run0 : Option (Grid 11) := box36653_8_gram324_run0Rows.map Grid.ofRows
private theorem box36653_8_gram324_run0_eq : (box36653_8_gram316_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_8_gram324_run0 := by decide +kernel

private theorem box36653_8_gram324_run : box36653_8_gram316_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_8_gram324_run0 :=
  box36653_8_gram324_run0_eq

private def box36653_8_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram324_run0 0 0 0 5 (185463671228634) false).map Grid.toRows)
private def box36653_8_gram324_left : Option (Grid 11) := box36653_8_gram324_leftRows.map Grid.ofRows
private theorem box36653_8_gram324_left_eq : splitChild? row36653Orientation.signs box36653_8_gram324_run0 0 0 0 5 (185463671228634) false = box36653_8_gram324_left := by decide +kernel

private def box36653_8_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram324_run0 0 0 0 5 (185463671228634) true).map Grid.toRows)
private def box36653_8_gram324_right : Option (Grid 11) := box36653_8_gram324_rightRows.map Grid.ofRows
private theorem box36653_8_gram324_right_eq : splitChild? row36653Orientation.signs box36653_8_gram324_run0 0 0 0 5 (185463671228634) true = box36653_8_gram324_right := by decide +kernel

private def box36653_8_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram324_left.bind (run row36653Orientation.signs 8 0x43214380324042303120428682533261405164a053a86184a083546354a164a0a380a18053a8a083a3406120a085a05260524380a685a2856582408153803180825081502150))).map Grid.toRows)
private def box36653_8_gram325_run0 : Option (Grid 11) := box36653_8_gram325_run0Rows.map Grid.ofRows
private theorem box36653_8_gram325_run0_eq : (box36653_8_gram324_left.bind (run row36653Orientation.signs 8 0x43214380324042303120428682533261405164a053a86184a083546354a164a0a380a18053a8a083a3406120a085a05260524380a685a2856582408153803180825081502150)) = box36653_8_gram325_run0 := by decide +kernel

private def box36653_8_gram325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram325_run0.bind (run row36653Orientation.signs 8 0x43214380324042303120428682533261405164a053a86184a083546354a164a0a380a18053a8a083a3406120a085a05260524380a685))).map Grid.toRows)
private def box36653_8_gram325_run8 : Option (Grid 11) := box36653_8_gram325_run8Rows.map Grid.ofRows
private theorem box36653_8_gram325_run8_eq : (box36653_8_gram325_run0.bind (run row36653Orientation.signs 8 0x43214380324042303120428682533261405164a053a86184a083546354a164a0a380a18053a8a083a3406120a085a05260524380a685)) = box36653_8_gram325_run8 := by decide +kernel

private def box36653_8_gram325_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram325_run8.bind (run row36653Orientation.signs 8 0x43214380324042303120428682533261405164a053a86184a083546354a164a0a380a18053a8))).map Grid.toRows)
private def box36653_8_gram325_run16 : Option (Grid 11) := box36653_8_gram325_run16Rows.map Grid.ofRows
private theorem box36653_8_gram325_run16_eq : (box36653_8_gram325_run8.bind (run row36653Orientation.signs 8 0x43214380324042303120428682533261405164a053a86184a083546354a164a0a380a18053a8)) = box36653_8_gram325_run16 := by decide +kernel

private def box36653_8_gram325_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram325_run16.bind (run row36653Orientation.signs 8 0x43214380324042303120428682533261405164a053a8))).map Grid.toRows)
private def box36653_8_gram325_run24 : Option (Grid 11) := box36653_8_gram325_run24Rows.map Grid.ofRows
private theorem box36653_8_gram325_run24_eq : (box36653_8_gram325_run16.bind (run row36653Orientation.signs 8 0x43214380324042303120428682533261405164a053a8)) = box36653_8_gram325_run24 := by decide +kernel

private def box36653_8_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram325_run24.bind (run row36653Orientation.signs 3 0x432143803240))).map Grid.toRows)
private def box36653_8_gram325_run32 : Option (Grid 11) := box36653_8_gram325_run32Rows.map Grid.ofRows
private theorem box36653_8_gram325_run32_eq : (box36653_8_gram325_run24.bind (run row36653Orientation.signs 3 0x432143803240)) = box36653_8_gram325_run32 := by decide +kernel

private theorem box36653_8_gram325_run : box36653_8_gram324_left.bind (run row36653Orientation.signs 35 0x43214380324042303120428682533261405164a053a86184a083546354a164a0a380a18053a8a083a3406120a085a05260524380a685a2856582408153803180825081502150) = box36653_8_gram325_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x43214380324042303120428682533261405164a053a86184a083546354a164a0a380a18053a8a083a3406120a085a05260524380a685a2856582408153803180825081502150 box36653_8_gram325_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x43214380324042303120428682533261405164a053a86184a083546354a164a0a380a18053a8a083a3406120a085a05260524380a685 box36653_8_gram325_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x43214380324042303120428682533261405164a053a86184a083546354a164a0a380a18053a8 box36653_8_gram325_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x43214380324042303120428682533261405164a053a8 box36653_8_gram325_run24_eq (box36653_8_gram325_run32_eq))))

def box36653_8_gram325 : Tree 11 := .close 35 0x43214380324042303120428682533261405164a053a86184a083546354a164a0a380a18053a8a083a3406120a085a05260524380a685a2856582408153803180825081502150
private theorem box36653_8_gram325_checked : box36653_8_gram325.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram324_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram325_run (by decide +kernel)

private def box36653_8_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram324_right.bind (run row36653Orientation.signs 6 0x54a14210a185408181502150))).map Grid.toRows)
private def box36653_8_gram326_run0 : Option (Grid 11) := box36653_8_gram326_run0Rows.map Grid.ofRows
private theorem box36653_8_gram326_run0_eq : (box36653_8_gram324_right.bind (run row36653Orientation.signs 6 0x54a14210a185408181502150)) = box36653_8_gram326_run0 := by decide +kernel

private theorem box36653_8_gram326_run : box36653_8_gram324_right.bind (run row36653Orientation.signs 6 0x54a14210a185408181502150) = box36653_8_gram326_run0 :=
  box36653_8_gram326_run0_eq

private def box36653_8_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram326_run0 0 0 0 8 (84480884863232) false).map Grid.toRows)
private def box36653_8_gram326_left : Option (Grid 11) := box36653_8_gram326_leftRows.map Grid.ofRows
private theorem box36653_8_gram326_left_eq : splitChild? row36653Orientation.signs box36653_8_gram326_run0 0 0 0 8 (84480884863232) false = box36653_8_gram326_left := by decide +kernel

private def box36653_8_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram326_run0 0 0 0 8 (84480884863232) true).map Grid.toRows)
private def box36653_8_gram326_right : Option (Grid 11) := box36653_8_gram326_rightRows.map Grid.ofRows
private theorem box36653_8_gram326_right_eq : splitChild? row36653Orientation.signs box36653_8_gram326_run0 0 0 0 8 (84480884863232) true = box36653_8_gram326_right := by decide +kernel

private def box36653_8_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram326_left.bind (run row36653Orientation.signs 8 0x421040a6428621a5a685a285645382536582a052a142603232614051a2418241423143806120421032104286a285a1856184546364536582408153804380318082508150))).map Grid.toRows)
private def box36653_8_gram327_run0 : Option (Grid 11) := box36653_8_gram327_run0Rows.map Grid.ofRows
private theorem box36653_8_gram327_run0_eq : (box36653_8_gram326_left.bind (run row36653Orientation.signs 8 0x421040a6428621a5a685a285645382536582a052a142603232614051a2418241423143806120421032104286a285a1856184546364536582408153804380318082508150)) = box36653_8_gram327_run0 := by decide +kernel

private def box36653_8_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram327_run0.bind (run row36653Orientation.signs 8 0x421040a6428621a5a685a285645382536582a052a142603232614051a2418241423143806120421032104286a285a18561845463))).map Grid.toRows)
private def box36653_8_gram327_run8 : Option (Grid 11) := box36653_8_gram327_run8Rows.map Grid.ofRows
private theorem box36653_8_gram327_run8_eq : (box36653_8_gram327_run0.bind (run row36653Orientation.signs 8 0x421040a6428621a5a685a285645382536582a052a142603232614051a2418241423143806120421032104286a285a18561845463)) = box36653_8_gram327_run8 := by decide +kernel

private def box36653_8_gram327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram327_run8.bind (run row36653Orientation.signs 8 0x421040a6428621a5a685a285645382536582a052a142603232614051a241824142314380))).map Grid.toRows)
private def box36653_8_gram327_run16 : Option (Grid 11) := box36653_8_gram327_run16Rows.map Grid.ofRows
private theorem box36653_8_gram327_run16_eq : (box36653_8_gram327_run8.bind (run row36653Orientation.signs 8 0x421040a6428621a5a685a285645382536582a052a142603232614051a241824142314380)) = box36653_8_gram327_run16 := by decide +kernel

private def box36653_8_gram327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram327_run16.bind (run row36653Orientation.signs 8 0x421040a6428621a5a685a285645382536582a052))).map Grid.toRows)
private def box36653_8_gram327_run24 : Option (Grid 11) := box36653_8_gram327_run24Rows.map Grid.ofRows
private theorem box36653_8_gram327_run24_eq : (box36653_8_gram327_run16.bind (run row36653Orientation.signs 8 0x421040a6428621a5a685a285645382536582a052)) = box36653_8_gram327_run24 := by decide +kernel

private def box36653_8_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram327_run24.bind (run row36653Orientation.signs 2 0x421040a6))).map Grid.toRows)
private def box36653_8_gram327_run32 : Option (Grid 11) := box36653_8_gram327_run32Rows.map Grid.ofRows
private theorem box36653_8_gram327_run32_eq : (box36653_8_gram327_run24.bind (run row36653Orientation.signs 2 0x421040a6)) = box36653_8_gram327_run32 := by decide +kernel

private theorem box36653_8_gram327_run : box36653_8_gram326_left.bind (run row36653Orientation.signs 34 0x421040a6428621a5a685a285645382536582a052a142603232614051a2418241423143806120421032104286a285a1856184546364536582408153804380318082508150) = box36653_8_gram327_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x421040a6428621a5a685a285645382536582a052a142603232614051a2418241423143806120421032104286a285a1856184546364536582408153804380318082508150 box36653_8_gram327_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x421040a6428621a5a685a285645382536582a052a142603232614051a2418241423143806120421032104286a285a18561845463 box36653_8_gram327_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x421040a6428621a5a685a285645382536582a052a142603232614051a241824142314380 box36653_8_gram327_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x421040a6428621a5a685a285645382536582a052 box36653_8_gram327_run24_eq (box36653_8_gram327_run32_eq))))

def box36653_8_gram327 : Tree 11 := .close 34 0x421040a6428621a5a685a285645382536582a052a142603232614051a2418241423143806120421032104286a285a1856184546364536582408153804380318082508150
private theorem box36653_8_gram327_checked : box36653_8_gram327.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram326_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram327_run (by decide +kernel)

private def box36653_8_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram326_right.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a2856184645382536582a14282413241423143804286a28564536582408153804380318082508150))).map Grid.toRows)
private def box36653_8_gram328_run0 : Option (Grid 11) := box36653_8_gram328_run0Rows.map Grid.ofRows
private theorem box36653_8_gram328_run0_eq : (box36653_8_gram326_right.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a2856184645382536582a14282413241423143804286a28564536582408153804380318082508150)) = box36653_8_gram328_run0 := by decide +kernel

private def box36653_8_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram328_run0.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a2856184645382536582a14282413241423143804286a285))).map Grid.toRows)
private def box36653_8_gram328_run8 : Option (Grid 11) := box36653_8_gram328_run8Rows.map Grid.ofRows
private theorem box36653_8_gram328_run8_eq : (box36653_8_gram328_run0.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a2856184645382536582a14282413241423143804286a285)) = box36653_8_gram328_run8 := by decide +kernel

private def box36653_8_gram328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram328_run8.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253))).map Grid.toRows)
private def box36653_8_gram328_run16 : Option (Grid 11) := box36653_8_gram328_run16Rows.map Grid.ofRows
private theorem box36653_8_gram328_run16_eq : (box36653_8_gram328_run8.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253)) = box36653_8_gram328_run16 := by decide +kernel

private def box36653_8_gram328_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram328_run16.bind (run row36653Orientation.signs 1 0x2186))).map Grid.toRows)
private def box36653_8_gram328_run24 : Option (Grid 11) := box36653_8_gram328_run24Rows.map Grid.ofRows
private theorem box36653_8_gram328_run24_eq : (box36653_8_gram328_run16.bind (run row36653Orientation.signs 1 0x2186)) = box36653_8_gram328_run24 := by decide +kernel

private theorem box36653_8_gram328_run : box36653_8_gram326_right.bind (run row36653Orientation.signs 25 0x218681a561a521a5a685a2856184645382536582a14282413241423143804286a28564536582408153804380318082508150) = box36653_8_gram328_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x218681a561a521a5a685a2856184645382536582a14282413241423143804286a28564536582408153804380318082508150 box36653_8_gram328_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x218681a561a521a5a685a2856184645382536582a14282413241423143804286a285 box36653_8_gram328_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x218681a561a521a5a685a285618464538253 box36653_8_gram328_run16_eq (box36653_8_gram328_run24_eq)))

def box36653_8_gram328 : Tree 11 := .close 25 0x218681a561a521a5a685a2856184645382536582a14282413241423143804286a28564536582408153804380318082508150
private theorem box36653_8_gram328_checked : box36653_8_gram328.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram326_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram328_run (by decide +kernel)

def box36653_8_gram326 : Tree 11 := .split 6 0x54a14210a185408181502150 0 8 (84480884863232) box36653_8_gram327 box36653_8_gram328
private theorem box36653_8_gram326_checked : box36653_8_gram326.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram324_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram326_run box36653_8_gram326_left_eq box36653_8_gram326_right_eq box36653_8_gram327_checked box36653_8_gram328_checked

def box36653_8_gram324 : Tree 11 := .split 3 0x531031808150 0 5 (185463671228634) box36653_8_gram325 box36653_8_gram326
private theorem box36653_8_gram324_checked : box36653_8_gram324.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram316_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram324_run box36653_8_gram324_left_eq box36653_8_gram324_right_eq box36653_8_gram325_checked box36653_8_gram326_checked

def box36653_8_gram316 : Tree 11 := .split 0 0x0 5 8 (-71858036567558) box36653_8_gram317 box36653_8_gram324
private theorem box36653_8_gram316_checked : box36653_8_gram316.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram306_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram316_run box36653_8_gram316_left_eq box36653_8_gram316_right_eq box36653_8_gram317_checked box36653_8_gram324_checked

def box36653_8_gram306 : Tree 11 := .split 0 0x0 0 8 (71858036567557) box36653_8_gram307 box36653_8_gram316
private theorem box36653_8_gram306_checked : box36653_8_gram306.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram292_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram306_run box36653_8_gram306_left_eq box36653_8_gram306_right_eq box36653_8_gram307_checked box36653_8_gram316_checked

def box36653_8_gram292 : Tree 11 := .split 0 0x0 0 5 (172840822932959) box36653_8_gram293 box36653_8_gram306
private theorem box36653_8_gram292_checked : box36653_8_gram292.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram291_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram292_run box36653_8_gram292_left_eq box36653_8_gram292_right_eq box36653_8_gram293_checked box36653_8_gram306_checked

private def box36653_8_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram291_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_8_gram329_run0 : Option (Grid 11) := box36653_8_gram329_run0Rows.map Grid.ofRows
private theorem box36653_8_gram329_run0_eq : (box36653_8_gram291_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_8_gram329_run0 := by decide +kernel

private theorem box36653_8_gram329_run : box36653_8_gram291_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_8_gram329_run0 :=
  box36653_8_gram329_run0_eq

private def box36653_8_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram329_run0 0 0 0 5 (172840822932959) false).map Grid.toRows)
private def box36653_8_gram329_left : Option (Grid 11) := box36653_8_gram329_leftRows.map Grid.ofRows
private theorem box36653_8_gram329_left_eq : splitChild? row36653Orientation.signs box36653_8_gram329_run0 0 0 0 5 (172840822932959) false = box36653_8_gram329_left := by decide +kernel

private def box36653_8_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram329_run0 0 0 0 5 (172840822932959) true).map Grid.toRows)
private def box36653_8_gram329_right : Option (Grid 11) := box36653_8_gram329_rightRows.map Grid.ofRows
private theorem box36653_8_gram329_right_eq : splitChild? row36653Orientation.signs box36653_8_gram329_run0 0 0 0 5 (172840822932959) true = box36653_8_gram329_right := by decide +kernel

private def box36653_8_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram329_left.bind (run row36653Orientation.signs 8 0x504154204263405132405420428664323240421042866453405143803260534065206043605254a140515480538043805310a1856582405154803180825081502150))).map Grid.toRows)
private def box36653_8_gram330_run0 : Option (Grid 11) := box36653_8_gram330_run0Rows.map Grid.ofRows
private theorem box36653_8_gram330_run0_eq : (box36653_8_gram329_left.bind (run row36653Orientation.signs 8 0x504154204263405132405420428664323240421042866453405143803260534065206043605254a140515480538043805310a1856582405154803180825081502150)) = box36653_8_gram330_run0 := by decide +kernel

private def box36653_8_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram330_run0.bind (run row36653Orientation.signs 8 0x504154204263405132405420428664323240421042866453405143803260534065206043605254a140515480538043805310))).map Grid.toRows)
private def box36653_8_gram330_run8 : Option (Grid 11) := box36653_8_gram330_run8Rows.map Grid.ofRows
private theorem box36653_8_gram330_run8_eq : (box36653_8_gram330_run0.bind (run row36653Orientation.signs 8 0x504154204263405132405420428664323240421042866453405143803260534065206043605254a140515480538043805310)) = box36653_8_gram330_run8 := by decide +kernel

private def box36653_8_gram330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram330_run8.bind (run row36653Orientation.signs 8 0x50415420426340513240542042866432324042104286645340514380326053406520))).map Grid.toRows)
private def box36653_8_gram330_run16 : Option (Grid 11) := box36653_8_gram330_run16Rows.map Grid.ofRows
private theorem box36653_8_gram330_run16_eq : (box36653_8_gram330_run8.bind (run row36653Orientation.signs 8 0x50415420426340513240542042866432324042104286645340514380326053406520)) = box36653_8_gram330_run16 := by decide +kernel

private def box36653_8_gram330_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram330_run16.bind (run row36653Orientation.signs 8 0x504154204263405132405420428664323240))).map Grid.toRows)
private def box36653_8_gram330_run24 : Option (Grid 11) := box36653_8_gram330_run24Rows.map Grid.ofRows
private theorem box36653_8_gram330_run24_eq : (box36653_8_gram330_run16.bind (run row36653Orientation.signs 8 0x504154204263405132405420428664323240)) = box36653_8_gram330_run24 := by decide +kernel

private def box36653_8_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram330_run24.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_8_gram330_run32 : Option (Grid 11) := box36653_8_gram330_run32Rows.map Grid.ofRows
private theorem box36653_8_gram330_run32_eq : (box36653_8_gram330_run24.bind (run row36653Orientation.signs 1 0x5041)) = box36653_8_gram330_run32 := by decide +kernel

private theorem box36653_8_gram330_run : box36653_8_gram329_left.bind (run row36653Orientation.signs 33 0x504154204263405132405420428664323240421042866453405143803260534065206043605254a140515480538043805310a1856582405154803180825081502150) = box36653_8_gram330_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x504154204263405132405420428664323240421042866453405143803260534065206043605254a140515480538043805310a1856582405154803180825081502150 box36653_8_gram330_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x504154204263405132405420428664323240421042866453405143803260534065206043605254a140515480538043805310 box36653_8_gram330_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x50415420426340513240542042866432324042104286645340514380326053406520 box36653_8_gram330_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x504154204263405132405420428664323240 box36653_8_gram330_run24_eq (box36653_8_gram330_run32_eq))))

def box36653_8_gram330 : Tree 11 := .close 33 0x504154204263405132405420428664323240421042866453405143803260534065206043605254a140515480538043805310a1856582405154803180825081502150
private theorem box36653_8_gram330_checked : box36653_8_gram330.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram329_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram330_run (by decide +kernel)

private def box36653_8_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram329_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram331_run0 : Option (Grid 11) := box36653_8_gram331_run0Rows.map Grid.ofRows
private theorem box36653_8_gram331_run0_eq : (box36653_8_gram329_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram331_run0 := by decide +kernel

private theorem box36653_8_gram331_run : box36653_8_gram329_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram331_run0 :=
  box36653_8_gram331_run0_eq

private def box36653_8_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram331_run0 0 0 0 8 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram331_left : Option (Grid 11) := box36653_8_gram331_leftRows.map Grid.ofRows
private theorem box36653_8_gram331_left_eq : splitChild? row36653Orientation.signs box36653_8_gram331_run0 0 0 0 8 (71858036567557) false = box36653_8_gram331_left := by decide +kernel

private def box36653_8_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram331_run0 0 0 0 8 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram331_right : Option (Grid 11) := box36653_8_gram331_rightRows.map Grid.ofRows
private theorem box36653_8_gram331_right_eq : splitChild? row36653Orientation.signs box36653_8_gram331_run0 0 0 0 8 (71858036567557) true = box36653_8_gram331_right := by decide +kernel

private def box36653_8_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram331_left.bind (run row36653Orientation.signs 8 0x40866084605265326432405132405420541042104286645340515480438053106582405154805380318082508150))).map Grid.toRows)
private def box36653_8_gram332_run0 : Option (Grid 11) := box36653_8_gram332_run0Rows.map Grid.ofRows
private theorem box36653_8_gram332_run0_eq : (box36653_8_gram331_left.bind (run row36653Orientation.signs 8 0x40866084605265326432405132405420541042104286645340515480438053106582405154805380318082508150)) = box36653_8_gram332_run0 := by decide +kernel

private def box36653_8_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram332_run0.bind (run row36653Orientation.signs 8 0x408660846052653264324051324054205410421042866453405154804380))).map Grid.toRows)
private def box36653_8_gram332_run8 : Option (Grid 11) := box36653_8_gram332_run8Rows.map Grid.ofRows
private theorem box36653_8_gram332_run8_eq : (box36653_8_gram332_run0.bind (run row36653Orientation.signs 8 0x408660846052653264324051324054205410421042866453405154804380)) = box36653_8_gram332_run8 := by decide +kernel

private def box36653_8_gram332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram332_run8.bind (run row36653Orientation.signs 7 0x4086608460526532643240513240))).map Grid.toRows)
private def box36653_8_gram332_run16 : Option (Grid 11) := box36653_8_gram332_run16Rows.map Grid.ofRows
private theorem box36653_8_gram332_run16_eq : (box36653_8_gram332_run8.bind (run row36653Orientation.signs 7 0x4086608460526532643240513240)) = box36653_8_gram332_run16 := by decide +kernel

private theorem box36653_8_gram332_run : box36653_8_gram331_left.bind (run row36653Orientation.signs 23 0x40866084605265326432405132405420541042104286645340515480438053106582405154805380318082508150) = box36653_8_gram332_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x40866084605265326432405132405420541042104286645340515480438053106582405154805380318082508150 box36653_8_gram332_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x408660846052653264324051324054205410421042866453405154804380 box36653_8_gram332_run8_eq (box36653_8_gram332_run16_eq))

def box36653_8_gram332 : Tree 11 := .close 23 0x40866084605265326432405132405420541042104286645340515480438053106582405154805380318082508150
private theorem box36653_8_gram332_checked : box36653_8_gram332.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram331_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram332_run (by decide +kernel)

private def box36653_8_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram331_right.bind (run row36653Orientation.signs 8 0x438054a1405154805310a1844051548031808150))).map Grid.toRows)
private def box36653_8_gram333_run0 : Option (Grid 11) := box36653_8_gram333_run0Rows.map Grid.ofRows
private theorem box36653_8_gram333_run0_eq : (box36653_8_gram331_right.bind (run row36653Orientation.signs 8 0x438054a1405154805310a1844051548031808150)) = box36653_8_gram333_run0 := by decide +kernel

private def box36653_8_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram333_run0.bind (run row36653Orientation.signs 2 0x438054a1))).map Grid.toRows)
private def box36653_8_gram333_run8 : Option (Grid 11) := box36653_8_gram333_run8Rows.map Grid.ofRows
private theorem box36653_8_gram333_run8_eq : (box36653_8_gram333_run0.bind (run row36653Orientation.signs 2 0x438054a1)) = box36653_8_gram333_run8 := by decide +kernel

private theorem box36653_8_gram333_run : box36653_8_gram331_right.bind (run row36653Orientation.signs 10 0x438054a1405154805310a1844051548031808150) = box36653_8_gram333_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x438054a1405154805310a1844051548031808150 box36653_8_gram333_run0_eq (box36653_8_gram333_run8_eq)

private def box36653_8_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram333_run8 0 0 5 8 (-21366643384857) false).map Grid.toRows)
private def box36653_8_gram333_left : Option (Grid 11) := box36653_8_gram333_leftRows.map Grid.ofRows
private theorem box36653_8_gram333_left_eq : splitChild? row36653Orientation.signs box36653_8_gram333_run8 0 0 5 8 (-21366643384857) false = box36653_8_gram333_left := by decide +kernel

private def box36653_8_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram333_run8 0 0 5 8 (-21366643384857) true).map Grid.toRows)
private def box36653_8_gram333_right : Option (Grid 11) := box36653_8_gram333_rightRows.map Grid.ofRows
private theorem box36653_8_gram333_right_eq : splitChild? row36653Orientation.signs box36653_8_gram333_run8 0 0 5 8 (-21366643384857) true = box36653_8_gram333_right := by decide +kernel

private def box36653_8_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram333_left.bind (run row36653Orientation.signs 8 0x6120605261846453654353a84380a34060434051a05254a1a285a185658253808250))).map Grid.toRows)
private def box36653_8_gram334_run0 : Option (Grid 11) := box36653_8_gram334_run0Rows.map Grid.ofRows
private theorem box36653_8_gram334_run0_eq : (box36653_8_gram333_left.bind (run row36653Orientation.signs 8 0x6120605261846453654353a84380a34060434051a05254a1a285a185658253808250)) = box36653_8_gram334_run0 := by decide +kernel

private def box36653_8_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram334_run0.bind (run row36653Orientation.signs 8 0x6120605261846453654353a84380a3406043))).map Grid.toRows)
private def box36653_8_gram334_run8 : Option (Grid 11) := box36653_8_gram334_run8Rows.map Grid.ofRows
private theorem box36653_8_gram334_run8_eq : (box36653_8_gram334_run0.bind (run row36653Orientation.signs 8 0x6120605261846453654353a84380a3406043)) = box36653_8_gram334_run8 := by decide +kernel

private def box36653_8_gram334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram334_run8.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_8_gram334_run16 : Option (Grid 11) := box36653_8_gram334_run16Rows.map Grid.ofRows
private theorem box36653_8_gram334_run16_eq : (box36653_8_gram334_run8.bind (run row36653Orientation.signs 1 0x6120)) = box36653_8_gram334_run16 := by decide +kernel

private theorem box36653_8_gram334_run : box36653_8_gram333_left.bind (run row36653Orientation.signs 17 0x6120605261846453654353a84380a34060434051a05254a1a285a185658253808250) = box36653_8_gram334_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x6120605261846453654353a84380a34060434051a05254a1a285a185658253808250 box36653_8_gram334_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x6120605261846453654353a84380a3406043 box36653_8_gram334_run8_eq (box36653_8_gram334_run16_eq))

private def box36653_8_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram334_run16 0 0 0 5 (185463671228634) false).map Grid.toRows)
private def box36653_8_gram334_left : Option (Grid 11) := box36653_8_gram334_leftRows.map Grid.ofRows
private theorem box36653_8_gram334_left_eq : splitChild? row36653Orientation.signs box36653_8_gram334_run16 0 0 0 5 (185463671228634) false = box36653_8_gram334_left := by decide +kernel

private def box36653_8_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram334_run16 0 0 0 5 (185463671228634) true).map Grid.toRows)
private def box36653_8_gram334_right : Option (Grid 11) := box36653_8_gram334_rightRows.map Grid.ofRows
private theorem box36653_8_gram334_right_eq : splitChild? row36653Orientation.signs box36653_8_gram334_run16 0 0 0 5 (185463671228634) true = box36653_8_gram334_right := by decide +kernel

private def box36653_8_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram334_left.bind (run row36653Orientation.signs 8 0x6321324061204286618464536043658242514051548082502150))).map Grid.toRows)
private def box36653_8_gram335_run0 : Option (Grid 11) := box36653_8_gram335_run0Rows.map Grid.ofRows
private theorem box36653_8_gram335_run0_eq : (box36653_8_gram334_left.bind (run row36653Orientation.signs 8 0x6321324061204286618464536043658242514051548082502150)) = box36653_8_gram335_run0 := by decide +kernel

private def box36653_8_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram335_run0.bind (run row36653Orientation.signs 5 0x63213240612042866184))).map Grid.toRows)
private def box36653_8_gram335_run8 : Option (Grid 11) := box36653_8_gram335_run8Rows.map Grid.ofRows
private theorem box36653_8_gram335_run8_eq : (box36653_8_gram335_run0.bind (run row36653Orientation.signs 5 0x63213240612042866184)) = box36653_8_gram335_run8 := by decide +kernel

private theorem box36653_8_gram335_run : box36653_8_gram334_left.bind (run row36653Orientation.signs 13 0x6321324061204286618464536043658242514051548082502150) = box36653_8_gram335_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x6321324061204286618464536043658242514051548082502150 box36653_8_gram335_run0_eq (box36653_8_gram335_run8_eq)

def box36653_8_gram335 : Tree 11 := .close 13 0x6321324061204286618464536043658242514051548082502150
private theorem box36653_8_gram335_checked : box36653_8_gram335.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram334_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram335_run (by decide +kernel)

private def box36653_8_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram334_right.bind (run row36653Orientation.signs 8 0x43213240423031204286645382536582326182502150))).map Grid.toRows)
private def box36653_8_gram336_run0 : Option (Grid 11) := box36653_8_gram336_run0Rows.map Grid.ofRows
private theorem box36653_8_gram336_run0_eq : (box36653_8_gram334_right.bind (run row36653Orientation.signs 8 0x43213240423031204286645382536582326182502150)) = box36653_8_gram336_run0 := by decide +kernel

private def box36653_8_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram336_run0.bind (run row36653Orientation.signs 3 0x432132404230))).map Grid.toRows)
private def box36653_8_gram336_run8 : Option (Grid 11) := box36653_8_gram336_run8Rows.map Grid.ofRows
private theorem box36653_8_gram336_run8_eq : (box36653_8_gram336_run0.bind (run row36653Orientation.signs 3 0x432132404230)) = box36653_8_gram336_run8 := by decide +kernel

private theorem box36653_8_gram336_run : box36653_8_gram334_right.bind (run row36653Orientation.signs 11 0x43213240423031204286645382536582326182502150) = box36653_8_gram336_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x43213240423031204286645382536582326182502150 box36653_8_gram336_run0_eq (box36653_8_gram336_run8_eq)

def box36653_8_gram336 : Tree 11 := .close 11 0x43213240423031204286645382536582326182502150
private theorem box36653_8_gram336_checked : box36653_8_gram336.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram334_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram336_run (by decide +kernel)

def box36653_8_gram334 : Tree 11 := .split 17 0x6120605261846453654353a84380a34060434051a05254a1a285a185658253808250 0 5 (185463671228634) box36653_8_gram335 box36653_8_gram336
private theorem box36653_8_gram334_checked : box36653_8_gram334.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram333_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram334_run box36653_8_gram334_left_eq box36653_8_gram334_right_eq box36653_8_gram335_checked box36653_8_gram336_checked

private def box36653_8_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram333_right.bind (run row36653Orientation.signs 8 0x2154546342632163653243214380324061204210428682a543856184645365824051548053808250))).map Grid.toRows)
private def box36653_8_gram337_run0 : Option (Grid 11) := box36653_8_gram337_run0Rows.map Grid.ofRows
private theorem box36653_8_gram337_run0_eq : (box36653_8_gram333_right.bind (run row36653Orientation.signs 8 0x2154546342632163653243214380324061204210428682a543856184645365824051548053808250)) = box36653_8_gram337_run0 := by decide +kernel

private def box36653_8_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram337_run0.bind (run row36653Orientation.signs 8 0x2154546342632163653243214380324061204210428682a5))).map Grid.toRows)
private def box36653_8_gram337_run8 : Option (Grid 11) := box36653_8_gram337_run8Rows.map Grid.ofRows
private theorem box36653_8_gram337_run8_eq : (box36653_8_gram337_run0.bind (run row36653Orientation.signs 8 0x2154546342632163653243214380324061204210428682a5)) = box36653_8_gram337_run8 := by decide +kernel

private def box36653_8_gram337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram337_run8.bind (run row36653Orientation.signs 4 0x2154546342632163))).map Grid.toRows)
private def box36653_8_gram337_run16 : Option (Grid 11) := box36653_8_gram337_run16Rows.map Grid.ofRows
private theorem box36653_8_gram337_run16_eq : (box36653_8_gram337_run8.bind (run row36653Orientation.signs 4 0x2154546342632163)) = box36653_8_gram337_run16 := by decide +kernel

private theorem box36653_8_gram337_run : box36653_8_gram333_right.bind (run row36653Orientation.signs 20 0x2154546342632163653243214380324061204210428682a543856184645365824051548053808250) = box36653_8_gram337_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x2154546342632163653243214380324061204210428682a543856184645365824051548053808250 box36653_8_gram337_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x2154546342632163653243214380324061204210428682a5 box36653_8_gram337_run8_eq (box36653_8_gram337_run16_eq))

def box36653_8_gram337 : Tree 11 := .close 20 0x2154546342632163653243214380324061204210428682a543856184645365824051548053808250
private theorem box36653_8_gram337_checked : box36653_8_gram337.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram333_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram337_run (by decide +kernel)

def box36653_8_gram333 : Tree 11 := .split 10 0x438054a1405154805310a1844051548031808150 5 8 (-21366643384857) box36653_8_gram334 box36653_8_gram337
private theorem box36653_8_gram333_checked : box36653_8_gram333.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram331_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram333_run box36653_8_gram333_left_eq box36653_8_gram333_right_eq box36653_8_gram334_checked box36653_8_gram337_checked

def box36653_8_gram331 : Tree 11 := .split 1 0x2150 0 8 (71858036567557) box36653_8_gram332 box36653_8_gram333
private theorem box36653_8_gram331_checked : box36653_8_gram331.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram329_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram331_run box36653_8_gram331_left_eq box36653_8_gram331_right_eq box36653_8_gram332_checked box36653_8_gram333_checked

def box36653_8_gram329 : Tree 11 := .split 1 0x4051 0 5 (172840822932959) box36653_8_gram330 box36653_8_gram331
private theorem box36653_8_gram329_checked : box36653_8_gram329.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram291_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram329_run box36653_8_gram329_left_eq box36653_8_gram329_right_eq box36653_8_gram330_checked box36653_8_gram331_checked

def box36653_8_gram291 : Tree 11 := .split 0 0x0 5 8 (-46612339976207) box36653_8_gram292 box36653_8_gram329
theorem box36653_8_gram291_checked : box36653_8_gram291.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram273_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram291_run box36653_8_gram291_left_eq box36653_8_gram291_right_eq box36653_8_gram292_checked box36653_8_gram329_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
