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
private theorem box36653_15_gram445_run : box36653_15_gram444_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram444_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram444_left

private def box36653_15_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram444_left 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram445_left : Option (Grid 11) := box36653_15_gram445_leftRows.map Grid.ofRows
private theorem box36653_15_gram445_left_eq : splitChild? row36653Orientation.signs box36653_15_gram444_left 0 0 0 8 (78309170554478) false = box36653_15_gram445_left := by decide +kernel

private def box36653_15_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram444_left 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram445_right : Option (Grid 11) := box36653_15_gram445_rightRows.map Grid.ofRows
private theorem box36653_15_gram445_right_eq : splitChild? row36653Orientation.signs box36653_15_gram444_left 0 0 0 8 (78309170554478) true = box36653_15_gram445_right := by decide +kernel

private def box36653_15_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram445_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_15_gram446_run0 : Option (Grid 11) := box36653_15_gram446_run0Rows.map Grid.ofRows
private theorem box36653_15_gram446_run0_eq : (box36653_15_gram445_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_15_gram446_run0 := by decide +kernel

private theorem box36653_15_gram446_run : box36653_15_gram445_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_15_gram446_run0 :=
  box36653_15_gram446_run0_eq

private def box36653_15_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram446_run0 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram446_left : Option (Grid 11) := box36653_15_gram446_leftRows.map Grid.ofRows
private theorem box36653_15_gram446_left_eq : splitChild? row36653Orientation.signs box36653_15_gram446_run0 0 0 5 8 (-78309170554478) false = box36653_15_gram446_left := by decide +kernel

private def box36653_15_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram446_run0 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram446_right : Option (Grid 11) := box36653_15_gram446_rightRows.map Grid.ofRows
private theorem box36653_15_gram446_right_eq : splitChild? row36653Orientation.signs box36653_15_gram446_run0 0 0 5 8 (-78309170554478) true = box36653_15_gram446_right := by decide +kernel

private def box36653_15_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram446_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_15_gram447_run0 : Option (Grid 11) := box36653_15_gram447_run0Rows.map Grid.ofRows
private theorem box36653_15_gram447_run0_eq : (box36653_15_gram446_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_15_gram447_run0 := by decide +kernel

private theorem box36653_15_gram447_run : box36653_15_gram446_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_15_gram447_run0 :=
  box36653_15_gram447_run0_eq

private def box36653_15_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram447_run0 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram447_left : Option (Grid 11) := box36653_15_gram447_leftRows.map Grid.ofRows
private theorem box36653_15_gram447_left_eq : splitChild? row36653Orientation.signs box36653_15_gram447_run0 0 0 0 5 (164259653656738) false = box36653_15_gram447_left := by decide +kernel

private def box36653_15_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram447_run0 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram447_right : Option (Grid 11) := box36653_15_gram447_rightRows.map Grid.ofRows
private theorem box36653_15_gram447_right_eq : splitChild? row36653Orientation.signs box36653_15_gram447_run0 0 0 0 5 (164259653656738) true = box36653_15_gram447_right := by decide +kernel

private def box36653_15_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram447_left.bind (run row36653Orientation.signs 8 0x5032326163213250315053a8a385a365618464536152653253a8a3654380a3503210a685a0856582a052408153803180825081502150))).map Grid.toRows)
private def box36653_15_gram448_run0 : Option (Grid 11) := box36653_15_gram448_run0Rows.map Grid.ofRows
private theorem box36653_15_gram448_run0_eq : (box36653_15_gram447_left.bind (run row36653Orientation.signs 8 0x5032326163213250315053a8a385a365618464536152653253a8a3654380a3503210a685a0856582a052408153803180825081502150)) = box36653_15_gram448_run0 := by decide +kernel

private def box36653_15_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram448_run0.bind (run row36653Orientation.signs 8 0x5032326163213250315053a8a385a365618464536152653253a8a3654380a3503210a685a085))).map Grid.toRows)
private def box36653_15_gram448_run8 : Option (Grid 11) := box36653_15_gram448_run8Rows.map Grid.ofRows
private theorem box36653_15_gram448_run8_eq : (box36653_15_gram448_run0.bind (run row36653Orientation.signs 8 0x5032326163213250315053a8a385a365618464536152653253a8a3654380a3503210a685a085)) = box36653_15_gram448_run8 := by decide +kernel

private def box36653_15_gram448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram448_run8.bind (run row36653Orientation.signs 8 0x5032326163213250315053a8a385a365618464536152))).map Grid.toRows)
private def box36653_15_gram448_run16 : Option (Grid 11) := box36653_15_gram448_run16Rows.map Grid.ofRows
private theorem box36653_15_gram448_run16_eq : (box36653_15_gram448_run8.bind (run row36653Orientation.signs 8 0x5032326163213250315053a8a385a365618464536152)) = box36653_15_gram448_run16 := by decide +kernel

private def box36653_15_gram448_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram448_run16.bind (run row36653Orientation.signs 3 0x503232616321))).map Grid.toRows)
private def box36653_15_gram448_run24 : Option (Grid 11) := box36653_15_gram448_run24Rows.map Grid.ofRows
private theorem box36653_15_gram448_run24_eq : (box36653_15_gram448_run16.bind (run row36653Orientation.signs 3 0x503232616321)) = box36653_15_gram448_run24 := by decide +kernel

private theorem box36653_15_gram448_run : box36653_15_gram447_left.bind (run row36653Orientation.signs 27 0x5032326163213250315053a8a385a365618464536152653253a8a3654380a3503210a685a0856582a052408153803180825081502150) = box36653_15_gram448_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x5032326163213250315053a8a385a365618464536152653253a8a3654380a3503210a685a0856582a052408153803180825081502150 box36653_15_gram448_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x5032326163213250315053a8a385a365618464536152653253a8a3654380a3503210a685a085 box36653_15_gram448_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x5032326163213250315053a8a385a365618464536152 box36653_15_gram448_run16_eq (box36653_15_gram448_run24_eq)))

def box36653_15_gram448 : Tree 11 := .close 27 0x5032326163213250315053a8a385a365618464536152653253a8a3654380a3503210a685a0856582a052408153803180825081502150
private theorem box36653_15_gram448_checked : box36653_15_gram448.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram447_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram448_run (by decide +kernel)

private def box36653_15_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram447_right.bind (run row36653Orientation.signs 7 0x61206032a1854081425181502150))).map Grid.toRows)
private def box36653_15_gram449_run0 : Option (Grid 11) := box36653_15_gram449_run0Rows.map Grid.ofRows
private theorem box36653_15_gram449_run0_eq : (box36653_15_gram447_right.bind (run row36653Orientation.signs 7 0x61206032a1854081425181502150)) = box36653_15_gram449_run0 := by decide +kernel

private theorem box36653_15_gram449_run : box36653_15_gram447_right.bind (run row36653Orientation.signs 7 0x61206032a1854081425181502150) = box36653_15_gram449_run0 :=
  box36653_15_gram449_run0_eq

private def box36653_15_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram449_run0 0 0 0 8 (66030530111298) false).map Grid.toRows)
private def box36653_15_gram449_left : Option (Grid 11) := box36653_15_gram449_leftRows.map Grid.ofRows
private theorem box36653_15_gram449_left_eq : splitChild? row36653Orientation.signs box36653_15_gram449_run0 0 0 0 8 (66030530111298) false = box36653_15_gram449_left := by decide +kernel

private def box36653_15_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram449_run0 0 0 0 8 (66030530111298) true).map Grid.toRows)
private def box36653_15_gram449_right : Option (Grid 11) := box36653_15_gram449_rightRows.map Grid.ofRows
private theorem box36653_15_gram449_right_eq : splitChild? row36653Orientation.signs box36653_15_gram449_run0 0 0 0 8 (66030530111298) true = box36653_15_gram449_right := by decide +kernel

private def box36653_15_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram449_left.bind (run row36653Orientation.signs 8 0x321021633162613232616150321061846453658254a153804380318082508150))).map Grid.toRows)
private def box36653_15_gram450_run0 : Option (Grid 11) := box36653_15_gram450_run0Rows.map Grid.ofRows
private theorem box36653_15_gram450_run0_eq : (box36653_15_gram449_left.bind (run row36653Orientation.signs 8 0x321021633162613232616150321061846453658254a153804380318082508150)) = box36653_15_gram450_run0 := by decide +kernel

private def box36653_15_gram450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram450_run0.bind (run row36653Orientation.signs 8 0x32102163316261323261615032106184))).map Grid.toRows)
private def box36653_15_gram450_run8 : Option (Grid 11) := box36653_15_gram450_run8Rows.map Grid.ofRows
private theorem box36653_15_gram450_run8_eq : (box36653_15_gram450_run0.bind (run row36653Orientation.signs 8 0x32102163316261323261615032106184)) = box36653_15_gram450_run8 := by decide +kernel

private theorem box36653_15_gram450_run : box36653_15_gram449_left.bind (run row36653Orientation.signs 16 0x321021633162613232616150321061846453658254a153804380318082508150) = box36653_15_gram450_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x321021633162613232616150321061846453658254a153804380318082508150 box36653_15_gram450_run0_eq (box36653_15_gram450_run8_eq)

def box36653_15_gram450 : Tree 11 := .close 16 0x321021633162613232616150321061846453658254a153804380318082508150
private theorem box36653_15_gram450_checked : box36653_15_gram450.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram449_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram450_run (by decide +kernel)

private def box36653_15_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram449_right.bind (run row36653Orientation.signs 8 0x43212130428664a2316261323261423132104286a685a28561846453658254a153804380318082508150))).map Grid.toRows)
private def box36653_15_gram451_run0 : Option (Grid 11) := box36653_15_gram451_run0Rows.map Grid.ofRows
private theorem box36653_15_gram451_run0_eq : (box36653_15_gram449_right.bind (run row36653Orientation.signs 8 0x43212130428664a2316261323261423132104286a685a28561846453658254a153804380318082508150)) = box36653_15_gram451_run0 := by decide +kernel

private def box36653_15_gram451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram451_run0.bind (run row36653Orientation.signs 8 0x43212130428664a2316261323261423132104286a685a2856184))).map Grid.toRows)
private def box36653_15_gram451_run8 : Option (Grid 11) := box36653_15_gram451_run8Rows.map Grid.ofRows
private theorem box36653_15_gram451_run8_eq : (box36653_15_gram451_run0.bind (run row36653Orientation.signs 8 0x43212130428664a2316261323261423132104286a685a2856184)) = box36653_15_gram451_run8 := by decide +kernel

private def box36653_15_gram451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram451_run8.bind (run row36653Orientation.signs 5 0x43212130428664a23162))).map Grid.toRows)
private def box36653_15_gram451_run16 : Option (Grid 11) := box36653_15_gram451_run16Rows.map Grid.ofRows
private theorem box36653_15_gram451_run16_eq : (box36653_15_gram451_run8.bind (run row36653Orientation.signs 5 0x43212130428664a23162)) = box36653_15_gram451_run16 := by decide +kernel

private theorem box36653_15_gram451_run : box36653_15_gram449_right.bind (run row36653Orientation.signs 21 0x43212130428664a2316261323261423132104286a685a28561846453658254a153804380318082508150) = box36653_15_gram451_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x43212130428664a2316261323261423132104286a685a28561846453658254a153804380318082508150 box36653_15_gram451_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x43212130428664a2316261323261423132104286a685a2856184 box36653_15_gram451_run8_eq (box36653_15_gram451_run16_eq))

def box36653_15_gram451 : Tree 11 := .close 21 0x43212130428664a2316261323261423132104286a685a28561846453658254a153804380318082508150
private theorem box36653_15_gram451_checked : box36653_15_gram451.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram449_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram451_run (by decide +kernel)

def box36653_15_gram449 : Tree 11 := .split 7 0x61206032a1854081425181502150 0 8 (66030530111298) box36653_15_gram450 box36653_15_gram451
private theorem box36653_15_gram449_checked : box36653_15_gram449.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram447_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram449_run box36653_15_gram449_left_eq box36653_15_gram449_right_eq box36653_15_gram450_checked box36653_15_gram451_checked

def box36653_15_gram447 : Tree 11 := .split 2 0xa2858250 0 5 (164259653656738) box36653_15_gram448 box36653_15_gram449
private theorem box36653_15_gram447_checked : box36653_15_gram447.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram446_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram447_run box36653_15_gram447_left_eq box36653_15_gram447_right_eq box36653_15_gram448_checked box36653_15_gram449_checked

private def box36653_15_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram446_right.bind (run row36653Orientation.signs 4 0x4051a052a2858250))).map Grid.toRows)
private def box36653_15_gram452_run0 : Option (Grid 11) := box36653_15_gram452_run0Rows.map Grid.ofRows
private theorem box36653_15_gram452_run0_eq : (box36653_15_gram446_right.bind (run row36653Orientation.signs 4 0x4051a052a2858250)) = box36653_15_gram452_run0 := by decide +kernel

private theorem box36653_15_gram452_run : box36653_15_gram446_right.bind (run row36653Orientation.signs 4 0x4051a052a2858250) = box36653_15_gram452_run0 :=
  box36653_15_gram452_run0_eq

private def box36653_15_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram452_run0 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram452_left : Option (Grid 11) := box36653_15_gram452_leftRows.map Grid.ofRows
private theorem box36653_15_gram452_left_eq : splitChild? row36653Orientation.signs box36653_15_gram452_run0 0 0 0 5 (164259653656738) false = box36653_15_gram452_left := by decide +kernel

private def box36653_15_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram452_run0 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram452_right : Option (Grid 11) := box36653_15_gram452_rightRows.map Grid.ofRows
private theorem box36653_15_gram452_right_eq : splitChild? row36653Orientation.signs box36653_15_gram452_run0 0 0 0 5 (164259653656738) true = box36653_15_gram452_right := by decide +kernel

private def box36653_15_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram452_left.bind (run row36653Orientation.signs 8 0xa641a621a421a150a2406120a16560a46184a0834263645365326032405143803250a3405420421053a84286a365405164a054804380a1806120a2103210a685a085608565824051548053803180825081502150))).map Grid.toRows)
private def box36653_15_gram453_run0 : Option (Grid 11) := box36653_15_gram453_run0Rows.map Grid.ofRows
private theorem box36653_15_gram453_run0_eq : (box36653_15_gram452_left.bind (run row36653Orientation.signs 8 0xa641a621a421a150a2406120a16560a46184a0834263645365326032405143803250a3405420421053a84286a365405164a054804380a1806120a2103210a685a085608565824051548053803180825081502150)) = box36653_15_gram453_run0 := by decide +kernel

private def box36653_15_gram453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram453_run0.bind (run row36653Orientation.signs 8 0xa641a621a421a150a2406120a16560a46184a0834263645365326032405143803250a3405420421053a84286a365405164a054804380a1806120a2103210a685a0856085))).map Grid.toRows)
private def box36653_15_gram453_run8 : Option (Grid 11) := box36653_15_gram453_run8Rows.map Grid.ofRows
private theorem box36653_15_gram453_run8_eq : (box36653_15_gram453_run0.bind (run row36653Orientation.signs 8 0xa641a621a421a150a2406120a16560a46184a0834263645365326032405143803250a3405420421053a84286a365405164a054804380a1806120a2103210a685a0856085)) = box36653_15_gram453_run8 := by decide +kernel

private def box36653_15_gram453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram453_run8.bind (run row36653Orientation.signs 8 0xa641a621a421a150a2406120a16560a46184a0834263645365326032405143803250a3405420421053a84286a365405164a05480))).map Grid.toRows)
private def box36653_15_gram453_run16 : Option (Grid 11) := box36653_15_gram453_run16Rows.map Grid.ofRows
private theorem box36653_15_gram453_run16_eq : (box36653_15_gram453_run8.bind (run row36653Orientation.signs 8 0xa641a621a421a150a2406120a16560a46184a0834263645365326032405143803250a3405420421053a84286a365405164a05480)) = box36653_15_gram453_run16 := by decide +kernel

private def box36653_15_gram453_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram453_run16.bind (run row36653Orientation.signs 8 0xa641a621a421a150a2406120a16560a46184a0834263645365326032405143803250a340))).map Grid.toRows)
private def box36653_15_gram453_run24 : Option (Grid 11) := box36653_15_gram453_run24Rows.map Grid.ofRows
private theorem box36653_15_gram453_run24_eq : (box36653_15_gram453_run16.bind (run row36653Orientation.signs 8 0xa641a621a421a150a2406120a16560a46184a0834263645365326032405143803250a340)) = box36653_15_gram453_run24 := by decide +kernel

private def box36653_15_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram453_run24.bind (run row36653Orientation.signs 8 0xa641a621a421a150a2406120a16560a46184a083))).map Grid.toRows)
private def box36653_15_gram453_run32 : Option (Grid 11) := box36653_15_gram453_run32Rows.map Grid.ofRows
private theorem box36653_15_gram453_run32_eq : (box36653_15_gram453_run24.bind (run row36653Orientation.signs 8 0xa641a621a421a150a2406120a16560a46184a083)) = box36653_15_gram453_run32 := by decide +kernel

private def box36653_15_gram453_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram453_run32.bind (run row36653Orientation.signs 2 0xa641a621))).map Grid.toRows)
private def box36653_15_gram453_run40 : Option (Grid 11) := box36653_15_gram453_run40Rows.map Grid.ofRows
private theorem box36653_15_gram453_run40_eq : (box36653_15_gram453_run32.bind (run row36653Orientation.signs 2 0xa641a621)) = box36653_15_gram453_run40 := by decide +kernel

private theorem box36653_15_gram453_run : box36653_15_gram452_left.bind (run row36653Orientation.signs 42 0xa641a621a421a150a2406120a16560a46184a0834263645365326032405143803250a3405420421053a84286a365405164a054804380a1806120a2103210a685a085608565824051548053803180825081502150) = box36653_15_gram453_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0xa641a621a421a150a2406120a16560a46184a0834263645365326032405143803250a3405420421053a84286a365405164a054804380a1806120a2103210a685a085608565824051548053803180825081502150 box36653_15_gram453_run0_eq (run_from_eq row36653Orientation.signs 8 26 0xa641a621a421a150a2406120a16560a46184a0834263645365326032405143803250a3405420421053a84286a365405164a054804380a1806120a2103210a685a0856085 box36653_15_gram453_run8_eq (run_from_eq row36653Orientation.signs 8 18 0xa641a621a421a150a2406120a16560a46184a0834263645365326032405143803250a3405420421053a84286a365405164a05480 box36653_15_gram453_run16_eq (run_from_eq row36653Orientation.signs 8 10 0xa641a621a421a150a2406120a16560a46184a0834263645365326032405143803250a340 box36653_15_gram453_run24_eq (run_from_eq row36653Orientation.signs 8 2 0xa641a621a421a150a2406120a16560a46184a083 box36653_15_gram453_run32_eq (box36653_15_gram453_run40_eq)))))

def box36653_15_gram453 : Tree 11 := .close 42 0xa641a621a421a150a2406120a16560a46184a0834263645365326032405143803250a3405420421053a84286a365405164a054804380a1806120a2103210a685a085608565824051548053803180825081502150
private theorem box36653_15_gram453_checked : box36653_15_gram453.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram452_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram453_run (by decide +kernel)

private def box36653_15_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram452_right.bind (run row36653Orientation.signs 8 0x6541542164a0548065205420612042104286a68560a461846052405164a0a480652054204286a6856084a08360526532405164a0a4805480a34053a8a083405154804380a3404051548043803210a685a085658254a14081a1803180825081502150))).map Grid.toRows)
private def box36653_15_gram454_run0 : Option (Grid 11) := box36653_15_gram454_run0Rows.map Grid.ofRows
private theorem box36653_15_gram454_run0_eq : (box36653_15_gram452_right.bind (run row36653Orientation.signs 8 0x6541542164a0548065205420612042104286a68560a461846052405164a0a480652054204286a6856084a08360526532405164a0a4805480a34053a8a083405154804380a3404051548043803210a685a085658254a14081a1803180825081502150)) = box36653_15_gram454_run0 := by decide +kernel

private def box36653_15_gram454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram454_run0.bind (run row36653Orientation.signs 8 0x6541542164a0548065205420612042104286a68560a461846052405164a0a480652054204286a6856084a08360526532405164a0a4805480a34053a8a083405154804380a3404051548043803210a685a085))).map Grid.toRows)
private def box36653_15_gram454_run8 : Option (Grid 11) := box36653_15_gram454_run8Rows.map Grid.ofRows
private theorem box36653_15_gram454_run8_eq : (box36653_15_gram454_run0.bind (run row36653Orientation.signs 8 0x6541542164a0548065205420612042104286a68560a461846052405164a0a480652054204286a6856084a08360526532405164a0a4805480a34053a8a083405154804380a3404051548043803210a685a085)) = box36653_15_gram454_run8 := by decide +kernel

private def box36653_15_gram454_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram454_run8.bind (run row36653Orientation.signs 8 0x6541542164a0548065205420612042104286a68560a461846052405164a0a480652054204286a6856084a08360526532405164a0a4805480a34053a8a08340515480))).map Grid.toRows)
private def box36653_15_gram454_run16 : Option (Grid 11) := box36653_15_gram454_run16Rows.map Grid.ofRows
private theorem box36653_15_gram454_run16_eq : (box36653_15_gram454_run8.bind (run row36653Orientation.signs 8 0x6541542164a0548065205420612042104286a68560a461846052405164a0a480652054204286a6856084a08360526532405164a0a4805480a34053a8a08340515480)) = box36653_15_gram454_run16 := by decide +kernel

private def box36653_15_gram454_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram454_run16.bind (run row36653Orientation.signs 8 0x6541542164a0548065205420612042104286a68560a461846052405164a0a480652054204286a6856084a083605265324051))).map Grid.toRows)
private def box36653_15_gram454_run24 : Option (Grid 11) := box36653_15_gram454_run24Rows.map Grid.ofRows
private theorem box36653_15_gram454_run24_eq : (box36653_15_gram454_run16.bind (run row36653Orientation.signs 8 0x6541542164a0548065205420612042104286a68560a461846052405164a0a480652054204286a6856084a083605265324051)) = box36653_15_gram454_run24 := by decide +kernel

private def box36653_15_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram454_run24.bind (run row36653Orientation.signs 8 0x6541542164a0548065205420612042104286a68560a461846052405164a0a4806520))).map Grid.toRows)
private def box36653_15_gram454_run32 : Option (Grid 11) := box36653_15_gram454_run32Rows.map Grid.ofRows
private theorem box36653_15_gram454_run32_eq : (box36653_15_gram454_run24.bind (run row36653Orientation.signs 8 0x6541542164a0548065205420612042104286a68560a461846052405164a0a4806520)) = box36653_15_gram454_run32 := by decide +kernel

private def box36653_15_gram454_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram454_run32.bind (run row36653Orientation.signs 8 0x6541542164a0548065205420612042104286))).map Grid.toRows)
private def box36653_15_gram454_run40 : Option (Grid 11) := box36653_15_gram454_run40Rows.map Grid.ofRows
private theorem box36653_15_gram454_run40_eq : (box36653_15_gram454_run32.bind (run row36653Orientation.signs 8 0x6541542164a0548065205420612042104286)) = box36653_15_gram454_run40 := by decide +kernel

private def box36653_15_gram454_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram454_run40.bind (run row36653Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36653_15_gram454_run48 : Option (Grid 11) := box36653_15_gram454_run48Rows.map Grid.ofRows
private theorem box36653_15_gram454_run48_eq : (box36653_15_gram454_run40.bind (run row36653Orientation.signs 1 0x6541)) = box36653_15_gram454_run48 := by decide +kernel

private theorem box36653_15_gram454_run : box36653_15_gram452_right.bind (run row36653Orientation.signs 49 0x6541542164a0548065205420612042104286a68560a461846052405164a0a480652054204286a6856084a08360526532405164a0a4805480a34053a8a083405154804380a3404051548043803210a685a085658254a14081a1803180825081502150) = box36653_15_gram454_run48 :=
  run_from_eq row36653Orientation.signs 8 41 0x6541542164a0548065205420612042104286a68560a461846052405164a0a480652054204286a6856084a08360526532405164a0a4805480a34053a8a083405154804380a3404051548043803210a685a085658254a14081a1803180825081502150 box36653_15_gram454_run0_eq (run_from_eq row36653Orientation.signs 8 33 0x6541542164a0548065205420612042104286a68560a461846052405164a0a480652054204286a6856084a08360526532405164a0a4805480a34053a8a083405154804380a3404051548043803210a685a085 box36653_15_gram454_run8_eq (run_from_eq row36653Orientation.signs 8 25 0x6541542164a0548065205420612042104286a68560a461846052405164a0a480652054204286a6856084a08360526532405164a0a4805480a34053a8a08340515480 box36653_15_gram454_run16_eq (run_from_eq row36653Orientation.signs 8 17 0x6541542164a0548065205420612042104286a68560a461846052405164a0a480652054204286a6856084a083605265324051 box36653_15_gram454_run24_eq (run_from_eq row36653Orientation.signs 8 9 0x6541542164a0548065205420612042104286a68560a461846052405164a0a4806520 box36653_15_gram454_run32_eq (run_from_eq row36653Orientation.signs 8 1 0x6541542164a0548065205420612042104286 box36653_15_gram454_run40_eq (box36653_15_gram454_run48_eq))))))

def box36653_15_gram454 : Tree 11 := .close 49 0x6541542164a0548065205420612042104286a68560a461846052405164a0a480652054204286a6856084a08360526532405164a0a4805480a34053a8a083405154804380a3404051548043803210a685a085658254a14081a1803180825081502150
private theorem box36653_15_gram454_checked : box36653_15_gram454.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram452_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram454_run (by decide +kernel)

def box36653_15_gram452 : Tree 11 := .split 4 0x4051a052a2858250 0 5 (164259653656738) box36653_15_gram453 box36653_15_gram454
private theorem box36653_15_gram452_checked : box36653_15_gram452.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram446_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram452_run box36653_15_gram452_left_eq box36653_15_gram452_right_eq box36653_15_gram453_checked box36653_15_gram454_checked

def box36653_15_gram446 : Tree 11 := .split 3 0x531031808150 5 8 (-78309170554478) box36653_15_gram447 box36653_15_gram452
private theorem box36653_15_gram446_checked : box36653_15_gram446.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram445_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram446_run box36653_15_gram446_left_eq box36653_15_gram446_right_eq box36653_15_gram447_checked box36653_15_gram452_checked

private theorem box36653_15_gram455_run : box36653_15_gram445_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram445_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram445_right

private def box36653_15_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram445_right 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram455_left : Option (Grid 11) := box36653_15_gram455_leftRows.map Grid.ofRows
private theorem box36653_15_gram455_left_eq : splitChild? row36653Orientation.signs box36653_15_gram445_right 0 0 5 8 (-78309170554478) false = box36653_15_gram455_left := by decide +kernel

private def box36653_15_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram445_right 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram455_right : Option (Grid 11) := box36653_15_gram455_rightRows.map Grid.ofRows
private theorem box36653_15_gram455_right_eq : splitChild? row36653Orientation.signs box36653_15_gram445_right 0 0 5 8 (-78309170554478) true = box36653_15_gram455_right := by decide +kernel

private def box36653_15_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram455_left.bind (run row36653Orientation.signs 2 0x43804051))).map Grid.toRows)
private def box36653_15_gram456_run0 : Option (Grid 11) := box36653_15_gram456_run0Rows.map Grid.ofRows
private theorem box36653_15_gram456_run0_eq : (box36653_15_gram455_left.bind (run row36653Orientation.signs 2 0x43804051)) = box36653_15_gram456_run0 := by decide +kernel

private theorem box36653_15_gram456_run : box36653_15_gram455_left.bind (run row36653Orientation.signs 2 0x43804051) = box36653_15_gram456_run0 :=
  box36653_15_gram456_run0_eq

private def box36653_15_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram456_run0 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram456_left : Option (Grid 11) := box36653_15_gram456_leftRows.map Grid.ofRows
private theorem box36653_15_gram456_left_eq : splitChild? row36653Orientation.signs box36653_15_gram456_run0 0 0 0 5 (164259653656738) false = box36653_15_gram456_left := by decide +kernel

private def box36653_15_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram456_run0 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram456_right : Option (Grid 11) := box36653_15_gram456_rightRows.map Grid.ofRows
private theorem box36653_15_gram456_right_eq : splitChild? row36653Orientation.signs box36653_15_gram456_run0 0 0 0 5 (164259653656738) true = box36653_15_gram456_right := by decide +kernel

private def box36653_15_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram456_left.bind (run row36653Orientation.signs 8 0x80a5a08585a0a083a340a083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_15_gram457_run0 : Option (Grid 11) := box36653_15_gram457_run0Rows.map Grid.ofRows
private theorem box36653_15_gram457_run0_eq : (box36653_15_gram456_left.bind (run row36653Orientation.signs 8 0x80a5a08585a0a083a340a083a350a085a05253805310a285318082508150)) = box36653_15_gram457_run0 := by decide +kernel

private def box36653_15_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram457_run0.bind (run row36653Orientation.signs 7 0x80a5a08585a0a083a340a083a350))).map Grid.toRows)
private def box36653_15_gram457_run8 : Option (Grid 11) := box36653_15_gram457_run8Rows.map Grid.ofRows
private theorem box36653_15_gram457_run8_eq : (box36653_15_gram457_run0.bind (run row36653Orientation.signs 7 0x80a5a08585a0a083a340a083a350)) = box36653_15_gram457_run8 := by decide +kernel

private theorem box36653_15_gram457_run : box36653_15_gram456_left.bind (run row36653Orientation.signs 15 0x80a5a08585a0a083a340a083a350a085a05253805310a285318082508150) = box36653_15_gram457_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x80a5a08585a0a083a340a083a350a085a05253805310a285318082508150 box36653_15_gram457_run0_eq (box36653_15_gram457_run8_eq)

def box36653_15_gram457 : Tree 11 := .close 15 0x80a5a08585a0a083a340a083a350a085a05253805310a285318082508150
private theorem box36653_15_gram457_checked : box36653_15_gram457.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram456_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram457_run (by decide +kernel)

private def box36653_15_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram456_right.bind (run row36653Orientation.signs 8 0x61206032531032104251318081502150))).map Grid.toRows)
private def box36653_15_gram458_run0 : Option (Grid 11) := box36653_15_gram458_run0Rows.map Grid.ofRows
private theorem box36653_15_gram458_run0_eq : (box36653_15_gram456_right.bind (run row36653Orientation.signs 8 0x61206032531032104251318081502150)) = box36653_15_gram458_run0 := by decide +kernel

private theorem box36653_15_gram458_run : box36653_15_gram456_right.bind (run row36653Orientation.signs 8 0x61206032531032104251318081502150) = box36653_15_gram458_run0 :=
  box36653_15_gram458_run0_eq

private def box36653_15_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram458_run0 0 0 0 8 (90587810997658) false).map Grid.toRows)
private def box36653_15_gram458_left : Option (Grid 11) := box36653_15_gram458_leftRows.map Grid.ofRows
private theorem box36653_15_gram458_left_eq : splitChild? row36653Orientation.signs box36653_15_gram458_run0 0 0 0 8 (90587810997658) false = box36653_15_gram458_left := by decide +kernel

private def box36653_15_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram458_run0 0 0 0 8 (90587810997658) true).map Grid.toRows)
private def box36653_15_gram458_right : Option (Grid 11) := box36653_15_gram458_rightRows.map Grid.ofRows
private theorem box36653_15_gram458_right_eq : splitChild? row36653Orientation.signs box36653_15_gram458_run0 0 0 0 8 (90587810997658) true = box36653_15_gram458_right := by decide +kernel

private def box36653_15_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram458_left.bind (run row36653Orientation.signs 8 0x6184645381536153816231626132326153a8a365618464a261a24231438032104286a685a285a18564536582408153804380318082508150))).map Grid.toRows)
private def box36653_15_gram459_run0 : Option (Grid 11) := box36653_15_gram459_run0Rows.map Grid.ofRows
private theorem box36653_15_gram459_run0_eq : (box36653_15_gram458_left.bind (run row36653Orientation.signs 8 0x6184645381536153816231626132326153a8a365618464a261a24231438032104286a685a285a18564536582408153804380318082508150)) = box36653_15_gram459_run0 := by decide +kernel

private def box36653_15_gram459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram459_run0.bind (run row36653Orientation.signs 8 0x6184645381536153816231626132326153a8a365618464a261a24231438032104286a685a285a185))).map Grid.toRows)
private def box36653_15_gram459_run8 : Option (Grid 11) := box36653_15_gram459_run8Rows.map Grid.ofRows
private theorem box36653_15_gram459_run8_eq : (box36653_15_gram459_run0.bind (run row36653Orientation.signs 8 0x6184645381536153816231626132326153a8a365618464a261a24231438032104286a685a285a185)) = box36653_15_gram459_run8 := by decide +kernel

private def box36653_15_gram459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram459_run8.bind (run row36653Orientation.signs 8 0x6184645381536153816231626132326153a8a365618464a2))).map Grid.toRows)
private def box36653_15_gram459_run16 : Option (Grid 11) := box36653_15_gram459_run16Rows.map Grid.ofRows
private theorem box36653_15_gram459_run16_eq : (box36653_15_gram459_run8.bind (run row36653Orientation.signs 8 0x6184645381536153816231626132326153a8a365618464a2)) = box36653_15_gram459_run16 := by decide +kernel

private def box36653_15_gram459_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram459_run16.bind (run row36653Orientation.signs 4 0x6184645381536153))).map Grid.toRows)
private def box36653_15_gram459_run24 : Option (Grid 11) := box36653_15_gram459_run24Rows.map Grid.ofRows
private theorem box36653_15_gram459_run24_eq : (box36653_15_gram459_run16.bind (run row36653Orientation.signs 4 0x6184645381536153)) = box36653_15_gram459_run24 := by decide +kernel

private theorem box36653_15_gram459_run : box36653_15_gram458_left.bind (run row36653Orientation.signs 28 0x6184645381536153816231626132326153a8a365618464a261a24231438032104286a685a285a18564536582408153804380318082508150) = box36653_15_gram459_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x6184645381536153816231626132326153a8a365618464a261a24231438032104286a685a285a18564536582408153804380318082508150 box36653_15_gram459_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x6184645381536153816231626132326153a8a365618464a261a24231438032104286a685a285a185 box36653_15_gram459_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x6184645381536153816231626132326153a8a365618464a2 box36653_15_gram459_run16_eq (box36653_15_gram459_run24_eq)))

def box36653_15_gram459 : Tree 11 := .close 28 0x6184645381536153816231626132326153a8a365618464a261a24231438032104286a685a285a18564536582408153804380318082508150
private theorem box36653_15_gram459_checked : box36653_15_gram459.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram458_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram459_run (by decide +kernel)

private def box36653_15_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram458_right.bind (run row36653Orientation.signs 8 0x50415420428640864083645365826052824165315431432153a842866184a3426431423132606120428661846032643143803210a285618464836582408153804380318082508150))).map Grid.toRows)
private def box36653_15_gram460_run0 : Option (Grid 11) := box36653_15_gram460_run0Rows.map Grid.ofRows
private theorem box36653_15_gram460_run0_eq : (box36653_15_gram458_right.bind (run row36653Orientation.signs 8 0x50415420428640864083645365826052824165315431432153a842866184a3426431423132606120428661846032643143803210a285618464836582408153804380318082508150)) = box36653_15_gram460_run0 := by decide +kernel

private def box36653_15_gram460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram460_run0.bind (run row36653Orientation.signs 8 0x50415420428640864083645365826052824165315431432153a842866184a3426431423132606120428661846032643143803210a2856184))).map Grid.toRows)
private def box36653_15_gram460_run8 : Option (Grid 11) := box36653_15_gram460_run8Rows.map Grid.ofRows
private theorem box36653_15_gram460_run8_eq : (box36653_15_gram460_run0.bind (run row36653Orientation.signs 8 0x50415420428640864083645365826052824165315431432153a842866184a3426431423132606120428661846032643143803210a2856184)) = box36653_15_gram460_run8 := by decide +kernel

private def box36653_15_gram460_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram460_run8.bind (run row36653Orientation.signs 8 0x50415420428640864083645365826052824165315431432153a842866184a3426431423132606120))).map Grid.toRows)
private def box36653_15_gram460_run16 : Option (Grid 11) := box36653_15_gram460_run16Rows.map Grid.ofRows
private theorem box36653_15_gram460_run16_eq : (box36653_15_gram460_run8.bind (run row36653Orientation.signs 8 0x50415420428640864083645365826052824165315431432153a842866184a3426431423132606120)) = box36653_15_gram460_run16 := by decide +kernel

private def box36653_15_gram460_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram460_run16.bind (run row36653Orientation.signs 8 0x504154204286408640836453658260528241653154314321))).map Grid.toRows)
private def box36653_15_gram460_run24 : Option (Grid 11) := box36653_15_gram460_run24Rows.map Grid.ofRows
private theorem box36653_15_gram460_run24_eq : (box36653_15_gram460_run16.bind (run row36653Orientation.signs 8 0x504154204286408640836453658260528241653154314321)) = box36653_15_gram460_run24 := by decide +kernel

private def box36653_15_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram460_run24.bind (run row36653Orientation.signs 4 0x5041542042864086))).map Grid.toRows)
private def box36653_15_gram460_run32 : Option (Grid 11) := box36653_15_gram460_run32Rows.map Grid.ofRows
private theorem box36653_15_gram460_run32_eq : (box36653_15_gram460_run24.bind (run row36653Orientation.signs 4 0x5041542042864086)) = box36653_15_gram460_run32 := by decide +kernel

private theorem box36653_15_gram460_run : box36653_15_gram458_right.bind (run row36653Orientation.signs 36 0x50415420428640864083645365826052824165315431432153a842866184a3426431423132606120428661846032643143803210a285618464836582408153804380318082508150) = box36653_15_gram460_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x50415420428640864083645365826052824165315431432153a842866184a3426431423132606120428661846032643143803210a285618464836582408153804380318082508150 box36653_15_gram460_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x50415420428640864083645365826052824165315431432153a842866184a3426431423132606120428661846032643143803210a2856184 box36653_15_gram460_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x50415420428640864083645365826052824165315431432153a842866184a3426431423132606120 box36653_15_gram460_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x504154204286408640836453658260528241653154314321 box36653_15_gram460_run24_eq (box36653_15_gram460_run32_eq))))

def box36653_15_gram460 : Tree 11 := .close 36 0x50415420428640864083645365826052824165315431432153a842866184a3426431423132606120428661846032643143803210a285618464836582408153804380318082508150
private theorem box36653_15_gram460_checked : box36653_15_gram460.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram458_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram460_run (by decide +kernel)

def box36653_15_gram458 : Tree 11 := .split 8 0x61206032531032104251318081502150 0 8 (90587810997658) box36653_15_gram459 box36653_15_gram460
private theorem box36653_15_gram458_checked : box36653_15_gram458.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram456_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram458_run box36653_15_gram458_left_eq box36653_15_gram458_right_eq box36653_15_gram459_checked box36653_15_gram460_checked

def box36653_15_gram456 : Tree 11 := .split 2 0x43804051 0 5 (164259653656738) box36653_15_gram457 box36653_15_gram458
private theorem box36653_15_gram456_checked : box36653_15_gram456.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram455_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram456_run box36653_15_gram456_left_eq box36653_15_gram456_right_eq box36653_15_gram457_checked box36653_15_gram458_checked

private def box36653_15_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram455_right.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_15_gram461_run0 : Option (Grid 11) := box36653_15_gram461_run0Rows.map Grid.ofRows
private theorem box36653_15_gram461_run0_eq : (box36653_15_gram455_right.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_15_gram461_run0 := by decide +kernel

private theorem box36653_15_gram461_run : box36653_15_gram455_right.bind (run row36653Orientation.signs 2 0x31808150) = box36653_15_gram461_run0 :=
  box36653_15_gram461_run0_eq

private def box36653_15_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram461_run0 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram461_left : Option (Grid 11) := box36653_15_gram461_leftRows.map Grid.ofRows
private theorem box36653_15_gram461_left_eq : splitChild? row36653Orientation.signs box36653_15_gram461_run0 0 0 0 5 (164259653656738) false = box36653_15_gram461_left := by decide +kernel

private def box36653_15_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram461_run0 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram461_right : Option (Grid 11) := box36653_15_gram461_rightRows.map Grid.ofRows
private theorem box36653_15_gram461_right_eq : splitChild? row36653Orientation.signs box36653_15_gram461_run0 0 0 0 5 (164259653656738) true = box36653_15_gram461_right := by decide +kernel

private def box36653_15_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram461_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a285408182508150))).map Grid.toRows)
private def box36653_15_gram462_run0 : Option (Grid 11) := box36653_15_gram462_run0Rows.map Grid.ofRows
private theorem box36653_15_gram462_run0_eq : (box36653_15_gram461_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a285408182508150)) = box36653_15_gram462_run0 := by decide +kernel

private def box36653_15_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram462_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_15_gram462_run8 : Option (Grid 11) := box36653_15_gram462_run8Rows.map Grid.ofRows
private theorem box36653_15_gram462_run8_eq : (box36653_15_gram462_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_15_gram462_run8 := by decide +kernel

private theorem box36653_15_gram462_run : box36653_15_gram461_left.bind (run row36653Orientation.signs 10 0x80a5a083a340a085a0524380a285408182508150) = box36653_15_gram462_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a340a085a0524380a285408182508150 box36653_15_gram462_run0_eq (box36653_15_gram462_run8_eq)

def box36653_15_gram462 : Tree 11 := .close 10 0x80a5a083a340a085a0524380a285408182508150
private theorem box36653_15_gram462_checked : box36653_15_gram462.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram461_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram462_run (by decide +kernel)

private def box36653_15_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram461_right.bind (run row36653Orientation.signs 8 0x53a8a340a085a05243804210a28540818250815021505310))).map Grid.toRows)
private def box36653_15_gram463_run0 : Option (Grid 11) := box36653_15_gram463_run0Rows.map Grid.ofRows
private theorem box36653_15_gram463_run0_eq : (box36653_15_gram461_right.bind (run row36653Orientation.signs 8 0x53a8a340a085a05243804210a28540818250815021505310)) = box36653_15_gram463_run0 := by decide +kernel

private def box36653_15_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram463_run0.bind (run row36653Orientation.signs 4 0x53a8a340a085a052))).map Grid.toRows)
private def box36653_15_gram463_run8 : Option (Grid 11) := box36653_15_gram463_run8Rows.map Grid.ofRows
private theorem box36653_15_gram463_run8_eq : (box36653_15_gram463_run0.bind (run row36653Orientation.signs 4 0x53a8a340a085a052)) = box36653_15_gram463_run8 := by decide +kernel

private theorem box36653_15_gram463_run : box36653_15_gram461_right.bind (run row36653Orientation.signs 12 0x53a8a340a085a05243804210a28540818250815021505310) = box36653_15_gram463_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x53a8a340a085a05243804210a28540818250815021505310 box36653_15_gram463_run0_eq (box36653_15_gram463_run8_eq)

private def box36653_15_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram463_run8 0 0 0 8 (90587810997658) false).map Grid.toRows)
private def box36653_15_gram463_left : Option (Grid 11) := box36653_15_gram463_leftRows.map Grid.ofRows
private theorem box36653_15_gram463_left_eq : splitChild? row36653Orientation.signs box36653_15_gram463_run8 0 0 0 8 (90587810997658) false = box36653_15_gram463_left := by decide +kernel

private def box36653_15_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram463_run8 0 0 0 8 (90587810997658) true).map Grid.toRows)
private def box36653_15_gram463_right : Option (Grid 11) := box36653_15_gram463_rightRows.map Grid.ofRows
private theorem box36653_15_gram463_right_eq : splitChild? row36653Orientation.signs box36653_15_gram463_run8 0 0 0 8 (90587810997658) true = box36653_15_gram463_right := by decide +kernel

private def box36653_15_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram463_left.bind (run row36653Orientation.signs 8 0x31626132326161506120321060a8a6856184a0836453658253804380318082508150))).map Grid.toRows)
private def box36653_15_gram464_run0 : Option (Grid 11) := box36653_15_gram464_run0Rows.map Grid.ofRows
private theorem box36653_15_gram464_run0_eq : (box36653_15_gram463_left.bind (run row36653Orientation.signs 8 0x31626132326161506120321060a8a6856184a0836453658253804380318082508150)) = box36653_15_gram464_run0 := by decide +kernel

private def box36653_15_gram464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram464_run0.bind (run row36653Orientation.signs 8 0x31626132326161506120321060a8a6856184))).map Grid.toRows)
private def box36653_15_gram464_run8 : Option (Grid 11) := box36653_15_gram464_run8Rows.map Grid.ofRows
private theorem box36653_15_gram464_run8_eq : (box36653_15_gram464_run0.bind (run row36653Orientation.signs 8 0x31626132326161506120321060a8a6856184)) = box36653_15_gram464_run8 := by decide +kernel

private def box36653_15_gram464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram464_run8.bind (run row36653Orientation.signs 1 0x3162))).map Grid.toRows)
private def box36653_15_gram464_run16 : Option (Grid 11) := box36653_15_gram464_run16Rows.map Grid.ofRows
private theorem box36653_15_gram464_run16_eq : (box36653_15_gram464_run8.bind (run row36653Orientation.signs 1 0x3162)) = box36653_15_gram464_run16 := by decide +kernel

private theorem box36653_15_gram464_run : box36653_15_gram463_left.bind (run row36653Orientation.signs 17 0x31626132326161506120321060a8a6856184a0836453658253804380318082508150) = box36653_15_gram464_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x31626132326161506120321060a8a6856184a0836453658253804380318082508150 box36653_15_gram464_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x31626132326161506120321060a8a6856184 box36653_15_gram464_run8_eq (box36653_15_gram464_run16_eq))

def box36653_15_gram464 : Tree 11 := .close 17 0x31626132326161506120321060a8a6856184a0836453658253804380318082508150
private theorem box36653_15_gram464_checked : box36653_15_gram464.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram463_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram464_run (by decide +kernel)

private def box36653_15_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram463_right.bind (run row36653Orientation.signs 8 0x31623142613232414380612032104286618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_15_gram465_run0 : Option (Grid 11) := box36653_15_gram465_run0Rows.map Grid.ofRows
private theorem box36653_15_gram465_run0_eq : (box36653_15_gram463_right.bind (run row36653Orientation.signs 8 0x31623142613232414380612032104286618464536582408153804380318082508150)) = box36653_15_gram465_run0 := by decide +kernel

private def box36653_15_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram465_run0.bind (run row36653Orientation.signs 8 0x316231426132324143806120321042866184))).map Grid.toRows)
private def box36653_15_gram465_run8 : Option (Grid 11) := box36653_15_gram465_run8Rows.map Grid.ofRows
private theorem box36653_15_gram465_run8_eq : (box36653_15_gram465_run0.bind (run row36653Orientation.signs 8 0x316231426132324143806120321042866184)) = box36653_15_gram465_run8 := by decide +kernel

private def box36653_15_gram465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram465_run8.bind (run row36653Orientation.signs 1 0x3162))).map Grid.toRows)
private def box36653_15_gram465_run16 : Option (Grid 11) := box36653_15_gram465_run16Rows.map Grid.ofRows
private theorem box36653_15_gram465_run16_eq : (box36653_15_gram465_run8.bind (run row36653Orientation.signs 1 0x3162)) = box36653_15_gram465_run16 := by decide +kernel

private theorem box36653_15_gram465_run : box36653_15_gram463_right.bind (run row36653Orientation.signs 17 0x31623142613232414380612032104286618464536582408153804380318082508150) = box36653_15_gram465_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x31623142613232414380612032104286618464536582408153804380318082508150 box36653_15_gram465_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x316231426132324143806120321042866184 box36653_15_gram465_run8_eq (box36653_15_gram465_run16_eq))

def box36653_15_gram465 : Tree 11 := .close 17 0x31623142613232414380612032104286618464536582408153804380318082508150
private theorem box36653_15_gram465_checked : box36653_15_gram465.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram463_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram465_run (by decide +kernel)

def box36653_15_gram463 : Tree 11 := .split 12 0x53a8a340a085a05243804210a28540818250815021505310 0 8 (90587810997658) box36653_15_gram464 box36653_15_gram465
private theorem box36653_15_gram463_checked : box36653_15_gram463.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram461_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram463_run box36653_15_gram463_left_eq box36653_15_gram463_right_eq box36653_15_gram464_checked box36653_15_gram465_checked

def box36653_15_gram461 : Tree 11 := .split 2 0x31808150 0 5 (164259653656738) box36653_15_gram462 box36653_15_gram463
private theorem box36653_15_gram461_checked : box36653_15_gram461.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram455_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram461_run box36653_15_gram461_left_eq box36653_15_gram461_right_eq box36653_15_gram462_checked box36653_15_gram463_checked

def box36653_15_gram455 : Tree 11 := .split 0 0x0 5 8 (-78309170554478) box36653_15_gram456 box36653_15_gram461
private theorem box36653_15_gram455_checked : box36653_15_gram455.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram445_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram455_run box36653_15_gram455_left_eq box36653_15_gram455_right_eq box36653_15_gram456_checked box36653_15_gram461_checked

def box36653_15_gram445 : Tree 11 := .split 0 0x0 0 8 (78309170554478) box36653_15_gram446 box36653_15_gram455
theorem box36653_15_gram445_checked : box36653_15_gram445.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram444_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram445_run box36653_15_gram445_left_eq box36653_15_gram445_right_eq box36653_15_gram446_checked box36653_15_gram455_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
