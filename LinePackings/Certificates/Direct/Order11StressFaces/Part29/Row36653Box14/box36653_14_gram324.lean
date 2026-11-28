module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_14_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram296_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram324_run0 : Option (Grid 11) := box36653_14_gram324_run0Rows.map Grid.ofRows
private theorem box36653_14_gram324_run0_eq : (box36653_14_gram296_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram324_run0 := by decide +kernel

private theorem box36653_14_gram324_run : box36653_14_gram296_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram324_run0 :=
  box36653_14_gram324_run0_eq

private def box36653_14_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram324_run0 0 0 0 8 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram324_left : Option (Grid 11) := box36653_14_gram324_leftRows.map Grid.ofRows
private theorem box36653_14_gram324_left_eq : splitChild? row36653Orientation.signs box36653_14_gram324_run0 0 0 0 8 (77382656350752) false = box36653_14_gram324_left := by decide +kernel

private def box36653_14_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram324_run0 0 0 0 8 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram324_right : Option (Grid 11) := box36653_14_gram324_rightRows.map Grid.ofRows
private theorem box36653_14_gram324_right_eq : splitChild? row36653Orientation.signs box36653_14_gram324_run0 0 0 0 8 (77382656350752) true = box36653_14_gram324_right := by decide +kernel

private theorem box36653_14_gram325_run : box36653_14_gram324_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram324_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram324_left

private def box36653_14_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram324_left 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram325_left : Option (Grid 11) := box36653_14_gram325_leftRows.map Grid.ofRows
private theorem box36653_14_gram325_left_eq : splitChild? row36653Orientation.signs box36653_14_gram324_left 0 0 5 8 (-126695877778564) false = box36653_14_gram325_left := by decide +kernel

private def box36653_14_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram324_left 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram325_right : Option (Grid 11) := box36653_14_gram325_rightRows.map Grid.ofRows
private theorem box36653_14_gram325_right_eq : splitChild? row36653Orientation.signs box36653_14_gram324_left 0 0 5 8 (-126695877778564) true = box36653_14_gram325_right := by decide +kernel

private def box36653_14_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram325_left.bind (run row36653Orientation.signs 4 0x4085605240516580))).map Grid.toRows)
private def box36653_14_gram326_run0 : Option (Grid 11) := box36653_14_gram326_run0Rows.map Grid.ofRows
private theorem box36653_14_gram326_run0_eq : (box36653_14_gram325_left.bind (run row36653Orientation.signs 4 0x4085605240516580)) = box36653_14_gram326_run0 := by decide +kernel

private theorem box36653_14_gram326_run : box36653_14_gram325_left.bind (run row36653Orientation.signs 4 0x4085605240516580) = box36653_14_gram326_run0 :=
  box36653_14_gram326_run0_eq

private def box36653_14_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram326_run0 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram326_left : Option (Grid 11) := box36653_14_gram326_leftRows.map Grid.ofRows
private theorem box36653_14_gram326_left_eq : splitChild? row36653Orientation.signs box36653_14_gram326_run0 0 0 0 5 (188337404563329) false = box36653_14_gram326_left := by decide +kernel

private def box36653_14_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram326_run0 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram326_right : Option (Grid 11) := box36653_14_gram326_rightRows.map Grid.ofRows
private theorem box36653_14_gram326_right_eq : splitChild? row36653Orientation.signs box36653_14_gram326_run0 0 0 0 5 (188337404563329) true = box36653_14_gram326_right := by decide +kernel

private def box36653_14_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram326_left.bind (run row36653Orientation.signs 8 0xa6856520612064a8a685605240515480652061846052815021506520))).map Grid.toRows)
private def box36653_14_gram327_run0 : Option (Grid 11) := box36653_14_gram327_run0Rows.map Grid.ofRows
private theorem box36653_14_gram327_run0_eq : (box36653_14_gram326_left.bind (run row36653Orientation.signs 8 0xa6856520612064a8a685605240515480652061846052815021506520)) = box36653_14_gram327_run0 := by decide +kernel

private def box36653_14_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram327_run0.bind (run row36653Orientation.signs 6 0xa6856520612064a8a6856052))).map Grid.toRows)
private def box36653_14_gram327_run8 : Option (Grid 11) := box36653_14_gram327_run8Rows.map Grid.ofRows
private theorem box36653_14_gram327_run8_eq : (box36653_14_gram327_run0.bind (run row36653Orientation.signs 6 0xa6856520612064a8a6856052)) = box36653_14_gram327_run8 := by decide +kernel

private theorem box36653_14_gram327_run : box36653_14_gram326_left.bind (run row36653Orientation.signs 14 0xa6856520612064a8a685605240515480652061846052815021506520) = box36653_14_gram327_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa6856520612064a8a685605240515480652061846052815021506520 box36653_14_gram327_run0_eq (box36653_14_gram327_run8_eq)

private def box36653_14_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram327_run8 0 0 0 8 (65054350993799) false).map Grid.toRows)
private def box36653_14_gram327_left : Option (Grid 11) := box36653_14_gram327_leftRows.map Grid.ofRows
private theorem box36653_14_gram327_left_eq : splitChild? row36653Orientation.signs box36653_14_gram327_run8 0 0 0 8 (65054350993799) false = box36653_14_gram327_left := by decide +kernel

private def box36653_14_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram327_run8 0 0 0 8 (65054350993799) true).map Grid.toRows)
private def box36653_14_gram327_right : Option (Grid 11) := box36653_14_gram327_rightRows.map Grid.ofRows
private theorem box36653_14_gram327_right_eq : splitChild? row36653Orientation.signs box36653_14_gram327_run8 0 0 0 8 (65054350993799) true = box36653_14_gram327_right := by decide +kernel

private def box36653_14_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram327_left.bind (run row36653Orientation.signs 8 0x50626580608440a264a0a6804286a054a08364a2a0514051548042104286a35464a2a142405154804380531042104286a285a364405164315480538043803180825081508210))).map Grid.toRows)
private def box36653_14_gram328_run0 : Option (Grid 11) := box36653_14_gram328_run0Rows.map Grid.ofRows
private theorem box36653_14_gram328_run0_eq : (box36653_14_gram327_left.bind (run row36653Orientation.signs 8 0x50626580608440a264a0a6804286a054a08364a2a0514051548042104286a35464a2a142405154804380531042104286a285a364405164315480538043803180825081508210)) = box36653_14_gram328_run0 := by decide +kernel

private def box36653_14_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram328_run0.bind (run row36653Orientation.signs 8 0x50626580608440a264a0a6804286a054a08364a2a0514051548042104286a35464a2a142405154804380531042104286a285a3644051))).map Grid.toRows)
private def box36653_14_gram328_run8 : Option (Grid 11) := box36653_14_gram328_run8Rows.map Grid.ofRows
private theorem box36653_14_gram328_run8_eq : (box36653_14_gram328_run0.bind (run row36653Orientation.signs 8 0x50626580608440a264a0a6804286a054a08364a2a0514051548042104286a35464a2a142405154804380531042104286a285a3644051)) = box36653_14_gram328_run8 := by decide +kernel

private def box36653_14_gram328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram328_run8.bind (run row36653Orientation.signs 8 0x50626580608440a264a0a6804286a054a08364a2a0514051548042104286a35464a2a1424051))).map Grid.toRows)
private def box36653_14_gram328_run16 : Option (Grid 11) := box36653_14_gram328_run16Rows.map Grid.ofRows
private theorem box36653_14_gram328_run16_eq : (box36653_14_gram328_run8.bind (run row36653Orientation.signs 8 0x50626580608440a264a0a6804286a054a08364a2a0514051548042104286a35464a2a1424051)) = box36653_14_gram328_run16 := by decide +kernel

private def box36653_14_gram328_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram328_run16.bind (run row36653Orientation.signs 8 0x50626580608440a264a0a6804286a054a08364a2a051))).map Grid.toRows)
private def box36653_14_gram328_run24 : Option (Grid 11) := box36653_14_gram328_run24Rows.map Grid.ofRows
private theorem box36653_14_gram328_run24_eq : (box36653_14_gram328_run16.bind (run row36653Orientation.signs 8 0x50626580608440a264a0a6804286a054a08364a2a051)) = box36653_14_gram328_run24 := by decide +kernel

private def box36653_14_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram328_run24.bind (run row36653Orientation.signs 3 0x506265806084))).map Grid.toRows)
private def box36653_14_gram328_run32 : Option (Grid 11) := box36653_14_gram328_run32Rows.map Grid.ofRows
private theorem box36653_14_gram328_run32_eq : (box36653_14_gram328_run24.bind (run row36653Orientation.signs 3 0x506265806084)) = box36653_14_gram328_run32 := by decide +kernel

private theorem box36653_14_gram328_run : box36653_14_gram327_left.bind (run row36653Orientation.signs 35 0x50626580608440a264a0a6804286a054a08364a2a0514051548042104286a35464a2a142405154804380531042104286a285a364405164315480538043803180825081508210) = box36653_14_gram328_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x50626580608440a264a0a6804286a054a08364a2a0514051548042104286a35464a2a142405154804380531042104286a285a364405164315480538043803180825081508210 box36653_14_gram328_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x50626580608440a264a0a6804286a054a08364a2a0514051548042104286a35464a2a142405154804380531042104286a285a3644051 box36653_14_gram328_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x50626580608440a264a0a6804286a054a08364a2a0514051548042104286a35464a2a1424051 box36653_14_gram328_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x50626580608440a264a0a6804286a054a08364a2a051 box36653_14_gram328_run24_eq (box36653_14_gram328_run32_eq))))

def box36653_14_gram328 : Tree 11 := .close 35 0x50626580608440a264a0a6804286a054a08364a2a0514051548042104286a35464a2a142405154804380531042104286a285a364405164315480538043803180825081508210
private theorem box36653_14_gram328_checked : box36653_14_gram328.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram327_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram328_run (by decide +kernel)

private def box36653_14_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram327_right.bind (run row36653Orientation.signs 8 0x806460524051648065205410408660524051643165805480438031808150))).map Grid.toRows)
private def box36653_14_gram329_run0 : Option (Grid 11) := box36653_14_gram329_run0Rows.map Grid.ofRows
private theorem box36653_14_gram329_run0_eq : (box36653_14_gram327_right.bind (run row36653Orientation.signs 8 0x806460524051648065205410408660524051643165805480438031808150)) = box36653_14_gram329_run0 := by decide +kernel

private def box36653_14_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram329_run0.bind (run row36653Orientation.signs 7 0x8064605240516480652054104086))).map Grid.toRows)
private def box36653_14_gram329_run8 : Option (Grid 11) := box36653_14_gram329_run8Rows.map Grid.ofRows
private theorem box36653_14_gram329_run8_eq : (box36653_14_gram329_run0.bind (run row36653Orientation.signs 7 0x8064605240516480652054104086)) = box36653_14_gram329_run8 := by decide +kernel

private theorem box36653_14_gram329_run : box36653_14_gram327_right.bind (run row36653Orientation.signs 15 0x806460524051648065205410408660524051643165805480438031808150) = box36653_14_gram329_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x806460524051648065205410408660524051643165805480438031808150 box36653_14_gram329_run0_eq (box36653_14_gram329_run8_eq)

def box36653_14_gram329 : Tree 11 := .close 15 0x806460524051648065205410408660524051643165805480438031808150
private theorem box36653_14_gram329_checked : box36653_14_gram329.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram327_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram329_run (by decide +kernel)

def box36653_14_gram327 : Tree 11 := .split 14 0xa6856520612064a8a685605240515480652061846052815021506520 0 8 (65054350993799) box36653_14_gram328 box36653_14_gram329
private theorem box36653_14_gram327_checked : box36653_14_gram327.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram326_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram327_run box36653_14_gram327_left_eq box36653_14_gram327_right_eq box36653_14_gram328_checked box36653_14_gram329_checked

private def box36653_14_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram326_right.bind (run row36653Orientation.signs 8 0x50414086645360525480438065205320321060524051658054803180815021506520))).map Grid.toRows)
private def box36653_14_gram330_run0 : Option (Grid 11) := box36653_14_gram330_run0Rows.map Grid.ofRows
private theorem box36653_14_gram330_run0_eq : (box36653_14_gram326_right.bind (run row36653Orientation.signs 8 0x50414086645360525480438065205320321060524051658054803180815021506520)) = box36653_14_gram330_run0 := by decide +kernel

private def box36653_14_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram330_run0.bind (run row36653Orientation.signs 8 0x504140866453605254804380652053203210))).map Grid.toRows)
private def box36653_14_gram330_run8 : Option (Grid 11) := box36653_14_gram330_run8Rows.map Grid.ofRows
private theorem box36653_14_gram330_run8_eq : (box36653_14_gram330_run0.bind (run row36653Orientation.signs 8 0x504140866453605254804380652053203210)) = box36653_14_gram330_run8 := by decide +kernel

private def box36653_14_gram330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram330_run8.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_14_gram330_run16 : Option (Grid 11) := box36653_14_gram330_run16Rows.map Grid.ofRows
private theorem box36653_14_gram330_run16_eq : (box36653_14_gram330_run8.bind (run row36653Orientation.signs 1 0x5041)) = box36653_14_gram330_run16 := by decide +kernel

private theorem box36653_14_gram330_run : box36653_14_gram326_right.bind (run row36653Orientation.signs 17 0x50414086645360525480438065205320321060524051658054803180815021506520) = box36653_14_gram330_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x50414086645360525480438065205320321060524051658054803180815021506520 box36653_14_gram330_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x504140866453605254804380652053203210 box36653_14_gram330_run8_eq (box36653_14_gram330_run16_eq))

def box36653_14_gram330 : Tree 11 := .close 17 0x50414086645360525480438065205320321060524051658054803180815021506520
private theorem box36653_14_gram330_checked : box36653_14_gram330.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram326_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram330_run (by decide +kernel)

def box36653_14_gram326 : Tree 11 := .split 4 0x4085605240516580 0 5 (188337404563329) box36653_14_gram327 box36653_14_gram330
private theorem box36653_14_gram326_checked : box36653_14_gram326.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram325_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram326_run box36653_14_gram326_left_eq box36653_14_gram326_right_eq box36653_14_gram327_checked box36653_14_gram330_checked

private theorem box36653_14_gram331_run : box36653_14_gram325_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram325_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram325_right

private def box36653_14_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram325_right 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram331_left : Option (Grid 11) := box36653_14_gram331_leftRows.map Grid.ofRows
private theorem box36653_14_gram331_left_eq : splitChild? row36653Orientation.signs box36653_14_gram325_right 0 0 0 5 (188337404563329) false = box36653_14_gram331_left := by decide +kernel

private def box36653_14_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram325_right 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram331_right : Option (Grid 11) := box36653_14_gram331_rightRows.map Grid.ofRows
private theorem box36653_14_gram331_right_eq : splitChild? row36653Orientation.signs box36653_14_gram325_right 0 0 0 5 (188337404563329) true = box36653_14_gram331_right := by decide +kernel

private def box36653_14_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram331_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram332_run0 : Option (Grid 11) := box36653_14_gram332_run0Rows.map Grid.ofRows
private theorem box36653_14_gram332_run0_eq : (box36653_14_gram331_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram332_run0 := by decide +kernel

private theorem box36653_14_gram332_run : box36653_14_gram331_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram332_run0 :=
  box36653_14_gram332_run0_eq

private def box36653_14_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram332_run0 0 0 0 8 (65054350993799) false).map Grid.toRows)
private def box36653_14_gram332_left : Option (Grid 11) := box36653_14_gram332_leftRows.map Grid.ofRows
private theorem box36653_14_gram332_left_eq : splitChild? row36653Orientation.signs box36653_14_gram332_run0 0 0 0 8 (65054350993799) false = box36653_14_gram332_left := by decide +kernel

private def box36653_14_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram332_run0 0 0 0 8 (65054350993799) true).map Grid.toRows)
private def box36653_14_gram332_right : Option (Grid 11) := box36653_14_gram332_rightRows.map Grid.ofRows
private theorem box36653_14_gram332_right_eq : splitChild? row36653Orientation.signs box36653_14_gram332_run0 0 0 0 8 (65054350993799) true = box36653_14_gram332_right := by decide +kernel

private def box36653_14_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram332_left.bind (run row36653Orientation.signs 8 0x438040515480405161205310321031808150))).map Grid.toRows)
private def box36653_14_gram333_run0 : Option (Grid 11) := box36653_14_gram333_run0Rows.map Grid.ofRows
private theorem box36653_14_gram333_run0_eq : (box36653_14_gram332_left.bind (run row36653Orientation.signs 8 0x438040515480405161205310321031808150)) = box36653_14_gram333_run0 := by decide +kernel

private def box36653_14_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram333_run0.bind (run row36653Orientation.signs 1 0x4380))).map Grid.toRows)
private def box36653_14_gram333_run8 : Option (Grid 11) := box36653_14_gram333_run8Rows.map Grid.ofRows
private theorem box36653_14_gram333_run8_eq : (box36653_14_gram333_run0.bind (run row36653Orientation.signs 1 0x4380)) = box36653_14_gram333_run8 := by decide +kernel

private theorem box36653_14_gram333_run : box36653_14_gram332_left.bind (run row36653Orientation.signs 9 0x438040515480405161205310321031808150) = box36653_14_gram333_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x438040515480405161205310321031808150 box36653_14_gram333_run0_eq (box36653_14_gram333_run8_eq)

private def box36653_14_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram333_run8 0 0 5 8 (-114367572421611) false).map Grid.toRows)
private def box36653_14_gram333_left : Option (Grid 11) := box36653_14_gram333_leftRows.map Grid.ofRows
private theorem box36653_14_gram333_left_eq : splitChild? row36653Orientation.signs box36653_14_gram333_run8 0 0 5 8 (-114367572421611) false = box36653_14_gram333_left := by decide +kernel

private def box36653_14_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram333_run8 0 0 5 8 (-114367572421611) true).map Grid.toRows)
private def box36653_14_gram333_right : Option (Grid 11) := box36653_14_gram333_rightRows.map Grid.ofRows
private theorem box36653_14_gram333_right_eq : splitChild? row36653Orientation.signs box36653_14_gram333_run8 0 0 5 8 (-114367572421611) true = box36653_14_gram333_right := by decide +kernel

private def box36653_14_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram333_left.bind (run row36653Orientation.signs 8 0x10633162615260523261653161846453658254805380318082508150))).map Grid.toRows)
private def box36653_14_gram334_run0 : Option (Grid 11) := box36653_14_gram334_run0Rows.map Grid.ofRows
private theorem box36653_14_gram334_run0_eq : (box36653_14_gram333_left.bind (run row36653Orientation.signs 8 0x10633162615260523261653161846453658254805380318082508150)) = box36653_14_gram334_run0 := by decide +kernel

private def box36653_14_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram334_run0.bind (run row36653Orientation.signs 6 0x106331626152605232616531))).map Grid.toRows)
private def box36653_14_gram334_run8 : Option (Grid 11) := box36653_14_gram334_run8Rows.map Grid.ofRows
private theorem box36653_14_gram334_run8_eq : (box36653_14_gram334_run0.bind (run row36653Orientation.signs 6 0x106331626152605232616531)) = box36653_14_gram334_run8 := by decide +kernel

private theorem box36653_14_gram334_run : box36653_14_gram333_left.bind (run row36653Orientation.signs 14 0x10633162615260523261653161846453658254805380318082508150) = box36653_14_gram334_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x10633162615260523261653161846453658254805380318082508150 box36653_14_gram334_run0_eq (box36653_14_gram334_run8_eq)

def box36653_14_gram334 : Tree 11 := .close 14 0x10633162615260523261653161846453658254805380318082508150
private theorem box36653_14_gram334_checked : box36653_14_gram334.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram333_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram334_run (by decide +kernel)

private def box36653_14_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram333_right.bind (run row36653Orientation.signs 8 0x3162613232616120321061846453658260325380318082508150))).map Grid.toRows)
private def box36653_14_gram335_run0 : Option (Grid 11) := box36653_14_gram335_run0Rows.map Grid.ofRows
private theorem box36653_14_gram335_run0_eq : (box36653_14_gram333_right.bind (run row36653Orientation.signs 8 0x3162613232616120321061846453658260325380318082508150)) = box36653_14_gram335_run0 := by decide +kernel

private def box36653_14_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram335_run0.bind (run row36653Orientation.signs 5 0x31626132326161203210))).map Grid.toRows)
private def box36653_14_gram335_run8 : Option (Grid 11) := box36653_14_gram335_run8Rows.map Grid.ofRows
private theorem box36653_14_gram335_run8_eq : (box36653_14_gram335_run0.bind (run row36653Orientation.signs 5 0x31626132326161203210)) = box36653_14_gram335_run8 := by decide +kernel

private theorem box36653_14_gram335_run : box36653_14_gram333_right.bind (run row36653Orientation.signs 13 0x3162613232616120321061846453658260325380318082508150) = box36653_14_gram335_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x3162613232616120321061846453658260325380318082508150 box36653_14_gram335_run0_eq (box36653_14_gram335_run8_eq)

def box36653_14_gram335 : Tree 11 := .close 13 0x3162613232616120321061846453658260325380318082508150
private theorem box36653_14_gram335_checked : box36653_14_gram335.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram333_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram335_run (by decide +kernel)

def box36653_14_gram333 : Tree 11 := .split 9 0x438040515480405161205310321031808150 5 8 (-114367572421611) box36653_14_gram334 box36653_14_gram335
private theorem box36653_14_gram333_checked : box36653_14_gram333.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram332_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram333_run box36653_14_gram333_left_eq box36653_14_gram333_right_eq box36653_14_gram334_checked box36653_14_gram335_checked

private def box36653_14_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram332_right.bind (run row36653Orientation.signs 8 0x438061206032405154805310405131808150))).map Grid.toRows)
private def box36653_14_gram336_run0 : Option (Grid 11) := box36653_14_gram336_run0Rows.map Grid.ofRows
private theorem box36653_14_gram336_run0_eq : (box36653_14_gram332_right.bind (run row36653Orientation.signs 8 0x438061206032405154805310405131808150)) = box36653_14_gram336_run0 := by decide +kernel

private def box36653_14_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram336_run0.bind (run row36653Orientation.signs 1 0x4380))).map Grid.toRows)
private def box36653_14_gram336_run8 : Option (Grid 11) := box36653_14_gram336_run8Rows.map Grid.ofRows
private theorem box36653_14_gram336_run8_eq : (box36653_14_gram336_run0.bind (run row36653Orientation.signs 1 0x4380)) = box36653_14_gram336_run8 := by decide +kernel

private theorem box36653_14_gram336_run : box36653_14_gram332_right.bind (run row36653Orientation.signs 9 0x438061206032405154805310405131808150) = box36653_14_gram336_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x438061206032405154805310405131808150 box36653_14_gram336_run0_eq (box36653_14_gram336_run8_eq)

private def box36653_14_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram336_run8 0 0 5 8 (-114367572421611) false).map Grid.toRows)
private def box36653_14_gram336_left : Option (Grid 11) := box36653_14_gram336_leftRows.map Grid.ofRows
private theorem box36653_14_gram336_left_eq : splitChild? row36653Orientation.signs box36653_14_gram336_run8 0 0 5 8 (-114367572421611) false = box36653_14_gram336_left := by decide +kernel

private def box36653_14_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram336_run8 0 0 5 8 (-114367572421611) true).map Grid.toRows)
private def box36653_14_gram336_right : Option (Grid 11) := box36653_14_gram336_rightRows.map Grid.ofRows
private theorem box36653_14_gram336_right_eq : splitChild? row36653Orientation.signs box36653_14_gram336_run8 0 0 5 8 (-114367572421611) true = box36653_14_gram336_right := by decide +kernel

private def box36653_14_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram336_left.bind (run row36653Orientation.signs 8 0x1086618481626052613232616531643161206184645365826052658054805380318082508150))).map Grid.toRows)
private def box36653_14_gram337_run0 : Option (Grid 11) := box36653_14_gram337_run0Rows.map Grid.ofRows
private theorem box36653_14_gram337_run0_eq : (box36653_14_gram336_left.bind (run row36653Orientation.signs 8 0x1086618481626052613232616531643161206184645365826052658054805380318082508150)) = box36653_14_gram337_run0 := by decide +kernel

private def box36653_14_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram337_run0.bind (run row36653Orientation.signs 8 0x10866184816260526132326165316431612061846453))).map Grid.toRows)
private def box36653_14_gram337_run8 : Option (Grid 11) := box36653_14_gram337_run8Rows.map Grid.ofRows
private theorem box36653_14_gram337_run8_eq : (box36653_14_gram337_run0.bind (run row36653Orientation.signs 8 0x10866184816260526132326165316431612061846453)) = box36653_14_gram337_run8 := by decide +kernel

private def box36653_14_gram337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram337_run8.bind (run row36653Orientation.signs 3 0x108661848162))).map Grid.toRows)
private def box36653_14_gram337_run16 : Option (Grid 11) := box36653_14_gram337_run16Rows.map Grid.ofRows
private theorem box36653_14_gram337_run16_eq : (box36653_14_gram337_run8.bind (run row36653Orientation.signs 3 0x108661848162)) = box36653_14_gram337_run16 := by decide +kernel

private theorem box36653_14_gram337_run : box36653_14_gram336_left.bind (run row36653Orientation.signs 19 0x1086618481626052613232616531643161206184645365826052658054805380318082508150) = box36653_14_gram337_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x1086618481626052613232616531643161206184645365826052658054805380318082508150 box36653_14_gram337_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x10866184816260526132326165316431612061846453 box36653_14_gram337_run8_eq (box36653_14_gram337_run16_eq))

def box36653_14_gram337 : Tree 11 := .close 19 0x1086618481626052613232616531643161206184645365826052658054805380318082508150
private theorem box36653_14_gram337_checked : box36653_14_gram337.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram336_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram337_run (by decide +kernel)

private def box36653_14_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram336_right.bind (run row36653Orientation.signs 8 0x6052605165316184645361536582538082508150))).map Grid.toRows)
private def box36653_14_gram338_run0 : Option (Grid 11) := box36653_14_gram338_run0Rows.map Grid.ofRows
private theorem box36653_14_gram338_run0_eq : (box36653_14_gram336_right.bind (run row36653Orientation.signs 8 0x6052605165316184645361536582538082508150)) = box36653_14_gram338_run0 := by decide +kernel

private def box36653_14_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram338_run0.bind (run row36653Orientation.signs 2 0x60526051))).map Grid.toRows)
private def box36653_14_gram338_run8 : Option (Grid 11) := box36653_14_gram338_run8Rows.map Grid.ofRows
private theorem box36653_14_gram338_run8_eq : (box36653_14_gram338_run0.bind (run row36653Orientation.signs 2 0x60526051)) = box36653_14_gram338_run8 := by decide +kernel

private theorem box36653_14_gram338_run : box36653_14_gram336_right.bind (run row36653Orientation.signs 10 0x6052605165316184645361536582538082508150) = box36653_14_gram338_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6052605165316184645361536582538082508150 box36653_14_gram338_run0_eq (box36653_14_gram338_run8_eq)

def box36653_14_gram338 : Tree 11 := .close 10 0x6052605165316184645361536582538082508150
private theorem box36653_14_gram338_checked : box36653_14_gram338.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram336_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram338_run (by decide +kernel)

def box36653_14_gram336 : Tree 11 := .split 9 0x438061206032405154805310405131808150 5 8 (-114367572421611) box36653_14_gram337 box36653_14_gram338
private theorem box36653_14_gram336_checked : box36653_14_gram336.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram332_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram336_run box36653_14_gram336_left_eq box36653_14_gram336_right_eq box36653_14_gram337_checked box36653_14_gram338_checked

def box36653_14_gram332 : Tree 11 := .split 1 0x2150 0 8 (65054350993799) box36653_14_gram333 box36653_14_gram336
private theorem box36653_14_gram332_checked : box36653_14_gram332.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram331_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram332_run box36653_14_gram332_left_eq box36653_14_gram332_right_eq box36653_14_gram333_checked box36653_14_gram336_checked

private def box36653_14_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram331_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram339_run0 : Option (Grid 11) := box36653_14_gram339_run0Rows.map Grid.ofRows
private theorem box36653_14_gram339_run0_eq : (box36653_14_gram331_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram339_run0 := by decide +kernel

private theorem box36653_14_gram339_run : box36653_14_gram331_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram339_run0 :=
  box36653_14_gram339_run0_eq

private def box36653_14_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram339_run0 0 0 0 8 (65054350993799) false).map Grid.toRows)
private def box36653_14_gram339_left : Option (Grid 11) := box36653_14_gram339_leftRows.map Grid.ofRows
private theorem box36653_14_gram339_left_eq : splitChild? row36653Orientation.signs box36653_14_gram339_run0 0 0 0 8 (65054350993799) false = box36653_14_gram339_left := by decide +kernel

private def box36653_14_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram339_run0 0 0 0 8 (65054350993799) true).map Grid.toRows)
private def box36653_14_gram339_right : Option (Grid 11) := box36653_14_gram339_rightRows.map Grid.ofRows
private theorem box36653_14_gram339_right_eq : splitChild? row36653Orientation.signs box36653_14_gram339_run0 0 0 0 8 (65054350993799) true = box36653_14_gram339_right := by decide +kernel

private def box36653_14_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram339_left.bind (run row36653Orientation.signs 8 0x43804251405154806520612060324051548053103210405131808150))).map Grid.toRows)
private def box36653_14_gram340_run0 : Option (Grid 11) := box36653_14_gram340_run0Rows.map Grid.ofRows
private theorem box36653_14_gram340_run0_eq : (box36653_14_gram339_left.bind (run row36653Orientation.signs 8 0x43804251405154806520612060324051548053103210405131808150)) = box36653_14_gram340_run0 := by decide +kernel

private def box36653_14_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram340_run0.bind (run row36653Orientation.signs 6 0x438042514051548065206120))).map Grid.toRows)
private def box36653_14_gram340_run8 : Option (Grid 11) := box36653_14_gram340_run8Rows.map Grid.ofRows
private theorem box36653_14_gram340_run8_eq : (box36653_14_gram340_run0.bind (run row36653Orientation.signs 6 0x438042514051548065206120)) = box36653_14_gram340_run8 := by decide +kernel

private theorem box36653_14_gram340_run : box36653_14_gram339_left.bind (run row36653Orientation.signs 14 0x43804251405154806520612060324051548053103210405131808150) = box36653_14_gram340_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x43804251405154806520612060324051548053103210405131808150 box36653_14_gram340_run0_eq (box36653_14_gram340_run8_eq)

private def box36653_14_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram340_run8 0 0 5 8 (-114367572421611) false).map Grid.toRows)
private def box36653_14_gram340_left : Option (Grid 11) := box36653_14_gram340_leftRows.map Grid.ofRows
private theorem box36653_14_gram340_left_eq : splitChild? row36653Orientation.signs box36653_14_gram340_run8 0 0 5 8 (-114367572421611) false = box36653_14_gram340_left := by decide +kernel

private def box36653_14_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram340_run8 0 0 5 8 (-114367572421611) true).map Grid.toRows)
private def box36653_14_gram340_right : Option (Grid 11) := box36653_14_gram340_rightRows.map Grid.ofRows
private theorem box36653_14_gram340_right_eq : splitChild? row36653Orientation.signs box36653_14_gram340_run8 0 0 5 8 (-114367572421611) true = box36653_14_gram340_right := by decide +kernel

private def box36653_14_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram340_left.bind (run row36653Orientation.signs 8 0x5061605160316521602161803180316065206120651021866184816260526531643143806520612040856184645360524051658054805380318082508150))).map Grid.toRows)
private def box36653_14_gram341_run0 : Option (Grid 11) := box36653_14_gram341_run0Rows.map Grid.ofRows
private theorem box36653_14_gram341_run0_eq : (box36653_14_gram340_left.bind (run row36653Orientation.signs 8 0x5061605160316521602161803180316065206120651021866184816260526531643143806520612040856184645360524051658054805380318082508150)) = box36653_14_gram341_run0 := by decide +kernel

private def box36653_14_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram341_run0.bind (run row36653Orientation.signs 8 0x50616051603165216021618031803160652061206510218661848162605265316431438065206120408561846453))).map Grid.toRows)
private def box36653_14_gram341_run8 : Option (Grid 11) := box36653_14_gram341_run8Rows.map Grid.ofRows
private theorem box36653_14_gram341_run8_eq : (box36653_14_gram341_run0.bind (run row36653Orientation.signs 8 0x50616051603165216021618031803160652061206510218661848162605265316431438065206120408561846453)) = box36653_14_gram341_run8 := by decide +kernel

private def box36653_14_gram341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram341_run8.bind (run row36653Orientation.signs 8 0x506160516031652160216180318031606520612065102186618481626052))).map Grid.toRows)
private def box36653_14_gram341_run16 : Option (Grid 11) := box36653_14_gram341_run16Rows.map Grid.ofRows
private theorem box36653_14_gram341_run16_eq : (box36653_14_gram341_run8.bind (run row36653Orientation.signs 8 0x506160516031652160216180318031606520612065102186618481626052)) = box36653_14_gram341_run16 := by decide +kernel

private def box36653_14_gram341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram341_run16.bind (run row36653Orientation.signs 7 0x5061605160316521602161803180))).map Grid.toRows)
private def box36653_14_gram341_run24 : Option (Grid 11) := box36653_14_gram341_run24Rows.map Grid.ofRows
private theorem box36653_14_gram341_run24_eq : (box36653_14_gram341_run16.bind (run row36653Orientation.signs 7 0x5061605160316521602161803180)) = box36653_14_gram341_run24 := by decide +kernel

private theorem box36653_14_gram341_run : box36653_14_gram340_left.bind (run row36653Orientation.signs 31 0x5061605160316521602161803180316065206120651021866184816260526531643143806520612040856184645360524051658054805380318082508150) = box36653_14_gram341_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x5061605160316521602161803180316065206120651021866184816260526531643143806520612040856184645360524051658054805380318082508150 box36653_14_gram341_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x50616051603165216021618031803160652061206510218661848162605265316431438065206120408561846453 box36653_14_gram341_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x506160516031652160216180318031606520612065102186618481626052 box36653_14_gram341_run16_eq (box36653_14_gram341_run24_eq)))

def box36653_14_gram341 : Tree 11 := .close 31 0x5061605160316521602161803180316065206120651021866184816260526531643143806520612040856184645360524051658054805380318082508150
private theorem box36653_14_gram341_checked : box36653_14_gram341.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram340_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram341_run (by decide +kernel)

private def box36653_14_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram340_right.bind (run row36653Orientation.signs 8 0x218681a5a1856184825364a2a162816261523261653142314286a685a285618464536153658253803280318082508150))).map Grid.toRows)
private def box36653_14_gram342_run0 : Option (Grid 11) := box36653_14_gram342_run0Rows.map Grid.ofRows
private theorem box36653_14_gram342_run0_eq : (box36653_14_gram340_right.bind (run row36653Orientation.signs 8 0x218681a5a1856184825364a2a162816261523261653142314286a685a285618464536153658253803280318082508150)) = box36653_14_gram342_run0 := by decide +kernel

private def box36653_14_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram342_run0.bind (run row36653Orientation.signs 8 0x218681a5a1856184825364a2a162816261523261653142314286a685a2856184))).map Grid.toRows)
private def box36653_14_gram342_run8 : Option (Grid 11) := box36653_14_gram342_run8Rows.map Grid.ofRows
private theorem box36653_14_gram342_run8_eq : (box36653_14_gram342_run0.bind (run row36653Orientation.signs 8 0x218681a5a1856184825364a2a162816261523261653142314286a685a2856184)) = box36653_14_gram342_run8 := by decide +kernel

private def box36653_14_gram342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram342_run8.bind (run row36653Orientation.signs 8 0x218681a5a1856184825364a2a1628162))).map Grid.toRows)
private def box36653_14_gram342_run16 : Option (Grid 11) := box36653_14_gram342_run16Rows.map Grid.ofRows
private theorem box36653_14_gram342_run16_eq : (box36653_14_gram342_run8.bind (run row36653Orientation.signs 8 0x218681a5a1856184825364a2a1628162)) = box36653_14_gram342_run16 := by decide +kernel

private theorem box36653_14_gram342_run : box36653_14_gram340_right.bind (run row36653Orientation.signs 24 0x218681a5a1856184825364a2a162816261523261653142314286a685a285618464536153658253803280318082508150) = box36653_14_gram342_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x218681a5a1856184825364a2a162816261523261653142314286a685a285618464536153658253803280318082508150 box36653_14_gram342_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x218681a5a1856184825364a2a162816261523261653142314286a685a2856184 box36653_14_gram342_run8_eq (box36653_14_gram342_run16_eq))

def box36653_14_gram342 : Tree 11 := .close 24 0x218681a5a1856184825364a2a162816261523261653142314286a685a285618464536153658253803280318082508150
private theorem box36653_14_gram342_checked : box36653_14_gram342.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram340_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram342_run (by decide +kernel)

def box36653_14_gram340 : Tree 11 := .split 14 0x43804251405154806520612060324051548053103210405131808150 5 8 (-114367572421611) box36653_14_gram341 box36653_14_gram342
private theorem box36653_14_gram340_checked : box36653_14_gram340.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram339_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram340_run box36653_14_gram340_left_eq box36653_14_gram340_right_eq box36653_14_gram341_checked box36653_14_gram342_checked

private def box36653_14_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram339_right.bind (run row36653Orientation.signs 8 0x618464536052405154804380652053203210605240516580538031808150))).map Grid.toRows)
private def box36653_14_gram343_run0 : Option (Grid 11) := box36653_14_gram343_run0Rows.map Grid.ofRows
private theorem box36653_14_gram343_run0_eq : (box36653_14_gram339_right.bind (run row36653Orientation.signs 8 0x618464536052405154804380652053203210605240516580538031808150)) = box36653_14_gram343_run0 := by decide +kernel

private def box36653_14_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram343_run0.bind (run row36653Orientation.signs 7 0x6184645360524051548043806520))).map Grid.toRows)
private def box36653_14_gram343_run8 : Option (Grid 11) := box36653_14_gram343_run8Rows.map Grid.ofRows
private theorem box36653_14_gram343_run8_eq : (box36653_14_gram343_run0.bind (run row36653Orientation.signs 7 0x6184645360524051548043806520)) = box36653_14_gram343_run8 := by decide +kernel

private theorem box36653_14_gram343_run : box36653_14_gram339_right.bind (run row36653Orientation.signs 15 0x618464536052405154804380652053203210605240516580538031808150) = box36653_14_gram343_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x618464536052405154804380652053203210605240516580538031808150 box36653_14_gram343_run0_eq (box36653_14_gram343_run8_eq)

private def box36653_14_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram343_run8 0 0 5 8 (-114367572421611) false).map Grid.toRows)
private def box36653_14_gram343_left : Option (Grid 11) := box36653_14_gram343_leftRows.map Grid.ofRows
private theorem box36653_14_gram343_left_eq : splitChild? row36653Orientation.signs box36653_14_gram343_run8 0 0 5 8 (-114367572421611) false = box36653_14_gram343_left := by decide +kernel

private def box36653_14_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram343_run8 0 0 5 8 (-114367572421611) true).map Grid.toRows)
private def box36653_14_gram343_right : Option (Grid 11) := box36653_14_gram343_rightRows.map Grid.ofRows
private theorem box36653_14_gram343_right_eq : splitChild? row36653Orientation.signs box36653_14_gram343_run8 0 0 5 8 (-114367572421611) true = box36653_14_gram343_right := by decide +kernel

private def box36653_14_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram343_left.bind (run row36653Orientation.signs 8 0x5420541042104286408664536052405154804380652060524051658054808250))).map Grid.toRows)
private def box36653_14_gram344_run0 : Option (Grid 11) := box36653_14_gram344_run0Rows.map Grid.ofRows
private theorem box36653_14_gram344_run0_eq : (box36653_14_gram343_left.bind (run row36653Orientation.signs 8 0x5420541042104286408664536052405154804380652060524051658054808250)) = box36653_14_gram344_run0 := by decide +kernel

private def box36653_14_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram344_run0.bind (run row36653Orientation.signs 8 0x54205410421042864086645360524051))).map Grid.toRows)
private def box36653_14_gram344_run8 : Option (Grid 11) := box36653_14_gram344_run8Rows.map Grid.ofRows
private theorem box36653_14_gram344_run8_eq : (box36653_14_gram344_run0.bind (run row36653Orientation.signs 8 0x54205410421042864086645360524051)) = box36653_14_gram344_run8 := by decide +kernel

private theorem box36653_14_gram344_run : box36653_14_gram343_left.bind (run row36653Orientation.signs 16 0x5420541042104286408664536052405154804380652060524051658054808250) = box36653_14_gram344_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x5420541042104286408664536052405154804380652060524051658054808250 box36653_14_gram344_run0_eq (box36653_14_gram344_run8_eq)

def box36653_14_gram344 : Tree 11 := .close 16 0x5420541042104286408664536052405154804380652060524051658054808250
private theorem box36653_14_gram344_checked : box36653_14_gram344.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram343_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram344_run (by decide +kernel)

private def box36653_14_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram343_right.bind (run row36653Orientation.signs 8 0x841040868162605265316431432161204286438561846052643153804380318082508150652061204210))).map Grid.toRows)
private def box36653_14_gram345_run0 : Option (Grid 11) := box36653_14_gram345_run0Rows.map Grid.ofRows
private theorem box36653_14_gram345_run0_eq : (box36653_14_gram343_right.bind (run row36653Orientation.signs 8 0x841040868162605265316431432161204286438561846052643153804380318082508150652061204210)) = box36653_14_gram345_run0 := by decide +kernel

private def box36653_14_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram345_run0.bind (run row36653Orientation.signs 8 0x8410408681626052653164314321612042864385618460526431))).map Grid.toRows)
private def box36653_14_gram345_run8 : Option (Grid 11) := box36653_14_gram345_run8Rows.map Grid.ofRows
private theorem box36653_14_gram345_run8_eq : (box36653_14_gram345_run0.bind (run row36653Orientation.signs 8 0x8410408681626052653164314321612042864385618460526431)) = box36653_14_gram345_run8 := by decide +kernel

private def box36653_14_gram345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram345_run8.bind (run row36653Orientation.signs 5 0x84104086816260526531))).map Grid.toRows)
private def box36653_14_gram345_run16 : Option (Grid 11) := box36653_14_gram345_run16Rows.map Grid.ofRows
private theorem box36653_14_gram345_run16_eq : (box36653_14_gram345_run8.bind (run row36653Orientation.signs 5 0x84104086816260526531)) = box36653_14_gram345_run16 := by decide +kernel

private theorem box36653_14_gram345_run : box36653_14_gram343_right.bind (run row36653Orientation.signs 21 0x841040868162605265316431432161204286438561846052643153804380318082508150652061204210) = box36653_14_gram345_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x841040868162605265316431432161204286438561846052643153804380318082508150652061204210 box36653_14_gram345_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x8410408681626052653164314321612042864385618460526431 box36653_14_gram345_run8_eq (box36653_14_gram345_run16_eq))

def box36653_14_gram345 : Tree 11 := .close 21 0x841040868162605265316431432161204286438561846052643153804380318082508150652061204210
private theorem box36653_14_gram345_checked : box36653_14_gram345.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram343_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram345_run (by decide +kernel)

def box36653_14_gram343 : Tree 11 := .split 15 0x618464536052405154804380652053203210605240516580538031808150 5 8 (-114367572421611) box36653_14_gram344 box36653_14_gram345
private theorem box36653_14_gram343_checked : box36653_14_gram343.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram339_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram343_run box36653_14_gram343_left_eq box36653_14_gram343_right_eq box36653_14_gram344_checked box36653_14_gram345_checked

def box36653_14_gram339 : Tree 11 := .split 1 0x2150 0 8 (65054350993799) box36653_14_gram340 box36653_14_gram343
private theorem box36653_14_gram339_checked : box36653_14_gram339.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram331_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram339_run box36653_14_gram339_left_eq box36653_14_gram339_right_eq box36653_14_gram340_checked box36653_14_gram343_checked

def box36653_14_gram331 : Tree 11 := .split 0 0x0 0 5 (188337404563329) box36653_14_gram332 box36653_14_gram339
private theorem box36653_14_gram331_checked : box36653_14_gram331.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram325_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram331_run box36653_14_gram331_left_eq box36653_14_gram331_right_eq box36653_14_gram332_checked box36653_14_gram339_checked

def box36653_14_gram325 : Tree 11 := .split 0 0x0 5 8 (-126695877778564) box36653_14_gram326 box36653_14_gram331
private theorem box36653_14_gram325_checked : box36653_14_gram325.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram324_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram325_run box36653_14_gram325_left_eq box36653_14_gram325_right_eq box36653_14_gram326_checked box36653_14_gram331_checked

private def box36653_14_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram324_right.bind (run row36653Orientation.signs 8 0x605243806520605240515480652060524051548040515480652060524051548065204085605240516580))).map Grid.toRows)
private def box36653_14_gram346_run0 : Option (Grid 11) := box36653_14_gram346_run0Rows.map Grid.ofRows
private theorem box36653_14_gram346_run0_eq : (box36653_14_gram324_right.bind (run row36653Orientation.signs 8 0x605243806520605240515480652060524051548040515480652060524051548065204085605240516580)) = box36653_14_gram346_run0 := by decide +kernel

private def box36653_14_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram346_run0.bind (run row36653Orientation.signs 8 0x6052438065206052405154806520605240515480405154806520))).map Grid.toRows)
private def box36653_14_gram346_run8 : Option (Grid 11) := box36653_14_gram346_run8Rows.map Grid.ofRows
private theorem box36653_14_gram346_run8_eq : (box36653_14_gram346_run0.bind (run row36653Orientation.signs 8 0x6052438065206052405154806520605240515480405154806520)) = box36653_14_gram346_run8 := by decide +kernel

private def box36653_14_gram346_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram346_run8.bind (run row36653Orientation.signs 5 0x60524380652060524051))).map Grid.toRows)
private def box36653_14_gram346_run16 : Option (Grid 11) := box36653_14_gram346_run16Rows.map Grid.ofRows
private theorem box36653_14_gram346_run16_eq : (box36653_14_gram346_run8.bind (run row36653Orientation.signs 5 0x60524380652060524051)) = box36653_14_gram346_run16 := by decide +kernel

private theorem box36653_14_gram346_run : box36653_14_gram324_right.bind (run row36653Orientation.signs 21 0x605243806520605240515480652060524051548040515480652060524051548065204085605240516580) = box36653_14_gram346_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x605243806520605240515480652060524051548040515480652060524051548065204085605240516580 box36653_14_gram346_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x6052438065206052405154806520605240515480405154806520 box36653_14_gram346_run8_eq (box36653_14_gram346_run16_eq))

private def box36653_14_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram346_run16 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram346_left : Option (Grid 11) := box36653_14_gram346_leftRows.map Grid.ofRows
private theorem box36653_14_gram346_left_eq : splitChild? row36653Orientation.signs box36653_14_gram346_run16 0 0 5 8 (-126695877778564) false = box36653_14_gram346_left := by decide +kernel

private def box36653_14_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram346_run16 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram346_right : Option (Grid 11) := box36653_14_gram346_rightRows.map Grid.ofRows
private theorem box36653_14_gram346_right_eq : splitChild? row36653Orientation.signs box36653_14_gram346_run16 0 0 5 8 (-126695877778564) true = box36653_14_gram346_right := by decide +kernel

private def box36653_14_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram346_left.bind (run row36653Orientation.signs 8 0x54205410421042a642964086a685a285a643605240516480438064306520541082104085605240516580548081506520))).map Grid.toRows)
private def box36653_14_gram347_run0 : Option (Grid 11) := box36653_14_gram347_run0Rows.map Grid.ofRows
private theorem box36653_14_gram347_run0_eq : (box36653_14_gram346_left.bind (run row36653Orientation.signs 8 0x54205410421042a642964086a685a285a643605240516480438064306520541082104085605240516580548081506520)) = box36653_14_gram347_run0 := by decide +kernel

private def box36653_14_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram347_run0.bind (run row36653Orientation.signs 8 0x54205410421042a642964086a685a285a6436052405164804380643065205410))).map Grid.toRows)
private def box36653_14_gram347_run8 : Option (Grid 11) := box36653_14_gram347_run8Rows.map Grid.ofRows
private theorem box36653_14_gram347_run8_eq : (box36653_14_gram347_run0.bind (run row36653Orientation.signs 8 0x54205410421042a642964086a685a285a6436052405164804380643065205410)) = box36653_14_gram347_run8 := by decide +kernel

private def box36653_14_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram347_run8.bind (run row36653Orientation.signs 8 0x54205410421042a642964086a685a285))).map Grid.toRows)
private def box36653_14_gram347_run16 : Option (Grid 11) := box36653_14_gram347_run16Rows.map Grid.ofRows
private theorem box36653_14_gram347_run16_eq : (box36653_14_gram347_run8.bind (run row36653Orientation.signs 8 0x54205410421042a642964086a685a285)) = box36653_14_gram347_run16 := by decide +kernel

private theorem box36653_14_gram347_run : box36653_14_gram346_left.bind (run row36653Orientation.signs 24 0x54205410421042a642964086a685a285a643605240516480438064306520541082104085605240516580548081506520) = box36653_14_gram347_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x54205410421042a642964086a685a285a643605240516480438064306520541082104085605240516580548081506520 box36653_14_gram347_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x54205410421042a642964086a685a285a6436052405164804380643065205410 box36653_14_gram347_run8_eq (box36653_14_gram347_run16_eq))

def box36653_14_gram347 : Tree 11 := .close 24 0x54205410421042a642964086a685a285a643605240516480438064306520541082104085605240516580548081506520
private theorem box36653_14_gram347_checked : box36653_14_gram347.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram346_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram347_run (by decide +kernel)

private theorem box36653_14_gram348_run : box36653_14_gram346_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram346_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram346_right

private def box36653_14_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram346_right 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram348_left : Option (Grid 11) := box36653_14_gram348_leftRows.map Grid.ofRows
private theorem box36653_14_gram348_left_eq : splitChild? row36653Orientation.signs box36653_14_gram346_right 0 0 0 5 (188337404563329) false = box36653_14_gram348_left := by decide +kernel

private def box36653_14_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram346_right 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram348_right : Option (Grid 11) := box36653_14_gram348_rightRows.map Grid.ofRows
private theorem box36653_14_gram348_right_eq : splitChild? row36653Orientation.signs box36653_14_gram346_right 0 0 0 5 (188337404563329) true = box36653_14_gram348_right := by decide +kernel

private def box36653_14_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram348_left.bind (run row36653Orientation.signs 8 0x6120405154806520532032106052405154803180815021506520))).map Grid.toRows)
private def box36653_14_gram349_run0 : Option (Grid 11) := box36653_14_gram349_run0Rows.map Grid.ofRows
private theorem box36653_14_gram349_run0_eq : (box36653_14_gram348_left.bind (run row36653Orientation.signs 8 0x6120405154806520532032106052405154803180815021506520)) = box36653_14_gram349_run0 := by decide +kernel

private def box36653_14_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram349_run0.bind (run row36653Orientation.signs 5 0x61204051548065205320))).map Grid.toRows)
private def box36653_14_gram349_run8 : Option (Grid 11) := box36653_14_gram349_run8Rows.map Grid.ofRows
private theorem box36653_14_gram349_run8_eq : (box36653_14_gram349_run0.bind (run row36653Orientation.signs 5 0x61204051548065205320)) = box36653_14_gram349_run8 := by decide +kernel

private theorem box36653_14_gram349_run : box36653_14_gram348_left.bind (run row36653Orientation.signs 13 0x6120405154806520532032106052405154803180815021506520) = box36653_14_gram349_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x6120405154806520532032106052405154803180815021506520 box36653_14_gram349_run0_eq (box36653_14_gram349_run8_eq)

private def box36653_14_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram349_run8 0 0 0 8 (89710961707705) false).map Grid.toRows)
private def box36653_14_gram349_left : Option (Grid 11) := box36653_14_gram349_leftRows.map Grid.ofRows
private theorem box36653_14_gram349_left_eq : splitChild? row36653Orientation.signs box36653_14_gram349_run8 0 0 0 8 (89710961707705) false = box36653_14_gram349_left := by decide +kernel

private def box36653_14_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram349_run8 0 0 0 8 (89710961707705) true).map Grid.toRows)
private def box36653_14_gram349_right : Option (Grid 11) := box36653_14_gram349_rightRows.map Grid.ofRows
private theorem box36653_14_gram349_right_eq : splitChild? row36653Orientation.signs box36653_14_gram349_run8 0 0 0 8 (89710961707705) true = box36653_14_gram349_right := by decide +kernel

private def box36653_14_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram349_left.bind (run row36653Orientation.signs 8 0x4086608464536052405240516531543143214380326065206120421053a84286a354605240526531643153804380532042104286a3846184326140516431548043806184645361324051548053804380318082508150))).map Grid.toRows)
private def box36653_14_gram350_run0 : Option (Grid 11) := box36653_14_gram350_run0Rows.map Grid.ofRows
private theorem box36653_14_gram350_run0_eq : (box36653_14_gram349_left.bind (run row36653Orientation.signs 8 0x4086608464536052405240516531543143214380326065206120421053a84286a354605240526531643153804380532042104286a3846184326140516431548043806184645361324051548053804380318082508150)) = box36653_14_gram350_run0 := by decide +kernel

private def box36653_14_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram350_run0.bind (run row36653Orientation.signs 8 0x4086608464536052405240516531543143214380326065206120421053a84286a354605240526531643153804380532042104286a38461843261405164315480438061846453))).map Grid.toRows)
private def box36653_14_gram350_run8 : Option (Grid 11) := box36653_14_gram350_run8Rows.map Grid.ofRows
private theorem box36653_14_gram350_run8_eq : (box36653_14_gram350_run0.bind (run row36653Orientation.signs 8 0x4086608464536052405240516531543143214380326065206120421053a84286a354605240526531643153804380532042104286a38461843261405164315480438061846453)) = box36653_14_gram350_run8 := by decide +kernel

private def box36653_14_gram350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram350_run8.bind (run row36653Orientation.signs 8 0x4086608464536052405240516531543143214380326065206120421053a84286a354605240526531643153804380532042104286a384))).map Grid.toRows)
private def box36653_14_gram350_run16 : Option (Grid 11) := box36653_14_gram350_run16Rows.map Grid.ofRows
private theorem box36653_14_gram350_run16_eq : (box36653_14_gram350_run8.bind (run row36653Orientation.signs 8 0x4086608464536052405240516531543143214380326065206120421053a84286a354605240526531643153804380532042104286a384)) = box36653_14_gram350_run16 := by decide +kernel

private def box36653_14_gram350_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram350_run16.bind (run row36653Orientation.signs 8 0x4086608464536052405240516531543143214380326065206120421053a84286a35460524052))).map Grid.toRows)
private def box36653_14_gram350_run24 : Option (Grid 11) := box36653_14_gram350_run24Rows.map Grid.ofRows
private theorem box36653_14_gram350_run24_eq : (box36653_14_gram350_run16.bind (run row36653Orientation.signs 8 0x4086608464536052405240516531543143214380326065206120421053a84286a35460524052)) = box36653_14_gram350_run24 := by decide +kernel

private def box36653_14_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram350_run24.bind (run row36653Orientation.signs 8 0x40866084645360524052405165315431432143803260))).map Grid.toRows)
private def box36653_14_gram350_run32 : Option (Grid 11) := box36653_14_gram350_run32Rows.map Grid.ofRows
private theorem box36653_14_gram350_run32_eq : (box36653_14_gram350_run24.bind (run row36653Orientation.signs 8 0x40866084645360524052405165315431432143803260)) = box36653_14_gram350_run32 := by decide +kernel

private def box36653_14_gram350_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram350_run32.bind (run row36653Orientation.signs 3 0x408660846453))).map Grid.toRows)
private def box36653_14_gram350_run40 : Option (Grid 11) := box36653_14_gram350_run40Rows.map Grid.ofRows
private theorem box36653_14_gram350_run40_eq : (box36653_14_gram350_run32.bind (run row36653Orientation.signs 3 0x408660846453)) = box36653_14_gram350_run40 := by decide +kernel

private theorem box36653_14_gram350_run : box36653_14_gram349_left.bind (run row36653Orientation.signs 43 0x4086608464536052405240516531543143214380326065206120421053a84286a354605240526531643153804380532042104286a3846184326140516431548043806184645361324051548053804380318082508150) = box36653_14_gram350_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0x4086608464536052405240516531543143214380326065206120421053a84286a354605240526531643153804380532042104286a3846184326140516431548043806184645361324051548053804380318082508150 box36653_14_gram350_run0_eq (run_from_eq row36653Orientation.signs 8 27 0x4086608464536052405240516531543143214380326065206120421053a84286a354605240526531643153804380532042104286a38461843261405164315480438061846453 box36653_14_gram350_run8_eq (run_from_eq row36653Orientation.signs 8 19 0x4086608464536052405240516531543143214380326065206120421053a84286a354605240526531643153804380532042104286a384 box36653_14_gram350_run16_eq (run_from_eq row36653Orientation.signs 8 11 0x4086608464536052405240516531543143214380326065206120421053a84286a35460524052 box36653_14_gram350_run24_eq (run_from_eq row36653Orientation.signs 8 3 0x40866084645360524052405165315431432143803260 box36653_14_gram350_run32_eq (box36653_14_gram350_run40_eq)))))

def box36653_14_gram350 : Tree 11 := .close 43 0x4086608464536052405240516531543143214380326065206120421053a84286a354605240526531643153804380532042104286a3846184326140516431548043806184645361324051548053804380318082508150
private theorem box36653_14_gram350_checked : box36653_14_gram350.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram349_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram350_run (by decide +kernel)

private def box36653_14_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram349_right.bind (run row36653Orientation.signs 8 0x50414086645360524380652065a84085a64360526580548053804380))).map Grid.toRows)
private def box36653_14_gram351_run0 : Option (Grid 11) := box36653_14_gram351_run0Rows.map Grid.ofRows
private theorem box36653_14_gram351_run0_eq : (box36653_14_gram349_right.bind (run row36653Orientation.signs 8 0x50414086645360524380652065a84085a64360526580548053804380)) = box36653_14_gram351_run0 := by decide +kernel

private def box36653_14_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram351_run0.bind (run row36653Orientation.signs 6 0x504140866453605243806520))).map Grid.toRows)
private def box36653_14_gram351_run8 : Option (Grid 11) := box36653_14_gram351_run8Rows.map Grid.ofRows
private theorem box36653_14_gram351_run8_eq : (box36653_14_gram351_run0.bind (run row36653Orientation.signs 6 0x504140866453605243806520)) = box36653_14_gram351_run8 := by decide +kernel

private theorem box36653_14_gram351_run : box36653_14_gram349_right.bind (run row36653Orientation.signs 14 0x50414086645360524380652065a84085a64360526580548053804380) = box36653_14_gram351_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x50414086645360524380652065a84085a64360526580548053804380 box36653_14_gram351_run0_eq (box36653_14_gram351_run8_eq)

def box36653_14_gram351 : Tree 11 := .close 14 0x50414086645360524380652065a84085a64360526580548053804380
private theorem box36653_14_gram351_checked : box36653_14_gram351.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram349_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram351_run (by decide +kernel)

def box36653_14_gram349 : Tree 11 := .split 13 0x6120405154806520532032106052405154803180815021506520 0 8 (89710961707705) box36653_14_gram350 box36653_14_gram351
private theorem box36653_14_gram349_checked : box36653_14_gram349.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram348_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram349_run box36653_14_gram349_left_eq box36653_14_gram349_right_eq box36653_14_gram350_checked box36653_14_gram351_checked

private def box36653_14_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram348_right.bind (run row36653Orientation.signs 8 0x6341632143803180326061508140652065104086608461434051648043803120541043a640a6a065a083a086a685a3546453a64360524051548043803260652053a8a35460524051548043806520532032104085618460524051658054803180815021506520))).map Grid.toRows)
private def box36653_14_gram352_run0 : Option (Grid 11) := box36653_14_gram352_run0Rows.map Grid.ofRows
private theorem box36653_14_gram352_run0_eq : (box36653_14_gram348_right.bind (run row36653Orientation.signs 8 0x6341632143803180326061508140652065104086608461434051648043803120541043a640a6a065a083a086a685a3546453a64360524051548043803260652053a8a35460524051548043806520532032104085618460524051658054803180815021506520)) = box36653_14_gram352_run0 := by decide +kernel

private def box36653_14_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram352_run0.bind (run row36653Orientation.signs 8 0x6341632143803180326061508140652065104086608461434051648043803120541043a640a6a065a083a086a685a3546453a64360524051548043803260652053a8a354605240515480438065205320321040856184))).map Grid.toRows)
private def box36653_14_gram352_run8 : Option (Grid 11) := box36653_14_gram352_run8Rows.map Grid.ofRows
private theorem box36653_14_gram352_run8_eq : (box36653_14_gram352_run0.bind (run row36653Orientation.signs 8 0x6341632143803180326061508140652065104086608461434051648043803120541043a640a6a065a083a086a685a3546453a64360524051548043803260652053a8a354605240515480438065205320321040856184)) = box36653_14_gram352_run8 := by decide +kernel

private def box36653_14_gram352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram352_run8.bind (run row36653Orientation.signs 8 0x6341632143803180326061508140652065104086608461434051648043803120541043a640a6a065a083a086a685a3546453a64360524051548043803260652053a8a3546052))).map Grid.toRows)
private def box36653_14_gram352_run16 : Option (Grid 11) := box36653_14_gram352_run16Rows.map Grid.ofRows
private theorem box36653_14_gram352_run16_eq : (box36653_14_gram352_run8.bind (run row36653Orientation.signs 8 0x6341632143803180326061508140652065104086608461434051648043803120541043a640a6a065a083a086a685a3546453a64360524051548043803260652053a8a3546052)) = box36653_14_gram352_run16 := by decide +kernel

private def box36653_14_gram352_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram352_run16.bind (run row36653Orientation.signs 8 0x6341632143803180326061508140652065104086608461434051648043803120541043a640a6a065a083a086a685a3546453a6436052))).map Grid.toRows)
private def box36653_14_gram352_run24 : Option (Grid 11) := box36653_14_gram352_run24Rows.map Grid.ofRows
private theorem box36653_14_gram352_run24_eq : (box36653_14_gram352_run16.bind (run row36653Orientation.signs 8 0x6341632143803180326061508140652065104086608461434051648043803120541043a640a6a065a083a086a685a3546453a6436052)) = box36653_14_gram352_run24 := by decide +kernel

private def box36653_14_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram352_run24.bind (run row36653Orientation.signs 8 0x6341632143803180326061508140652065104086608461434051648043803120541043a640a6))).map Grid.toRows)
private def box36653_14_gram352_run32 : Option (Grid 11) := box36653_14_gram352_run32Rows.map Grid.ofRows
private theorem box36653_14_gram352_run32_eq : (box36653_14_gram352_run24.bind (run row36653Orientation.signs 8 0x6341632143803180326061508140652065104086608461434051648043803120541043a640a6)) = box36653_14_gram352_run32 := by decide +kernel

private def box36653_14_gram352_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram352_run32.bind (run row36653Orientation.signs 8 0x63416321438031803260615081406520651040866084))).map Grid.toRows)
private def box36653_14_gram352_run40 : Option (Grid 11) := box36653_14_gram352_run40Rows.map Grid.ofRows
private theorem box36653_14_gram352_run40_eq : (box36653_14_gram352_run32.bind (run row36653Orientation.signs 8 0x63416321438031803260615081406520651040866084)) = box36653_14_gram352_run40 := by decide +kernel

private def box36653_14_gram352_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram352_run40.bind (run row36653Orientation.signs 3 0x634163214380))).map Grid.toRows)
private def box36653_14_gram352_run48 : Option (Grid 11) := box36653_14_gram352_run48Rows.map Grid.ofRows
private theorem box36653_14_gram352_run48_eq : (box36653_14_gram352_run40.bind (run row36653Orientation.signs 3 0x634163214380)) = box36653_14_gram352_run48 := by decide +kernel

private theorem box36653_14_gram352_run : box36653_14_gram348_right.bind (run row36653Orientation.signs 51 0x6341632143803180326061508140652065104086608461434051648043803120541043a640a6a065a083a086a685a3546453a64360524051548043803260652053a8a35460524051548043806520532032104085618460524051658054803180815021506520) = box36653_14_gram352_run48 :=
  run_from_eq row36653Orientation.signs 8 43 0x6341632143803180326061508140652065104086608461434051648043803120541043a640a6a065a083a086a685a3546453a64360524051548043803260652053a8a35460524051548043806520532032104085618460524051658054803180815021506520 box36653_14_gram352_run0_eq (run_from_eq row36653Orientation.signs 8 35 0x6341632143803180326061508140652065104086608461434051648043803120541043a640a6a065a083a086a685a3546453a64360524051548043803260652053a8a354605240515480438065205320321040856184 box36653_14_gram352_run8_eq (run_from_eq row36653Orientation.signs 8 27 0x6341632143803180326061508140652065104086608461434051648043803120541043a640a6a065a083a086a685a3546453a64360524051548043803260652053a8a3546052 box36653_14_gram352_run16_eq (run_from_eq row36653Orientation.signs 8 19 0x6341632143803180326061508140652065104086608461434051648043803120541043a640a6a065a083a086a685a3546453a6436052 box36653_14_gram352_run24_eq (run_from_eq row36653Orientation.signs 8 11 0x6341632143803180326061508140652065104086608461434051648043803120541043a640a6 box36653_14_gram352_run32_eq (run_from_eq row36653Orientation.signs 8 3 0x63416321438031803260615081406520651040866084 box36653_14_gram352_run40_eq (box36653_14_gram352_run48_eq))))))

def box36653_14_gram352 : Tree 11 := .close 51 0x6341632143803180326061508140652065104086608461434051648043803120541043a640a6a065a083a086a685a3546453a64360524051548043803260652053a8a35460524051548043806520532032104085618460524051658054803180815021506520
private theorem box36653_14_gram352_checked : box36653_14_gram352.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram348_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram352_run (by decide +kernel)

def box36653_14_gram348 : Tree 11 := .split 0 0x0 0 5 (188337404563329) box36653_14_gram349 box36653_14_gram352
private theorem box36653_14_gram348_checked : box36653_14_gram348.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram346_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram348_run box36653_14_gram348_left_eq box36653_14_gram348_right_eq box36653_14_gram349_checked box36653_14_gram352_checked

def box36653_14_gram346 : Tree 11 := .split 21 0x605243806520605240515480652060524051548040515480652060524051548065204085605240516580 5 8 (-126695877778564) box36653_14_gram347 box36653_14_gram348
private theorem box36653_14_gram346_checked : box36653_14_gram346.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram324_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram346_run box36653_14_gram346_left_eq box36653_14_gram346_right_eq box36653_14_gram347_checked box36653_14_gram348_checked

def box36653_14_gram324 : Tree 11 := .split 1 0x2150 0 8 (77382656350752) box36653_14_gram325 box36653_14_gram346
theorem box36653_14_gram324_checked : box36653_14_gram324.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram296_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram324_run box36653_14_gram324_left_eq box36653_14_gram324_right_eq box36653_14_gram325_checked box36653_14_gram346_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
