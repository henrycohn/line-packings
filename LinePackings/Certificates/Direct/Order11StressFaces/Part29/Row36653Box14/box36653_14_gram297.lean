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
private theorem box36653_14_gram297_run : box36653_14_gram296_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram296_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram296_left

private def box36653_14_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram296_left 0 0 0 8 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram297_left : Option (Grid 11) := box36653_14_gram297_leftRows.map Grid.ofRows
private theorem box36653_14_gram297_left_eq : splitChild? row36653Orientation.signs box36653_14_gram296_left 0 0 0 8 (77382656350752) false = box36653_14_gram297_left := by decide +kernel

private def box36653_14_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram296_left 0 0 0 8 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram297_right : Option (Grid 11) := box36653_14_gram297_rightRows.map Grid.ofRows
private theorem box36653_14_gram297_right_eq : splitChild? row36653Orientation.signs box36653_14_gram296_left 0 0 0 8 (77382656350752) true = box36653_14_gram297_right := by decide +kernel

private theorem box36653_14_gram298_run : box36653_14_gram297_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram297_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram297_left

private def box36653_14_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram297_left 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram298_left : Option (Grid 11) := box36653_14_gram298_leftRows.map Grid.ofRows
private theorem box36653_14_gram298_left_eq : splitChild? row36653Orientation.signs box36653_14_gram297_left 0 0 5 8 (-126695877778564) false = box36653_14_gram298_left := by decide +kernel

private def box36653_14_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram297_left 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram298_right : Option (Grid 11) := box36653_14_gram298_rightRows.map Grid.ofRows
private theorem box36653_14_gram298_right_eq : splitChild? row36653Orientation.signs box36653_14_gram297_left 0 0 5 8 (-126695877778564) true = box36653_14_gram298_right := by decide +kernel

private def box36653_14_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram298_left.bind (run row36653Orientation.signs 2 0x605265a8))).map Grid.toRows)
private def box36653_14_gram299_run0 : Option (Grid 11) := box36653_14_gram299_run0Rows.map Grid.ofRows
private theorem box36653_14_gram299_run0_eq : (box36653_14_gram298_left.bind (run row36653Orientation.signs 2 0x605265a8)) = box36653_14_gram299_run0 := by decide +kernel

private theorem box36653_14_gram299_run : box36653_14_gram298_left.bind (run row36653Orientation.signs 2 0x605265a8) = box36653_14_gram299_run0 :=
  box36653_14_gram299_run0_eq

private def box36653_14_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram299_run0 0 0 0 5 (163680793849423) false).map Grid.toRows)
private def box36653_14_gram299_left : Option (Grid 11) := box36653_14_gram299_leftRows.map Grid.ofRows
private theorem box36653_14_gram299_left_eq : splitChild? row36653Orientation.signs box36653_14_gram299_run0 0 0 0 5 (163680793849423) false = box36653_14_gram299_left := by decide +kernel

private def box36653_14_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram299_run0 0 0 0 5 (163680793849423) true).map Grid.toRows)
private def box36653_14_gram299_right : Option (Grid 11) := box36653_14_gram299_rightRows.map Grid.ofRows
private theorem box36653_14_gram299_right_eq : splitChild? row36653Orientation.signs box36653_14_gram299_run0 0 0 0 5 (163680793849423) true = box36653_14_gram299_right := by decide +kernel

private def box36653_14_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram299_left.bind (run row36653Orientation.signs 8 0x6184a05260526520612064a8a685a285605240518250815021506520))).map Grid.toRows)
private def box36653_14_gram300_run0 : Option (Grid 11) := box36653_14_gram300_run0Rows.map Grid.ofRows
private theorem box36653_14_gram300_run0_eq : (box36653_14_gram299_left.bind (run row36653Orientation.signs 8 0x6184a05260526520612064a8a685a285605240518250815021506520)) = box36653_14_gram300_run0 := by decide +kernel

private def box36653_14_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram300_run0.bind (run row36653Orientation.signs 6 0x6184a05260526520612064a8))).map Grid.toRows)
private def box36653_14_gram300_run8 : Option (Grid 11) := box36653_14_gram300_run8Rows.map Grid.ofRows
private theorem box36653_14_gram300_run8_eq : (box36653_14_gram300_run0.bind (run row36653Orientation.signs 6 0x6184a05260526520612064a8)) = box36653_14_gram300_run8 := by decide +kernel

private theorem box36653_14_gram300_run : box36653_14_gram299_left.bind (run row36653Orientation.signs 14 0x6184a05260526520612064a8a685a285605240518250815021506520) = box36653_14_gram300_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x6184a05260526520612064a8a685a285605240518250815021506520 box36653_14_gram300_run0_eq (box36653_14_gram300_run8_eq)

private def box36653_14_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram300_run8 0 0 0 8 (65054350993799) false).map Grid.toRows)
private def box36653_14_gram300_left : Option (Grid 11) := box36653_14_gram300_leftRows.map Grid.ofRows
private theorem box36653_14_gram300_left_eq : splitChild? row36653Orientation.signs box36653_14_gram300_run8 0 0 0 8 (65054350993799) false = box36653_14_gram300_left := by decide +kernel

private def box36653_14_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram300_run8 0 0 0 8 (65054350993799) true).map Grid.toRows)
private def box36653_14_gram300_right : Option (Grid 11) := box36653_14_gram300_rightRows.map Grid.ofRows
private theorem box36653_14_gram300_right_eq : splitChild? row36653Orientation.signs box36653_14_gram300_run8 0 0 0 8 (65054350993799) true = box36653_14_gram300_right := by decide +kernel

private def box36653_14_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram300_left.bind (run row36653Orientation.signs 8 0x8032826132616184643143806180318082508150))).map Grid.toRows)
private def box36653_14_gram301_run0 : Option (Grid 11) := box36653_14_gram301_run0Rows.map Grid.ofRows
private theorem box36653_14_gram301_run0_eq : (box36653_14_gram300_left.bind (run row36653Orientation.signs 8 0x8032826132616184643143806180318082508150)) = box36653_14_gram301_run0 := by decide +kernel

private def box36653_14_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram301_run0.bind (run row36653Orientation.signs 2 0x80328261))).map Grid.toRows)
private def box36653_14_gram301_run8 : Option (Grid 11) := box36653_14_gram301_run8Rows.map Grid.ofRows
private theorem box36653_14_gram301_run8_eq : (box36653_14_gram301_run0.bind (run row36653Orientation.signs 2 0x80328261)) = box36653_14_gram301_run8 := by decide +kernel

private theorem box36653_14_gram301_run : box36653_14_gram300_left.bind (run row36653Orientation.signs 10 0x8032826132616184643143806180318082508150) = box36653_14_gram301_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x8032826132616184643143806180318082508150 box36653_14_gram301_run0_eq (box36653_14_gram301_run8_eq)

def box36653_14_gram301 : Tree 11 := .close 10 0x8032826132616184643143806180318082508150
private theorem box36653_14_gram301_checked : box36653_14_gram301.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram300_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram301_run (by decide +kernel)

private def box36653_14_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram300_right.bind (run row36653Orientation.signs 8 0x653165213180814065206320612053a8408660a46184a364a0836052a361326164a0a680a1806510a0856184a054a0834051643154804380618031808150))).map Grid.toRows)
private def box36653_14_gram302_run0 : Option (Grid 11) := box36653_14_gram302_run0Rows.map Grid.ofRows
private theorem box36653_14_gram302_run0_eq : (box36653_14_gram300_right.bind (run row36653Orientation.signs 8 0x653165213180814065206320612053a8408660a46184a364a0836052a361326164a0a680a1806510a0856184a054a0834051643154804380618031808150)) = box36653_14_gram302_run0 := by decide +kernel

private def box36653_14_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram302_run0.bind (run row36653Orientation.signs 8 0x653165213180814065206320612053a8408660a46184a364a0836052a361326164a0a680a1806510a0856184a054))).map Grid.toRows)
private def box36653_14_gram302_run8 : Option (Grid 11) := box36653_14_gram302_run8Rows.map Grid.ofRows
private theorem box36653_14_gram302_run8_eq : (box36653_14_gram302_run0.bind (run row36653Orientation.signs 8 0x653165213180814065206320612053a8408660a46184a364a0836052a361326164a0a680a1806510a0856184a054)) = box36653_14_gram302_run8 := by decide +kernel

private def box36653_14_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram302_run8.bind (run row36653Orientation.signs 8 0x653165213180814065206320612053a8408660a46184a364a0836052a361))).map Grid.toRows)
private def box36653_14_gram302_run16 : Option (Grid 11) := box36653_14_gram302_run16Rows.map Grid.ofRows
private theorem box36653_14_gram302_run16_eq : (box36653_14_gram302_run8.bind (run row36653Orientation.signs 8 0x653165213180814065206320612053a8408660a46184a364a0836052a361)) = box36653_14_gram302_run16 := by decide +kernel

private def box36653_14_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram302_run16.bind (run row36653Orientation.signs 7 0x6531652131808140652063206120))).map Grid.toRows)
private def box36653_14_gram302_run24 : Option (Grid 11) := box36653_14_gram302_run24Rows.map Grid.ofRows
private theorem box36653_14_gram302_run24_eq : (box36653_14_gram302_run16.bind (run row36653Orientation.signs 7 0x6531652131808140652063206120)) = box36653_14_gram302_run24 := by decide +kernel

private theorem box36653_14_gram302_run : box36653_14_gram300_right.bind (run row36653Orientation.signs 31 0x653165213180814065206320612053a8408660a46184a364a0836052a361326164a0a680a1806510a0856184a054a0834051643154804380618031808150) = box36653_14_gram302_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x653165213180814065206320612053a8408660a46184a364a0836052a361326164a0a680a1806510a0856184a054a0834051643154804380618031808150 box36653_14_gram302_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x653165213180814065206320612053a8408660a46184a364a0836052a361326164a0a680a1806510a0856184a054 box36653_14_gram302_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x653165213180814065206320612053a8408660a46184a364a0836052a361 box36653_14_gram302_run16_eq (box36653_14_gram302_run24_eq)))

def box36653_14_gram302 : Tree 11 := .close 31 0x653165213180814065206320612053a8408660a46184a364a0836052a361326164a0a680a1806510a0856184a054a0834051643154804380618031808150
private theorem box36653_14_gram302_checked : box36653_14_gram302.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram300_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram302_run (by decide +kernel)

def box36653_14_gram300 : Tree 11 := .split 14 0x6184a05260526520612064a8a685a285605240518250815021506520 0 8 (65054350993799) box36653_14_gram301 box36653_14_gram302
private theorem box36653_14_gram300_checked : box36653_14_gram300.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram299_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram300_run box36653_14_gram300_left_eq box36653_14_gram300_right_eq box36653_14_gram301_checked box36653_14_gram302_checked

private def box36653_14_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram299_right.bind (run row36653Orientation.signs 8 0x612064a8a685a0526052405154806520a28540856184605240518250815021506520))).map Grid.toRows)
private def box36653_14_gram303_run0 : Option (Grid 11) := box36653_14_gram303_run0Rows.map Grid.ofRows
private theorem box36653_14_gram303_run0_eq : (box36653_14_gram299_right.bind (run row36653Orientation.signs 8 0x612064a8a685a0526052405154806520a28540856184605240518250815021506520)) = box36653_14_gram303_run0 := by decide +kernel

private def box36653_14_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram303_run0.bind (run row36653Orientation.signs 8 0x612064a8a685a0526052405154806520a285))).map Grid.toRows)
private def box36653_14_gram303_run8 : Option (Grid 11) := box36653_14_gram303_run8Rows.map Grid.ofRows
private theorem box36653_14_gram303_run8_eq : (box36653_14_gram303_run0.bind (run row36653Orientation.signs 8 0x612064a8a685a0526052405154806520a285)) = box36653_14_gram303_run8 := by decide +kernel

private def box36653_14_gram303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram303_run8.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_14_gram303_run16 : Option (Grid 11) := box36653_14_gram303_run16Rows.map Grid.ofRows
private theorem box36653_14_gram303_run16_eq : (box36653_14_gram303_run8.bind (run row36653Orientation.signs 1 0x6120)) = box36653_14_gram303_run16 := by decide +kernel

private theorem box36653_14_gram303_run : box36653_14_gram299_right.bind (run row36653Orientation.signs 17 0x612064a8a685a0526052405154806520a28540856184605240518250815021506520) = box36653_14_gram303_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x612064a8a685a0526052405154806520a28540856184605240518250815021506520 box36653_14_gram303_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x612064a8a685a0526052405154806520a285 box36653_14_gram303_run8_eq (box36653_14_gram303_run16_eq))

private def box36653_14_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram303_run16 0 0 0 8 (65054350993799) false).map Grid.toRows)
private def box36653_14_gram303_left : Option (Grid 11) := box36653_14_gram303_leftRows.map Grid.ofRows
private theorem box36653_14_gram303_left_eq : splitChild? row36653Orientation.signs box36653_14_gram303_run16 0 0 0 8 (65054350993799) false = box36653_14_gram303_left := by decide +kernel

private def box36653_14_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram303_run16 0 0 0 8 (65054350993799) true).map Grid.toRows)
private def box36653_14_gram303_right : Option (Grid 11) := box36653_14_gram303_rightRows.map Grid.ofRows
private theorem box36653_14_gram303_right_eq : splitChild? row36653Orientation.signs box36653_14_gram303_run16 0 0 0 8 (65054350993799) true = box36653_14_gram303_right := by decide +kernel

private def box36653_14_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram303_left.bind (run row36653Orientation.signs 8 0x632132606320612060a4a083a680a360a340a085a054a0834052a3423261a05143804286a14242514051643154804286a28561846431618443806180318082508150))).map Grid.toRows)
private def box36653_14_gram304_run0 : Option (Grid 11) := box36653_14_gram304_run0Rows.map Grid.ofRows
private theorem box36653_14_gram304_run0_eq : (box36653_14_gram303_left.bind (run row36653Orientation.signs 8 0x632132606320612060a4a083a680a360a340a085a054a0834052a3423261a05143804286a14242514051643154804286a28561846431618443806180318082508150)) = box36653_14_gram304_run0 := by decide +kernel

private def box36653_14_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram304_run0.bind (run row36653Orientation.signs 8 0x632132606320612060a4a083a680a360a340a085a054a0834052a3423261a05143804286a14242514051643154804286a285))).map Grid.toRows)
private def box36653_14_gram304_run8 : Option (Grid 11) := box36653_14_gram304_run8Rows.map Grid.ofRows
private theorem box36653_14_gram304_run8_eq : (box36653_14_gram304_run0.bind (run row36653Orientation.signs 8 0x632132606320612060a4a083a680a360a340a085a054a0834052a3423261a05143804286a14242514051643154804286a285)) = box36653_14_gram304_run8 := by decide +kernel

private def box36653_14_gram304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram304_run8.bind (run row36653Orientation.signs 8 0x632132606320612060a4a083a680a360a340a085a054a0834052a3423261a0514380))).map Grid.toRows)
private def box36653_14_gram304_run16 : Option (Grid 11) := box36653_14_gram304_run16Rows.map Grid.ofRows
private theorem box36653_14_gram304_run16_eq : (box36653_14_gram304_run8.bind (run row36653Orientation.signs 8 0x632132606320612060a4a083a680a360a340a085a054a0834052a3423261a0514380)) = box36653_14_gram304_run16 := by decide +kernel

private def box36653_14_gram304_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram304_run16.bind (run row36653Orientation.signs 8 0x632132606320612060a4a083a680a360a340))).map Grid.toRows)
private def box36653_14_gram304_run24 : Option (Grid 11) := box36653_14_gram304_run24Rows.map Grid.ofRows
private theorem box36653_14_gram304_run24_eq : (box36653_14_gram304_run16.bind (run row36653Orientation.signs 8 0x632132606320612060a4a083a680a360a340)) = box36653_14_gram304_run24 := by decide +kernel

private def box36653_14_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram304_run24.bind (run row36653Orientation.signs 1 0x6321))).map Grid.toRows)
private def box36653_14_gram304_run32 : Option (Grid 11) := box36653_14_gram304_run32Rows.map Grid.ofRows
private theorem box36653_14_gram304_run32_eq : (box36653_14_gram304_run24.bind (run row36653Orientation.signs 1 0x6321)) = box36653_14_gram304_run32 := by decide +kernel

private theorem box36653_14_gram304_run : box36653_14_gram303_left.bind (run row36653Orientation.signs 33 0x632132606320612060a4a083a680a360a340a085a054a0834052a3423261a05143804286a14242514051643154804286a28561846431618443806180318082508150) = box36653_14_gram304_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x632132606320612060a4a083a680a360a340a085a054a0834052a3423261a05143804286a14242514051643154804286a28561846431618443806180318082508150 box36653_14_gram304_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x632132606320612060a4a083a680a360a340a085a054a0834052a3423261a05143804286a14242514051643154804286a285 box36653_14_gram304_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x632132606320612060a4a083a680a360a340a085a054a0834052a3423261a0514380 box36653_14_gram304_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x632132606320612060a4a083a680a360a340 box36653_14_gram304_run24_eq (box36653_14_gram304_run32_eq))))

def box36653_14_gram304 : Tree 11 := .close 33 0x632132606320612060a4a083a680a360a340a085a054a0834052a3423261a05143804286a14242514051643154804286a28561846431618443806180318082508150
private theorem box36653_14_gram304_checked : box36653_14_gram304.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram303_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram304_run (by decide +kernel)

private def box36653_14_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram303_right.bind (run row36653Orientation.signs 8 0x6320608432544052405143805410421053a842864086a35464a260524052a342a680548065205310821042104286a2854085a0546052405164316580548053804380318082508150))).map Grid.toRows)
private def box36653_14_gram305_run0 : Option (Grid 11) := box36653_14_gram305_run0Rows.map Grid.ofRows
private theorem box36653_14_gram305_run0_eq : (box36653_14_gram303_right.bind (run row36653Orientation.signs 8 0x6320608432544052405143805410421053a842864086a35464a260524052a342a680548065205310821042104286a2854085a0546052405164316580548053804380318082508150)) = box36653_14_gram305_run0 := by decide +kernel

private def box36653_14_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram305_run0.bind (run row36653Orientation.signs 8 0x6320608432544052405143805410421053a842864086a35464a260524052a342a680548065205310821042104286a2854085a05460524051))).map Grid.toRows)
private def box36653_14_gram305_run8 : Option (Grid 11) := box36653_14_gram305_run8Rows.map Grid.ofRows
private theorem box36653_14_gram305_run8_eq : (box36653_14_gram305_run0.bind (run row36653Orientation.signs 8 0x6320608432544052405143805410421053a842864086a35464a260524052a342a680548065205310821042104286a2854085a05460524051)) = box36653_14_gram305_run8 := by decide +kernel

private def box36653_14_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram305_run8.bind (run row36653Orientation.signs 8 0x6320608432544052405143805410421053a842864086a35464a260524052a342a680548065205310))).map Grid.toRows)
private def box36653_14_gram305_run16 : Option (Grid 11) := box36653_14_gram305_run16Rows.map Grid.ofRows
private theorem box36653_14_gram305_run16_eq : (box36653_14_gram305_run8.bind (run row36653Orientation.signs 8 0x6320608432544052405143805410421053a842864086a35464a260524052a342a680548065205310)) = box36653_14_gram305_run16 := by decide +kernel

private def box36653_14_gram305_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram305_run16.bind (run row36653Orientation.signs 8 0x6320608432544052405143805410421053a842864086a354))).map Grid.toRows)
private def box36653_14_gram305_run24 : Option (Grid 11) := box36653_14_gram305_run24Rows.map Grid.ofRows
private theorem box36653_14_gram305_run24_eq : (box36653_14_gram305_run16.bind (run row36653Orientation.signs 8 0x6320608432544052405143805410421053a842864086a354)) = box36653_14_gram305_run24 := by decide +kernel

private def box36653_14_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram305_run24.bind (run row36653Orientation.signs 4 0x6320608432544052))).map Grid.toRows)
private def box36653_14_gram305_run32 : Option (Grid 11) := box36653_14_gram305_run32Rows.map Grid.ofRows
private theorem box36653_14_gram305_run32_eq : (box36653_14_gram305_run24.bind (run row36653Orientation.signs 4 0x6320608432544052)) = box36653_14_gram305_run32 := by decide +kernel

private theorem box36653_14_gram305_run : box36653_14_gram303_right.bind (run row36653Orientation.signs 36 0x6320608432544052405143805410421053a842864086a35464a260524052a342a680548065205310821042104286a2854085a0546052405164316580548053804380318082508150) = box36653_14_gram305_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x6320608432544052405143805410421053a842864086a35464a260524052a342a680548065205310821042104286a2854085a0546052405164316580548053804380318082508150 box36653_14_gram305_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x6320608432544052405143805410421053a842864086a35464a260524052a342a680548065205310821042104286a2854085a05460524051 box36653_14_gram305_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x6320608432544052405143805410421053a842864086a35464a260524052a342a680548065205310 box36653_14_gram305_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x6320608432544052405143805410421053a842864086a354 box36653_14_gram305_run24_eq (box36653_14_gram305_run32_eq))))

def box36653_14_gram305 : Tree 11 := .close 36 0x6320608432544052405143805410421053a842864086a35464a260524052a342a680548065205310821042104286a2854085a0546052405164316580548053804380318082508150
private theorem box36653_14_gram305_checked : box36653_14_gram305.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram303_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram305_run (by decide +kernel)

def box36653_14_gram303 : Tree 11 := .split 17 0x612064a8a685a0526052405154806520a28540856184605240518250815021506520 0 8 (65054350993799) box36653_14_gram304 box36653_14_gram305
private theorem box36653_14_gram303_checked : box36653_14_gram303.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram299_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram303_run box36653_14_gram303_left_eq box36653_14_gram303_right_eq box36653_14_gram304_checked box36653_14_gram305_checked

def box36653_14_gram299 : Tree 11 := .split 2 0x605265a8 0 5 (163680793849423) box36653_14_gram300 box36653_14_gram303
private theorem box36653_14_gram299_checked : box36653_14_gram299.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram298_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram299_run box36653_14_gram299_left_eq box36653_14_gram299_right_eq box36653_14_gram300_checked box36653_14_gram303_checked

private theorem box36653_14_gram306_run : box36653_14_gram298_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram298_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram298_right

private def box36653_14_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram298_right 0 0 0 5 (163680793849423) false).map Grid.toRows)
private def box36653_14_gram306_left : Option (Grid 11) := box36653_14_gram306_leftRows.map Grid.ofRows
private theorem box36653_14_gram306_left_eq : splitChild? row36653Orientation.signs box36653_14_gram298_right 0 0 0 5 (163680793849423) false = box36653_14_gram306_left := by decide +kernel

private def box36653_14_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram298_right 0 0 0 5 (163680793849423) true).map Grid.toRows)
private def box36653_14_gram306_right : Option (Grid 11) := box36653_14_gram306_rightRows.map Grid.ofRows
private theorem box36653_14_gram306_right_eq : splitChild? row36653Orientation.signs box36653_14_gram298_right 0 0 0 5 (163680793849423) true = box36653_14_gram306_right := by decide +kernel

private def box36653_14_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram306_left.bind (run row36653Orientation.signs 8 0x64a053a8a0834051a3506120a085a05253805310a685a28565823180825081502150))).map Grid.toRows)
private def box36653_14_gram307_run0 : Option (Grid 11) := box36653_14_gram307_run0Rows.map Grid.ofRows
private theorem box36653_14_gram307_run0_eq : (box36653_14_gram306_left.bind (run row36653Orientation.signs 8 0x64a053a8a0834051a3506120a085a05253805310a685a28565823180825081502150)) = box36653_14_gram307_run0 := by decide +kernel

private def box36653_14_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram307_run0.bind (run row36653Orientation.signs 8 0x64a053a8a0834051a3506120a085a0525380))).map Grid.toRows)
private def box36653_14_gram307_run8 : Option (Grid 11) := box36653_14_gram307_run8Rows.map Grid.ofRows
private theorem box36653_14_gram307_run8_eq : (box36653_14_gram307_run0.bind (run row36653Orientation.signs 8 0x64a053a8a0834051a3506120a085a0525380)) = box36653_14_gram307_run8 := by decide +kernel

private def box36653_14_gram307_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram307_run8.bind (run row36653Orientation.signs 1 0x64a0))).map Grid.toRows)
private def box36653_14_gram307_run16 : Option (Grid 11) := box36653_14_gram307_run16Rows.map Grid.ofRows
private theorem box36653_14_gram307_run16_eq : (box36653_14_gram307_run8.bind (run row36653Orientation.signs 1 0x64a0)) = box36653_14_gram307_run16 := by decide +kernel

private theorem box36653_14_gram307_run : box36653_14_gram306_left.bind (run row36653Orientation.signs 17 0x64a053a8a0834051a3506120a085a05253805310a685a28565823180825081502150) = box36653_14_gram307_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x64a053a8a0834051a3506120a085a05253805310a685a28565823180825081502150 box36653_14_gram307_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x64a053a8a0834051a3506120a085a0525380 box36653_14_gram307_run8_eq (box36653_14_gram307_run16_eq))

private def box36653_14_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram307_run16 0 0 0 8 (65054350993799) false).map Grid.toRows)
private def box36653_14_gram307_left : Option (Grid 11) := box36653_14_gram307_leftRows.map Grid.ofRows
private theorem box36653_14_gram307_left_eq : splitChild? row36653Orientation.signs box36653_14_gram307_run16 0 0 0 8 (65054350993799) false = box36653_14_gram307_left := by decide +kernel

private def box36653_14_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram307_run16 0 0 0 8 (65054350993799) true).map Grid.toRows)
private def box36653_14_gram307_right : Option (Grid 11) := box36653_14_gram307_rightRows.map Grid.ofRows
private theorem box36653_14_gram307_right_eq : splitChild? row36653Orientation.signs box36653_14_gram307_run16 0 0 0 8 (65054350993799) true = box36653_14_gram307_right := by decide +kernel

private def box36653_14_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram307_left.bind (run row36653Orientation.signs 8 0x618481626132326164a03210a685618465824081318082508150))).map Grid.toRows)
private def box36653_14_gram308_run0 : Option (Grid 11) := box36653_14_gram308_run0Rows.map Grid.ofRows
private theorem box36653_14_gram308_run0_eq : (box36653_14_gram307_left.bind (run row36653Orientation.signs 8 0x618481626132326164a03210a685618465824081318082508150)) = box36653_14_gram308_run0 := by decide +kernel

private def box36653_14_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram308_run0.bind (run row36653Orientation.signs 5 0x618481626132326164a0))).map Grid.toRows)
private def box36653_14_gram308_run8 : Option (Grid 11) := box36653_14_gram308_run8Rows.map Grid.ofRows
private theorem box36653_14_gram308_run8_eq : (box36653_14_gram308_run0.bind (run row36653Orientation.signs 5 0x618481626132326164a0)) = box36653_14_gram308_run8 := by decide +kernel

private theorem box36653_14_gram308_run : box36653_14_gram307_left.bind (run row36653Orientation.signs 13 0x618481626132326164a03210a685618465824081318082508150) = box36653_14_gram308_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x618481626132326164a03210a685618465824081318082508150 box36653_14_gram308_run0_eq (box36653_14_gram308_run8_eq)

def box36653_14_gram308 : Tree 11 := .close 13 0x618481626132326164a03210a685618465824081318082508150
private theorem box36653_14_gram308_checked : box36653_14_gram308.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram307_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram308_run (by decide +kernel)

private def box36653_14_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram307_right.bind (run row36653Orientation.signs 8 0x10838162316261323261321061846453658254804380318082508150))).map Grid.toRows)
private def box36653_14_gram309_run0 : Option (Grid 11) := box36653_14_gram309_run0Rows.map Grid.ofRows
private theorem box36653_14_gram309_run0_eq : (box36653_14_gram307_right.bind (run row36653Orientation.signs 8 0x10838162316261323261321061846453658254804380318082508150)) = box36653_14_gram309_run0 := by decide +kernel

private def box36653_14_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram309_run0.bind (run row36653Orientation.signs 6 0x108381623162613232613210))).map Grid.toRows)
private def box36653_14_gram309_run8 : Option (Grid 11) := box36653_14_gram309_run8Rows.map Grid.ofRows
private theorem box36653_14_gram309_run8_eq : (box36653_14_gram309_run0.bind (run row36653Orientation.signs 6 0x108381623162613232613210)) = box36653_14_gram309_run8 := by decide +kernel

private theorem box36653_14_gram309_run : box36653_14_gram307_right.bind (run row36653Orientation.signs 14 0x10838162316261323261321061846453658254804380318082508150) = box36653_14_gram309_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x10838162316261323261321061846453658254804380318082508150 box36653_14_gram309_run0_eq (box36653_14_gram309_run8_eq)

def box36653_14_gram309 : Tree 11 := .close 14 0x10838162316261323261321061846453658254804380318082508150
private theorem box36653_14_gram309_checked : box36653_14_gram309.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram307_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram309_run (by decide +kernel)

def box36653_14_gram307 : Tree 11 := .split 17 0x64a053a8a0834051a3506120a085a05253805310a685a28565823180825081502150 0 8 (65054350993799) box36653_14_gram308 box36653_14_gram309
private theorem box36653_14_gram307_checked : box36653_14_gram307.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram306_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram307_run box36653_14_gram307_left_eq box36653_14_gram307_right_eq box36653_14_gram308_checked box36653_14_gram309_checked

private def box36653_14_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram306_right.bind (run row36653Orientation.signs 5 0x40515310318081502150))).map Grid.toRows)
private def box36653_14_gram310_run0 : Option (Grid 11) := box36653_14_gram310_run0Rows.map Grid.ofRows
private theorem box36653_14_gram310_run0_eq : (box36653_14_gram306_right.bind (run row36653Orientation.signs 5 0x40515310318081502150)) = box36653_14_gram310_run0 := by decide +kernel

private theorem box36653_14_gram310_run : box36653_14_gram306_right.bind (run row36653Orientation.signs 5 0x40515310318081502150) = box36653_14_gram310_run0 :=
  box36653_14_gram310_run0_eq

private def box36653_14_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram310_run0 0 0 0 8 (65054350993799) false).map Grid.toRows)
private def box36653_14_gram310_left : Option (Grid 11) := box36653_14_gram310_leftRows.map Grid.ofRows
private theorem box36653_14_gram310_left_eq : splitChild? row36653Orientation.signs box36653_14_gram310_run0 0 0 0 8 (65054350993799) false = box36653_14_gram310_left := by decide +kernel

private def box36653_14_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram310_run0 0 0 0 8 (65054350993799) true).map Grid.toRows)
private def box36653_14_gram310_right : Option (Grid 11) := box36653_14_gram310_rightRows.map Grid.ofRows
private theorem box36653_14_gram310_right_eq : splitChild? row36653Orientation.signs box36653_14_gram310_run0 0 0 0 8 (65054350993799) true = box36653_14_gram310_right := by decide +kernel

private def box36653_14_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram310_left.bind (run row36653Orientation.signs 8 0x803282613261618461326120321064a8a6856582318082508150))).map Grid.toRows)
private def box36653_14_gram311_run0 : Option (Grid 11) := box36653_14_gram311_run0Rows.map Grid.ofRows
private theorem box36653_14_gram311_run0_eq : (box36653_14_gram310_left.bind (run row36653Orientation.signs 8 0x803282613261618461326120321064a8a6856582318082508150)) = box36653_14_gram311_run0 := by decide +kernel

private def box36653_14_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram311_run0.bind (run row36653Orientation.signs 5 0x80328261326161846132))).map Grid.toRows)
private def box36653_14_gram311_run8 : Option (Grid 11) := box36653_14_gram311_run8Rows.map Grid.ofRows
private theorem box36653_14_gram311_run8_eq : (box36653_14_gram311_run0.bind (run row36653Orientation.signs 5 0x80328261326161846132)) = box36653_14_gram311_run8 := by decide +kernel

private theorem box36653_14_gram311_run : box36653_14_gram310_left.bind (run row36653Orientation.signs 13 0x803282613261618461326120321064a8a6856582318082508150) = box36653_14_gram311_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x803282613261618461326120321064a8a6856582318082508150 box36653_14_gram311_run0_eq (box36653_14_gram311_run8_eq)

def box36653_14_gram311 : Tree 11 := .close 13 0x803282613261618461326120321064a8a6856582318082508150
private theorem box36653_14_gram311_checked : box36653_14_gram311.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram310_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram311_run (by decide +kernel)

private def box36653_14_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram310_right.bind (run row36653Orientation.signs 8 0x6120218660a46184a083816261326032326164a0a680a380a36061206184a0836032326140516431a3506120a0856184a0526032643161203210a685a2856184645365826032548053804380318082508150))).map Grid.toRows)
private def box36653_14_gram312_run0 : Option (Grid 11) := box36653_14_gram312_run0Rows.map Grid.ofRows
private theorem box36653_14_gram312_run0_eq : (box36653_14_gram310_right.bind (run row36653Orientation.signs 8 0x6120218660a46184a083816261326032326164a0a680a380a36061206184a0836032326140516431a3506120a0856184a0526032643161203210a685a2856184645365826032548053804380318082508150)) = box36653_14_gram312_run0 := by decide +kernel

private def box36653_14_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram312_run0.bind (run row36653Orientation.signs 8 0x6120218660a46184a083816261326032326164a0a680a380a36061206184a0836032326140516431a3506120a0856184a0526032643161203210a685a28561846453))).map Grid.toRows)
private def box36653_14_gram312_run8 : Option (Grid 11) := box36653_14_gram312_run8Rows.map Grid.ofRows
private theorem box36653_14_gram312_run8_eq : (box36653_14_gram312_run0.bind (run row36653Orientation.signs 8 0x6120218660a46184a083816261326032326164a0a680a380a36061206184a0836032326140516431a3506120a0856184a0526032643161203210a685a28561846453)) = box36653_14_gram312_run8 := by decide +kernel

private def box36653_14_gram312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram312_run8.bind (run row36653Orientation.signs 8 0x6120218660a46184a083816261326032326164a0a680a380a36061206184a0836032326140516431a3506120a0856184a052))).map Grid.toRows)
private def box36653_14_gram312_run16 : Option (Grid 11) := box36653_14_gram312_run16Rows.map Grid.ofRows
private theorem box36653_14_gram312_run16_eq : (box36653_14_gram312_run8.bind (run row36653Orientation.signs 8 0x6120218660a46184a083816261326032326164a0a680a380a36061206184a0836032326140516431a3506120a0856184a052)) = box36653_14_gram312_run16 := by decide +kernel

private def box36653_14_gram312_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram312_run16.bind (run row36653Orientation.signs 8 0x6120218660a46184a083816261326032326164a0a680a380a36061206184a0836032))).map Grid.toRows)
private def box36653_14_gram312_run24 : Option (Grid 11) := box36653_14_gram312_run24Rows.map Grid.ofRows
private theorem box36653_14_gram312_run24_eq : (box36653_14_gram312_run16.bind (run row36653Orientation.signs 8 0x6120218660a46184a083816261326032326164a0a680a380a36061206184a0836032)) = box36653_14_gram312_run24 := by decide +kernel

private def box36653_14_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram312_run24.bind (run row36653Orientation.signs 8 0x6120218660a46184a0838162613260323261))).map Grid.toRows)
private def box36653_14_gram312_run32 : Option (Grid 11) := box36653_14_gram312_run32Rows.map Grid.ofRows
private theorem box36653_14_gram312_run32_eq : (box36653_14_gram312_run24.bind (run row36653Orientation.signs 8 0x6120218660a46184a0838162613260323261)) = box36653_14_gram312_run32 := by decide +kernel

private def box36653_14_gram312_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram312_run32.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_14_gram312_run40 : Option (Grid 11) := box36653_14_gram312_run40Rows.map Grid.ofRows
private theorem box36653_14_gram312_run40_eq : (box36653_14_gram312_run32.bind (run row36653Orientation.signs 1 0x6120)) = box36653_14_gram312_run40 := by decide +kernel

private theorem box36653_14_gram312_run : box36653_14_gram310_right.bind (run row36653Orientation.signs 41 0x6120218660a46184a083816261326032326164a0a680a380a36061206184a0836032326140516431a3506120a0856184a0526032643161203210a685a2856184645365826032548053804380318082508150) = box36653_14_gram312_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x6120218660a46184a083816261326032326164a0a680a380a36061206184a0836032326140516431a3506120a0856184a0526032643161203210a685a2856184645365826032548053804380318082508150 box36653_14_gram312_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x6120218660a46184a083816261326032326164a0a680a380a36061206184a0836032326140516431a3506120a0856184a0526032643161203210a685a28561846453 box36653_14_gram312_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x6120218660a46184a083816261326032326164a0a680a380a36061206184a0836032326140516431a3506120a0856184a052 box36653_14_gram312_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x6120218660a46184a083816261326032326164a0a680a380a36061206184a0836032 box36653_14_gram312_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x6120218660a46184a0838162613260323261 box36653_14_gram312_run32_eq (box36653_14_gram312_run40_eq)))))

def box36653_14_gram312 : Tree 11 := .close 41 0x6120218660a46184a083816261326032326164a0a680a380a36061206184a0836032326140516431a3506120a0856184a0526032643161203210a685a2856184645365826032548053804380318082508150
private theorem box36653_14_gram312_checked : box36653_14_gram312.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram310_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram312_run (by decide +kernel)

def box36653_14_gram310 : Tree 11 := .split 5 0x40515310318081502150 0 8 (65054350993799) box36653_14_gram311 box36653_14_gram312
private theorem box36653_14_gram310_checked : box36653_14_gram310.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram306_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram310_run box36653_14_gram310_left_eq box36653_14_gram310_right_eq box36653_14_gram311_checked box36653_14_gram312_checked

def box36653_14_gram306 : Tree 11 := .split 0 0x0 0 5 (163680793849423) box36653_14_gram307 box36653_14_gram310
private theorem box36653_14_gram306_checked : box36653_14_gram306.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram298_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram306_run box36653_14_gram306_left_eq box36653_14_gram306_right_eq box36653_14_gram307_checked box36653_14_gram310_checked

def box36653_14_gram298 : Tree 11 := .split 0 0x0 5 8 (-126695877778564) box36653_14_gram299 box36653_14_gram306
private theorem box36653_14_gram298_checked : box36653_14_gram298.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram297_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram298_run box36653_14_gram298_left_eq box36653_14_gram298_right_eq box36653_14_gram299_checked box36653_14_gram306_checked

private theorem box36653_14_gram313_run : box36653_14_gram297_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram297_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram297_right

private def box36653_14_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram297_right 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram313_left : Option (Grid 11) := box36653_14_gram313_leftRows.map Grid.ofRows
private theorem box36653_14_gram313_left_eq : splitChild? row36653Orientation.signs box36653_14_gram297_right 0 0 5 8 (-126695877778564) false = box36653_14_gram313_left := by decide +kernel

private def box36653_14_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram297_right 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram313_right : Option (Grid 11) := box36653_14_gram313_rightRows.map Grid.ofRows
private theorem box36653_14_gram313_right_eq : splitChild? row36653Orientation.signs box36653_14_gram297_right 0 0 5 8 (-126695877778564) true = box36653_14_gram313_right := by decide +kernel

private def box36653_14_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram313_left.bind (run row36653Orientation.signs 8 0xa364605264a0a6856520a08360524051548043806520a0526052405154806520a2854085605240516580))).map Grid.toRows)
private def box36653_14_gram314_run0 : Option (Grid 11) := box36653_14_gram314_run0Rows.map Grid.ofRows
private theorem box36653_14_gram314_run0_eq : (box36653_14_gram313_left.bind (run row36653Orientation.signs 8 0xa364605264a0a6856520a08360524051548043806520a0526052405154806520a2854085605240516580)) = box36653_14_gram314_run0 := by decide +kernel

private def box36653_14_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram314_run0.bind (run row36653Orientation.signs 8 0xa364605264a0a6856520a08360524051548043806520a0526052))).map Grid.toRows)
private def box36653_14_gram314_run8 : Option (Grid 11) := box36653_14_gram314_run8Rows.map Grid.ofRows
private theorem box36653_14_gram314_run8_eq : (box36653_14_gram314_run0.bind (run row36653Orientation.signs 8 0xa364605264a0a6856520a08360524051548043806520a0526052)) = box36653_14_gram314_run8 := by decide +kernel

private def box36653_14_gram314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram314_run8.bind (run row36653Orientation.signs 5 0xa364605264a0a6856520))).map Grid.toRows)
private def box36653_14_gram314_run16 : Option (Grid 11) := box36653_14_gram314_run16Rows.map Grid.ofRows
private theorem box36653_14_gram314_run16_eq : (box36653_14_gram314_run8.bind (run row36653Orientation.signs 5 0xa364605264a0a6856520)) = box36653_14_gram314_run16 := by decide +kernel

private theorem box36653_14_gram314_run : box36653_14_gram313_left.bind (run row36653Orientation.signs 21 0xa364605264a0a6856520a08360524051548043806520a0526052405154806520a2854085605240516580) = box36653_14_gram314_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa364605264a0a6856520a08360524051548043806520a0526052405154806520a2854085605240516580 box36653_14_gram314_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa364605264a0a6856520a08360524051548043806520a0526052 box36653_14_gram314_run8_eq (box36653_14_gram314_run16_eq))

private def box36653_14_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram314_run16 0 0 0 5 (163680793849423) false).map Grid.toRows)
private def box36653_14_gram314_left : Option (Grid 11) := box36653_14_gram314_leftRows.map Grid.ofRows
private theorem box36653_14_gram314_left_eq : splitChild? row36653Orientation.signs box36653_14_gram314_run16 0 0 0 5 (163680793849423) false = box36653_14_gram314_left := by decide +kernel

private def box36653_14_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram314_run16 0 0 0 5 (163680793849423) true).map Grid.toRows)
private def box36653_14_gram314_right : Option (Grid 11) := box36653_14_gram314_rightRows.map Grid.ofRows
private theorem box36653_14_gram314_right_eq : splitChild? row36653Orientation.signs box36653_14_gram314_run16 0 0 0 5 (163680793849423) true = box36653_14_gram314_right := by decide +kernel

private def box36653_14_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram314_left.bind (run row36653Orientation.signs 8 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a843856084a254a08340a2a051405164a042a0a360a250a12053a84286a685a285a154a054a083605264a05480a360a3406520612082104210a6856184a054a083a0526052405154803180815021506520))).map Grid.toRows)
private def box36653_14_gram315_run0 : Option (Grid 11) := box36653_14_gram315_run0Rows.map Grid.ofRows
private theorem box36653_14_gram315_run0_eq : (box36653_14_gram314_left.bind (run row36653Orientation.signs 8 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a843856084a254a08340a2a051405164a042a0a360a250a12053a84286a685a285a154a054a083605264a05480a360a3406520612082104210a6856184a054a083a0526052405154803180815021506520)) = box36653_14_gram315_run0 := by decide +kernel

private def box36653_14_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram315_run0.bind (run row36653Orientation.signs 8 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a843856084a254a08340a2a051405164a042a0a360a250a12053a84286a685a285a154a054a083605264a05480a360a3406520612082104210a6856184a054a083))).map Grid.toRows)
private def box36653_14_gram315_run8 : Option (Grid 11) := box36653_14_gram315_run8Rows.map Grid.ofRows
private theorem box36653_14_gram315_run8_eq : (box36653_14_gram315_run0.bind (run row36653Orientation.signs 8 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a843856084a254a08340a2a051405164a042a0a360a250a12053a84286a685a285a154a054a083605264a05480a360a3406520612082104210a6856184a054a083)) = box36653_14_gram315_run8 := by decide +kernel

private def box36653_14_gram315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram315_run8.bind (run row36653Orientation.signs 8 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a843856084a254a08340a2a051405164a042a0a360a250a12053a84286a685a285a154a054a083605264a05480a360a340))).map Grid.toRows)
private def box36653_14_gram315_run16 : Option (Grid 11) := box36653_14_gram315_run16Rows.map Grid.ofRows
private theorem box36653_14_gram315_run16_eq : (box36653_14_gram315_run8.bind (run row36653Orientation.signs 8 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a843856084a254a08340a2a051405164a042a0a360a250a12053a84286a685a285a154a054a083605264a05480a360a340)) = box36653_14_gram315_run16 := by decide +kernel

private def box36653_14_gram315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram315_run16.bind (run row36653Orientation.signs 8 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a843856084a254a08340a2a051405164a042a0a360a250a12053a84286a685a285))).map Grid.toRows)
private def box36653_14_gram315_run24 : Option (Grid 11) := box36653_14_gram315_run24Rows.map Grid.ofRows
private theorem box36653_14_gram315_run24_eq : (box36653_14_gram315_run16.bind (run row36653Orientation.signs 8 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a843856084a254a08340a2a051405164a042a0a360a250a12053a84286a685a285)) = box36653_14_gram315_run24 := by decide +kernel

private def box36653_14_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram315_run24.bind (run row36653Orientation.signs 8 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a843856084a254a08340a2a051405164a0))).map Grid.toRows)
private def box36653_14_gram315_run32 : Option (Grid 11) := box36653_14_gram315_run32Rows.map Grid.ofRows
private theorem box36653_14_gram315_run32_eq : (box36653_14_gram315_run24.bind (run row36653Orientation.signs 8 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a843856084a254a08340a2a051405164a0)) = box36653_14_gram315_run32 := by decide +kernel

private def box36653_14_gram315_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram315_run32.bind (run row36653Orientation.signs 8 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a8))).map Grid.toRows)
private def box36653_14_gram315_run40 : Option (Grid 11) := box36653_14_gram315_run40Rows.map Grid.ofRows
private theorem box36653_14_gram315_run40_eq : (box36653_14_gram315_run32.bind (run row36653Orientation.signs 8 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a8)) = box36653_14_gram315_run40 := by decide +kernel

private def box36653_14_gram315_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram315_run40.bind (run row36653Orientation.signs 8 0x5420541042a64086a68560846453654340a260524051))).map Grid.toRows)
private def box36653_14_gram315_run48 : Option (Grid 11) := box36653_14_gram315_run48Rows.map Grid.ofRows
private theorem box36653_14_gram315_run48_eq : (box36653_14_gram315_run40.bind (run row36653Orientation.signs 8 0x5420541042a64086a68560846453654340a260524051)) = box36653_14_gram315_run48 := by decide +kernel

private def box36653_14_gram315_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram315_run48.bind (run row36653Orientation.signs 3 0x5420541042a6))).map Grid.toRows)
private def box36653_14_gram315_run56 : Option (Grid 11) := box36653_14_gram315_run56Rows.map Grid.ofRows
private theorem box36653_14_gram315_run56_eq : (box36653_14_gram315_run48.bind (run row36653Orientation.signs 3 0x5420541042a6)) = box36653_14_gram315_run56 := by decide +kernel

private theorem box36653_14_gram315_run : box36653_14_gram314_left.bind (run row36653Orientation.signs 59 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a843856084a254a08340a2a051405164a042a0a360a250a12053a84286a685a285a154a054a083605264a05480a360a3406520612082104210a6856184a054a083a0526052405154803180815021506520) = box36653_14_gram315_run56 :=
  run_from_eq row36653Orientation.signs 8 51 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a843856084a254a08340a2a051405164a042a0a360a250a12053a84286a685a285a154a054a083605264a05480a360a3406520612082104210a6856184a054a083a0526052405154803180815021506520 box36653_14_gram315_run0_eq (run_from_eq row36653Orientation.signs 8 43 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a843856084a254a08340a2a051405164a042a0a360a250a12053a84286a685a285a154a054a083605264a05480a360a3406520612082104210a6856184a054a083 box36653_14_gram315_run8_eq (run_from_eq row36653Orientation.signs 8 35 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a843856084a254a08340a2a051405164a042a0a360a250a12053a84286a685a285a154a054a083605264a05480a360a340 box36653_14_gram315_run16_eq (run_from_eq row36653Orientation.signs 8 27 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a843856084a254a08340a2a051405164a042a0a360a250a12053a84286a685a285 box36653_14_gram315_run24_eq (run_from_eq row36653Orientation.signs 8 19 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a843856084a254a08340a2a051405164a0 box36653_14_gram315_run32_eq (run_from_eq row36653Orientation.signs 8 11 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a8 box36653_14_gram315_run40_eq (run_from_eq row36653Orientation.signs 8 3 0x5420541042a64086a68560846453654340a260524051 box36653_14_gram315_run48_eq (box36653_14_gram315_run56_eq)))))))

def box36653_14_gram315 : Tree 11 := .close 59 0x5420541042a64086a68560846453654340a26052405165315360a250315053406520541053a843856084a254a08340a2a051405164a042a0a360a250a12053a84286a685a285a154a054a083605264a05480a360a3406520612082104210a6856184a054a083a0526052405154803180815021506520
private theorem box36653_14_gram315_checked : box36653_14_gram315.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram314_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram315_run (by decide +kernel)

private def box36653_14_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram314_right.bind (run row36653Orientation.signs 8 0x61436152654265806480438031808140652031205410421042a642864086a685a28560a4a254a054a083a6436052405164a054804380a3603260652082104210a68540856184a054a0836052405165805480815021506520))).map Grid.toRows)
private def box36653_14_gram316_run0 : Option (Grid 11) := box36653_14_gram316_run0Rows.map Grid.ofRows
private theorem box36653_14_gram316_run0_eq : (box36653_14_gram314_right.bind (run row36653Orientation.signs 8 0x61436152654265806480438031808140652031205410421042a642864086a685a28560a4a254a054a083a6436052405164a054804380a3603260652082104210a68540856184a054a0836052405165805480815021506520)) = box36653_14_gram316_run0 := by decide +kernel

private def box36653_14_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram316_run0.bind (run row36653Orientation.signs 8 0x61436152654265806480438031808140652031205410421042a642864086a685a28560a4a254a054a083a6436052405164a054804380a3603260652082104210a68540856184a054))).map Grid.toRows)
private def box36653_14_gram316_run8 : Option (Grid 11) := box36653_14_gram316_run8Rows.map Grid.ofRows
private theorem box36653_14_gram316_run8_eq : (box36653_14_gram316_run0.bind (run row36653Orientation.signs 8 0x61436152654265806480438031808140652031205410421042a642864086a685a28560a4a254a054a083a6436052405164a054804380a3603260652082104210a68540856184a054)) = box36653_14_gram316_run8 := by decide +kernel

private def box36653_14_gram316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram316_run8.bind (run row36653Orientation.signs 8 0x61436152654265806480438031808140652031205410421042a642864086a685a28560a4a254a054a083a6436052405164a054804380a360))).map Grid.toRows)
private def box36653_14_gram316_run16 : Option (Grid 11) := box36653_14_gram316_run16Rows.map Grid.ofRows
private theorem box36653_14_gram316_run16_eq : (box36653_14_gram316_run8.bind (run row36653Orientation.signs 8 0x61436152654265806480438031808140652031205410421042a642864086a685a28560a4a254a054a083a6436052405164a054804380a360)) = box36653_14_gram316_run16 := by decide +kernel

private def box36653_14_gram316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram316_run16.bind (run row36653Orientation.signs 8 0x61436152654265806480438031808140652031205410421042a642864086a685a28560a4a254a054))).map Grid.toRows)
private def box36653_14_gram316_run24 : Option (Grid 11) := box36653_14_gram316_run24Rows.map Grid.ofRows
private theorem box36653_14_gram316_run24_eq : (box36653_14_gram316_run16.bind (run row36653Orientation.signs 8 0x61436152654265806480438031808140652031205410421042a642864086a685a28560a4a254a054)) = box36653_14_gram316_run24 := by decide +kernel

private def box36653_14_gram316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram316_run24.bind (run row36653Orientation.signs 8 0x614361526542658064804380318081406520312054104210))).map Grid.toRows)
private def box36653_14_gram316_run32 : Option (Grid 11) := box36653_14_gram316_run32Rows.map Grid.ofRows
private theorem box36653_14_gram316_run32_eq : (box36653_14_gram316_run24.bind (run row36653Orientation.signs 8 0x614361526542658064804380318081406520312054104210)) = box36653_14_gram316_run32 := by decide +kernel

private def box36653_14_gram316_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram316_run32.bind (run row36653Orientation.signs 4 0x6143615265426580))).map Grid.toRows)
private def box36653_14_gram316_run40 : Option (Grid 11) := box36653_14_gram316_run40Rows.map Grid.ofRows
private theorem box36653_14_gram316_run40_eq : (box36653_14_gram316_run32.bind (run row36653Orientation.signs 4 0x6143615265426580)) = box36653_14_gram316_run40 := by decide +kernel

private theorem box36653_14_gram316_run : box36653_14_gram314_right.bind (run row36653Orientation.signs 44 0x61436152654265806480438031808140652031205410421042a642864086a685a28560a4a254a054a083a6436052405164a054804380a3603260652082104210a68540856184a054a0836052405165805480815021506520) = box36653_14_gram316_run40 :=
  run_from_eq row36653Orientation.signs 8 36 0x61436152654265806480438031808140652031205410421042a642864086a685a28560a4a254a054a083a6436052405164a054804380a3603260652082104210a68540856184a054a0836052405165805480815021506520 box36653_14_gram316_run0_eq (run_from_eq row36653Orientation.signs 8 28 0x61436152654265806480438031808140652031205410421042a642864086a685a28560a4a254a054a083a6436052405164a054804380a3603260652082104210a68540856184a054 box36653_14_gram316_run8_eq (run_from_eq row36653Orientation.signs 8 20 0x61436152654265806480438031808140652031205410421042a642864086a685a28560a4a254a054a083a6436052405164a054804380a360 box36653_14_gram316_run16_eq (run_from_eq row36653Orientation.signs 8 12 0x61436152654265806480438031808140652031205410421042a642864086a685a28560a4a254a054 box36653_14_gram316_run24_eq (run_from_eq row36653Orientation.signs 8 4 0x614361526542658064804380318081406520312054104210 box36653_14_gram316_run32_eq (box36653_14_gram316_run40_eq)))))

def box36653_14_gram316 : Tree 11 := .close 44 0x61436152654265806480438031808140652031205410421042a642864086a685a28560a4a254a054a083a6436052405164a054804380a3603260652082104210a68540856184a054a0836052405165805480815021506520
private theorem box36653_14_gram316_checked : box36653_14_gram316.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram314_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram316_run (by decide +kernel)

def box36653_14_gram314 : Tree 11 := .split 21 0xa364605264a0a6856520a08360524051548043806520a0526052405154806520a2854085605240516580 0 5 (163680793849423) box36653_14_gram315 box36653_14_gram316
private theorem box36653_14_gram314_checked : box36653_14_gram314.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram313_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram314_run box36653_14_gram314_left_eq box36653_14_gram314_right_eq box36653_14_gram315_checked box36653_14_gram316_checked

private theorem box36653_14_gram317_run : box36653_14_gram313_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram313_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram313_right

private def box36653_14_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram313_right 0 0 0 5 (163680793849423) false).map Grid.toRows)
private def box36653_14_gram317_left : Option (Grid 11) := box36653_14_gram317_leftRows.map Grid.ofRows
private theorem box36653_14_gram317_left_eq : splitChild? row36653Orientation.signs box36653_14_gram313_right 0 0 0 5 (163680793849423) false = box36653_14_gram317_left := by decide +kernel

private def box36653_14_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram313_right 0 0 0 5 (163680793849423) true).map Grid.toRows)
private def box36653_14_gram317_right : Option (Grid 11) := box36653_14_gram317_rightRows.map Grid.ofRows
private theorem box36653_14_gram317_right_eq : splitChild? row36653Orientation.signs box36653_14_gram313_right 0 0 0 5 (163680793849423) true = box36653_14_gram317_right := by decide +kernel

private def box36653_14_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram317_left.bind (run row36653Orientation.signs 8 0x42514051548061206032405132106184318081502150))).map Grid.toRows)
private def box36653_14_gram318_run0 : Option (Grid 11) := box36653_14_gram318_run0Rows.map Grid.ofRows
private theorem box36653_14_gram318_run0_eq : (box36653_14_gram317_left.bind (run row36653Orientation.signs 8 0x42514051548061206032405132106184318081502150)) = box36653_14_gram318_run0 := by decide +kernel

private def box36653_14_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram318_run0.bind (run row36653Orientation.signs 3 0x425140515480))).map Grid.toRows)
private def box36653_14_gram318_run8 : Option (Grid 11) := box36653_14_gram318_run8Rows.map Grid.ofRows
private theorem box36653_14_gram318_run8_eq : (box36653_14_gram318_run0.bind (run row36653Orientation.signs 3 0x425140515480)) = box36653_14_gram318_run8 := by decide +kernel

private theorem box36653_14_gram318_run : box36653_14_gram317_left.bind (run row36653Orientation.signs 11 0x42514051548061206032405132106184318081502150) = box36653_14_gram318_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x42514051548061206032405132106184318081502150 box36653_14_gram318_run0_eq (box36653_14_gram318_run8_eq)

private def box36653_14_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram318_run8 0 0 0 8 (89710961707705) false).map Grid.toRows)
private def box36653_14_gram318_left : Option (Grid 11) := box36653_14_gram318_leftRows.map Grid.ofRows
private theorem box36653_14_gram318_left_eq : splitChild? row36653Orientation.signs box36653_14_gram318_run8 0 0 0 8 (89710961707705) false = box36653_14_gram318_left := by decide +kernel

private def box36653_14_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram318_run8 0 0 0 8 (89710961707705) true).map Grid.toRows)
private def box36653_14_gram318_right : Option (Grid 11) := box36653_14_gram318_rightRows.map Grid.ofRows
private theorem box36653_14_gram318_right_eq : splitChild? row36653Orientation.signs box36653_14_gram318_run8 0 0 0 8 (89710961707705) true = box36653_14_gram318_right := by decide +kernel

private def box36653_14_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram318_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a083a052a285a38443808250))).map Grid.toRows)
private def box36653_14_gram319_run0 : Option (Grid 11) := box36653_14_gram319_run0Rows.map Grid.ofRows
private theorem box36653_14_gram319_run0_eq : (box36653_14_gram318_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a083a052a285a38443808250)) = box36653_14_gram319_run0 := by decide +kernel

private def box36653_14_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram319_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_14_gram319_run8 : Option (Grid 11) := box36653_14_gram319_run8Rows.map Grid.ofRows
private theorem box36653_14_gram319_run8_eq : (box36653_14_gram319_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_14_gram319_run8 := by decide +kernel

private theorem box36653_14_gram319_run : box36653_14_gram318_left.bind (run row36653Orientation.signs 10 0x80a5a083a340a085a083a052a285a38443808250) = box36653_14_gram319_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a340a085a083a052a285a38443808250 box36653_14_gram319_run0_eq (box36653_14_gram319_run8_eq)

def box36653_14_gram319 : Tree 11 := .close 10 0x80a5a083a340a085a083a052a285a38443808250
private theorem box36653_14_gram319_checked : box36653_14_gram319.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram318_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram319_run (by decide +kernel)

private def box36653_14_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram318_right.bind (run row36653Orientation.signs 8 0x605260816531618081608150315085306520612053a86184a3546052a34265316431543142314321538043806120531053a84286a2854085a38461846582605240516431658054804380318082508150))).map Grid.toRows)
private def box36653_14_gram320_run0 : Option (Grid 11) := box36653_14_gram320_run0Rows.map Grid.ofRows
private theorem box36653_14_gram320_run0_eq : (box36653_14_gram318_right.bind (run row36653Orientation.signs 8 0x605260816531618081608150315085306520612053a86184a3546052a34265316431543142314321538043806120531053a84286a2854085a38461846582605240516431658054804380318082508150)) = box36653_14_gram320_run0 := by decide +kernel

private def box36653_14_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram320_run0.bind (run row36653Orientation.signs 8 0x605260816531618081608150315085306520612053a86184a3546052a34265316431543142314321538043806120531053a84286a2854085a384618465826052))).map Grid.toRows)
private def box36653_14_gram320_run8 : Option (Grid 11) := box36653_14_gram320_run8Rows.map Grid.ofRows
private theorem box36653_14_gram320_run8_eq : (box36653_14_gram320_run0.bind (run row36653Orientation.signs 8 0x605260816531618081608150315085306520612053a86184a3546052a34265316431543142314321538043806120531053a84286a2854085a384618465826052)) = box36653_14_gram320_run8 := by decide +kernel

private def box36653_14_gram320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram320_run8.bind (run row36653Orientation.signs 8 0x605260816531618081608150315085306520612053a86184a3546052a342653164315431423143215380438061205310))).map Grid.toRows)
private def box36653_14_gram320_run16 : Option (Grid 11) := box36653_14_gram320_run16Rows.map Grid.ofRows
private theorem box36653_14_gram320_run16_eq : (box36653_14_gram320_run8.bind (run row36653Orientation.signs 8 0x605260816531618081608150315085306520612053a86184a3546052a342653164315431423143215380438061205310)) = box36653_14_gram320_run16 := by decide +kernel

private def box36653_14_gram320_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram320_run16.bind (run row36653Orientation.signs 8 0x605260816531618081608150315085306520612053a86184a3546052a3426531))).map Grid.toRows)
private def box36653_14_gram320_run24 : Option (Grid 11) := box36653_14_gram320_run24Rows.map Grid.ofRows
private theorem box36653_14_gram320_run24_eq : (box36653_14_gram320_run16.bind (run row36653Orientation.signs 8 0x605260816531618081608150315085306520612053a86184a3546052a3426531)) = box36653_14_gram320_run24 := by decide +kernel

private def box36653_14_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram320_run24.bind (run row36653Orientation.signs 8 0x60526081653161808160815031508530))).map Grid.toRows)
private def box36653_14_gram320_run32 : Option (Grid 11) := box36653_14_gram320_run32Rows.map Grid.ofRows
private theorem box36653_14_gram320_run32_eq : (box36653_14_gram320_run24.bind (run row36653Orientation.signs 8 0x60526081653161808160815031508530)) = box36653_14_gram320_run32 := by decide +kernel

private theorem box36653_14_gram320_run : box36653_14_gram318_right.bind (run row36653Orientation.signs 40 0x605260816531618081608150315085306520612053a86184a3546052a34265316431543142314321538043806120531053a84286a2854085a38461846582605240516431658054804380318082508150) = box36653_14_gram320_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x605260816531618081608150315085306520612053a86184a3546052a34265316431543142314321538043806120531053a84286a2854085a38461846582605240516431658054804380318082508150 box36653_14_gram320_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x605260816531618081608150315085306520612053a86184a3546052a34265316431543142314321538043806120531053a84286a2854085a384618465826052 box36653_14_gram320_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x605260816531618081608150315085306520612053a86184a3546052a342653164315431423143215380438061205310 box36653_14_gram320_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x605260816531618081608150315085306520612053a86184a3546052a3426531 box36653_14_gram320_run24_eq (box36653_14_gram320_run32_eq))))

def box36653_14_gram320 : Tree 11 := .close 40 0x605260816531618081608150315085306520612053a86184a3546052a34265316431543142314321538043806120531053a84286a2854085a38461846582605240516431658054804380318082508150
private theorem box36653_14_gram320_checked : box36653_14_gram320.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram318_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram320_run (by decide +kernel)

def box36653_14_gram318 : Tree 11 := .split 11 0x42514051548061206032405132106184318081502150 0 8 (89710961707705) box36653_14_gram319 box36653_14_gram320
private theorem box36653_14_gram318_checked : box36653_14_gram318.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram317_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram318_run box36653_14_gram318_left_eq box36653_14_gram318_right_eq box36653_14_gram319_checked box36653_14_gram320_checked

private def box36653_14_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram317_right.bind (run row36653Orientation.signs 7 0x6120603240513210318081502150))).map Grid.toRows)
private def box36653_14_gram321_run0 : Option (Grid 11) := box36653_14_gram321_run0Rows.map Grid.ofRows
private theorem box36653_14_gram321_run0_eq : (box36653_14_gram317_right.bind (run row36653Orientation.signs 7 0x6120603240513210318081502150)) = box36653_14_gram321_run0 := by decide +kernel

private theorem box36653_14_gram321_run : box36653_14_gram317_right.bind (run row36653Orientation.signs 7 0x6120603240513210318081502150) = box36653_14_gram321_run0 :=
  box36653_14_gram321_run0_eq

private def box36653_14_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram321_run0 0 0 0 8 (89710961707705) false).map Grid.toRows)
private def box36653_14_gram321_left : Option (Grid 11) := box36653_14_gram321_leftRows.map Grid.ofRows
private theorem box36653_14_gram321_left_eq : splitChild? row36653Orientation.signs box36653_14_gram321_run0 0 0 0 8 (89710961707705) false = box36653_14_gram321_left := by decide +kernel

private def box36653_14_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram321_run0 0 0 0 8 (89710961707705) true).map Grid.toRows)
private def box36653_14_gram321_right : Option (Grid 11) := box36653_14_gram321_rightRows.map Grid.ofRows
private theorem box36653_14_gram321_right_eq : splitChild? row36653Orientation.signs box36653_14_gram321_run0 0 0 0 8 (89710961707705) true = box36653_14_gram321_right := by decide +kernel

private def box36653_14_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram321_left.bind (run row36653Orientation.signs 8 0x31808160316061206184816260526132326164313260652061206510618460526531643143806120618460324051643154805380438053103210618464836582405154804380318082508150))).map Grid.toRows)
private def box36653_14_gram322_run0 : Option (Grid 11) := box36653_14_gram322_run0Rows.map Grid.ofRows
private theorem box36653_14_gram322_run0_eq : (box36653_14_gram321_left.bind (run row36653Orientation.signs 8 0x31808160316061206184816260526132326164313260652061206510618460526531643143806120618460324051643154805380438053103210618464836582405154804380318082508150)) = box36653_14_gram322_run0 := by decide +kernel

private def box36653_14_gram322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram322_run0.bind (run row36653Orientation.signs 8 0x318081603160612061848162605261323261643132606520612065106184605265316431438061206184603240516431548053804380531032106184))).map Grid.toRows)
private def box36653_14_gram322_run8 : Option (Grid 11) := box36653_14_gram322_run8Rows.map Grid.ofRows
private theorem box36653_14_gram322_run8_eq : (box36653_14_gram322_run0.bind (run row36653Orientation.signs 8 0x318081603160612061848162605261323261643132606520612065106184605265316431438061206184603240516431548053804380531032106184)) = box36653_14_gram322_run8 := by decide +kernel

private def box36653_14_gram322_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram322_run8.bind (run row36653Orientation.signs 8 0x3180816031606120618481626052613232616431326065206120651061846052653164314380612061846032))).map Grid.toRows)
private def box36653_14_gram322_run16 : Option (Grid 11) := box36653_14_gram322_run16Rows.map Grid.ofRows
private theorem box36653_14_gram322_run16_eq : (box36653_14_gram322_run8.bind (run row36653Orientation.signs 8 0x3180816031606120618481626052613232616431326065206120651061846052653164314380612061846032)) = box36653_14_gram322_run16 := by decide +kernel

private def box36653_14_gram322_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram322_run16.bind (run row36653Orientation.signs 8 0x31808160316061206184816260526132326164313260652061206510))).map Grid.toRows)
private def box36653_14_gram322_run24 : Option (Grid 11) := box36653_14_gram322_run24Rows.map Grid.ofRows
private theorem box36653_14_gram322_run24_eq : (box36653_14_gram322_run16.bind (run row36653Orientation.signs 8 0x31808160316061206184816260526132326164313260652061206510)) = box36653_14_gram322_run24 := by decide +kernel

private def box36653_14_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram322_run24.bind (run row36653Orientation.signs 6 0x318081603160612061848162))).map Grid.toRows)
private def box36653_14_gram322_run32 : Option (Grid 11) := box36653_14_gram322_run32Rows.map Grid.ofRows
private theorem box36653_14_gram322_run32_eq : (box36653_14_gram322_run24.bind (run row36653Orientation.signs 6 0x318081603160612061848162)) = box36653_14_gram322_run32 := by decide +kernel

private theorem box36653_14_gram322_run : box36653_14_gram321_left.bind (run row36653Orientation.signs 38 0x31808160316061206184816260526132326164313260652061206510618460526531643143806120618460324051643154805380438053103210618464836582405154804380318082508150) = box36653_14_gram322_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x31808160316061206184816260526132326164313260652061206510618460526531643143806120618460324051643154805380438053103210618464836582405154804380318082508150 box36653_14_gram322_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x318081603160612061848162605261323261643132606520612065106184605265316431438061206184603240516431548053804380531032106184 box36653_14_gram322_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x3180816031606120618481626052613232616431326065206120651061846052653164314380612061846032 box36653_14_gram322_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x31808160316061206184816260526132326164313260652061206510 box36653_14_gram322_run24_eq (box36653_14_gram322_run32_eq))))

def box36653_14_gram322 : Tree 11 := .close 38 0x31808160316061206184816260526132326164313260652061206510618460526531643143806120618460324051643154805380438053103210618464836582405154804380318082508150
private theorem box36653_14_gram322_checked : box36653_14_gram322.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram321_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram322_run (by decide +kernel)

private def box36653_14_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram321_right.bind (run row36653Orientation.signs 8 0x5041542042104286408660524051653164315431432165206120312053a84286a384618460526431438065206120531082104210408561846052405165805480318082508150))).map Grid.toRows)
private def box36653_14_gram323_run0 : Option (Grid 11) := box36653_14_gram323_run0Rows.map Grid.ofRows
private theorem box36653_14_gram323_run0_eq : (box36653_14_gram321_right.bind (run row36653Orientation.signs 8 0x5041542042104286408660524051653164315431432165206120312053a84286a384618460526431438065206120531082104210408561846052405165805480318082508150)) = box36653_14_gram323_run0 := by decide +kernel

private def box36653_14_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram323_run0.bind (run row36653Orientation.signs 8 0x5041542042104286408660524051653164315431432165206120312053a84286a3846184605264314380652061205310821042104085))).map Grid.toRows)
private def box36653_14_gram323_run8 : Option (Grid 11) := box36653_14_gram323_run8Rows.map Grid.ofRows
private theorem box36653_14_gram323_run8_eq : (box36653_14_gram323_run0.bind (run row36653Orientation.signs 8 0x5041542042104286408660524051653164315431432165206120312053a84286a3846184605264314380652061205310821042104085)) = box36653_14_gram323_run8 := by decide +kernel

private def box36653_14_gram323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram323_run8.bind (run row36653Orientation.signs 8 0x5041542042104286408660524051653164315431432165206120312053a84286a38461846052))).map Grid.toRows)
private def box36653_14_gram323_run16 : Option (Grid 11) := box36653_14_gram323_run16Rows.map Grid.ofRows
private theorem box36653_14_gram323_run16_eq : (box36653_14_gram323_run8.bind (run row36653Orientation.signs 8 0x5041542042104286408660524051653164315431432165206120312053a84286a38461846052)) = box36653_14_gram323_run16 := by decide +kernel

private def box36653_14_gram323_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram323_run16.bind (run row36653Orientation.signs 8 0x50415420421042864086605240516531643154314321))).map Grid.toRows)
private def box36653_14_gram323_run24 : Option (Grid 11) := box36653_14_gram323_run24Rows.map Grid.ofRows
private theorem box36653_14_gram323_run24_eq : (box36653_14_gram323_run16.bind (run row36653Orientation.signs 8 0x50415420421042864086605240516531643154314321)) = box36653_14_gram323_run24 := by decide +kernel

private def box36653_14_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram323_run24.bind (run row36653Orientation.signs 3 0x504154204210))).map Grid.toRows)
private def box36653_14_gram323_run32 : Option (Grid 11) := box36653_14_gram323_run32Rows.map Grid.ofRows
private theorem box36653_14_gram323_run32_eq : (box36653_14_gram323_run24.bind (run row36653Orientation.signs 3 0x504154204210)) = box36653_14_gram323_run32 := by decide +kernel

private theorem box36653_14_gram323_run : box36653_14_gram321_right.bind (run row36653Orientation.signs 35 0x5041542042104286408660524051653164315431432165206120312053a84286a384618460526431438065206120531082104210408561846052405165805480318082508150) = box36653_14_gram323_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x5041542042104286408660524051653164315431432165206120312053a84286a384618460526431438065206120531082104210408561846052405165805480318082508150 box36653_14_gram323_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x5041542042104286408660524051653164315431432165206120312053a84286a3846184605264314380652061205310821042104085 box36653_14_gram323_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x5041542042104286408660524051653164315431432165206120312053a84286a38461846052 box36653_14_gram323_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x50415420421042864086605240516531643154314321 box36653_14_gram323_run24_eq (box36653_14_gram323_run32_eq))))

def box36653_14_gram323 : Tree 11 := .close 35 0x5041542042104286408660524051653164315431432165206120312053a84286a384618460526431438065206120531082104210408561846052405165805480318082508150
private theorem box36653_14_gram323_checked : box36653_14_gram323.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram321_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram323_run (by decide +kernel)

def box36653_14_gram321 : Tree 11 := .split 7 0x6120603240513210318081502150 0 8 (89710961707705) box36653_14_gram322 box36653_14_gram323
private theorem box36653_14_gram321_checked : box36653_14_gram321.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram317_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram321_run box36653_14_gram321_left_eq box36653_14_gram321_right_eq box36653_14_gram322_checked box36653_14_gram323_checked

def box36653_14_gram317 : Tree 11 := .split 0 0x0 0 5 (163680793849423) box36653_14_gram318 box36653_14_gram321
private theorem box36653_14_gram317_checked : box36653_14_gram317.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram313_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram317_run box36653_14_gram317_left_eq box36653_14_gram317_right_eq box36653_14_gram318_checked box36653_14_gram321_checked

def box36653_14_gram313 : Tree 11 := .split 0 0x0 5 8 (-126695877778564) box36653_14_gram314 box36653_14_gram317
private theorem box36653_14_gram313_checked : box36653_14_gram313.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram297_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram313_run box36653_14_gram313_left_eq box36653_14_gram313_right_eq box36653_14_gram314_checked box36653_14_gram317_checked

def box36653_14_gram297 : Tree 11 := .split 0 0x0 0 8 (77382656350752) box36653_14_gram298 box36653_14_gram313
theorem box36653_14_gram297_checked : box36653_14_gram297.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram296_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram297_run box36653_14_gram297_left_eq box36653_14_gram297_right_eq box36653_14_gram298_checked box36653_14_gram313_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
